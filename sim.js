/* 스트리트뷰 드라이빙 시뮬레이터 — Google Maps JavaScript API + Street View
 * 원리: 스트리트뷰는 사진 지점(pano)끼리 연결(link)되어 있다. 차량 방향(heading)에 가장 가까운
 * 연결 지점으로 주행 거리만큼 이동(setPano)하며, 이동 사이의 화면은 사진 전환으로 표현한다.
 */
(() => {
  'use strict';
  const $ = (id) => document.getElementById(id);
  const DEG = Math.PI / 180;
  const VMAX = 22;                 // m/s (약 80 km/h)
  const KEY_STORE = 'streetDrive.apiKey';
  const LINK_CONE = 70;            // 차 방향 기준 이 각도 안의 연결 지점만 후보로 본다
  const TRAIL_MAX = 2000;

  // 출발 위치 목록 (대략적인 좌표)
  const PRESETS = [
    { name: '서울 강남역 사거리', lat: 37.4979, lng: 127.0276 },
    { name: '서울 세종대로 (광화문)', lat: 37.5729, lng: 126.9769 },
    { name: '부산 해운대 해변로', lat: 35.1587, lng: 129.1604 },
    { name: '제주 시내 (연동)', lat: 33.4890, lng: 126.4983 },
    { name: '뉴욕 타임스스퀘어', lat: 40.7580, lng: -73.9855 },
    { name: '샌프란시스코 롬바드 스트리트', lat: 37.8021, lng: -122.4187 },
    { name: '파리 샹젤리제', lat: 48.8698, lng: 2.3076 },
    { name: '도쿄 시부야', lat: 35.6595, lng: 139.7005 },
  ];

  // ---------- 상태 ----------
  let gmaps = null, svc = null, geocoder = null;
  let pano = null, mini = null, miniMarker = null, trail = null, mapsInited = false;
  let loading = null, panoEls = [], panoInsts = [], actIdx = 0;   // 두 스트리트뷰를 번갈아 쓴다 (loading: 뒤에서 불러오는 중)
  let started = false, paused = false;
  let lastT = performance.now();
  let lastPovSent = 0, lastIconRot = -999, pendingCarry = 0, busyAt = 0;
  let curPanoId = null, prevPanoId = null;   // 현재/직전 사진 지점 (직전 지점으로 되돌아가지 않기 위함)
  const cache = new Map();         // pano id -> {lat, lng}
  const pending = new Set();       // 위치 조회 중인 pano id
  const keys = {};
  const car = {
    heading: 0, speed: 0, travelled: 0, lat: 0, lng: 0,
    links: [], busy: false, needHeading: true,
    startPano: null, startHeading: 0, startName: '',
  };

  // ---------- 유틸 ----------
  const clamp = (x, a, b) => Math.min(b, Math.max(a, x));
  const norm360 = (h) => ((h % 360) + 360) % 360;
  const angDiff = (a, b) => ((a - b) % 360 + 540) % 360 - 180;   // -180..180
  function dist(lat1, lng1, lat2, lng2) {                      // 미터 (하버사인)
    const R = 6371000, p = DEG;
    const dLat = (lat2 - lat1) * p, dLng = (lng2 - lng1) * p;
    const a = Math.sin(dLat / 2) ** 2 + Math.cos(lat1 * p) * Math.cos(lat2 * p) * Math.sin(dLng / 2) ** 2;
    return 2 * R * Math.asin(Math.sqrt(a));
  }
  const compass = (h) => ['N', 'NE', 'E', 'SE', 'S', 'SW', 'W', 'NW'][Math.round(norm360(h) / 45) % 8];
  const withTimeout = (p, ms) => Promise.race([p, new Promise((_, rej) => setTimeout(() => rej(new Error('지도 로딩 시간 초과 (API 키 또는 네트워크 확인)')), ms))]);

  // ---------- Google 지도 로딩 ----------
  function loadGoogle(key) {
    if (window.google && google.maps && google.maps.StreetViewPanorama) return Promise.resolve();
    return new Promise((resolve, reject) => {
      window.gm_authFailure = () => reject(new Error(
        'API 키가 거부되었습니다. Maps JavaScript API와 Street View가 이 키에 대해 사용 설정되어 있고 결제 계정이 연결되어 있는지 확인하세요.'));
      window.__streetDriveInit = () => resolve();
      const s = document.createElement('script');
      s.src = 'https://maps.googleapis.com/maps/api/js?key=' + encodeURIComponent(key) + '&callback=__streetDriveInit';
      s.async = true;
      s.onerror = () => reject(new Error('Google 지도 스크립트를 불러오지 못했습니다 (네트워크 확인).'));
      document.head.appendChild(s);
    });
  }
  function geocode(q) {
    return new Promise((resolve, reject) => geocoder.geocode({ address: q }, (r, s) => {
      if (s === 'OK' && r[0]) resolve(r[0].geometry.location);
      else reject(new Error('장소를 찾지 못했습니다: ' + q));
    }));
  }
  function nearestPano(latLng) {
    return new Promise((resolve, reject) => svc.getPanorama({
      location: latLng, radius: 300,
      preference: gmaps.StreetViewPreference.NEAREST,
      source: gmaps.StreetViewSource.OUTDOOR,
    }, (d, s) => s === 'OK' ? resolve(d) : reject(new Error('이 근처에는 도로 스트리트뷰 사진이 없습니다. 다른 위치를 입력해 보세요.'))));
  }
  function fetchLatLng(id) {               // 연결 지점의 좌표를 캐시에 저장
    if (cache.has(id) || pending.has(id)) return;
    pending.add(id);
    svc.getPanorama({ pano: id }, (d, s) => {
      pending.delete(id);
      if (s === 'OK') {
        const c = { lat: d.location.latLng.lat(), lng: d.location.latLng.lng() };
        cache.set(id, c);
        if (id === curPanoId) { car.lat = c.lat; car.lng = c.lng; }   // 현재 지점 좌표가 늦게 온 경우
      }
    });
  }

  // ---------- 지도/스트리트뷰 구성 ----------
  function setupMaps(data) {
    const el1 = $('pano');
    const el2 = document.createElement('div');
    el2.style.cssText = 'position:absolute;inset:0;opacity:0;pointer-events:none;';
    el1.after(el2);
    panoEls = [el1, el2];
    for (const el of panoEls) el.style.transition = 'opacity .2s';
    panoInsts = [makePano(el1, data.location.pano), makePano(el2, data.location.pano)];
    actIdx = 0;
    pano = panoInsts[0];

    const ll = data.location.latLng;
    mini = new gmaps.Map($('mini'), {
      center: ll, zoom: 17, disableDefaultUI: true, gestureHandling: 'none', clickableIcons: false,
      mapTypeId: 'roadmap',
    });
    trail = new gmaps.Polyline({ map: mini, strokeColor: '#ffb000', strokeWeight: 4, strokeOpacity: .9 });
    miniMarker = new gmaps.Marker({
      map: mini, position: ll, clickable: false,
      icon: { path: gmaps.SymbolPath.FORWARD_CLOSED_ARROW, scale: 6, fillColor: '#ff3b6b', fillOpacity: 1,
        strokeColor: '#ffffff', strokeWeight: 1.5, rotation: 0 },
    });
    mapsInited = true;
  }
  function makePano(el, panoId) {
    const inst = new gmaps.StreetViewPanorama(el, {
      pano: panoId, pov: { heading: 0, pitch: 0 }, visible: true,
      clickToGo: false, linksControl: false, panControl: false, addressControl: false,
      fullscreenControl: false, zoomControl: false, motionTracking: false,
      motionTrackingControl: false, enableCloseButton: false,
    });
    inst.addListener('pano_changed', () => onInstPanoChanged(inst));
    inst.addListener('links_changed', () => { if (inst === pano) onLinksChanged(); });
    inst.addListener('pov_changed', () => { if (inst === pano) onPovChanged(); });
    return inst;
  }
  function standbyInst() { return panoInsts[1 - actIdx]; }
  function onInstPanoChanged(inst) {
    if (inst !== pano) {
      if (inst !== loading) return;        // 뒤에서 미리 불러온 사진이 준비됐을 때만 전환
      showPano(inst);
    }
    onPanoChanged();
  }
  function showPano(inst) {                // 크로스페이드: 새 사진을 켜고 이전 사진을 끈다
    const next = panoInsts.indexOf(inst);
    panoEls[next].style.opacity = '1';
    panoEls[next].style.pointerEvents = 'auto';
    panoEls[actIdx].style.opacity = '0';
    panoEls[actIdx].style.pointerEvents = 'none';
    actIdx = next;
    pano = inst;
    loading = null;
    lastPovSent = -999;                    // 새 화면의 시점을 강제로 맞춘다
  }
  function setIconRotation(h) {
    if (!miniMarker) return;
    miniMarker.setIcon(Object.assign({}, miniMarker.getIcon(), { rotation: h }));
    lastIconRot = h;
  }
  function setPov(h) {                     // 우리가 시점을 바꿀 때 (pov_changed 오인 방지용 기록)
    if (!pano) return;
    if (Math.abs(angDiff(h, lastPovSent)) > 0.2) {
      pano.setPov({ heading: h, pitch: 0 });
      lastPovSent = h;
    }
  }

  // ---------- 스트리트뷰 이벤트 ----------
  function onPanoChanged() {
    car.busy = false;                      // 위치를 못 읽어도 전환은 끝난 것으로 본다
    const id = pano.getPano();
    if (!id) return;
    const p = pano.getPosition();
    if (p) cache.set(id, { lat: p.lat(), lng: p.lng() });
    const known = cache.get(id);
    if (known) { car.lat = known.lat; car.lng = known.lng; }
    else fetchLatLng(id);                  // 위치를 모르면 조회 결과가 오면 갱신 (아래 fetchLatLng)
    prevPanoId = curPanoId; curPanoId = id;
    car.links = [];                        // 옛 지점의 연결 목록을 버리고 새 목록을 받는다
    car.travelled = pendingCarry;          // 연결 지점 사이에서 넘긴 거리 이월
    pendingCarry = 0;
    setPov(car.heading);

    const path = trail.getPath();
    path.push(new gmaps.LatLng(car.lat, car.lng));
    if (path.getLength() > TRAIL_MAX) path.removeAt(0);
    mini.panTo({ lat: car.lat, lng: car.lng });
    miniMarker.setPosition({ lat: car.lat, lng: car.lng });
    setIconRotation(car.heading);
    onLinksChanged();                      // 현재 지점의 연결 목록을 바로 읽는다
  }
  function onLinksChanged() {
    const links = pano.getLinks() || [];
    car.links = links.map((l) => ({ pano: l.pano, heading: l.heading }));
    car.links.forEach((l) => fetchLatLng(l.pano));
    if (car.needHeading && car.links.length) {       // 출발 시 도로 방향으로 맞춤
      car.heading = norm360(car.links[0].heading);
      car.needHeading = false;
      setPov(car.heading);
    }
  }
  function onPovChanged() {                // 사용자가 화면을 드래그해 둘러보면 차 방향도 따라간다
    const h = pano.getPov().heading;
    if (Math.abs(angDiff(h, lastPovSent)) > 1.5) {
      car.heading = norm360(h);
      lastPovSent = h;
    }
  }

  // 차 방향에 가장 가까운 연결 지점 (cone 안에서)
  function bestLink(maxDeg) {
    let best = null, bd = maxDeg;
    for (const l of car.links) {
      if (l.pano === prevPanoId) continue;   // 방금 지나온 지점으로 되돌아가지 않는다
      const d = Math.abs(angDiff(l.heading, car.heading));
      if (d <= bd) { bd = d; best = l; }
    }
    return best;
  }

  // ---------- 주행 ----------
  function setStatus(text) {
    const el = $('hudStatus');
    if (el.textContent !== text) el.textContent = text;
  }
  function update(dt) {
    // 가속/제동
    if (keys.w) car.speed += 2.5 * dt;
    else if (keys.s) car.speed -= (car.speed > 0.5 ? 7 : 1.5) * dt;
    else car.speed -= 0.5 * dt;             // 자연 감속
    if (keys.space) car.speed -= 12 * dt;   // 핸드브레이크
    car.speed = clamp(car.speed, 0, VMAX);

    // 조향
    const steer = (keys.d ? 1 : 0) - (keys.a ? 1 : 0);
    if (steer) {
      car.heading = norm360(car.heading + steer * 55 * dt * clamp(car.speed / 6, 0.35, 1));
    } else if (car.speed > 0.5) {
      const b = bestLink(LINK_CONE);        // 자동 차선 유지
      if (b) car.heading = norm360(car.heading + angDiff(b.heading, car.heading) * Math.min(1, 1.2 * dt));
    }

    // 이동
    if (car.busy && performance.now() - busyAt > 4000) car.busy = false;   // 전환이 멈추면 다시 시도
    if (car.speed <= 0.2) {
      setStatus('정지');
    } else if (car.busy) {
      setStatus('사진 전환 중…');
    } else {
      car.travelled += car.speed * dt;
      const b = bestLink(LINK_CONE);
      if (!b) {
        car.speed = Math.max(0, car.speed - 14 * dt);
        setStatus('막다른 길 · 방향(A/D)을 돌리세요');
      } else {
        const c = cache.get(b.pano);
        if (!c) {
          fetchLatLng(b.pano);
          setStatus('연결 지점 좌표 조회 중…');
        } else {
          const d = dist(car.lat, car.lng, c.lat, c.lng);
          if (car.travelled >= d) {
            car.busy = true; busyAt = performance.now();
            pendingCarry = car.travelled - d;
            loading = standbyInst();       // 뒤쪽 스트리트뷰에서 다음 사진을 불러온다
            loading.setPano(b.pano);
            setStatus('');
          } else {
            setStatus('다음 지점까지 ' + Math.round(d - car.travelled) + ' m · 차 ' +
              car.lat.toFixed(5) + ',' + car.lng.toFixed(5) + ' → ' + c.lat.toFixed(5) + ',' + c.lng.toFixed(5));
          }
        }
      }
    }

    // 시점 및 HUD
    setPov(car.heading);
    if (Math.abs(angDiff(car.heading, lastIconRot)) > 3) setIconRotation(car.heading);
    $('hudSpeed').innerHTML = Math.round(car.speed * 3.6) + '<small>km/h</small>';
    $('hudHead').textContent = compass(car.heading) + ' ' + Math.round(norm360(car.heading)) + '°';
  }
  function frame(now) {
    const dt = Math.min(0.05, (now - lastT) / 1000);
    lastT = now;
    if (started && !paused) update(dt);
    requestAnimationFrame(frame);
  }

  // ---------- 조작 ----------
  // e.code(물리 키 위치)로 판별한다. e.key는 한글 입력 상태에서 'ㅈ', 'ㅁ' 등이 되어 W/A/S/D가 안 먹는다.
  const CODE_MAP = {
    KeyW: 'w', ArrowUp: 'w', KeyS: 's', ArrowDown: 's',
    KeyA: 'a', ArrowLeft: 'a', KeyD: 'd', ArrowRight: 'd',
    Space: 'space', KeyP: 'p', KeyR: 'r', KeyH: 'h',
  };
  function keyOf(e) {
    return CODE_MAP[e.code] || '';
  }
  function togglePause() {
    paused = !paused;
    $('btnPause').textContent = paused ? '재개' : '일시정지';
    $('paused').style.display = paused ? 'block' : 'none';
    if (paused) for (const k in keys) keys[k] = false;
  }
  function resetDrive() {
    if (!pano || !car.startPano) return;
    car.speed = 0; car.travelled = 0; car.heading = car.startHeading;
    trail.getPath().clear();
    if (pano.getPano() === car.startPano) {
      car.busy = false;
      setPov(car.heading);
    } else {
      car.busy = true;
      loading = standbyInst();
      loading.setPano(car.startPano);
    }
  }
  window.addEventListener('keydown', (e) => {
    if (!started) return;
    if (e.target && /INPUT|SELECT|TEXTAREA/.test(e.target.tagName)) return;
    const k = keyOf(e);
    if (['w', 'a', 's', 'd', 'space'].includes(k)) { keys[k] = true; e.preventDefault(); }
    if (k === 'p') togglePause();
    if (k === 'r') resetDrive();
    if (k === 'h') $('help').classList.toggle('hidden');
  });
  window.addEventListener('keyup', (e) => {
    const k = keyOf(e);
    if (k in keys) keys[k] = false;
  });
  window.addEventListener('blur', () => { for (const k in keys) keys[k] = false; });
  $('btnPause').onclick = togglePause;
  $('btnReset').onclick = resetDrive;
  $('btnHelp').onclick = () => $('help').classList.toggle('hidden');

  // ---------- 시작 화면 ----------
  function fillPresets() {
    PRESETS.forEach((p, i) => $('preset').add(new Option(p.name, i)));
  }
  async function startDrive() {
    const err = $('startErr');
    err.textContent = '';
    const key = $('apiKey').value.trim();
    if (!key) { err.textContent = 'API 키를 입력하세요.'; return; }
    if ($('remember').checked) localStorage.setItem(KEY_STORE, key);
    else localStorage.removeItem(KEY_STORE);

    $('go').disabled = true;
    err.textContent = '지도 불러오는 중…';
    try {
      await withTimeout(loadGoogle(key), 15000);
      gmaps = google.maps;
      if (!svc) { svc = new gmaps.StreetViewService(); geocoder = new gmaps.Geocoder(); }

      const q = $('query').value.trim();
      let latLng, name;
      if (q) {
        err.textContent = '위치 검색 중…';
        latLng = await geocode(q);
        name = q;
      } else {
        const p = PRESETS[+$('preset').value];
        latLng = { lat: p.lat, lng: p.lng };
        name = p.name;
      }
      err.textContent = '도로 사진 찾는 중…';
      const data = await nearestPano(latLng);

      if (!mapsInited) setupMaps(data);
      else {
        trail.getPath().clear();
        loading = null;
        pano.setPano(data.location.pano);
        mini.setCenter(data.location.latLng);
        miniMarker.setPosition(data.location.latLng);
      }
      car.startPano = data.location.pano;
      cache.set(data.location.pano, { lat: data.location.latLng.lat(), lng: data.location.latLng.lng() });
      car.startName = name;
      // 사진을 찍을 때의 전방(차량 진행 방향)으로 시작한다. 첫 연결 지점 방향은 뒤쪽일 수 있다.
      const ch = data.tiles && data.tiles.centerHeading;
      car.heading = typeof ch === 'number' ? norm360(ch) : 0;
      car.startHeading = car.heading;
      car.needHeading = false;
      car.speed = 0; car.travelled = 0; car.busy = false;
      car.links = []; pendingCarry = 0;
      $('hudLoc').textContent = name;
      setStatus('');
      $('start').style.display = 'none';
      started = true;
      lastT = performance.now();
    } catch (e) {
      err.textContent = e.message;
    } finally {
      $('go').disabled = false;
    }
  }

  function init() {
    fillPresets();
    const saved = localStorage.getItem(KEY_STORE);
    if (saved) $('apiKey').value = saved;
    $('go').onclick = startDrive;
    $('apiKey').addEventListener('keydown', (e) => { if (e.key === 'Enter') startDrive(); });
    requestAnimationFrame(frame);
  }
  init();
})();

/* Homepage cover: Roman turns to the Trapezium, collects light from stars A–D and takes a picture,
   then pauses, re-aims and takes the next one, in an endless loop.
   The light follows simple physics, not to scale: the stars shine steadily in every direction, photons leave
   at random times, move in straight lines at one speed, and only those that line up with the mirror are collected.
   The photons freeze during the pause and then carry on from the same places.
   It plays for everyone, including when the system asks for reduced motion (Windows sends that request whenever
   "Animation effects" is off), so the Pause button must stay visible. Without JavaScript the cover is a still. */
(() => {
  const scene = document.querySelector('.carina-panorama');
  const cluster = scene?.querySelector('.orion-trapezium');
  const scope = scene?.querySelector('.roman-scope');
  const mirror = scene?.querySelector('.roman-mirror');
  const button = document.querySelector('.cover-toggle');
  const canvas = scene?.querySelector('canvas');
  const ctx = canvas?.getContext('2d');
  if (!ctx || !cluster || !scope || !mirror || !button) return;

  // Seconds within a cycle: on target, picture taken, pause over. The first cycle starts LEAD seconds early,
  // so pictures come at 3, 6, 9 ... seconds.
  const AIMED = .9, SHUTTER = 2, CYCLE = 3, LEAD = 1;
  const PERIOD = 18;                       // each photon is emitted again after this long
  // Centers of A, B, C and D in the 512 × 512 Orion image.
  const STARS = [[337, 249], [297, 180], [249, 327], [142, 269]];
  const PHOTONS = 2800;                    // total emitted per period on a wide screen
  const clamp = x => Math.min(1, Math.max(0, x));
  const ease = x => { x = clamp(x); return x * x * x * (x * (6 * x - 15) + 10); };
  // Fixed pseudo-random numbers, so every cycle looks the same.
  const noise = n => { const x = Math.sin(n * 127.1 + 11.7) * 43758.5453; return x - Math.floor(x); };

  // Photons that miss the mirror are drawn on a layer behind the telescope.
  const back = document.createElement('canvas');
  back.setAttribute('aria-hidden', 'true');
  scope.before(back);
  const behind = back.getContext('2d');

  const photons = Array.from({ length: PHOTONS }, (_, i) => {
    const angle = 2 * Math.PI * noise(i + .3);
    return { emitted: PERIOD * noise(i + .1), cos: Math.cos(angle), sin: Math.sin(angle) };
  });

  // A narrow cyan streak with a fading tail distinguishes moving light from the fixed stars.
  const streak = document.createElement('canvas');
  streak.width = 32;
  streak.height = 8;
  const ink = streak.getContext('2d');
  const trail = ink.createLinearGradient(0, 0, 32, 0);
  trail.addColorStop(0, 'rgba(20,208,255,0)');
  trail.addColorStop(.7, 'rgba(34,224,255,.96)');
  trail.addColorStop(1, '#8bfff9');
  ink.fillStyle = trail;
  ink.beginPath();
  ink.moveTo(0, 4);
  ink.lineTo(28, 0);
  ink.arc(28, 4, 4, -Math.PI / 2, Math.PI / 2);
  ink.fill();

  let aimed, stars, target, width = 0, height = 0, clock = -LEAD, last = 0, frame = 0;
  let visible = true, paused = false;

  // 0 is the resting pose, 1 points at the cluster.
  function turn(aim) {
    const mix = (a, b) => a + (b - a) * aim;
    scope.style.transform =
      `perspective(1100px) rotateY(${mix(24, -14)}deg) rotateX(${mix(-5, 4)}deg) rotate(${mix(-10, 6)}deg)`;
  }

  function mirrorPosition() {
    const box = scene.getBoundingClientRect(), m = mirror.getBoundingClientRect();
    return { x: m.left + m.width / 2 - box.left, y: m.top + m.height / 2 - box.top, width: m.width, height: m.height };
  }

  function resize() {
    const ratio = Math.min(devicePixelRatio || 1, 2);
    width = scene.clientWidth; height = scene.clientHeight;
    canvas.width = Math.round(width * ratio); canvas.height = Math.round(height * ratio);
    ctx.setTransform(ratio, 0, 0, ratio, 0, 0);
    // The back layer sits inside the telescope's box, so shift it to line up with the cover.
    const box = scene.getBoundingClientRect(), parent = back.parentElement.getBoundingClientRect();
    back.width = canvas.width; back.height = canvas.height;
    Object.assign(back.style, { left: `${box.left - parent.left}px`, top: `${box.top - parent.top}px`, width: `${width}px`, height: `${height}px` });
    behind.setTransform(ratio, 0, 0, ratio, 0, 0);
    // Keep the four sources and viewfinder registered with the responsive photo.
    const image = cluster.getBoundingClientRect();
    const left = image.left - box.left, top = image.top - box.top;
    stars = STARS.map(([x, y]) => [left + image.width * x / 512, top + image.height * y / 512]);
    target = { x: left + image.width / 2, y: top + image.height / 2, size: image.width };
    // Test photons against the aimed mirror so none appear or vanish as it turns.
    const pose = scope.style.transform;
    turn(1);
    aimed = mirrorPosition();
    scope.style.transform = pose;
  }

  function glow(x, y, r, color, alpha) {
    if (alpha <= 0) return;
    const g = ctx.createRadialGradient(x, y, 0, x, y, r);
    g.addColorStop(0, `rgba(${color},${alpha})`);
    g.addColorStop(1, `rgba(${color},0)`);
    ctx.fillStyle = g;
    ctx.fillRect(x - r, y - r, 2 * r, 2 * r);
  }

  function draw() {
    const cycle = Math.max(0, Math.floor(clock / CYCLE)), t = clock - cycle * CYCLE;
    // The first turn starts from the resting pose. Later ones are a smaller nudge away and back.
    const aim = cycle === 0 ? ease((t + LEAD) / (AIMED + LEAD)) : 1 - .25 * ease(t / .5) * (1 - ease((t - .4) / (AIMED - .4)));
    turn(aim);

    ctx.clearRect(0, 0, width, height);
    behind.clearRect(0, 0, width, height);
    const m = mirrorPosition(), mx = m.x, my = m.y;
    const w = Math.max(4, Math.min(5.8, height / 48)), h = w / 4;
    const speed = Math.max(.056 * width, .18 * height);      // one speed for all photons, in pixels per second
    const count = Math.round(PHOTONS * Math.min(1, Math.max(.3, width * height / 385000)));
    const radius = aimed.height * .42;
    ctx.globalCompositeOperation = behind.globalCompositeOperation = 'lighter';

    // The photon clock counts running time only, so it stops during each pause.
    const start = cycle * SHUTTER, now = start + Math.min(t, SHUTTER);
    let collected = 0;
    for (let i = 0; i < count; i++) {
      const [sx, sy] = stars[i % stars.length];
      const dx = aimed.x - sx, dy = aimed.y - sy;
      const { emitted, cos, sin } = photons[i];
      const age = ((now - emitted) % PERIOD + PERIOD) % PERIOD, travelled = speed * age;
      // Straight path: does it cross the mirror, and does it arrive during the exposure?
      const along = dx * cos + dy * sin, miss = Math.abs(dx * sin - dy * cos);
      const arrival = now - age + along / speed;
      const blocked = along > 0 && miss < radius;
      const hit = blocked && arrival > 0 && arrival % SHUTTER > AIMED;
      if (hit && arrival > start && arrival <= now) collected++;
      if (blocked && travelled >= along) continue;
      const x = sx + travelled * cos, y = sy + travelled * sin;
      if (x < -w || x > width + w || y < -w || y > height + w) continue;
      const layer = hit ? ctx : behind;
      layer.save();
      layer.translate(x, y);
      layer.transform(cos, sin, -sin, cos, 0, 0);
      layer.drawImage(streak, -w, -h / 2, w, h);
      layer.restore();
    }

    // The mirror brightens with each photon collected and fades after the exposure is read out.
    const after = t - SHUTTER;
    const flash = after < 0 ? 0 : Math.exp(-after * 3.2);
    const charge = Math.min(1, collected / (count * .024 * (SHUTTER - AIMED) / PERIOD)) * (after < 0 ? 1 : Math.exp(-after * 4));
    glow(mx, my, m.width * .85, '255,232,195', .6 * charge);
    ctx.globalCompositeOperation = 'source-over';
    scene.dataset.collected = collected;

    // Frame the cluster without covering the star labels.
    const lock = Math.max(cycle === 0 ? 0 : 1 - ease(t / .35), ease((t - .4) / .5));
    if (lock > 0) {
      const { x: sx, y: sy } = target;
      const rx = target.size * (.32 + .045 * (1 - lock) - .01 * flash), ry = rx * .77, c = rx * .2;
      if (flash > .02) { ctx.fillStyle = `rgba(255,248,230,${.18 * flash})`; ctx.fillRect(sx - rx, sy - ry, 2 * rx, 2 * ry); }
      ctx.strokeStyle = `rgba(255,255,255,${.85 * lock})`;
      ctx.lineWidth = 1.5;
      ctx.beginPath();
      for (const [u, v] of [[-1, -1], [1, -1], [1, 1], [-1, 1]]) {
        ctx.moveTo(sx + u * rx, sy + v * (ry - c)); ctx.lineTo(sx + u * rx, sy + v * ry); ctx.lineTo(sx + u * (rx - c), sy + v * ry);
      }
      ctx.stroke();
    }
  }

  function tick(now) {
    clock += Math.min(.1, (now - last) / 1000);
    last = now;
    draw();
    frame = requestAnimationFrame(tick);
  }

  function update() {
    cancelAnimationFrame(frame);
    button.hidden = false;
    button.textContent = paused ? 'Play' : 'Pause';
    button.setAttribute('aria-label', `${paused ? 'Play' : 'Pause'} the telescope animation`);
    if (!paused && visible && !document.hidden) {
      last = performance.now();
      frame = requestAnimationFrame(tick);
    }
  }

  button.addEventListener('click', () => { paused = !paused; update(); });
  document.addEventListener('visibilitychange', update);
  new IntersectionObserver(([entry]) => { visible = entry.isIntersecting; update(); }).observe(scene);
  new ResizeObserver(() => { resize(); draw(); }).observe(scene);
  resize();
  update();
})();

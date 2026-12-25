/* Homepage cover: Roman turns to a bright star, collects its light and takes a picture,
   then pauses, re-aims and takes the next one, in an endless loop.
   The light follows simple physics, not to scale: the star shines steadily in every direction, photons leave
   at random times, move in straight lines at one speed, and only those that line up with the mirror are collected.
   The photons freeze during the pause and then carry on from the same places.
   Without JavaScript, or with reduced motion, the cover is the still illustration. */
(() => {
  const scene = document.querySelector('.carina-panorama');
  const nebula = scene?.querySelector('.carina-nebula');
  const scope = scene?.querySelector('.roman-scope');
  const mirror = scene?.querySelector('.roman-mirror');
  const button = document.querySelector('.cover-toggle');
  const canvas = scene?.querySelector('canvas');
  const ctx = canvas?.getContext('2d');
  if (!ctx || !nebula || !scope || !mirror || !button) return;

  // Seconds within a cycle: on target, picture taken, pause over. The first cycle starts LEAD seconds early,
  // so pictures come at 3, 6, 9 ... seconds.
  const AIMED = .9, SHUTTER = 2, CYCLE = 3, LEAD = 1;
  const PERIOD = 10;                       // each photon is emitted again after this long
  const STAR = [0.3155, 0.451];            // bright star, as fractions of carina-cover.webp
  const PHOTONS = 7500;                    // emitted per period on a wide screen
  // Color, relative wavelength and share of the photons. Color changes the wavelength, never the speed.
  const COLORS = [['185,208,255', .8, .2], ['232,240,255', .95, .22], ['255,240,208', 1.05, .28], ['255,212,170', 1.25, .3]];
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
    const angle = 2 * Math.PI * noise(i + .3), pick = noise(i + .7);
    let color = 0, sum = COLORS[0][2];
    while (pick > sum && color < COLORS.length - 1) sum += COLORS[++color][2];
    return { emitted: PERIOD * noise(i + .1), cos: Math.cos(angle), sin: Math.sin(angle), color };
  });

  // A photon is drawn as a short transverse wave packet. Each color is drawn once and reused.
  const SPRITE = { width: 14, height: 8, scale: 4 };
  const sprites = COLORS.map(([color, wavelength]) => {
    const sprite = document.createElement('canvas');
    sprite.width = SPRITE.width * SPRITE.scale; sprite.height = SPRITE.height * SPRITE.scale;
    const c = sprite.getContext('2d');
    c.scale(SPRITE.scale, SPRITE.scale);
    c.translate(SPRITE.width / 2, SPRITE.height / 2);
    const halo = c.createRadialGradient(0, 0, 0, 0, 0, 3.6);
    halo.addColorStop(0, `rgba(${color},.95)`); halo.addColorStop(.3, `rgba(${color},.4)`); halo.addColorStop(1, `rgba(${color},0)`);
    c.fillStyle = halo; c.fillRect(-4, -4, 8, 8);
    const fade = c.createLinearGradient(-6, 0, 6, 0);
    fade.addColorStop(0, `rgba(${color},0)`); fade.addColorStop(.5, `rgba(${color},1)`); fade.addColorStop(1, `rgba(${color},0)`);
    c.strokeStyle = fade; c.lineWidth = .7;
    c.beginPath();
    for (let x = -6; x <= 6; x += .1) c.lineTo(x, 1.7 * Math.exp(-x * x / 9) * Math.sin(2 * Math.PI * x / (2.6 * wavelength)));
    c.stroke();
    return sprite;
  });

  let aimed, width = 0, height = 0, clock = -LEAD, last = 0, frame = 0;
  let visible = true, paused = false;
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');

  // 0 is the resting pose, 1 points at the star.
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
    // Photons are tested against the mirror as it points at the star, so none appear or vanish as it turns.
    const pose = scope.style.transform;
    turn(1);
    aimed = mirrorPosition();
    scope.style.transform = pose;
  }

  // Where object-fit: cover places the star.
  function starPosition() {
    const w = nebula.naturalWidth || 2008, h = nebula.naturalHeight || 1478;
    const scale = Math.max(width / w, height / h);
    const [px, py] = getComputedStyle(nebula).objectPosition.split(' ').map(v => parseFloat(v) / 100);
    return [(width - w * scale) * px + STAR[0] * w * scale, (height - h * scale) * py + STAR[1] * h * scale];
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
    const [sx, sy] = starPosition();
    const m = mirrorPosition(), mx = m.x, my = m.y;
    const size = Math.max(.55, Math.min(.75, height / 400));
    const w = SPRITE.width * size, h = SPRITE.height * size;
    const speed = Math.max(.1 * width, .32 * height);        // one speed for all photons, in pixels per second
    const count = Math.round(PHOTONS * Math.min(1, Math.max(.3, width * height / 385000)));
    const dx = aimed.x - sx, dy = aimed.y - sy, radius = aimed.height * .42;
    ctx.globalCompositeOperation = behind.globalCompositeOperation = 'lighter';

    // The photon clock counts running time only, so it stops during each pause.
    const start = cycle * SHUTTER, now = start + Math.min(t, SHUTTER);
    let collected = 0;
    for (let i = 0; i < count; i++) {
      const { emitted, cos, sin, color } = photons[i];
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
      layer.drawImage(sprites[color], -w / 2, -h / 2, w, h);
      layer.restore();
    }

    // The mirror brightens with each photon collected and fades after the exposure is read out.
    const after = t - SHUTTER;
    const flash = after < 0 ? 0 : Math.exp(-after * 3.2);
    const charge = Math.min(1, collected / (count * .024 * (SHUTTER - AIMED) / PERIOD)) * (after < 0 ? 1 : Math.exp(-after * 4));
    glow(mx, my, m.width * .85, '255,232,195', .6 * charge);
    ctx.globalCompositeOperation = 'source-over';
    scene.dataset.collected = collected;

    // Viewfinder corners close on the star, blink with the shutter and hold through the pause.
    const lock = Math.max(cycle === 0 ? 0 : 1 - ease(t / .35), ease((t - .4) / .5));
    if (lock > 0) {
      const r = height * (.165 + .1 * (1 - lock) - .02 * flash), c = r * .36;
      if (flash > .02) { ctx.fillStyle = `rgba(255,248,230,${.45 * flash})`; ctx.fillRect(sx - r, sy - r, 2 * r, 2 * r); }
      ctx.strokeStyle = `rgba(255,255,255,${.85 * lock})`;
      ctx.lineWidth = 1.5;
      ctx.beginPath();
      for (const [u, v] of [[-1, -1], [1, -1], [1, 1], [-1, 1]]) {
        ctx.moveTo(sx + u * r, sy + v * (r - c)); ctx.lineTo(sx + u * r, sy + v * r); ctx.lineTo(sx + u * (r - c), sy + v * r);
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
    button.hidden = reduced.matches;
    button.textContent = paused ? 'Play' : 'Pause';
    button.setAttribute('aria-label', `${paused ? 'Play' : 'Pause'} the telescope animation`);
    if (reduced.matches) {
      scope.style.transform = '';
      ctx.clearRect(0, 0, width, height);
      behind.clearRect(0, 0, width, height);
    } else if (!paused && visible && !document.hidden) {
      last = performance.now();
      frame = requestAnimationFrame(tick);
    }
  }

  button.addEventListener('click', () => { paused = !paused; update(); });
  reduced.addEventListener('change', update);
  document.addEventListener('visibilitychange', update);
  new IntersectionObserver(([entry]) => { visible = entry.isIntersecting; update(); }).observe(scene);
  new ResizeObserver(() => { resize(); if (!reduced.matches) draw(); }).observe(scene);
  resize();
  update();
})();

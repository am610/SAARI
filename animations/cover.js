/* Homepage cover: Roman turns to a bright star, collects its light, takes an exposure and turns back.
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

  const CYCLE = 16, AIMED = 3.2, SHUTTER = 10.4, RETURN = 12.4, HOME = 15.6;
  const STAR = [0.3155, 0.451];            // bright star, as fractions of carina-cover.webp
  const PHOTONS = 90, FLIGHT = 2.3;        // photons per exposure, seconds from star to mirror
  const STRAY = 170, DRIFT = 3.4;           // photons that miss the telescope, seconds until they fade
  const clamp = x => Math.min(1, Math.max(0, x));
  const ease = x => { x = clamp(x); return x * x * x * (x * (6 * x - 15) + 10); };
  // Fixed pseudo-random numbers, so every cycle looks the same.
  const noise = n => { const x = Math.sin(n * 127.1 + 11.7) * 43758.5453; return x - Math.floor(x); };

  let width = 0, height = 0, clock = 0, last = 0, frame = 0;
  let visible = true, paused = false;
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');

  function resize() {
    const ratio = Math.min(devicePixelRatio || 1, 2);
    width = scene.clientWidth; height = scene.clientHeight;
    canvas.width = Math.round(width * ratio); canvas.height = Math.round(height * ratio);
    ctx.setTransform(ratio, 0, 0, ratio, 0, 0);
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

  // A photon is drawn as a short packet of waves with a bright front.
  function photon(x, y, angle, size, phase, alpha) {
    ctx.save();
    ctx.translate(x, y);
    ctx.rotate(angle);
    const length = 26 * size;
    const fade = ctx.createLinearGradient(-length, 0, 0, 0);
    fade.addColorStop(0, 'rgba(255,214,140,0)');
    fade.addColorStop(1, `rgba(255,240,205,${alpha})`);
    ctx.strokeStyle = fade;
    ctx.lineWidth = 1.5 * size;
    ctx.beginPath();
    for (let s = -length; s <= 0; s += 1) {
      const envelope = Math.sin(Math.PI * (s + length) / length);
      ctx.lineTo(s, 3.4 * size * envelope * Math.sin(s / (1.25 * size) + phase));
    }
    ctx.stroke();
    ctx.restore();
    glow(x, y, 20 * size, '255,205,130', .42 * alpha);
    glow(x, y, 6.5 * size, '255,240,205', alpha);
  }

  function draw() {
    const t = clock % CYCLE;
    const aim = ease(t / AIMED) * (1 - ease((t - RETURN) / (HOME - RETURN)));
    const mix = (a, b) => a + (b - a) * aim;
    scope.style.transform =
      `perspective(1100px) rotateY(${mix(24, -14)}deg) rotateX(${mix(-5, 4)}deg) rotate(${mix(-10, 6)}deg)`;

    ctx.clearRect(0, 0, width, height);
    const [sx, sy] = starPosition();
    const box = scene.getBoundingClientRect(), m = mirror.getBoundingClientRect();
    const mx = m.left + m.width / 2 - box.left, my = m.top + m.height / 2 - box.top;
    const size = Math.max(.72, Math.min(1.15, height / 270));
    ctx.globalCompositeOperation = 'lighter';

    // Narrow screens get fewer photons.
    const share = Math.min(1, Math.max(.4, width / 1000));
    const photons = Math.round(PHOTONS * share), stray = Math.round(STRAY * share);

    // A soft haze fills the space between the star and the mirror.
    const haze = ease((t - AIMED) / 2) * (1 - ease((t - SHUTTER) / 1.2));
    for (let i = 0; i <= 8; i++) {
      const q = i / 8;
      glow(sx + (mx - sx) * q, sy + (my - sy) * q, height * (.2 + .32 * Math.sin(Math.PI * q)), '255,205,135',
        .08 * haze * (1 + .2 * Math.sin(t * 1.7 - i)));
    }

    // The star shines in every direction; most of its light misses the telescope.
    for (let i = 0; i < stray; i++) {
      const p = (t - AIMED + .6 - (SHUTTER - AIMED - .6) * (i + noise(i + 200)) / stray) / DRIFT;
      if (p <= 0 || p >= 1) continue;
      const angle = 2 * Math.PI * noise(i + 300), reach = height * (.5 + 1.5 * noise(i + 400)) * p;
      const alpha = (.5 + .5 * noise(i + 500)) * Math.min(1, p * 5, (1 - p) * 2);
      photon(sx + reach * Math.cos(angle), sy + reach * Math.sin(angle), angle, size * (.6 + .5 * noise(i + 600)), t * 11 + i, alpha);
    }

    // The rest spreads out, then narrows onto the mirror.
    let collected = 0;
    const span = SHUTTER - AIMED - FLIGHT;
    for (let i = 0; i < photons; i++) {
      const p = (t - AIMED - span * (i + .6 * noise(i)) / photons) / FLIGHT;
      if (p >= 1) { collected++; continue; }
      if (p <= 0) continue;
      const spread = (noise(i + 50) - .5) * height * .95, end = (noise(i + 90) - .5) * m.height * .6;
      const at = q => [sx + (mx - sx) * q, sy + (my - sy) * q + spread * Math.sin(Math.PI * q) + end * q];
      const [x, y] = at(p), [bx, by] = at(p - .02);
      photon(x, y, Math.atan2(y - by, x - bx), size * (.75 + .6 * noise(i + 130)), t * 14 + i,
        (.65 + .35 * noise(i + 170)) * Math.min(1, p * 6, (1 - p) * 9));
    }

    // The mirror brightens as light collects, then flashes with the exposure.
    const after = t - SHUTTER;
    const flash = after < 0 ? 0 : Math.exp(-after * 3.2);
    const charge = collected / photons * (after < 0 ? 1 : Math.exp(-after * 1.6));
    glow(mx, my, m.width * (.75 + .5 * flash), '255,226,170', .5 * charge + .5 * flash);
    glow(sx, sy, height * .2, '255,226,170', .22 * aim * (1 + .25 * Math.sin(t * 2.4)) + .4 * flash);
    ctx.globalCompositeOperation = 'source-over';

    // Viewfinder corners close on the star, then blink with the shutter.
    const lock = ease((t - 1.8) / 1.6) * (1 - ease((t - RETURN) / .8));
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

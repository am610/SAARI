// Both panels advance through the same samples, including when scrubbing.
(() => {
  const figure = document.querySelector('.orbit-demo');
  const { masses, positions, end, percent } = unequalOrbit;
  const find = selector => figure.querySelector(selector);
  const button = find('#orbit-toggle'), slider = find('#orbit-time');
  const curve = find('.orbit-curve'), point = find('.orbit-point');
  const clock = find('#orbit-clock'), change = find('#orbit-change');
  const last = positions.length - 1;
  const colors = ['#1168bc', '#bd3f14', '#087754', '#7049a1'];

  function svg(group, tag, attrs) {
    const el = document.createElementNS('http://www.w3.org/2000/svg', tag);
    for (const [key, value] of Object.entries(attrs)) el.setAttribute(key, value);
    find(group).append(el);
    return el;
  }

  function place(el, [x, y]) {
    el.setAttribute('cx', x);
    el.setAttribute('cy', y);
  }

  const stars = masses.map((mass, i) => {
    const color = colors[i], r = 10 * Math.sqrt(mass);
    const track = positions.map(frame => [160 + 112 * frame[i][0], 120 - 112 * frame[i][1]]);
    const start = svg('.orbit-start', 'circle', {r, fill: 'none', stroke: color, 'stroke-dasharray': '3 3'});
    place(start, track[0]);
    const trail = svg('.orbit-trails', 'polyline', {
      fill: 'none', stroke: color, 'stroke-width': 2, opacity: .65
    });
    const dot = svg('.orbit-bodies', 'circle', {r, fill: color, stroke: 'white', 'stroke-width': 1.5});
    return {dot, trail, track};
  });
  const chart = percent.map((p, i) => [44 + 256 * i / last, 24 - 56 * p]);
  // Reuse path segments instead of formatting coordinates each frame.
  const segments = points => points.map(pair => pair.map(v => v.toFixed(2)).join(','));
  const line = segments(chart);
  stars.forEach(star => { star.path = segments(star.track); });

  let index = 0, active = true, visible = false, frame, previous, elapsed = 0;
  const duration = 12000;
  function draw(i) {
    index = i;
    for (const {dot, trail, track, path} of stars) {
      place(dot, track[i]);
      trail.setAttribute('points', path.slice(0, i + 1).join(' '));
    }
    curve.setAttribute('d', 'M' + line.slice(0, i + 1).join(' L'));
    place(point, chart[i]);
    slider.value = clock.textContent = (end * i / last).toFixed(3);
    change.textContent = i === 0 ? '0%' : Math.abs(percent[i]) < .001
      ? '< 0.001% drop' : '−' + Math.abs(percent[i]).toFixed(3) + '%';
  }

  function tick(now) {
    if (previous !== undefined) elapsed += now - previous;
    previous = now;
    if (elapsed > duration + 2400) elapsed = 0;
    const next = Math.min(last, Math.floor(elapsed * last / duration));
    if (next !== index) draw(next);
    frame = requestAnimationFrame(tick);
  }

  function sync() {
    cancelAnimationFrame(frame);
    previous = undefined;
    button.textContent = active ? 'Pause' : index === last ? 'Replay' : 'Play';
    if (active && visible && !document.hidden) frame = requestAnimationFrame(tick);
  }

  button.addEventListener('click', () => {
    if (!active && index === last) { elapsed = 0; draw(0); }
    active = !active;
    sync();
  });
  slider.addEventListener('input', () => {
    active = false;
    elapsed = duration * slider.valueAsNumber / end;
    draw(Math.round(last * slider.valueAsNumber / end));
    sync();
  });
  document.addEventListener('visibilitychange', sync);
  new IntersectionObserver(entries => {
    const entry = entries[entries.length - 1];
    visible = entry.intersectionRatio >= 0.25;
    // Start a fresh loop on return unless the reader paused or scrubbed.
    if (!entry.isIntersecting && active) {
      elapsed = 0;
      draw(0);
    }
    sync();
  }, { threshold: [0, 0.25] }).observe(figure);
  draw(0);
  sync();
})();

// Both panels advance through the same samples, including when scrubbing.
(() => {
  const figure = document.querySelector('.orbit-demo');
  const { masses, positions, velocities, end, percent } = unequalOrbit;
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

  // Plot positions and tick marks in the same model coordinates.
  // The fixed viewport includes the full orbit and velocity arrows.
  const scale = 100 / 1.2;
  const x = value => 172 + scale * value;
  const y = value => 118 - scale * value;
  const timeX = time => 44 + 256 * time / end;
  const spreadY = percent => 18 - 332 * percent / 3;

  function grid(group, xs, ys, xLabel, yLabel, title) {
    const left = xs[0], right = xs.at(-1), top = ys[0], bottom = ys.at(-1);
    const lines = {minor: '', major: '', zero: '', 'tick-marks': '', frame: `M${left} ${top}H${right}V${bottom}H${left}Z`};
    function label(x, y, text, anchor = 'middle') {
      const el = svg(group, 'text', {x, y, 'text-anchor': anchor});
      el.textContent = text;
      return el;
    }
    function ticks(values, format, vertical) {
      values.forEach((v, i) => {
        const text = format(i);
        const size = text ? 6 : 3;
        const kind = text === '0' ? 'zero' : text ? 'major' : 'minor';
        if (i && i < values.length - 1) {
          lines[kind] += vertical ? `M${left} ${v}H${right}` : `M${v} ${top}V${bottom}`;
        }
        if (vertical) {
          lines['tick-marks'] += `M${left} ${v}h${size}M${right} ${v}h-${size}`;
          if (text) label(left - 7, v + 4, text, 'end');
        } else {
          lines['tick-marks'] += `M${v} ${top}v${size}M${v} ${bottom}v-${size}`;
          if (text) label(v, bottom + 17, text);
        }
      });
    }
    ticks(xs, xLabel, false);
    ticks(ys, yLabel, true);
    for (const [kind, d] of Object.entries(lines)) {
      if (d) svg(group, 'path', {d, fill: 'none', class: 'grid-' + kind});
    }
    label((left + right) / 2, bottom + 39, title).setAttribute('class', 'axis-title');
  }

  const range = (count, project) => Array.from({length: count + 1}, (_, i) => project(i));
  // Keep a faint reference grid behind the stars without axes or tick labels.
  const guides = range(24, i => {
    const value = (i - 12) / 10;
    return `M${x(value)} 18V218 M72 ${y(value)}H272`;
  });
  svg('.position-grid', 'path', {d: guides.join(' '), fill: 'none', class: 'grid-minor', 'stroke-width': 0.7});
  grid('.spread-grid', range(16, i => timeX(i * end / 16)), range(12, i => spreadY(-i / 4)),
       i => i % 4 ? '' : (i * end / 16).toFixed(1), i => i % 4 ? '' : (i ? '−' + i / 4 : '0') + '%', 'Model time');

  const stars = masses.map((mass, i) => {
    const color = colors[i], r = 10 * Math.sqrt(mass);
    const track = positions.map(frame => [x(frame[i][0]), y(frame[i][1])]);
    const start = svg('.orbit-start', 'circle', {r, fill: 'none', stroke: color, 'stroke-dasharray': '3 3'});
    place(start, track[0]);
    const trail = svg('.orbit-trails', 'polyline', {
      fill: 'none', stroke: color, 'stroke-width': 2, opacity: .65
    });
    const dot = svg('.orbit-bodies', 'circle', {r, fill: color, stroke: 'white', 'stroke-width': 1.5});
    const number = svg('.orbit-bodies', 'text', {class: 'body-number'});
    number.textContent = i + 1;
    const arrow = svg('.orbit-velocities', 'path', {fill: color, stroke: 'white', 'stroke-width': 0.65});
    const label = document.createElement('span');
    const badge = document.createElement('b');
    badge.style.backgroundColor = color;
    badge.textContent = i + 1;
    label.append(badge, mass.toFixed(3));
    find('.orbit-masses').append(label);
    return {dot, trail, track, number, arrow, r};
  });
  const chart = percent.map((p, i) => [timeX(end * i / last), spreadY(p)]);
  // Reuse path segments instead of formatting coordinates each frame.
  const segments = points => points.map(pair => pair.map(v => v.toFixed(2)).join(','));
  const line = segments(chart);
  stars.forEach(star => { star.path = segments(star.track); });

  let index = 0, active = true, visible = false, frame, previous, elapsed = 0;
  const duration = 12000;
  function draw(i) {
    index = i;
    for (const [j, {dot, trail, track, path, number, arrow, r}] of stars.entries()) {
      place(dot, track[i]);
      const [cx, cy] = track[i];
      number.setAttribute('x', cx);
      number.setAttribute('y', cy + 3.8);
      // Use the integrator's instantaneous velocity, reversing y for SVG.
      // Measure length from the marker rim so larger masses do not hide speed.
      const [vx, vy] = velocities[i][j];
      const length = 16 * Math.hypot(vx, vy);
      const head = Math.min(8, length);
      const angle = Math.atan2(-vy, vx) * 180 / Math.PI;
      arrow.setAttribute('transform', `translate(${cx} ${cy}) rotate(${angle}) translate(${r} 0)`);
      arrow.setAttribute('d', `M0 -1.5 H${length-head} V${-head*.6} L${length} 0 L${length-head} ${head*.6} V1.5 H0Z`);
      trail.setAttribute('points', path.slice(0, i + 1).join(' '));
    }
    curve.setAttribute('d', 'M' + line.slice(0, i + 1).join(' L'));
    place(point, chart[i]);
    slider.value = clock.textContent = (end * i / last).toFixed(3);
    find('#orbit-status').textContent = i === last ? 'End of sample' : '';
    change.textContent = i === 0 ? '0%' : Math.abs(percent[i]) < .001
      ? 'Below 0.001%' : percent[i].toFixed(3).replace('-', '−') + '%';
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

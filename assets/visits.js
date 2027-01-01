// Count visits with the counter of pcao3.web.engr.illinois.edu, under the name "saariproject".
// The counter shows the path and not the id, so the name is in both. Local previews are not counted.
(() => {
  if (location.hostname !== 'saariproject.web.illinois.edu') return;
  if (self !== top) return; // a page inside another page is not a visit of its own
  const on = query => matchMedia(query).matches ? '1' : '0';
  const send = () => {
    const visit = new URLSearchParams({
      id: 'saariproject',
      path: 'saariproject ' + location.pathname.replace(/index\.html$/, ''),
      ref: document.referrer,
      scr: screen.width + 'x' + screen.height,
      lang: navigator.language || '',
      tz: Intl.DateTimeFormat().resolvedOptions().timeZone || '',
      cpu: navigator.hardwareConcurrency || '',
      mem: navigator.deviceMemory || '',
      touch: navigator.maxTouchPoints ?? '',
      dark: on('(prefers-color-scheme: dark)'),
      hc: on('(prefers-contrast: more), (forced-colors: active)'),
      motion: on('(prefers-reduced-motion: reduce)'),
      hdr: on('(dynamic-range: high)'),
      wd: navigator.webdriver ? '1' : '0'
    });
    fetch('https://statcounter.vercel.app/count?' + visit, { mode: 'no-cors', credentials: 'omit', cache: 'no-store', keepalive: true }).catch(() => {});
  };
  // After the page has loaded, so that counting does not slow it down.
  const later = () => setTimeout(send, 1500);
  if (document.readyState === 'complete') later(); else addEventListener('load', later);
})();

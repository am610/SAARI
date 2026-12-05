"""Build the crossing-orbit HTML dataset, looping GIF and repeated MOV.

From the repository root run python -m animations.render_crossing_orbits.
Uses the same Python, Playwright and FFmpeg dependencies as render_plate1.
"""

import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import numpy as np
from scipy.optimize import root

from animations.animate_saari import integrate_control, TIME_MAX
from animations.render_plate1 import DIRECTORY, MEDIA, DURATION, record_cycle, export_gif, export_movie

NAME = "crossing_orbits"
PAGE = DIRECTORY / f"{NAME}.html"


def crossing_data():
    control = integrate_control()
    solution = control["solution"]

    # Find where star 4's outbound leg meets star 1's later trajectory.
    def residual(times):
        early, late = solution(times).T.reshape(2, 2, 4, 2)
        return early[0, 3] - late[0, 0]

    def jacobian(times):
        early, late = solution(times).T.reshape(2, 2, 4, 2)
        return np.column_stack((early[1, 3], -late[1, 0]))

    result = root(residual, [0.42, 0.53], jac=jacobian, tol=1e-12)
    first, second = result.x
    if not (result.success and 0 < first < second < TIME_MAX
            and np.linalg.norm(residual(result.x)) < 1e-12
            and abs(np.linalg.det(jacobian(result.x))) > 0.1):
        raise ValueError("Could not verify the two transverse visits to the crossing.")
    states = solution(result.x).T.reshape(2, 2, 4, 2)
    separations = np.linalg.norm(states[:, 0, 0] - states[:, 0, 3], axis=1)
    if np.min(separations) < 0.1:
        raise ValueError("Unexpected simultaneous separation at the crossing visits.")

    # Sample at uniform times. Cubic Hermite interpolation in the player uses both
    # the coordinates and velocities. Check it at all interval midpoints.
    times = np.linspace(0, TIME_MAX, 1201)
    samples = solution(times).T.reshape(-1, 2, 8).round(12)
    dt = times[1]
    midpoints = (samples[:-1, 0] + samples[1:, 0])/2 + dt*(samples[:-1, 1] - samples[1:, 1])/8
    reference = solution((times[1:] + times[:-1])/2)[:8].T
    if np.max(np.abs(midpoints - reference)) > 1e-8:
        raise ValueError("Orbit sampling lost precision.")
    return {
        "duration": DURATION, "tMax": TIME_MAX, "samples": samples.tolist(),
        "visits": result.x.tolist(), "crossing": states[0, 0, 3].tolist(),
        "separations": separations.tolist(),
    }


def render_variant(view, gif_only=False, mov_only=False):
    name = NAME if view == "planar" else NAME + "_depth"
    page = DIRECTORY / f"{name}.html"
    model = crossing_data()
    if view == "depth":
        model["duration"] = 18
    gravity_page = (DIRECTORY / "gravity_volume.html").read_text()
    field = re.search(r'<script id="field" type="application/json">(.*?)</script>', gravity_page, re.S)
    model["background"] = json.loads(field[1])["background"]
    html, count = re.subn(
        r'(<script id="trajectory" type="application/json">).*?(</script>)',
        lambda match: match[1] + json.dumps(model, separators=(",", ":")) + match[2],
        PAGE.read_text(), flags=re.DOTALL,
    )
    if count != 1:
        raise ValueError("Expected a single trajectory dataset.")
    if view == "depth":
        html = html.replace('data-view="planar"', 'data-view="depth"')
        html = html.replace('<canvas id="plate" width="1440" height="788"',
                            '<canvas id="plate" width="1920" height="1080"')
        title = "Constant inertia forces rigid rotation"
        html = html.replace('<title>Crossing orbits ·', f'<title>{title} ·')
        html = html.replace('<h1 class="sr">Crossing orbits</h1>', f'<h1 class="sr">{title}</h1>')
        html = html.replace('media/crossing_orbits.', 'media/crossing_orbits_depth.')
        html = html.replace('Four-body trajectory and magnified path crossing',
                            'Four trajectories plotted against elapsed time and an overhead view of the crossing')
    page.write_text(html)
    MEDIA.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=MEDIA) as directory:
        work = Path(directory)
        clip = work / "cycle.mov"
        record_cycle(clip, page, duration=model["duration"])
        if not gif_only:
            export_movie(clip, work, name)
        if not mov_only:
            export_gif(clip, work, name, 1056, crop_height=578 if view == "depth" else None)
        for export in work.glob(f"{name}.*"):
            export.replace(MEDIA / export.name)
    print(name, "verified visit times", model["visits"], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--view", choices=("planar", "depth", "both"), default="both")
    formats = parser.add_mutually_exclusive_group()
    formats.add_argument("--gif-only", action="store_true")
    formats.add_argument("--mov-only", action="store_true")
    args = parser.parse_args()
    for view in (("planar", "depth") if args.view == "both" else (args.view,)):
        render_variant(view, args.gif_only, args.mov_only)

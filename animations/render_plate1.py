"""Regenerate Plate 1 with python -m animations.render_plate1.

Requires the animate_saari dependencies, Playwright with Chromium (or Chrome),
and FFmpeg. The HTML embeds the plate geometry and scientific samples and opens offline.
"""

import base64
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import numpy as np
from playwright.sync_api import sync_playwright

from animations.animate_saari import TIME_MAX, integrate_control
from assets.generate_plate1_what_is_saari import Plate1Config, plate1_geometry

DIRECTORY = Path(__file__).resolve().parent
PAGE = DIRECTORY / "plate1_quartets.html"
MEDIA = DIRECTORY / "media"
FPS = 25
DURATION = 12
REPLAYS = 3


def serialize_panel(geometry, wire):
    """Use the same angular and radial wire indices as plot_surface(stride=3)."""
    grid = geometry["mesh"]
    angular, radial = [np.unique(np.r_[np.arange(0, n, 3), n-1]) for n in grid.shape[:2]]
    wires = [grid[a] for a in angular[:-1]] + [grid[:, r] for r in radial]
    panel = {key: np.asarray(value).round(8).tolist()
             for key, value in geometry.items() if key != "mesh"}
    panel.update(mesh=grid[np.ix_(angular, radial)].round(8).tolist(),
                 wires=[line.round(8).tolist() for line in wires], wire=wire)
    return panel


def refresh_orbits():
    control = integrate_control()
    times = np.linspace(0, TIME_MAX, 1801)
    positions = control["solution"](times)[:8].T
    cfg = Plate1Config()
    rigid, deforming = plate1_geometry(cfg)
    model = {
        "panels": [serialize_panel(rigid, cfg.wire_left), serialize_panel(deforming, cfg.wire_right)],
        "azim": cfg.azim, "elev": cfg.elev,
        "colors": {k: v for k, v in vars(cfg).items() if isinstance(v, str) and v.startswith("#")},
        "duration": DURATION, "lead": 1, "run": 9, "tMax": TIME_MAX,
        "spin": control["rigid_spin"], "samples": positions.round(11).tolist(),
    }
    data = json.dumps(model, separators=(",", ":"))
    html, edits = re.subn(
        r'(<script id="orbit-data" type="application/json">).*?(</script>)',
        lambda match: match[1] + data + match[2], PAGE.read_text(), flags=re.DOTALL,
    )
    if edits != 1:
        raise ValueError("Expected one embedded orbit dataset in the player.")
    PAGE.write_text(html)
    print("Embedded both 3D panels and the verified orbital samples.", flush=True)


def ffmpeg(*args):
    subprocess.run(["ffmpeg", "-loglevel", "error", "-y", *args], check=True)


def record_cycle(movie, page_path=PAGE, *, duration=DURATION):
    with sync_playwright() as playwright:
        browser_type = playwright.chromium
        browser = (browser_type.launch() if Path(browser_type.executable_path).exists()
                   else browser_type.launch(channel="chrome"))
        page = browser.new_page(reduced_motion="reduce")
        page.goto(page_path.as_uri())
        page.wait_for_function("typeof plateFrame === 'function'")
        args = ["ffmpeg", "-loglevel", "error", "-y", "-f", "image2pipe",
                "-framerate", str(FPS), "-c:v", "png", "-i", "-", "-c:v", "libx264",
                "-preset", "medium", "-crf", "19", "-pix_fmt", "yuv420p",
                "-g", str(FPS), "-bf", "0", "-colorspace", "bt709",
                "-vf", "scale=out_color_matrix=bt709", movie]
        with subprocess.Popen(args, stdin=subprocess.PIPE) as encoder:
            for frame in range(FPS * duration):
                encoded = page.evaluate("""seconds => {
                    plateFrame(seconds);
                    return document.querySelector('canvas').toDataURL('image/png').split(',')[1];
                }""", frame / FPS)
                encoder.stdin.write(base64.b64decode(encoded))
            encoder.stdin.close()
            if encoder.wait():
                raise RuntimeError(f"FFmpeg failed to encode frames from {page_path.name}.")
        browser.close()


def export_movie(clip, work, name):
    movie = work / f"{name}.mov"
    ffmpeg("-stream_loop", str(REPLAYS - 1), "-i", clip, "-c", "copy",
           "-movflags", "+faststart", movie)


def export_loop(clip, work, name, gif_width):
    export_movie(clip, work, name)
    export_gif(clip, work, name, gif_width)


def export_gif(clip, work, name, gif_width, *, crop_height=None):
    scale = f"fps=50/3,scale={gif_width}:-2:flags=lanczos"
    if crop_height is not None:
        scale += f",crop=iw:{crop_height}"
    palette = work / "palette.png"
    ffmpeg("-i", clip, "-vf", scale + ",palettegen", "-frames:v", "1", palette)
    gif = work / f"{name}.gif"
    ffmpeg("-i", clip, "-i", palette, "-lavfi",
           f"[0:v]{scale}[v];[v][1:v]paletteuse=dither=none",
           "-loop", "0", gif)


def main():
    refresh_orbits()
    MEDIA.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=MEDIA) as directory:
        work = Path(directory)
        cycle = work / "cycle.mov"
        record_cycle(cycle)
        for name, region, gif_width in (
            ("plate1_quartets", None, 1008),
            ("plate1_rigid_pinwheel", "crop=iw/2:ih:0:0", 600),
            ("plate1_shape_shifting_quartet", "crop=iw/2:ih:iw/2:0", 600),
        ):
            clip = cycle
            if region:
                clip = work / f"{name}-cycle.mov"
                ffmpeg("-i", cycle, "-vf", region, "-c:v", "libx264", "-crf", "19",
                       "-pix_fmt", "yuv420p", "-g", str(FPS), "-bf", "0", clip)
            export_loop(clip, work, name, gif_width)
        for export in (*work.glob("plate1_*.gif"), *work.glob("plate1_*.mov")):
            if not export.stem.endswith("-cycle"):
                export.replace(MEDIA / export.name)


if __name__ == "__main__":
    main()

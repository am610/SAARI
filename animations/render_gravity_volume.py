"""Render the 3D Newtonian field of the triangle-and-center relative equilibrium.

Run python -m animations.render_gravity_volume (optionally --background pointing
to the original Spitzer JPEG, or --data-only). Requires scikit-image, Pillow and
the numerical, browser and FFmpeg dependencies of render_plate1.
"""
import argparse
import base64
import hashlib
from io import BytesIO
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from urllib.request import urlopen

import numpy as np
from PIL import Image, ImageOps
from scipy.ndimage import label
from skimage.measure import marching_cubes

from animations.animate_saari import newton, separations
from animations.render_plate1 import DIRECTORY, MEDIA, DURATION, record_cycle, export_loop, ffmpeg

NAME = "gravity_volume"
PAGE = DIRECTORY / f"{NAME}.html"
IMAGE_URL = ("https://assets.science.nasa.gov/content/dam/science/missions/webb/"
             "science/2019/10/STScI-01EVSV6PXGB5WAZHH0KFAH2V48.jpg")
IMAGE_DIGEST = "8b497dca96e3d5c60bc194c28271a7f92c816c5b9f6ad689ad3efefd20014447"
STARS = np.array([[1, 0, 0], [-0.5, np.sqrt(3)/2, 0],
                  [-0.5, -np.sqrt(3)/2, 0], [0, 0, 0]])
LEVELS = (5.10, 6.60)
QUANTIZATION = 16000


def encoded(array):
    return base64.b64encode(array.tobytes()).decode("ascii")


def potential_magnitude(points):
    """Return -Phi in units GM/R for four unit point masses."""
    field = np.zeros(points.shape[:-1])
    with np.errstate(divide="ignore"):
        for body in STARS:
            field += 1/np.linalg.norm(points - body, axis=-1)
    return field


def gravity(points):
    """Acceleration in units GM/R², with no self-force or softening."""
    result = np.zeros_like(points)
    for body in STARS:
        delta = body - points
        result += delta / np.linalg.norm(delta, axis=-1)[..., None]**3
    return result


def surface_meshes():
    axis = np.linspace(-1.6, 1.6, 181)
    grid = np.stack(np.meshgrid(axis, axis, axis, indexing="ij"), axis=-1)
    volume = potential_magnitude(grid)
    # marching_cubes needs finite samples even far inside a closed surface.
    volume = np.minimum(volume, 100)
    surfaces = []
    for level, desired_count in zip(LEVELS, (1, 4)):
        count = label(volume > level)[1]
        if count != desired_count:
            raise ValueError(f"Unexpected number of enclosed regions at {level}: {count}")
        verts, faces, _, _ = marching_cubes(volume, level, spacing=[axis[1]-axis[0]]*3,
                                            allow_degenerate=False)
        verts = verts + axis[0]
        # grad(-Phi) = g. Correct the interpolated vertices onto the analytic level.
        for _ in range(2):
            grad = gravity(verts)
            verts -= ((potential_magnitude(verts)-level)/np.sum(grad*grad, axis=1))[:, None]*grad
        coords = np.rint(verts*QUANTIZATION).astype("<i2")
        mesh = coords.astype(float)/QUANTIZATION
        errors = np.abs(potential_magnitude(mesh[faces].mean(axis=1)) - level)
        if errors.max()/level > .002 or np.max(np.abs(potential_magnitude(mesh)-level)) > .002:
            raise ValueError("Surface interpolation exceeded the field tolerance.")
        if len(verts) > 65535:
            raise ValueError("Mesh needs 32-bit indices.")
        surfaces.append({"level": -level, "vertices": encoded(coords),
                         "indices": encoded(faces.astype("<u2"))})
        print(f"Phi = {-level:.2f}: {count} region(s), {len(faces)} faces, "
              f"max relative centroid residual {errors.max()/level:.3g}", flush=True)
    return surfaces


def streamlines():
    """Integrate unit tangents parallel to g. The parameter is arc length."""
    n = 144
    k = np.arange(n)+.5
    z = 1-2*k/n
    phi = np.pi*(3-np.sqrt(5))*k
    rho = np.sqrt(1-z*z)
    xyz = 1.72*np.column_stack((rho*np.cos(phi),rho*np.sin(phi),z))
    trails = [[p.copy()] for p in xyz]
    active = np.ones(n, dtype=bool)
    step = .022

    def tangent(p):
        g = gravity(p)
        return g/np.linalg.norm(g, axis=1)[:, None]

    for _ in range(180):
        ids = np.flatnonzero(active)
        if not len(ids):
            break
        x = xyz[ids]
        a = tangent(x)
        b = tangent(x+step*a/2)
        c = tangent(x+step*b/2)
        d = tangent(x+step*c)
        next_x = x+step*(a+2*b+2*c+d)/6
        if np.any(potential_magnitude(next_x) < potential_magnitude(x)):
            raise ValueError("Field line turned away from gravity.")
        xyz[ids] = next_x
        for i, p in zip(ids, next_x):
            trails[i].append(p.copy())
        active[ids] = np.min(np.linalg.norm(next_x[:, None, :]-STARS, axis=2), axis=1) > .065
    if np.any(active):
        raise ValueError("A field line did not reach a mass.")
    lines = [np.asarray(points) for points in trails]
    return {"lengths": [len(q) for q in lines],
            "positions": encoded(np.rint(np.concatenate(lines)*QUANTIZATION).astype("<i2"))}


def background(path):
    if path:
        raw = path.read_bytes()
    else:
        with urlopen(IMAGE_URL, timeout=30) as response:
            raw = response.read()
    if hashlib.sha256(raw).hexdigest() != IMAGE_DIGEST:
        raise ValueError("Expected the 2679 × 1929 original Spitzer Galactic Center JPEG.")
    photo = ImageOps.fit(Image.open(BytesIO(raw)).convert("RGB"), (1920, 1080), centering=(.5,.56))
    output = BytesIO()
    photo.save(output, "JPEG", quality=90, optimize=True)
    return base64.b64encode(output.getvalue()).decode("ascii")


def build(player_background):
    omega2 = 1+1/np.sqrt(3)
    initial = STARS[:, :2].copy()
    accel = newton(0, np.r_[initial.ravel(), np.zeros(8)])[8:].reshape(4,2)
    np.testing.assert_allclose(accel, -omega2*initial, atol=1e-14)
    np.testing.assert_allclose(np.sum(initial**2), 3, atol=1e-14)
    np.testing.assert_allclose(np.min(separations(initial)), 1, atol=1e-14)
    model = {"duration": DURATION, "omega": np.sqrt(omega2), "stars": STARS.tolist(),
             "scale": QUANTIZATION, "surfaces": surface_meshes(), "lines": streamlines(),
             "background": player_background}
    text, count = re.subn(r'(<script id="field" type="application/json">).*?(</script>)',
                          lambda m: m[1]+json.dumps(model,separators=(",",":"))+m[2],
                          PAGE.read_text(), flags=re.S)
    if count != 1:
        raise ValueError("Missing field dataset in player.")
    PAGE.write_text(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--background", type=Path)
    parser.add_argument("--data-only", action="store_true")
    args = parser.parse_args()
    build(background(args.background))
    if args.data_only:
        return
    MEDIA.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=MEDIA) as tmp:
        work = Path(tmp)
        cycle = work/"cycle.mov"
        record_cycle(cycle, PAGE)
        ffmpeg("-i", cycle, "-c", "copy", "-movflags", "+faststart", work/f"{NAME}.mp4")
        export_loop(cycle, work, NAME, 960)
        poster = work/f"{NAME}_poster.jpg"
        ffmpeg("-i", cycle, "-frames:v", "1", "-q:v", "2", poster)
        poster.replace(MEDIA/poster.name)
        for ext in (".mp4", ".gif", ".mov"):
            (work/(NAME+ext)).replace(MEDIA/(NAME+ext))


if __name__ == "__main__":
    main()

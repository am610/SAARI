#!/usr/bin/env python3
"""Render:
1. Animated WSJ-style editorial collage GIF (assets/story_figures/authors_and_orbit_grid.gif, 1080x630):
   - Left (685 x 630): Four-body space-time diagram over the supplied Roman Carina Nebula image
   - Top-Right (385 x 310): Static portrait of Ayan Mitra (press-kit/photos/ayan_mitra.jpg)
   - Bottom-Right (385 x 310): Wider studio portrait of Phuong M. Cao (press-kit/photos/phuong_cao_wide.jpg)
2. 1200x630 Open Graph / LinkedIn / X preview card (assets/story_figures/social_preview_card.jpg).
"""

from __future__ import annotations

import argparse
import base64
import io
import json
import pathlib
import re
import subprocess
import tempfile
from PIL import Image, ImageDraw, ImageEnhance, ImageFont

ROOT = pathlib.Path(__file__).resolve().parent.parent


def load_spitzer() -> Image.Image:
    html_txt = (ROOT / "animations/crossing_orbits_depth.html").read_text(encoding="utf-8")
    m = re.search(r'<script id="trajectory" type="application/json">(.*?)</script>', html_txt, re.S)
    bg = json.loads(m.group(1))["background"]
    raw_b64 = next(v for v in bg.values() if isinstance(v, str) and len(v) > 500) if isinstance(bg, dict) else bg
    if "," in raw_b64[:80]:
        raw_b64 = raw_b64.split(",", 1)[1]
    return Image.open(io.BytesIO(base64.b64decode(raw_b64))).convert("RGB")


def make_backdrop(photo: Image.Image, w: int, h: int, brightness: float = 0.42, blend_alpha: float = 0.88) -> Image.Image:
    ratio = max(w / photo.width, h / photo.height)
    scaled = photo.resize(
        (round(photo.width * ratio), round(photo.height * ratio)),
        Image.Resampling.LANCZOS,
    )
    x = (scaled.width - w) // 2
    y = (scaled.height - h) // 2
    crop = scaled.crop((x, y, x + w, y + h))
    dark_floor = Image.new("RGB", (w, h), (5, 8, 15))
    return Image.blend(dark_floor, ImageEnhance.Brightness(crop).enhance(brightness), blend_alpha)


def make_feathered_mask(w: int, h: int, top_f: int = 30, bot_f: int = 18, side_f: int = 18) -> Image.Image:
    mask_1d = Image.new("L", (1, h), 255)
    for y in range(top_f):
        mask_1d.putpixel((0, y), int(255 * ((y / top_f) ** 1.5)))
    for y in range(bot_f):
        mask_1d.putpixel((0, h - 1 - y), int(255 * ((y / bot_f) ** 1.5)))
    mask = mask_1d.resize((w, h), Image.Resampling.NEAREST)
    for x in range(side_f):
        fx = (x / side_f) ** 1.5
        for y in range(h):
            mask.putpixel((x, y), int(mask.getpixel((x, y)) * fx))
            mask.putpixel((w - 1 - x, y), int(mask.getpixel((w - 1 - x, y)) * fx))
    return mask


def load_font(size: int, bold: bool = False) -> ImageFont.FreeTypeFont | ImageFont.ImageFont:
    candidates = (
        [
            "/System/Library/Fonts/Supplemental/Arial Bold.ttf",
            "/System/Library/Fonts/HelveticaNeue.ttc",
            "/System/Library/Fonts/SFNS.ttf",
        ]
        if bold
        else [
            "/System/Library/Fonts/Supplemental/Georgia.ttf",
            "/System/Library/Fonts/Supplemental/Times New Roman.ttf",
            "/System/Library/Fonts/HelveticaNeue.ttc",
        ]
    )
    for p in candidates:
        if pathlib.Path(p).exists():
            try:
                return ImageFont.truetype(p, size)
            except Exception:
                pass
    return ImageFont.load_default()


def _setup_orbit_cutout(page, crop):
    page.goto((ROOT / "animations/crossing_orbits_depth.html").as_uri())
    page.wait_for_function("typeof plateFrame === 'function'")
    page.evaluate("""([x, y, width, height]) => {
      ctx.clearRect(0, -marginY, 1440, frameHeight);
      // Cover the nebula behind the four star labels, including the bright star below Star 4.
      ctx.fillStyle = '#0b1520';
      ctx.beginPath();
      ctx.roundRect(48, 584, 400, 46, 6);
      ctx.fill();
      drawBase(false);
      const cache = background.getContext('2d');
      cache.clearRect(0, 0, background.width, background.height);
      cache.drawImage(canvas, 0, 0);
      const cutout = document.createElement('canvas');
      cutout.width = width;
      cutout.height = height;
      const cut = cutout.getContext('2d');
      cut.globalCompositeOperation = 'copy';
      window.orbitCutout = seconds => {
        ctx.clearRect(0, -marginY, 1440, frameHeight);
        plateFrame(seconds);
        cut.drawImage(canvas, x, y, width, height, 0, 0, width, height);
        return cutout.toDataURL('image/png').split(',')[1];
      };
    }""", crop)


def render_orbit_still(crop, seconds: float = 17.5) -> Image.Image:
    """Render a single transparent RGBA cutout from the depth player for the static social card."""
    from playwright.sync_api import sync_playwright

    with sync_playwright() as playwright:
        chromium = playwright.chromium
        browser = (chromium.launch() if pathlib.Path(chromium.executable_path).is_file()
                   else chromium.launch(channel="chrome"))
        page = browser.new_page(reduced_motion="reduce")
        _setup_orbit_cutout(page, crop)
        png_b64 = page.evaluate("t => orbitCutout(t)", seconds)
        browser.close()
    return Image.open(io.BytesIO(base64.b64decode(png_b64))).convert("RGBA")


def render_collage(base, output, crop, size, offset):
    """Composite transparent frames from the depth player over the static photo and portraits."""
    from playwright.sync_api import sync_playwright

    with tempfile.TemporaryDirectory(dir=output.parent) as tmp, sync_playwright() as playwright:
        work = pathlib.Path(tmp)
        base.save(work / "base.png")
        chromium = playwright.chromium
        browser = (chromium.launch() if pathlib.Path(chromium.executable_path).is_file()
                   else chromium.launch(channel="chrome"))
        page = browser.new_page(reduced_motion="reduce")
        _setup_orbit_cutout(page, crop)

        filters = (
            f"[0:v]fps=15,scale={size[0]}:{size[1]}:flags=lanczos,format=rgba[orbit];"
            f"[1:v][orbit]overlay={offset[0]}:{offset[1]},split[s0][s1];"
            "[s0]palettegen=max_colors=256:stats_mode=full[pal];"
            "[s1][pal]paletteuse=dither=bayer:bayer_scale=4:diff_mode=rectangle"
        )
        cmd = ["ffmpeg", "-loglevel", "error", "-y", "-f", "image2pipe", "-framerate", "25",
               "-c:v", "png", "-i", "-", "-i", str(work / "base.png"), "-filter_complex",
               filters, "-loop", "0", str(work / output.name)]
        with subprocess.Popen(cmd, stdin=subprocess.PIPE) as encoder:
            for frame in range(round(page.evaluate("duration") * 25)):
                png = page.evaluate("t => orbitCutout(t)", frame / 25)
                encoder.stdin.write(base64.b64decode(png))
            encoder.stdin.close()
            if encoder.wait():
                raise RuntimeError("Could not encode the authors and orbit GIF")
        browser.close()
        (work / output.name).replace(output)
    print(f"Wrote {output}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--gif-only", action="store_true", help="Render the animated authors collage")
    modes.add_argument("--social-only", action="store_true", help="Render the static social card")
    args = parser.parse_args()
    mitra_src = Image.open(ROOT / "press-kit/photos/ayan_mitra.jpg").convert("RGB")

    # --- 1. Animated GIF Collage (1080 x 630) ---
    # Left (685 x 630): animated four-star trajectory on the Carina Nebula Complex
    # Right (385 x 310 x 2): static portraits of Mitra (top) and Cao (bottom), 10px white gutters
    GW, GH = 1080, 630
    G = 10
    RIGHT_W = 385
    LEFT_W = GW - RIGHT_W - G   # 685
    CELL_H = (GH - G) // 2      # 310 (aspect ratio 1.242 : 1)

    static_base = Image.new("RGB", (GW, GH), (255, 255, 255))

    # Top-Right: Ayan Mitra (static, centered on subject at x=1618, y=365..915 in 2048x1536 photo)
    mh = 550
    mw = round(mh * RIGHT_W / CELL_H)
    mx0 = max(0, min(mitra_src.width - mw, 1618 - mw // 2))
    my0 = 365
    mitra_crop = mitra_src.crop((mx0, my0, mx0 + mw, my0 + mh)).resize(
        (RIGHT_W, CELL_H), Image.Resampling.LANCZOS
    )
    static_base.paste(mitra_crop, (LEFT_W + G, 0))

    # Crop dimensions from 1920x1080 crossing_orbits_depth.mov: x=24..1032 (1008), y=298..858 (560)
    CROP_X, CROP_Y, CROP_W, CROP_H = 24, 298, 1008, 560
    sc_scale = min((LEFT_W - 18) / CROP_W, (GH - 32) / CROP_H)
    sc_w = round(CROP_W * sc_scale) // 2 * 2   # 666
    sc_h = round(CROP_H * sc_scale) // 2 * 2   # 370
    ox = (LEFT_W - sc_w) // 2                  # 9
    oy = (GH - sc_h) // 2                      # 130

    out_gif = ROOT / "assets/story_figures/authors_and_orbit_grid.gif"

    # At 355 px wide, Cao's eye spacing matches Mitra's in the panel.
    # Widen only the outer strips to fill the tile, preserving the face's proportions.
    with Image.open(ROOT / "press-kit/photos/phuong_cao_wide.jpg") as photo:
        portrait = photo.convert("RGB").resize((355, 355), Image.Resampling.LANCZOS)
    margin = (RIGHT_W - portrait.width) // 2
    edge = 48
    cao_tile = Image.new("RGB", (RIGHT_W, CELL_H))
    cao_tile.paste(portrait, (margin, 0))
    for src_x, dst_x in ((0, 0), (portrait.width - edge, RIGHT_W - edge - margin)):
        strip = portrait.crop((src_x, 0, src_x + edge, CELL_H))
        cao_tile.paste(strip.resize((edge + margin, CELL_H), Image.Resampling.LANCZOS), (dst_x, 0))

    with Image.open(ROOT / "nancy-grace-roman-space-telescope-carina-nebula-complex.png") as carina:
        rotated_carina = carina.convert("RGB").transpose(Image.Transpose.ROTATE_90)

    if not args.social_only:
        static_base.paste(cao_tile, (LEFT_W + G, CELL_H + G))
        left_bg = make_backdrop(rotated_carina, LEFT_W, GH, brightness=0.66, blend_alpha=0.94)
        static_base.paste(left_bg, (0, 0))
        render_collage(static_base, out_gif, [CROP_X, CROP_Y, CROP_W, CROP_H], (sc_w, sc_h), (ox, oy))
    if args.gif_only:
        return

    # Remove superseded static authors_and_orbit_grid.jpg if present
    old_jpg = ROOT / "assets/story_figures/authors_and_orbit_grid.jpg"
    if old_jpg.exists():
        old_jpg.unlink()

    # --- 2. Open Graph / LinkedIn / X Social Preview Card (1200 x 630, static JPEG required by LinkedIn/X) ---
    SW, SH = 1200, 630
    social = make_backdrop(rotated_carina, SW, SH, brightness=0.34, blend_alpha=0.86)

    # Frame the glowing Carina cavity directly behind the right-side four-body trajectories (matching the 685x630 GIF panel)
    right_bg = make_backdrop(rotated_carina, LEFT_W, SH, brightness=0.64, blend_alpha=0.94)
    right_mask = Image.new("L", (LEFT_W, SH), 255)
    feather_w = 180
    for x in range(feather_w):
        alpha = int(255 * ((x / feather_w) ** 1.4))
        for y in range(SH):
            right_mask.putpixel((x, y), alpha)
    social.paste(right_bg, (SW - LEFT_W, 0), right_mask)

    overlay = Image.new("RGBA", (SW, SH), (0, 0, 0, 0))
    odraw = ImageDraw.Draw(overlay)
    for x in range(660):
        t = max(0.0, min(1.0, (x - 455) / 205))
        alpha = int(212 * (1.0 - (t ** 1.35)))
        odraw.line([(x, 0), (x, SH)], fill=(9, 17, 32, alpha))
    social_rgba = Image.alpha_composite(social.convert("RGBA"), overlay)

    orbit_rgba = render_orbit_still([CROP_X, CROP_Y, CROP_W, CROP_H], seconds=17.5)
    r_scale = min(610 / CROP_W, 430 / CROP_H)
    rw, rh = round(CROP_W * r_scale), round(CROP_H * r_scale)
    orbit_scaled = orbit_rgba.resize((rw, rh), Image.Resampling.LANCZOS)
    orbit_layer = Image.new("RGBA", (SW, SH), (0, 0, 0, 0))
    orbit_x = SW - LEFT_W + (LEFT_W - rw) // 2 + 18
    orbit_y = (SH - rh) // 2 + 6
    orbit_layer.paste(orbit_scaled, (orbit_x, orbit_y), orbit_scaled)
    social = Image.alpha_composite(social_rgba, orbit_layer).convert("RGB")

    sdraw = ImageDraw.Draw(social)
    sdraw.rectangle([54, 58, 110, 64], fill=(255, 95, 5))
    f_kicker = load_font(16, bold=True)
    f_title = load_font(40, bold=False)
    f_sub = load_font(19, bold=False)
    f_meta = load_font(17, bold=True)

    sdraw.text((54, 78), "NCSA  ·  UNIVERSITY OF ILLINOIS URBANA-CHAMPAIGN", fill=(182, 204, 235), font=f_kicker)
    ty = 126
    for ln in ["The Impossible Dance:", "Proving Saari’s four-body", "conjecture after 56 years"]:
        sdraw.text((54, ty), ln, fill=(255, 255, 255), font=f_title)
        ty += 52
    ty += 18
    for ln in ["All positive planar masses  ·  144 CAS & Arb verifiers", "Equal masses: full Lean 4 proof (157,627 lines)  ·  arXiv:2612.01111"]:
        sdraw.text((54, ty), ln, fill=(205, 218, 236), font=f_sub)
        ty += 30

    av_size = 64
    for idx, crop_img in enumerate([mitra_crop, cao_tile]):
        sq = min(crop_img.width, crop_img.height)
        sx = (crop_img.width - sq) // 2
        av = crop_img.crop((sx, 0, sx + sq, sq)).resize((av_size, av_size), Image.Resampling.LANCZOS)
        cmask = Image.new("L", (av_size, av_size), 0)
        ImageDraw.Draw(cmask).ellipse([0, 0, av_size - 1, av_size - 1], fill=255)
        ax, ay = 56 + idx * 54, 504
        sdraw.ellipse([ax - 2, ay - 2, ax + av_size + 1, ay + av_size + 1], fill=(255, 255, 255))
        social.paste(av, (ax, ay), cmask)

    sdraw.text((186, 514), "Ayan Mitra & Phuong M. Cao", fill=(255, 255, 255), font=f_meta)
    sdraw.text((186, 540), "saariproject.web.illinois.edu", fill=(150, 185, 235), font=f_kicker)

    social_path = ROOT / "assets/story_figures/social_preview_card.jpg"
    social.save(social_path, quality=92, subsampling=0)
    print(f"Wrote {social_path} ({SW}x{SH}, {social_path.stat().st_size // 1024} KB)")


if __name__ == "__main__":
    main()

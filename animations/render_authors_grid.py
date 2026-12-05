#!/usr/bin/env python3
"""Render:
1. Animated WSJ-style editorial collage GIF (assets/story_figures/authors_and_orbit_grid.gif, 1080x630):
   - Left (1x2, 685 x 630): Animated 4-star 3D trajectory sculpture over Spitzer infrared nebula
   - Top-Right (385 x 310): Static portrait of Ayan Mitra (press-kit/photos/ayan_mitra.jpg)
   - Bottom-Right (385 x 310): Static portrait of Phuong M. Cao (press-kit/photos/phuong_cao.jpg)
2. 1200x630 Open Graph / LinkedIn / X preview card (assets/story_figures/social_preview_card.jpg).
"""

from __future__ import annotations

import base64
import io
import json
import pathlib
import re
import subprocess
import sys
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


def make_spitzer_backdrop(spitzer: Image.Image, w: int, h: int, brightness: float = 0.42, blend_alpha: float = 0.88) -> Image.Image:
    sp_ratio = max(w / spitzer.width, h / spitzer.height)
    sp_scaled = spitzer.resize(
        (round(spitzer.width * sp_ratio), round(spitzer.height * sp_ratio)),
        Image.Resampling.LANCZOS,
    )
    sx0 = (sp_scaled.width - w) // 2
    sy0 = (sp_scaled.height - h) // 2
    sp_crop = sp_scaled.crop((sx0, sy0, sx0 + w, sy0 + h))
    dark_floor = Image.new("RGB", (w, h), (5, 8, 15))
    return Image.blend(dark_floor, ImageEnhance.Brightness(sp_crop).enhance(brightness), blend_alpha)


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


def main() -> None:
    spitzer = load_spitzer()
    mitra_src = Image.open(ROOT / "press-kit/photos/ayan_mitra.jpg").convert("RGB")
    cao_src = Image.open(ROOT / "press-kit/photos/phuong_cao.jpg").convert("RGB")

    # --- 1. Animated GIF Collage (1080 x 630) ---
    # Left (685 x 630): animated 4-star trajectory on Spitzer nebula
    # Right (385 x 310 x 2): static portraits of Mitra (top) and Cao (bottom), 10px white gutters
    GW, GH = 1080, 630
    G = 10
    RIGHT_W = 385
    LEFT_W = GW - RIGHT_W - G   # 685
    CELL_H = (GH - G) // 2      # 310 (aspect ratio 1.242 : 1)

    static_base = Image.new("RGB", (GW, GH), (255, 255, 255))
    left_bg = make_spitzer_backdrop(spitzer, LEFT_W, GH)
    static_base.paste(left_bg, (0, 0))

    # Top-Right: Ayan Mitra (static, centered on subject at x=1618, y=365..915 in 2048x1536 photo)
    mh = 550
    mw = round(mh * RIGHT_W / CELL_H)
    mx0 = max(0, min(mitra_src.width - mw, 1618 - mw // 2))
    my0 = 365
    mitra_crop = mitra_src.crop((mx0, my0, mx0 + mw, my0 + mh)).resize(
        (RIGHT_W, CELL_H), Image.Resampling.LANCZOS
    )
    static_base.paste(mitra_crop, (LEFT_W + G, 0))

    # Bottom-Right: Phuong M. Cao (static)
    cw = 1826
    ch = round(cw * CELL_H / RIGHT_W)
    cy0 = 24
    cao_crop = cao_src.crop((0, cy0, cw, cy0 + ch)).resize(
        (RIGHT_W, CELL_H), Image.Resampling.LANCZOS
    )
    static_base.paste(cao_crop, (LEFT_W + G, CELL_H + G))

    # Crop dimensions from 1920x1080 crossing_orbits_depth.mov: x=24..1032 (1008), y=298..858 (560)
    CROP_X, CROP_Y, CROP_W, CROP_H = 24, 298, 1008, 560
    sc_scale = min((LEFT_W - 18) / CROP_W, (GH - 32) / CROP_H)
    sc_w = round(CROP_W * sc_scale) // 2 * 2   # 666
    sc_h = round(CROP_H * sc_scale) // 2 * 2   # 370
    ox = (LEFT_W - sc_w) // 2                  # 9
    oy = (GH - sc_h) // 2                      # 130

    out_gif = ROOT / "assets/story_figures/authors_and_orbit_grid.gif"
    mov_in = ROOT / "animations/media/crossing_orbits_depth.mov"

    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = pathlib.Path(tmp)
        base_png = tmp_path / "static_base.png"
        mask_png = tmp_path / "sculpt_mask.png"
        frame_png = tmp_path / "hero_frame.png"

        if "--social-only" not in sys.argv:
            static_base.save(base_png)
            make_feathered_mask(sc_w, sc_h, top_f=28, bot_f=16, side_f=16).save(mask_png)

            # Render seamless 18-second cycle GIF: animated left stars + rock-solid static right portraits
            filter_complex = (
                f"[0:v]fps=15,crop={CROP_W}:{CROP_H}:{CROP_X}:{CROP_Y},"
                f"scale={sc_w}:{sc_h}:flags=lanczos,format=rgb24[anim];"
                f"[2:v]format=gray[msk];"
                f"[anim][msk]alphamerge[anim_a];"
                f"[1:v][anim_a]overlay={ox}:{oy}:shortest=0,split[s0][s1];"
                f"[s0]palettegen=max_colors=256:stats_mode=full[pal];"
                f"[s1][pal]paletteuse=dither=bayer:bayer_scale=4:diff_mode=rectangle"
            )
            subprocess.run(
                [
                    "ffmpeg", "-y",
                    "-t", "18.0", "-i", str(mov_in),
                    "-i", str(base_png),
                    "-i", str(mask_png),
                    "-filter_complex", filter_complex,
                    "-loop", "0",
                    str(out_gif),
                ],
                check=True,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            print(f"Wrote {out_gif} ({GW}x{GH}, {out_gif.stat().st_size / (1024 * 1024):.2f} MB)")

        # Extract single HD frame at t=16.0s for the static Open Graph social card
        subprocess.run(
            [
                "ffmpeg", "-y", "-ss", "16.0", "-i", str(mov_in),
                "-frames:v", "1", str(frame_png),
            ],
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        anim_hd = Image.open(frame_png).convert("RGB")

    # Remove superseded static authors_and_orbit_grid.jpg if present
    old_jpg = ROOT / "assets/story_figures/authors_and_orbit_grid.jpg"
    if old_jpg.exists():
        old_jpg.unlink()

    # --- 2. Open Graph / LinkedIn / X Social Preview Card (1200 x 630, static JPEG required by LinkedIn/X) ---
    SW, SH = 1200, 630
    social = make_spitzer_backdrop(spitzer, SW, SH, brightness=0.38, blend_alpha=0.85)

    right_orbit = make_spitzer_backdrop(spitzer, 596, 490)
    sculpt_hd = anim_hd.crop((CROP_X, CROP_Y, CROP_X + CROP_W, CROP_Y + CROP_H))
    r_scale = min(568 / CROP_W, 450 / CROP_H)
    rw, rh = round(CROP_W * r_scale), round(CROP_H * r_scale)
    right_orbit.paste(
        sculpt_hd.resize((rw, rh), Image.Resampling.LANCZOS),
        ((596 - rw) // 2, (490 - rh) // 2),
        make_feathered_mask(rw, rh, 28, 16, 16),
    )
    social.paste(right_orbit, (588, 70), make_feathered_mask(596, 490, 40, 40, 64))

    overlay = Image.new("RGBA", (SW, SH), (0, 0, 0, 0))
    odraw = ImageDraw.Draw(overlay)
    for x in range(650):
        t = max(0.0, min(1.0, (x - 470) / 180))
        alpha = int(205 * (1.0 - (t ** 1.3)))
        odraw.line([(x, 0), (x, SH)], fill=(9, 17, 32, alpha))
    social = Image.alpha_composite(social.convert("RGBA"), overlay).convert("RGB")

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
    for ln in ["All positive planar masses  ·  144 CAS & Arb verifiers", "6,474 lines of Lean 4 (0 sorry)  ·  arXiv:2612.01111"]:
        sdraw.text((54, ty), ln, fill=(205, 218, 236), font=f_sub)
        ty += 30

    av_size = 64
    for idx, crop_img in enumerate([mitra_crop, cao_crop]):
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

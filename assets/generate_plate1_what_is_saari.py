#!/usr/bin/env python3
"""Standalone, customizable generator for Plate 1 ('WHAT IS THE IMPOSSIBLE DANCE?').

Default execution reproduces assets/story_figures/plate1_what_is_saari.png
identically to make_plate1_what_is_saari() in assets/generate_story_figures.py,
while exposing clean CLI flags and dataclass parameters for easy modification
(resolution/DPI, vector PDF export, 3D camera angle, funnel depth, spiral ripple
amplitude, ring warp, colors, and text).

Examples:
  # 1. Exact default reproduction (2880 x 1656 px PNG at 180 DPI)
  python assets/generate_plate1_what_is_saari.py

  # 2. High-res 300 DPI print PNG + vector PDF to custom path
  python assets/generate_plate1_what_is_saari.py --dpi 300 --pdf --output /tmp/plate1_print.png

  # 3. Steeper top-down camera angle and stronger spiral wave
  python assets/generate_plate1_what_is_saari.py --elev 42 --azim -48 --ripple-amp 0.34 --output /tmp/plate1_custom.png
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d import Axes3D  # noqa: F401
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_OUT = ROOT / "assets" / "story_figures" / "plate1_what_is_saari.png"


@dataclass
class Plate1Config:
    # Canvas & output
    figsize: tuple[float, float] = (16.0, 9.2)
    dpi: int = 180
    export_pdf: bool = False

    # Palette (LIGO-inspired deep-space theme)
    bg_black: str = "#020409"
    surface_face: str = "#0d4f8b"
    wire_left: str = "#2ea8ff"
    wire_right: str = "#3cc2ff"
    text_white: str = "#f4f7fc"
    text_muted: str = "#9bb0cc"
    cyan: str = "#38d9ff"
    amber: str = "#ff9f43"
    coral: str = "#ff5e6c"
    gold: str = "#ffd166"

    # 3D polar mesh & geometry
    r_min: float = 0.15
    r_max: float = 3.0
    n_radial: int = 55
    n_azimuthal: int = 90
    ring_radius: float = 1.45
    rigid_well_depth: float = 1.35
    deform_well_depth: float = 1.05
    ripple_amp: float = 0.24
    warp_amp: float = 0.28

    # Camera orientation
    elev: float = 32.0
    azim: float = -55.0

    # Copy / labels
    title: str = "WHAT IS THE IMPOSSIBLE DANCE?"
    footer: str = (
        "SAARI CONJECTURE (N = 4, PLANAR)  ·  EVERY POSITIVE MASS VECTOR  ·  "
        "RIGID ROTATION IS THE ONLY CONSTANT-INERTIA SOLUTION"
    )


def render_plate1(output_path: Path, cfg: Plate1Config) -> None:
    dark_rc = {
        "font.family": "DejaVu Sans",
        "mathtext.fontset": "dejavusans",
        "figure.facecolor": cfg.bg_black,
        "savefig.facecolor": cfg.bg_black,
        "text.color": cfg.text_white,
    }

    with plt.rc_context(dark_rc):
        # Step 1: Create dark-space canvas & top two-column editorial header
        fig = plt.figure(figsize=cfg.figsize, dpi=cfg.dpi)
        fig.patch.set_facecolor(cfg.bg_black)

        fig.text(
            0.045,
            0.915,
            cfg.title,
            fontsize=33,
            fontweight="black",
            color=cfg.text_white,
            family="DejaVu Sans",
        )
        fig.text(
            0.045,
            0.850,
            "Just as an ice skater spinning with fixed arms keeps a constant spread,\n"
            "four stars in a rigid formation keep their total moment of inertia I(t) fixed.",
            fontsize=13.5,
            color=cfg.text_muted,
            linespacing=1.4,
        )
        fig.text(
            0.495,
            0.850,
            "In 1970, Donald Saari asked: could four stars shape-shift freely while still\n"
            "keeping I(t) perfectly constant? Our proof draft shows Newton's gravity forbids it.",
            fontsize=13.5,
            color=cfg.text_muted,
            linespacing=1.4,
        )

        # Step 2: Build shared polar coordinate meshgrid (R, TH) -> Cartesian (X, Y)
        r = np.linspace(cfg.r_min, cfg.r_max, cfg.n_radial)
        th = np.linspace(0.0, 2.0 * np.pi, cfg.n_azimuthal)
        R, TH = np.meshgrid(r, th)
        X = R * np.cos(TH)
        Y = R * np.sin(TH)

        ring_th = np.linspace(0.0, 2.0 * np.pi, 200)
        ring_r = cfg.ring_radius

        # Step 3: Left 3D panel — 1. Rigid Pinwheel (Relative Equilibrium)
        ax1 = fig.add_axes([0.02, 0.19, 0.46, 0.62], projection="3d")
        ax1.set_facecolor(cfg.bg_black)
        Z1 = -cfg.rigid_well_depth * np.exp(-0.55 * R**2)
        ax1.plot_surface(
            X,
            Y,
            Z1,
            color=cfg.surface_face,
            alpha=0.58,
            rstride=3,
            cstride=3,
            edgecolor=cfg.wire_left,
            linewidth=0.38,
            antialiased=True,
        )

        # Dual-stroke glowing constant-inertia ring
        ring_z = -cfg.rigid_well_depth * np.exp(-0.55 * ring_r**2) + 0.05
        ax1.plot(ring_r * np.cos(ring_th), ring_r * np.sin(ring_th), ring_z, color=cfg.cyan, lw=2.5, alpha=0.95)
        ax1.plot(ring_r * np.cos(ring_th), ring_r * np.sin(ring_th), ring_z, color=cfg.cyan, lw=7.0, alpha=0.20)

        # 4 bodies in centered equilateral triangle + dashed mutual-distance chords + golden spin arcs
        angles_rigid = [0.25, 0.25 + 2.0 * np.pi / 3.0, 0.25 + 4.0 * np.pi / 3.0]
        pts_x = [ring_r * np.cos(a) for a in angles_rigid] + [0.0]
        pts_y = [ring_r * np.sin(a) for a in angles_rigid] + [0.0]
        pts_z = [ring_z + 0.08] * 3 + [-cfg.rigid_well_depth + 0.14]

        for i in range(3):
            j = (i + 1) % 3
            ax1.plot(
                [pts_x[i], pts_x[j]],
                [pts_y[i], pts_y[j]],
                [pts_z[i], pts_z[j]],
                color="#7ee8ff",
                lw=1.3,
                alpha=0.65,
                ls="--",
            )
            ax1.plot(
                [pts_x[i], 0.0],
                [pts_y[i], 0.0],
                [pts_z[i], pts_z[3]],
                color="#7ee8ff",
                lw=1.1,
                alpha=0.45,
                ls=":",
            )

        for a in angles_rigid:
            arc = np.linspace(a - 0.55, a - 0.12, 30)
            ax1.plot(ring_r * np.cos(arc), ring_r * np.sin(arc), ring_z + 0.08, color=cfg.gold, lw=3.0, alpha=0.85)

        ax1.scatter(pts_x, pts_y, pts_z, s=420, color=cfg.cyan, alpha=0.22, edgecolors="none")
        ax1.scatter(pts_x, pts_y, pts_z, s=150, color="#e6fbff", edgecolors=cfg.cyan, lw=1.5)

        ax1.view_init(elev=cfg.elev, azim=cfg.azim)
        ax1.set_xlim(-2.6, 2.6)
        ax1.set_ylim(-2.6, 2.6)
        ax1.set_zlim(-1.8, 0.9)
        ax1.set_axis_off()

        # Step 4: Right 3D panel — 2. Shape-Shifting Distortion & Spiral Ripple
        ax2 = fig.add_axes([0.50, 0.19, 0.48, 0.62], projection="3d")
        ax2.set_facecolor(cfg.bg_black)
        Z2 = -cfg.deform_well_depth * np.exp(-0.5 * R**2) + cfg.ripple_amp * np.sin(3.4 * R - 2.0 * TH) * np.exp(
            -0.18 * (R - 1.3) ** 2
        )
        ax2.plot_surface(
            X,
            Y,
            Z2,
            color=cfg.surface_face,
            alpha=0.58,
            rstride=3,
            cstride=3,
            edgecolor=cfg.wire_right,
            linewidth=0.38,
            antialiased=True,
        )

        # Dashed unperturbed ring vs quadrupole-warped coral ring
        ax2.plot(
            ring_r * np.cos(ring_th),
            ring_r * np.sin(ring_th),
            -cfg.deform_well_depth * np.exp(-0.5 * ring_r**2) + 0.05,
            color=cfg.text_muted,
            lw=1.4,
            ls="--",
            alpha=0.55,
        )
        warp_r = ring_r * (1.0 + cfg.warp_amp * np.cos(2.0 * ring_th - 0.6))
        warp_z = (
            -cfg.deform_well_depth * np.exp(-0.5 * warp_r**2)
            + cfg.ripple_amp * np.sin(3.4 * warp_r - 2.0 * ring_th) * np.exp(-0.18 * (warp_r - 1.3) ** 2)
            + 0.09
        )
        ax2.plot(warp_r * np.cos(ring_th), warp_r * np.sin(ring_th), warp_z, color=cfg.coral, lw=2.6, alpha=0.95)
        ax2.plot(warp_r * np.cos(ring_th), warp_r * np.sin(ring_th), warp_z, color=cfg.coral, lw=7.0, alpha=0.22)

        # 4 displaced stars with 3-step motion-blur trails
        s_coords = [
            (1.85, 0.45, 0.15),
            (-1.82, -0.35, 0.12),
            (-0.42, 0.92, -0.35),
            (0.38, -0.95, -0.35),
        ]
        for sx, sy, sz in s_coords:
            for k, al in enumerate([0.12, 0.24, 0.42], start=1):
                ax2.scatter(
                    [sx * (1.0 - 0.08 * k)],
                    [sy * (1.0 - 0.08 * k)],
                    [sz - 0.02 * k],
                    s=120,
                    color=cfg.amber,
                    alpha=al,
                    edgecolors="none",
                )
            ax2.scatter([sx], [sy], [sz], s=440, color=cfg.coral, alpha=0.24, edgecolors="none")
            ax2.scatter([sx], [sy], [sz], s=155, color="#fff3e6", edgecolors=cfg.amber, lw=1.6)

        ax2.view_init(elev=cfg.elev, azim=cfg.azim)
        ax2.set_xlim(-2.6, 2.6)
        ax2.set_ylim(-2.6, 2.6)
        ax2.set_zlim(-1.8, 0.9)
        ax2.set_axis_off()

        # Step 5: Full-canvas 2D overlay axis for sharp numbers, leader lines & captions
        ov = fig.add_axes([0, 0, 1, 1], frameon=False)
        ov.set_xlim(0, 1)
        ov.set_ylim(0, 1)
        ov.set_axis_off()

        ov.text(0.055, 0.72, "1", fontsize=44, fontweight="black", color=cfg.text_white)
        ov.text(0.515, 0.72, "2", fontsize=44, fontweight="black", color=cfg.text_white)

        def callout(x0: float, y0: float, x1: float, y1: float, text: str, ha: str = "center", col: str = cfg.text_white) -> None:
            ov.plot([x0, x1], [y0, y1], color=col, lw=1.2, alpha=0.85)
            ov.scatter([x0], [y0], s=28, color=col, zorder=6)
            ov.text(x1, y1 + 0.012, text, fontsize=11.5, fontweight="bold", color=col, ha=ha, va="bottom")

        callout(0.25, 0.56, 0.25, 0.74, "Rigid Pinwheel (Allowed)", col=cfg.cyan)
        callout(0.39, 0.57, 0.42, 0.72, "Constant-inertia ring", col=cfg.text_white)
        callout(0.67, 0.57, 0.65, 0.74, "Shape-shifting quartet", col=cfg.gold)
        callout(0.84, 0.55, 0.86, 0.72, "8th-order gravity ripple", col=cfg.coral)

        ov.text(
            0.045,
            0.145,
            "1.  A rigid formation (relative equilibrium) spins like a\n"
            "pinwheel. Every distance between stars stays locked,\n"
            "so the total size I(t) naturally stays constant forever.",
            fontsize=12.2,
            color=cfg.text_muted,
            va="top",
            linespacing=1.42,
        )
        ov.text(
            0.385,
            0.145,
            "2.  Try to flex the shape while holding total size fixed: as one pair pulls\n"
            "inward, another swings out. A clever launch can fake a constant-size dance\n"
            "through seven orders of calculus—before gravity's 8th derivative breaks the ring.",
            fontsize=12.2,
            color=cfg.text_muted,
            va="top",
            linespacing=1.42,
        )
        ov.text(0.045, 0.035, cfg.footer, fontsize=10.5, fontweight="bold", color=cfg.cyan, alpha=0.85)

        output_path.parent.mkdir(parents=True, exist_ok=True)
        fig.savefig(output_path, dpi=cfg.dpi, bbox_inches="tight", pad_inches=0.1, facecolor=cfg.bg_black)
        if cfg.export_pdf:
            fig.savefig(output_path.with_suffix(".pdf"), dpi=cfg.dpi, bbox_inches="tight", pad_inches=0.1, facecolor=cfg.bg_black)
        plt.close(fig)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUT, help="Output PNG path")
    parser.add_argument("--dpi", type=int, default=180, help="Raster resolution in DPI (default: 180 -> 2880x1656 px)")
    parser.add_argument("--pdf", action="store_true", help="Also write a vector/hybrid PDF alongside the PNG")
    parser.add_argument("--elev", type=float, default=32.0, help="3D camera elevation angle in degrees (default: 32)")
    parser.add_argument("--azim", type=float, default=-55.0, help="3D camera azimuth angle in degrees (default: -55)")
    parser.add_argument("--ripple-amp", type=float, default=0.24, help="Amplitude of spiral gravity wave on panel 2")
    parser.add_argument("--warp-amp", type=float, default=0.28, help="Quadrupole distortion of the coral ring on panel 2")
    parser.add_argument("--title", type=str, default=Plate1Config.title, help="Top headline string")
    args = parser.parse_args()

    cfg = Plate1Config(
        dpi=args.dpi,
        export_pdf=args.pdf,
        elev=args.elev,
        azim=args.azim,
        ripple_amp=args.ripple_amp,
        warp_amp=args.warp_amp,
        title=args.title,
    )
    render_plate1(args.output, cfg)
    print(f"Saved {args.output} (dpi={cfg.dpi}, elev={cfg.elev}, azim={cfg.azim})")


if __name__ == "__main__":
    main()

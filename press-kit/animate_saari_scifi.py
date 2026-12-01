#!/usr/bin/env python3
"""Render a 1080p sci-fi edition of the pure-math equal-mass planar Saari proof animation.

Preserves the exact mathematical content and 7-chapter structure of animations/animate_saari.py
(certified DOP853 Newtonian 4-body trajectories, 7th-order flat inertia jet & 8th-order breakout,
d=3 fixed-potential parallelogram-to-rectangle sweep, d=2 tangential divisor K_4 graphs, and
d=1 normalized pair-sum conic parity obstruction) while rendering on a deep-space bioluminescent
canvas with live Newtonian potential-well fields and glowing polar coordinate grids.

Outputs in press-kit/animations/:
  - saari_scifi_proof.mp4
  - saari_scifi_proof.webm
  - saari_scifi_proof_poster.png
"""

from __future__ import annotations

import argparse
from itertools import combinations
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import matplotlib

matplotlib.use("Agg")

from matplotlib.animation import FFMpegWriter
from matplotlib.colors import LinearSegmentedColormap
from matplotlib import pyplot as plt
from matplotlib.ticker import AutoMinorLocator, NullFormatter
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from animations.animate_saari import (
    EDGES,
    GRAPH_POINTS,
    TIME_MAX,
    integrate_control,
    parallelogram,
    rotate,
    separations,
    smooth_progress,
)
from verification.plot_parallelogram_levels import level_curve

# Deep-space bioluminescent sci-fi palette
SPACE = "#04060E"
PANEL = "#080D1A"
TEXT = "#F8FAFC"
MUTED = "#94A3B8"
GRID = "#1E293B"
CYAN = "#38BDF8"
TEAL_GLOW = "#2DD4BF"
MAGENTA = "#F472B6"
CORAL = "#FB7185"
GOLD = "#FACC15"
VIOLET = "#A78BFA"
BODY_COLORS = (CYAN, MAGENTA, TEAL_GLOW, GOLD)

POTENTIAL_CMAP = LinearSegmentedColormap.from_list(
    "scifi_potential",
    ["#04060E", "#07142B", "#0B2B53", "#115088", "#1D84C6", "#56CFE1"],
)

SCIFI_STYLE = {
    "font.family": "DejaVu Sans",
    "mathtext.fontset": "dejavusans",
    "axes.labelcolor": TEXT,
    "text.color": TEXT,
    "xtick.color": MUTED,
    "ytick.color": MUTED,
    "axes.edgecolor": "#334155",
    "axes.facecolor": PANEL,
    "figure.facecolor": SPACE,
    "savefig.facecolor": SPACE,
}


def resolve_ffmpeg(explicit: str | None) -> str:
    if explicit:
        return explicit
    try:
        import imageio_ffmpeg

        return imageio_ffmpeg.get_ffmpeg_exe()
    except ImportError:
        return "ffmpeg"


def ftext(fig, x, y, text, size=20, color=TEXT, **kwargs):
    return fig.text(x, y, text, fontsize=size, color=color, **kwargs)


def header(fig, title, subtitle):
    ftext(fig, 0.055, 0.956, "SAARI’S CONJECTURE  ·  NEWTONIAN FOUR-BODY PROOF", 12, color=CYAN, weight="bold", va="top")
    ftext(fig, 0.055, 0.911, title, 34, color=TEXT, weight="bold", va="top")
    ftext(fig, 0.057, 0.838, subtitle, 17.5, color=MUTED, va="top")


def footer(fig, text):
    ftext(fig, 0.055, 0.058, text, 12.8, color="#64748B", va="top")


def setup_axes(fig, rect, *, aspect="auto"):
    ax = fig.add_axes(rect, aspect=aspect, facecolor=PANEL)
    ax.tick_params(which="major", direction="in", length=5, width=1, labelsize=15, top=True, right=True, pad=7, colors=MUTED)
    ax.tick_params(which="minor", direction="in", length=3, width=1, top=True, right=True, colors=MUTED)
    for spine in ax.spines.values():
        spine.set_color("#334155")
    ax.set_axisbelow(True)
    ax.grid(color=GRID, linewidth=0.75)
    return ax


def potential_field_axes(fig, rect, radius, show_scale=True, grid_res=84):
    """2D physical plane with live glowing Newtonian potential-well heatmap + polar spacetime rings."""
    ax = setup_axes(fig, rect, aspect="equal")
    ax.set(xlim=(-radius, radius), ylim=(-radius, radius))
    xs = np.linspace(-radius, radius, grid_res)
    xx, yy = np.meshgrid(xs, xs)

    im = ax.imshow(
        np.zeros((grid_res, grid_res)),
        extent=(-radius, radius, -radius, radius),
        origin="lower",
        cmap=POTENTIAL_CMAP,
        vmin=1.3,
        vmax=5.4,
        interpolation="bilinear",
        alpha=0.92,
        zorder=0,
    )

    # Subtle polar coordinate rings & spokes evoking curved potential geometry
    ang = np.linspace(0, 2 * np.pi, 160)
    for r_ring in np.linspace(radius * 0.28, radius * 0.88, 3):
        ax.plot(r_ring * np.cos(ang), r_ring * np.sin(ang), color="#7DD3FC", lw=0.65, alpha=0.18, zorder=1)
    for th in np.linspace(0, np.pi, 4, endpoint=False):
        ax.plot(
            [-radius * 0.92 * np.cos(th), radius * 0.92 * np.cos(th)],
            [-radius * 0.92 * np.sin(th), radius * 0.92 * np.sin(th)],
            color="#7DD3FC",
            lw=0.55,
            alpha=0.14,
            zorder=1,
        )

    if show_scale:
        ax.grid(False)
        ax.set_xticks([-0.5, 0, 0.5])
        ax.set_yticks([-0.5, 0, 0.5])
        ax.set_xlabel("$x$", fontsize=20, labelpad=6, color=TEXT)
        ax.set_ylabel("$y$", fontsize=20, labelpad=4, color=TEXT)
    else:
        ax.grid(False)
        ax.set_xticks([])
        ax.set_yticks([])
        for spine in ax.spines.values():
            spine.set_color("#1E293B")

    ax.plot(0, 0, "+", color="#94A3B8", markersize=8, markeredgewidth=1.0, zorder=2, alpha=0.65)

    def update_potential(positions):
        # Softened planar Newtonian test potential sum_a 1 / sqrt(|r - q_a|^2 + eps^2)
        u = np.zeros_like(xx)
        for bx, by in positions:
            u += 1.0 / np.sqrt((xx - bx) ** 2 + (yy - by) ** 2 + 0.24**2)
        im.set_data(u)

    return ax, update_potential


def glowing_bodies(ax, positions, edges=EDGES, with_trails=False, size=135):
    """Draw neon-haloed point masses, mutual-distance chords, and luminous orbital trails."""
    guides = [ax.plot(*positions[[i, j]].T, color="#7DD3FC", alpha=0.35, lw=1.15, zorder=3)[0] for i, j in edges]
    halos = ax.scatter(*positions.T, color=BODY_COLORS, s=size * 3.2, alpha=0.24, linewidth=0, zorder=5)
    cores = ax.scatter(*positions.T, color=BODY_COLORS, s=size, linewidth=1.3, edgecolor="#FFFFFF", zorder=6)
    trails_glow = []
    trails_core = []
    if with_trails:
        trails_glow = [ax.plot([], [], color=c, lw=5.0, alpha=0.20, zorder=3)[0] for c in BODY_COLORS]
        trails_core = [ax.plot([], [], color=c, lw=2.1, alpha=0.88, zorder=4)[0] for c in BODY_COLORS]

    def update(new_positions, histories=None):
        halos.set_offsets(new_positions)
        cores.set_offsets(new_positions)
        for line, (i, j) in zip(guides, edges, strict=True):
            line.set_data(*new_positions[[i, j]].T)
        if histories is not None:
            for i, (lg, lc) in enumerate(zip(trails_glow, trails_core)):
                lg.set_data(*histories[:, i].T)
                lc.set_data(*histories[:, i].T)

    return update


def scene_opening(fig, example):
    ftext(fig, 0.068, 0.867, "NEWTONIAN FOUR-BODY PROBLEM  ·  SCI-FI VISUAL EDITION", 13.5, CYAN, weight="bold")
    ftext(fig, 0.064, 0.760, "The Impossible Dance", 52, TEXT, weight="bold")
    ftext(fig, 0.067, 0.662, "Saari’s conjecture for four bodies in the plane", 25, MUTED)
    ftext(fig, 0.069, 0.474, "Constant moment of inertia", 26, CYAN, weight="bold")
    ftext(fig, 0.069, 0.414, "about the center of mass", 22, TEXT)
    ftext(fig, 0.069, 0.330, "forces uniform rotation of a fixed shape.", 22, TEXT)
    footer(fig, "Exact Newtonian trajectories & gravitational potential landscape  •  Zero noise, pure mathematics")
    ax, upd_pot = potential_field_axes(fig, (0.595, 0.21, 0.355, 0.58), 0.76, show_scale=False, grid_res=96)
    upd_bodies = glowing_bodies(ax, example["positions"], size=195)

    def update(progress):
        pos = rotate(example["positions"], 1.25 * progress)
        upd_pot(pos)
        upd_bodies(pos)

    return update


def scene_motion(fig, example):
    header(
        fig,
        "The same shape, two different motions",
        "Four unit masses start at the vertices and center of an equilateral triangle with I(0) = 1.",
    )
    footer(fig, r"$G=1$, $m_i=1$, $I(0)=1$   •   Glowing wells show live Newtonian potential $-U(x,y;t)$.")
    rigid_ax, upd_pot_r = potential_field_axes(fig, (0.070, 0.235, 0.232, 0.44), 1.04)
    deform_ax, upd_pot_d = potential_field_axes(fig, (0.340, 0.235, 0.232, 0.44), 1.04)
    ftext(fig, 0.186, 0.742, "Uniform rotation", 20, TEAL_GLOW, ha="center", weight="bold")
    ftext(fig, 0.456, 0.742, "Deforming solution", 20, CORAL, ha="center", weight="bold")
    ftext(fig, 0.186, 0.692, "Exact relative equilibrium", 13, MUTED, ha="center")
    ftext(fig, 0.456, 0.692, "7th-order flat inertia launch", 13, MUTED, ha="center")
    initial = example["positions"]
    move_rigid = glowing_bodies(rigid_ax, initial, with_trails=True, size=115)
    move_deform = glowing_bodies(deform_ax, initial, with_trails=True, size=115)

    ax = setup_axes(fig, (0.642, 0.254, 0.304, 0.428))
    ax.set(xlim=(0, TIME_MAX), ylim=(-0.036, 0.65), xticks=[0, 0.2, 0.4, 0.6], yticks=[0, 0.2, 0.4, 0.6])
    ax.xaxis.set_minor_locator(AutoMinorLocator(2))
    ax.yaxis.set_minor_locator(AutoMinorLocator(2))
    ax.set_xlabel("Physical time $t$", fontsize=20, labelpad=7)
    ax.set_ylabel(r"$I(t)-I(0)$", fontsize=20, labelpad=6)
    ax.axhline(0, color=TEAL_GLOW, lw=2.2, label="Uniform rotation")
    curve_glow, = ax.plot([], [], color=CORAL, lw=6.0, alpha=0.22)
    curve, = ax.plot([], [], color=CORAL, lw=2.8, label="Deforming solution")
    marker, = ax.plot([], [], "o", ms=7.5, color=GOLD, mec="#FFFFFF", mew=1.0)
    ax.legend(loc="upper left", fontsize=13, frameon=False, labelcolor=TEXT)
    clock = ftext(fig, 0.456, 0.140, "", 20, color=CYAN, ha="center", weight="bold")

    def update(progress):
        time = TIME_MAX * smooth_progress(progress)
        past = np.linspace(max(0, time - 0.24), time, 75)
        rigid_history = np.array([rotate(initial, example["rigid_spin"] * instant) for instant in past])
        deform_history = example["solution"](past)[:8].T.reshape(-1, 4, 2)
        upd_pot_r(rigid_history[-1])
        upd_pot_d(deform_history[-1])
        move_rigid(rigid_history[-1], rigid_history)
        move_deform(deform_history[-1], deform_history)
        end = np.searchsorted(example["times"], time)
        change = np.sum(deform_history[-1] ** 2) - 1
        tx = np.r_[example["times"][:end], time]
        ty = np.r_[example["inertia_change"][:end], change]
        curve_glow.set_data(tx, ty)
        curve.set_data(tx, ty)
        marker.set_data([time], [change])
        clock.set_text(rf"$t={time:.3f}$")

    return update


def scene_jets(fig, example):
    header(
        fig,
        "Seven flat derivatives can hide a changing shape",
        "Log-log Taylor breakout of the deforming solution near t = 0",
    )
    ax = setup_axes(fig, (0.125, 0.218, 0.463, 0.525))
    times = np.geomspace(0.032, 0.19, 180)
    positions = example["solution"](times)[:8]
    inertia_change = np.sum(positions**2, axis=0) - 1
    coefficient = example["coefficient"]
    ax.set(
        xscale="log",
        yscale="log",
        xlim=(0.029, 0.213),
        ylim=(2.8e-11, 1.9e-4),
        xticks=[0.03, 0.05, 0.10, 0.20],
        xticklabels=["0.03", "0.05", "0.10", "0.20"],
    )
    ax.xaxis.set_minor_formatter(NullFormatter())
    ax.set_xlabel("Physical time $t$  (log scale)", fontsize=20, labelpad=7)
    ax.set_ylabel(r"$I(t)-I(0)$  (log scale)", fontsize=20, labelpad=8)
    ax.plot(times, coefficient * times**8, color=CYAN, ls=(0, (4, 3)), lw=2.0, label=r"Exact leading term $c\,t^8$")
    dots, = ax.plot([], [], linestyle="none", marker="o", ms=5.2, color=GOLD, mec="#FFFFFF", mew=0.5, label="Integrated solution")
    ax.legend(loc="upper left", fontsize=14, frameon=False, labelcolor=TEXT)
    ftext(fig, 0.648, 0.665, "Certified Taylor jet at t = 0", 20, CYAN, weight="bold")
    ftext(fig, 0.648, 0.565, r"$I^{(1)}(0)=\cdots=I^{(7)}(0)=0$", 24, TEXT)
    ftext(fig, 0.648, 0.465, r"$I^{(8)}(0)>0$", 28, CORAL, weight="bold")
    ftext(
        fig,
        0.648,
        0.315,
        "Across general positive masses,\n13 flat derivatives are possible,\nrequiring at least 14 derivatives\nat a single instant (N* ≥ 14).",
        16.5,
        MUTED,
        linespacing=1.45,
    )
    footer(fig, "Exact derivatives certified via Arb ball arithmetic. Dots come from DOP853 integration.")

    def update(progress):
        end = int(smooth_progress(progress, 0.03, 0.68) * (len(times) - 1))
        dots.set_data(times[: end + 1 : 5], inertia_change[: end + 1 : 5])

    return update


def scene_potential_level(fig):
    header(
        fig,
        r"$d=3$  •  A rectangle on the same potential level",
        "Continuous unit-inertia parallelograms sharing fixed Newtonian potential U = 8.5",
    )
    target = 8.5
    a, b = level_curve(target / np.sqrt(2))
    x, y = np.sqrt(a[::-1]), np.sqrt(b[::-1])
    shapes = parallelogram(x, y)
    ax = setup_axes(fig, (0.110, 0.245, 0.417, 0.487))
    angle = np.linspace(0, np.pi / 2, 201)
    ax.fill(np.r_[0, np.cos(angle), 0], np.r_[0, np.sin(angle), 0], color="#0E1A2F")
    ax.plot(np.cos(angle), np.sin(angle), color=MUTED, lw=1.2, ls=(0, (4, 3)))
    ax.plot(x, y, color=TEAL_GLOW, lw=6.5, alpha=0.22)
    ax.plot(x, y, color=TEAL_GLOW, lw=3.2)
    ax.plot(x[-1], y[-1], "o", ms=9, color=SPACE, markeredgecolor=TEAL_GLOW, markeredgewidth=2.2)
    focus, = ax.plot([], [], "o", ms=9, color=GOLD, markeredgecolor="#FFFFFF", markeredgewidth=1.3)
    ax.text(0.615, 0.61, "Collinear boundary", rotation=-28, color=MUTED, fontsize=13)
    ax.text(0.045, 0.54, r"$U=8.5$", fontsize=18, color=TEAL_GLOW, weight="bold")
    ax.set(xlim=(-0.016, 1.04), ylim=(-0.016, 1.04), xticks=[0, 0.25, 0.5, 0.75, 1], yticks=[0, 0.25, 0.5, 0.75, 1])
    ax.set_xlabel(r"$X=(|u|^2-|v|^2)/s$", fontsize=20, labelpad=7)
    ax.set_ylabel(r"$Y=2u\cdot v/s$", fontsize=20, labelpad=8)

    drawing_ax, upd_pot = potential_field_axes(fig, (0.640, 0.355, 0.270, 0.375), 0.66, show_scale=False)
    draw_shape = glowing_bodies(drawing_ax, shapes[0], edges=((0, 1), (1, 2), (2, 3), (0, 3)), size=125)
    ftext(fig, 0.775, 0.750, "Unit-inertia parallelograms", 17, TEXT, ha="center", weight="bold")
    name = ftext(fig, 0.775, 0.315, "", 20, GOLD, ha="center", weight="bold")
    ftext(
        fig,
        0.775,
        0.185,
        "At the nonsquare rectangle, exact inertia\nidentities exclude every velocity fiber.",
        15,
        MUTED,
        ha="center",
        linespacing=1.4,
    )
    footer(fig, r"Here $d$ is the complex algebraic dimension of the squared-distance Zariski closure.")

    def update(progress):
        fraction = smooth_progress(progress, 0.08, 0.75)
        index = round(fraction * (len(shapes) - 1))
        focus.set_data([x[index]], [y[index]])
        upd_pot(shapes[index])
        draw_shape(shapes[index])
        if index == len(shapes) - 1:
            name.set_text("Nonsquare rectangle")
        elif index == 0:
            name.set_text("Rhombus")
        else:
            name.set_text("Parallelogram")

    return update


def neon_graph(fig, rect, zeros, poles=(), true=()):
    ax = fig.add_axes(rect, aspect="equal", facecolor="none")
    ax.set(xlim=(-1.3, 1.3), ylim=(-0.9, 0.9))
    ax.axis("off")
    for edge in EDGES:
        color, width, style = "#334155", 1.2, "-"
        if edge in poles:
            color, width = CYAN, 3.0
        if edge in zeros:
            color, width, style = CORAL, 3.2, (0, (3.0, 1.8))
        if edge in true:
            style = "-"
        pts = GRAPH_POINTS[list(edge)].T
        if edge in poles or edge in zeros:
            ax.plot(*pts, color=color, lw=width * 2.3, ls=style, alpha=0.22)
        ax.plot(*pts, color=color, lw=width, ls=style)
    ax.scatter(*GRAPH_POINTS.T, s=76, color=GOLD, zorder=5, edgecolor="#FFFFFF", linewidth=1.1)
    return ax


def scene_divisor(fig):
    header(
        fig,
        r"$d=2$  •  A pole selects a tangential divisor",
        "Boundary degenerations of a 2D distance surface tested through complementary edge pairs",
    )
    ftext(fig, 0.065, 0.728, r"$C_j=1/r_j+1/b_j$", 25, CYAN, weight="bold")
    ftext(fig, 0.066, 0.672, r"Some $C_j$ has a pole", 17, TEXT)
    ftext(fig, 0.379, 0.728, r"$\longrightarrow$", 23, GOLD)
    ftext(fig, 0.448, 0.728, "Tangential divisor", 23, TEAL_GLOW, weight="bold")
    ftext(fig, 0.448, 0.672, "Hodge connectedness forces equal masses", 17, TEXT)
    ftext(fig, 0.064, 0.576, "Shape infinity", 19, CYAN, weight="bold")
    ftext(fig, 0.064, 0.333, "Finite shape", 19, CORAL, weight="bold")
    specs = [
        (0.29, 0.460, ((1, 2), (1, 3), (2, 3)), ((0, 1), (0, 2), (0, 3)), (), "Three largest poles"),
        (0.60, 0.460, ((0, 1), (0, 3)), ((0, 2), (1, 2), (1, 3), (2, 3)), (), "Four largest poles"),
        (0.253, 0.208, ((0, 1), (0, 2), (1, 2)), (), (), "Nontrue triangle"),
        (0.440, 0.208, ((0, 1), (0, 2), (1, 2)), (), ((0, 1),), "Triangle with true pair"),
        (0.623, 0.208, ((0, 1), (1, 2), (2, 3)), (), (), "Three-edge path"),
        (0.805, 0.208, ((0, 1), (0, 2), (1, 2), (2, 3)), (), (), "Attached triangle"),
    ]
    drawings = []
    for left, bottom, zeros, poles, true, name in specs:
        ax = neon_graph(fig, (left, bottom, 0.112, 0.145), zeros, poles, true)
        label = ftext(fig, left + 0.056, bottom - 0.024, name, 13.5, color=TEXT, ha="center")
        drawings.append((ax, label))
    ftext(fig, 0.064, 0.121, "Cyan: largest pole", 13.5, CYAN, weight="bold")
    ftext(fig, 0.281, 0.121, "Dashed coral: nontrue zero", 13.5, CORAL, weight="bold")
    ftext(fig, 0.607, 0.121, "Solid coral: true coincidence", 13.5, CORAL, weight="bold")
    footer(fig, "Local binary & balanced-mass equations eliminate all six boundary graphs.")

    def update(progress):
        for i, (ax, label) in enumerate(drawings):
            show = progress >= (0.22 if i < 2 else 0.46)
            ax.set_visible(show)
            label.set_visible(show)

    return update


def scene_conic(fig):
    header(
        fig,
        r"$d=1$  •  A conic gives a square obstruction",
        "Normalized pair sums on a hypothetical constant-inertia curve meet a simple-zero parity barrier",
    )
    total, sum_squares = 21.0, 171.5
    radius = np.sqrt(sum_squares - total**2 / 3)
    angle = np.linspace(0, 2 * np.pi, 1001)
    x, y = radius * np.cos(angle), radius * np.sin(angle)
    basis = np.array([[0, 1, -1]]) / np.sqrt(2)
    vertical = np.array([[2, -1, -1]]) / np.sqrt(6)
    sums = total / 3 + x[:, None] * basis + y[:, None] * vertical
    cut = (4 - total / 3) / vertical[0, 0]
    cross_x = np.sqrt(radius**2 - cut**2)

    ax = setup_axes(fig, (0.100, 0.207, 0.447, 0.526), aspect="equal")
    ax.set(xlim=(-5.65, 5.8), ylim=(-5.6, 5.6), xticks=[-4, -2, 0, 2, 4], yticks=[-4, -2, 0, 2, 4])
    ax.set_xlabel(r"$(z_2-z_3)/\sqrt{2}$", fontsize=20, labelpad=8)
    ax.set_ylabel(r"$(2z_1-z_2-z_3)/\sqrt{6}$", fontsize=20, labelpad=8)
    ax.plot(x, y, lw=1.8, color="#64748B", label="Illustrative real conic")
    admissible = np.all(sums > 4, axis=1)
    ax.plot(np.where(admissible, x, np.nan), y, color=TEAL_GLOW, lw=7.0, alpha=0.22)
    ax.plot(np.where(admissible, x, np.nan), y, color=TEAL_GLOW, lw=3.6, label=r"All $z_j>4$")
    ax.axhline(cut, color=MAGENTA, lw=1.8, ls=(0, (3, 2)))
    ax.text(-5.3, cut - 0.65, r"$z_1=4$", fontsize=16, color=MAGENTA)
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.18), ncols=2, fontsize=12, frameon=False, labelcolor=TEXT)
    point, = ax.plot([], [], "o", color=GOLD, mec="#FFFFFF", mew=1.3, ms=10)

    ftext(fig, 0.574, 0.666, r"$\prod_{j=1}^3 z_j(z_j-4)$", 31, color=CYAN)
    ftext(fig, 0.574, 0.594, "Planar Gram determinant requires a square.", 17.5, TEXT)
    consequence = ftext(fig, 0.574, 0.472, "A simple zero has odd valuation.", 18, CORAL, weight="bold")
    triangle = neon_graph(fig, (0.575, 0.222, 0.124, 0.204), ((0, 1), (0, 2), (1, 2)))
    conclusion = ftext(fig, 0.710, 0.334, "Forces a finite\nnontrue triangle", 19, TEXT, weight="bold", linespacing=1.35, va="center")
    detail = ftext(fig, 0.710, 0.241, "Eliminated in characteristic zero", 13, MUTED)
    footer(fig, r"All remaining unequal-mass $d=1$ strata are closed by exact Singular & FLINT/Arb certificates.")

    def update(progress):
        show_crossing = progress >= 0.29
        point.set_data([cross_x], [cut])
        point.set_visible(show_crossing)
        consequence.set_visible(show_crossing)
        end = progress >= 0.57
        for artist in (triangle, conclusion, detail):
            artist.set_visible(end)

    return update


def scene_closing(fig, example):
    ftext(fig, 0.067, 0.862, "PLANAR FOUR-BODY RIGIDITY THEOREM", 14, CYAN, weight="bold")
    ftext(fig, 0.064, 0.748, "Constant inertia forces\nrelative equilibrium", 43, TEXT, weight="bold", linespacing=1.26, va="top")
    ftext(fig, 0.067, 0.460, "Eliminated positive algebraic dimensions:", 17, MUTED)
    ftext(fig, 0.067, 0.370, r"$d=3$", 23, CORAL, weight="bold")
    ftext(fig, 0.067, 0.310, r"$d=2$", 23, TEAL_GLOW, weight="bold")
    ftext(fig, 0.067, 0.250, r"$d=1$", 23, CYAN, weight="bold")
    ftext(fig, 0.147, 0.370, "Rectangle & adjacent collision collar", 18, TEXT)
    ftext(fig, 0.147, 0.310, "Tangential divisor & Hodge mass lock", 18, TEXT)
    ftext(fig, 0.147, 0.250, "Conic parity, pole sign & Arb mass ties", 18, TEXT)
    footer(fig, "The Impossible Dance  •  Ayan Mitra & Phuong M. Cao  •  NCSA, University of Illinois Urbana-Champaign")
    ax, upd_pot = potential_field_axes(fig, (0.618, 0.220, 0.320, 0.56), 0.72, show_scale=False, grid_res=96)
    draw = glowing_bodies(ax, example["positions"], size=185)

    def update(progress):
        pos = rotate(example["positions"], -1.15 * progress)
        upd_pot(pos)
        draw(pos)

    return update


def build_scenes(fig, example):
    return (
        ("theorem", 5, lambda: scene_opening(fig, example), 0.25),
        ("motion", 18, lambda: scene_motion(fig, example), 0.94),
        ("short_time", 9, lambda: scene_jets(fig, example), 0.90),
        ("potential_level", 12, lambda: scene_potential_level(fig), 0.90),
        ("divisor", 12, lambda: scene_divisor(fig), 0.90),
        ("conic", 12, lambda: scene_conic(fig), 0.90),
        ("conclusion", 6, lambda: scene_closing(fig, example), 0.55),
    )


def render_scifi_movie(out_dir: Path, fps: int, dpi: int, ffmpeg: str) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    example = integrate_control()
    with plt.rc_context({**SCIFI_STYLE, "animation.ffmpeg_path": ffmpeg}):
        fig = plt.figure(figsize=(16, 9), dpi=dpi)
        timeline = build_scenes(fig, example)

        # Save high-res poster frame from the glowing dual-motion scene
        fig.clear()
        timeline[1][2]()(timeline[1][3])
        fig.savefig(out_dir / "saari_scifi_proof_poster.png", dpi=dpi, facecolor=SPACE)

        writer = FFMpegWriter(
            fps=fps,
            codec="libx264",
            bitrate=-1,
            extra_args=[
                "-vf",
                "pad=ceil(iw/2)*2:ceil(ih/2)*2",
                "-pix_fmt",
                "yuv420p",
                "-crf",
                "19",
                "-preset",
                "veryfast",
                "-threads",
                "4",
                "-movflags",
                "+faststart",
            ],
            metadata={"title": "The Impossible Dance — Sci-Fi Pure-Math Proof Animation"},
        )
        mp4_path = out_dir / "saari_scifi_proof.mp4"
        webm_path = out_dir / "saari_scifi_proof.webm"
        with TemporaryDirectory(prefix=".scifi-render-", dir=out_dir) as temp:
            draft_mp4 = Path(temp) / mp4_path.name
            with writer.saving(fig, draft_mp4, dpi):
                for name, duration, setup, _ in timeline:
                    fig.clear()
                    update = setup()
                    print(f"[sci-fi] Rendering {name} ({duration} s)", flush=True)
                    for progress in np.linspace(0.0, 1.0, duration * fps):
                        update(progress)
                        writer.grab_frame()
            draft_webm = Path(temp) / webm_path.name
            subprocess.run(
                [
                    ffmpeg,
                    "-y",
                    "-nostdin",
                    "-hide_banner",
                    "-loglevel",
                    "error",
                    "-i",
                    str(draft_mp4),
                    "-an",
                    "-c:v",
                    "libvpx-vp9",
                    "-crf",
                    "30",
                    "-b:v",
                    "0",
                    "-row-mt",
                    "1",
                    "-cpu-used",
                    "5",
                    "-threads",
                    "8",
                    str(draft_webm),
                ],
                check=True,
            )
            draft_mp4.replace(mp4_path)
            draft_webm.replace(webm_path)
        plt.close(fig)
    print(f"Wrote {mp4_path.name}, {webm_path.name}, and saari_scifi_proof_poster.png to {out_dir}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=ROOT / "press-kit" / "animations")
    parser.add_argument("--fps", type=int, default=20)
    parser.add_argument("--dpi", type=int, default=120)
    parser.add_argument("--ffmpeg", default=None)
    args = parser.parse_args()
    render_scifi_movie(args.output_dir, args.fps, args.dpi, resolve_ffmpeg(args.ffmpeg))


if __name__ == "__main__":
    main()

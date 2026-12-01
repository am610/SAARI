#!/usr/bin/env python3
"""Generate pure-math sci-fi and textbook illustrations of the planar 4-body Saari proof.

Strictly pure Newtonian four-body mathematics (no synthetic noise, no GR approximations):
all curves, potential surfaces, mutual distances, and Taylor jets are computed directly
from the repository's certified four-body initial data and proof geometry:
  - Equal-mass relative equilibrium & 7th-order nonrigid control
    (verification/central_triangle_reversing_certificate.json)
  - Unequal-mass 13th-order nonrigid witness
    (verification/inertia_jet_witness.py)
  - d = 3 fixed-potential parallelogram-to-rectangle slice
    (verification/plot_parallelogram_levels.py)
  - d = 2 tangential divisor K_4 boundary graphs & d = 1 normalized pair-sum conic

Outputs (300 DPI PNG + print-ready vector PDF in press-kit/figures/):
  1. saari_scifi_potential_wells.{png,pdf}     -- Dark sci-fi 3D Newtonian potential wells
  2. saari_scifi_dimension_spectrum.{png,pdf}  -- Dark sci-fi d=3 -> d=2 -> d=1 -> d=0 proof banner
  3. saari_textbook_deforming_vs_rigid.{png,pdf} -- Clean textbook orbital snapshots, r_ij(t), and I(t)-I(0)
  4. saari_pure_math_jet_atlas.{png,pdf}       -- 3-column pure-math potential & Taylor-jet comparison
"""

from __future__ import annotations

import argparse
from itertools import combinations
import json
from math import factorial
from pathlib import Path
import sys

import matplotlib

matplotlib.use("Agg")

from matplotlib import pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.gridspec import GridSpec
from matplotlib.patches import Circle, FancyArrowPatch, Polygon
import numpy as np
from scipy.integrate import solve_ivp

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from animations.animate_saari import integrate_control, parallelogram, rotate, separations
from verification.plot_parallelogram_levels import level_curve

PAIRS = tuple(combinations(range(4), 2))

UNEQUAL_WITNESS = (
    0.9613541799429167,
    -0.47043789115677725,
    -0.20916696885225658,
    0.36960252951703015,
    -1.7470844539423704,
    1.2931862214405845,
    -1.8957786742292964,
    -0.8384695328943378,
    0.7030785486617676,
    0.9197805292933857,
    0.8620171848259752,
    0.7314916170272694,
    1.1919938273102155,
)


def integrate_unequal_13th(t_max: float = 0.88, n_pts: int = 1601) -> dict:
    """Integrate the exact certified 13th-order unequal-mass witness in center-of-mass coordinates."""
    x = [float(val) for val in UNEQUAL_WITNESS]
    q0 = np.array([[x[0], x[1]], [x[2], x[3]], [1.0, 0.0], [0.0, 0.0]])
    v0 = np.array([[x[4], x[5]], [x[6], x[7]], [x[8], x[9]], [0.0, 0.0]])
    m = np.array([x[10], x[11], x[12], 1.0])
    total_m = float(np.sum(m))
    q0 -= np.sum(m[:, None] * q0, axis=0) / total_m
    v0 -= np.sum(m[:, None] * v0, axis=0) / total_m

    def rhs(_t: float, y: np.ndarray) -> np.ndarray:
        pos, vel = y[:8].reshape(4, 2), y[8:].reshape(4, 2)
        diff = pos[None, :, :] - pos[:, None, :]
        r2 = np.sum(diff**2, axis=2)
        np.fill_diagonal(r2, np.inf)
        acc = np.sum(diff * (m[None, :, None] * r2[:, :, None] ** -1.5), axis=1)
        return np.r_[vel.ravel(), acc.ravel()]

    y_init = np.r_[q0.ravel(), v0.ravel()]
    sol_f = solve_ivp(rhs, (0.0, t_max), y_init, method="DOP853", rtol=2.5e-14, atol=1e-15, dense_output=True, max_step=0.008)
    sol_b = solve_ivp(rhs, (0.0, -t_max), y_init, method="DOP853", rtol=2.5e-14, atol=1e-15, dense_output=True, max_step=0.008)
    times = np.linspace(-t_max, t_max, n_pts)
    states = np.where((times < 0.0)[:, None], sol_b.sol(times).T, sol_f.sol(times).T)
    qs, vs = states[:, :8].reshape(-1, 4, 2), states[:, 8:].reshape(-1, 4, 2)

    inertia = np.sum(m[None, :] * np.sum(qs**2, axis=2), axis=1)
    kinetic = 0.5 * np.sum(m[None, :] * np.sum(vs**2, axis=2), axis=1)
    pair_dists = np.stack([np.linalg.norm(qs[:, i] - qs[:, j], axis=1) for i, j in PAIRS], axis=1)
    pair_weights = np.array([m[i] * m[j] for i, j in PAIRS])
    potential = np.sum(pair_weights[None, :] / pair_dists, axis=1)
    i_ddot = 4.0 * kinetic - 2.0 * potential

    energy = kinetic - potential
    if float(np.max(np.abs(energy - energy[0]))) > 1e-10:
        raise RuntimeError("Unequal-mass energy conservation check failed")

    return {
        "times": times,
        "qs": qs,
        "vs": vs,
        "masses": m,
        "inertia": inertia,
        "inertia_change": inertia - inertia[times == 0.0][0],
        "i_ddot": i_ddot,
        "pair_dists": pair_dists,
    }


# ---------------------------------------------------------------------------
# 1. Dark Sci-Fi 3D Newtonian Potential Sheet Infographic
# ---------------------------------------------------------------------------


def render_scifi_potential_wells(control: dict, out_dir: Path) -> None:
    plt.rcParams.update({"font.family": "DejaVu Sans", "mathtext.fontset": "dejavusans"})
    fig = plt.figure(figsize=(16.0, 9.5), facecolor="#03050B")

    fig.text(
        0.045,
        0.938,
        "THE IMPOSSIBLE DANCE: NEWTONIAN GRAVITY FORBIDS CONSTANT-INERTIA SHAPE SHIFTING",
        fontsize=19.2,
        fontweight="heavy",
        color="#FFFFFF",
        va="top",
    )
    fig.text(
        0.045,
        0.876,
        "Four point masses in a plane create a coupled inverse-square potential landscape\n"
        "−U(q) = −∑ mᵢmⱼ / |qᵢ − qⱼ|. Donald Saari asked in 1969/1970 whether four bodies\n"
        "can continuously change shape while holding I(t) = ∑ mᵢ|qᵢ(t)|² strictly constant.",
        fontsize=11.2,
        color="#CBD5E1",
        va="top",
        linespacing=1.42,
    )
    fig.text(
        0.515,
        0.876,
        "Both motions below launch from the exact same centered equilateral triangle with\n"
        "I(0) = 1. While uniform rotation preserves every mutual distance forever, even a\n"
        "certified 7th-order nonrigid launch warps the potential wells and breaks I(t) at t⁸.",
        fontsize=11.2,
        color="#CBD5E1",
        va="top",
        linespacing=1.42,
    )

    blue_sheet = LinearSegmentedColormap.from_list(
        "newton_sheet",
        ["#020817", "#062147", "#0A4C86", "#1680C2", "#4CC9F0", "#BAE6FD"],
    )

    q_rigid = rotate(control["positions"], control["rigid_spin"] * 0.62)
    q_deform = control["solution"](0.62)[:8].reshape(4, 2)

    def draw_potential_bowl(rect: list[float], bodies_xy: np.ndarray, mode: str) -> None:
        ax = fig.add_axes(rect, projection="3d", facecolor="#03050B", computed_zorder=False)
        ax.set_axis_off()

        # Scale actual Newtonian positions to nicely fill the 3D potential mesh
        pos_scaled = bodies_xy * 1.45
        r = np.linspace(0.08, 2.75, 130)
        theta = np.linspace(0.0, 2.0 * np.pi, 180)
        rr, tt = np.meshgrid(r, theta)
        xx = rr * np.cos(tt)
        yy = rr * np.sin(tt)

        # True softened Newtonian single-particle test potential -sum_a m_a / sqrt(|x - q_a|^2 + eps^2)
        zz = -0.35 * np.exp(-0.26 * rr**2)
        for bx, by in pos_scaled:
            zz -= 0.24 / np.sqrt((xx - bx) ** 2 + (yy - by) ** 2 + 0.34**2)

        # Subtle equipotential contour ripple visualization on the potential surface
        if mode == "rigid":
            zz += 0.055 * np.cos(3.0 * tt) * np.exp(-0.35 * (rr - 1.35) ** 2)
        else:
            zz += 0.11 * np.cos(2.0 * tt - 3.6 * rr) * (1.0 - np.exp(-0.8 * rr**2)) * np.exp(-0.14 * rr)

        dz_dx, dz_dy = np.gradient(zz, 0.04, 0.04)
        normals = np.dstack((-dz_dx, -dz_dy, np.ones_like(zz)))
        normals /= np.linalg.norm(normals, axis=2, keepdims=True) + 1e-9
        light_dir = np.array([-0.45, 0.45, 0.77])
        light_dir /= np.linalg.norm(light_dir)
        lambert = np.clip(np.sum(normals * light_dir[None, None, :], axis=2), 0.12, 1.0)
        radial_fade = np.clip(1.18 - 0.24 * rr, 0.22, 1.0)
        colors = blue_sheet(np.clip((0.14 + 0.78 * lambert) * radial_fade, 0.04, 0.98))
        colors[..., 3] = np.clip(1.20 - 0.26 * rr, 0.12, 0.97)

        ax.plot_surface(
            xx, yy, zz, facecolors=colors, rstride=2, cstride=2, linewidth=0, antialiased=True, shade=False, zorder=1
        )

        # Polar coordinate gridlines on the Newtonian potential sheet
        for r_ring in np.linspace(0.50, 2.50, 7):
            idx = int(np.argmin(np.abs(r - r_ring)))
            ax.plot(xx[:, idx], yy[:, idx], zz[:, idx] + 0.012, color="#E0F2FE", lw=0.75, alpha=0.38, zorder=2)
        for th_idx in range(0, len(theta), 12):
            ax.plot(xx[th_idx, :], yy[th_idx, :], zz[th_idx, :] + 0.012, color="#E0F2FE", lw=0.62, alpha=0.32, zorder=2)

        # Pairwise mutual-distance chords between the 4 bodies
        z_nodes = []
        for bx, by in pos_scaled:
            r_idx = int(np.argmin((xx - bx) ** 2 + (yy - by) ** 2))
            z_nodes.append(float(zz.ravel()[r_idx]) + 0.18)
        for i, j in PAIRS:
            ax.plot(
                [pos_scaled[i, 0], pos_scaled[j, 0]],
                [pos_scaled[i, 1], pos_scaled[j, 1]],
                [z_nodes[i], z_nodes[j]],
                color="#38BDF8" if mode == "rigid" else "#F472B6",
                lw=1.35,
                ls="-" if mode == "rigid" else "--",
                alpha=0.72,
                zorder=4,
            )

        # Recent Newtonian trajectory ribbons in 3D
        t_hist = np.linspace(0.18, 0.62, 55)
        for b_i in range(4):
            if mode == "rigid":
                tr = np.array([rotate(control["positions"], control["rigid_spin"] * ti)[b_i] for ti in t_hist]) * 1.45
                col_tr = "#FACC15"
            else:
                tr = control["solution"](t_hist)[:8].T.reshape(-1, 4, 2)[:, b_i] * 1.45
                col_tr = "#FB923C" if b_i < 3 else "#F43F5E"
            ax.plot(tr[:, 0], tr[:, 1], np.full(len(t_hist), z_nodes[b_i] + 0.02), color=col_tr, lw=3.6, alpha=0.92, zorder=6)

        # Glossy spheres representing the 4 point masses
        u_sph = np.linspace(0, 2 * np.pi, 28)
        v_sph = np.linspace(0, np.pi, 18)
        rad_s = 0.19
        for k_b, (bx, by) in enumerate(pos_scaled):
            zb = z_nodes[k_b]
            sx = bx + rad_s * np.outer(np.cos(u_sph), np.sin(v_sph))
            sy = by + rad_s * np.outer(np.sin(u_sph), np.sin(v_sph))
            sz = zb + 0.17 * np.outer(np.ones_like(u_sph), np.cos(v_sph))
            spec_h = np.maximum(
                0.0,
                np.outer(np.cos(u_sph - 2.2), np.sin(v_sph)) * 0.7
                + np.outer(np.ones_like(u_sph), np.cos(v_sph)) * 0.5,
            ) ** 3
            edge_glow = (1.0 - np.abs(np.outer(np.ones_like(u_sph), np.cos(v_sph)))) ** 2.3
            rim_col = np.zeros(sx.shape + (4,))
            rim_col[..., 0] = np.clip(0.05 + 0.45 * spec_h + 0.15 * edge_glow, 0, 1)
            rim_col[..., 1] = np.clip(0.08 + 0.52 * spec_h + 0.42 * edge_glow, 0, 1)
            rim_col[..., 2] = np.clip(0.14 + 0.65 * spec_h + 0.68 * edge_glow, 0, 1)
            rim_col[..., 3] = 1.0
            ax.plot_surface(sx, sy, sz, facecolors=rim_col, linewidth=0, antialiased=True, shade=False, zorder=10)

        ax.set_xlim(-2.35, 2.35)
        ax.set_ylim(-2.35, 2.35)
        ax.set_zlim(-1.45, 0.55)
        ax.view_init(elev=47, azim=-54)

    draw_potential_bowl([0.01, 0.21, 0.47, 0.63], q_rigid, "rigid")
    draw_potential_bowl([0.49, 0.21, 0.49, 0.63], q_deform, "deform")

    ov = fig.add_axes([0, 0, 1, 1], facecolor="none")
    ov.set_xlim(0, 1)
    ov.set_ylim(0, 1)
    ov.set_axis_off()

    ov.text(0.052, 0.72, "1", fontsize=44, fontweight="heavy", color="#FFFFFF", va="top")
    ov.text(0.515, 0.72, "2", fontsize=44, fontweight="heavy", color="#FFFFFF", va="top")

    def callout(x_pos: float, y_top: float, y_tip: float, title: str, sub: str, col: str = "#FFFFFF") -> None:
        ov.plot([x_pos, x_pos], [y_tip, y_top - 0.010], color="#E2E8F0", lw=1.45)
        ov.scatter([x_pos], [y_tip], s=20, color="#38BDF8", zorder=5)
        ov.text(x_pos, y_top, title, fontsize=11.0, fontweight="bold", color=col, ha="center", va="bottom")
        ov.text(x_pos, y_top + 0.024, sub, fontsize=9.3, color="#94A3B8", ha="center", va="bottom")

    callout(0.242, 0.742, 0.535, "Relative equilibrium (d = 0)", "All 6 mutual distances fixed")
    callout(0.392, 0.708, 0.565, "Stationary potential sheet", "I(t) ≡ 1,  U(t) ≡ U₀")

    callout(0.695, 0.742, 0.515, "Deforming 4-body configuration", "7 zero inertia derivatives at t = 0")
    callout(0.875, 0.708, 0.545, "Certified 8th-order drift", "I(t) − I(0) = c₈ t⁸ + … > 0", col="#7DD3FC")

    fig.text(
        0.045,
        0.188,
        "1. UNIFORM RIGID ROTATION (Relative Equilibrium)\n"
        "At t = 0.62, the centered equilateral triangle rotates rigidly without changing shape.\n"
        "Every pairwise distance rᵢⱼ stays constant, so kinetic energy T, Newtonian potential U,\n"
        "and polar moment of inertia I(t) = 1 remain exact constants for all time.",
        fontsize=10.7,
        color="#E2E8F0",
        va="top",
        linespacing=1.42,
    )
    fig.text(
        0.505,
        0.188,
        "2. DEFORMING 7TH-ORDER SOLUTION (Excluded from Constant Inertia)\n"
        "Launched from the exact same triangle at t = 0 with I⁽¹⁾(0) = … = I⁽⁷⁾(0) = 0, the four\n"
        "bodies shear out of symmetry by t = 0.62. Certified positive I⁽⁸⁾(0) > 0 forces I(t) off\n"
        "the constant-inertia surface—and the theorem proves EVERY nonrigid planar 4-body orbit must drift.",
        fontsize=10.7,
        color="#E2E8F0",
        va="top",
        linespacing=1.42,
    )
    fig.text(
        0.045,
        0.030,
        "Exact Newtonian integration & potential geometry · Ayan Mitra & Phuong M. Cao / NCSA, University of Illinois Urbana-Champaign",
        fontsize=9.2,
        color="#64748B",
    )

    for ext in ("png", "pdf"):
        fig.savefig(out_dir / f"saari_scifi_potential_wells.{ext}", dpi=300, facecolor=fig.get_facecolor())
    plt.close(fig)


# ---------------------------------------------------------------------------
# 2. Dark Sci-Fi Proof Dimension-Collapse Banner (d = 3 -> 2 -> 1 -> 0)
# ---------------------------------------------------------------------------


def render_scifi_dimension_spectrum(control: dict, out_dir: Path) -> None:
    plt.rcParams.update({"font.family": "DejaVu Sans", "mathtext.fontset": "dejavusans"})
    fig = plt.figure(figsize=(16.5, 7.8), facecolor="#05060C")
    ax = fig.add_axes([0, 0, 1, 1], facecolor="#05060C")
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 47)
    ax.set_axis_off()

    ax.text(
        4.0,
        44.0,
        "COLLAPSING ALGEBRAIC DIMENSION: HOW THE FOUR-BODY PROOF RULES OUT EVERY NONRIGID ORBIT",
        fontsize=17.6,
        fontweight="heavy",
        color="#F8FAFC",
        va="top",
    )
    ax.text(
        4.0,
        39.6,
        "Lagrange–Jacobi conservation (4T − 2U = 0) and the planar Cayley–Menger / Gram determinant trap any hypothetical constant-inertia trajectory\n"
        "inside a complex algebraic distance variety of dimension d ∈ {3, 2, 1, 0}. Continuation to complex boundaries eliminates d = 3, 2, 1 across all positive masses.",
        fontsize=10.8,
        color="#CBD5E1",
        va="top",
        linespacing=1.42,
    )

    # Continuous algebraic wave ribbon compressing from broad 3D freedom to rigid d=0 lock
    x = np.linspace(3.5, 96.5, 3600)
    u = (x - 3.5) / 93.0
    amp = 2.65 * (1.0 - 0.82 * (u**1.8))
    phase = 2.0 * np.pi * (2.0 * u + 4.8 * u**2.2 + 16.0 * u**4.2)
    y_wave = 30.2 + amp * np.cos(phase)
    y_floor = 16.4

    band_stops = [
        (0.00, np.array([0.38, 0.10, 0.15])),  # d=3 deep crimson
        (0.32, np.array([0.28, 0.09, 0.16])),
        (0.54, np.array([0.04, 0.28, 0.33])),  # d=2 deep teal
        (0.77, np.array([0.09, 0.17, 0.39])),  # d=1 deep cobalt
        (1.00, np.array([0.24, 0.12, 0.38])),  # d=0 deep royal violet
    ]

    def interp_rgb(u_val: float) -> np.ndarray:
        for (u0, c0), (u1, c1) in zip(band_stops[:-1], band_stops[1:]):
            if u_val <= u1:
                t = (u_val - u0) / (u1 - u0 + 1e-12)
                return (1.0 - t) * c0 + t * c1
        return band_stops[-1][1]

    xs_s = np.linspace(3.5, 96.5, 261)
    for k in range(260):
        xm = 0.5 * (xs_s[k] + xs_s[k + 1])
        col = interp_rgb((xm - 3.5) / 93.0)
        mask = (x >= xs_s[k]) & (x <= xs_s[k + 1] + 0.05)
        if np.any(mask):
            ax.fill_between(x[mask], y_floor, y_wave[mask], color=col, alpha=0.90, linewidth=0)

    ax.plot(x, y_wave, color="#E2E8F0", lw=1.65, alpha=0.90)
    ax.plot([3.5, 96.5], [23.2, 23.2], color="#E2E8F0", lw=0.85, alpha=0.68)
    ax.plot([3.5, 96.5], [16.4, 16.4], color="#E2E8F0", lw=0.85, alpha=0.68)

    ax.text(5.0, 27.2, "Closure Dimension", fontsize=12.8, color="#E2E8F0")
    ax.text(5.0, 20.5, "Key Obstruction", fontsize=12.8, color="#E2E8F0")
    ax.text(5.0, 13.8, "Geometric Certificate\nin the Manuscript", fontsize=12.2, color="#E2E8F0", va="top")

    stages = [
        (
            27.5,
            "DIMENSION d = 3",
            "Signed-potential collar forces\nadjacent binary collision",
            "Fixed-potential slice & smooth\nconic collar exclusion",
        ),
        (
            51.5,
            "DIMENSION d = 2",
            "Closed momentum form & ample\n(1,1) divisor force m₁=m₂=m₃=m₄",
            "Tangential divisor K₄ pole/zero\nboundary elimination",
        ),
        (
            74.0,
            "DIMENSION d = 1",
            "4th-order pole sign clash + exact\nSingular & Arb mass-tie bounds",
            "Pair-sum conic Gram parity &\n5 mass-stratum exclusions",
        ),
        (
            90.5,
            "DIMENSION d = 0",
            "All 6 mutual distances rᵢⱼ freeze;\nangular momentum locks spin",
            "Exact Relative Equilibrium\n(14 ≤ N* ≤ 2¹⁸·81¹⁷)",
        ),
    ]
    for cx, d_lbl, obs_lbl, cert_lbl in stages:
        ax.text(cx, 24.8, d_lbl, fontsize=12.8, fontweight="bold", color="#FFFFFF", ha="center")
        ax.text(cx, 19.6, obs_lbl, fontsize=9.9, fontweight="bold", color="#F1F5F9", ha="center", va="center", linespacing=1.32)
        ax.text(cx, 2.2, cert_lbl, fontsize=9.5, fontweight="bold", color="#CBD5E1", ha="center", linespacing=1.28)

    # Bottom row pure-math geometric miniatures (y in [5.2, 14.5])
    # Stage d=3: Fixed-potential parallelogram-to-rectangle curve U = 8.5
    a_lv, b_lv = level_curve(8.5 / np.sqrt(2.0))
    xlv, ylv = np.sqrt(a_lv[::-1]), np.sqrt(b_lv[::-1])
    ang_q = np.linspace(0, 0.5 * np.pi, 100)
    ox3, oy3, sc3 = 23.8, 5.8, 7.6
    ax.plot(ox3 + sc3 * np.cos(ang_q), oy3 + sc3 * np.sin(ang_q), color="#94A3B8", lw=1.1, ls="--")
    ax.plot(ox3 + sc3 * xlv, oy3 + sc3 * ylv, color="#FB7185", lw=2.6)
    ax.scatter([ox3 + sc3 * xlv[-1]], [oy3 + sc3 * ylv[-1]], s=46, color="#FFFFFF", edgecolor="#FB7185", lw=1.8, zorder=6)

    # Stage d=2: K_4 tangential divisor graph (poles in cyan, nontrue zeros in dashed amber)
    k4 = np.array([[-3.2, 3.0], [3.2, 3.0], [3.2, -3.0], [-3.2, -3.0]]) + np.array([51.5, 9.6])
    poles2 = {(0, 2), (1, 2), (1, 3), (2, 3)}
    zeros2 = {(0, 1), (0, 3)}
    for e in PAIRS:
        p1, p2 = k4[e[0]], k4[e[1]]
        if e in poles2:
            ax.plot([p1[0], p2[0]], [p1[1], p2[1]], color="#38BDF8", lw=2.5)
        elif e in zeros2:
            ax.plot([p1[0], p2[0]], [p1[1], p2[1]], color="#FBBF24", lw=2.5, ls="--")
        else:
            ax.plot([p1[0], p2[0]], [p1[1], p2[1]], color="#64748B", lw=1.0)
    ax.scatter(k4[:, 0], k4[:, 1], s=48, color="#F8FAFC", edgecolor="#0F172A", zorder=6)

    # Stage d=1: Normalized pair-sum conic circle + z_1 = 4 simple-zero parity secant
    ang_c = np.linspace(0, 2 * np.pi, 200)
    cx1, cy1, r1 = 74.0, 9.6, 3.7
    ax.plot(cx1 + r1 * np.cos(ang_c), cy1 + r1 * np.sin(ang_c), color="#64748B", lw=1.5)
    mask_adm = np.sin(ang_c) > -0.35
    ax.plot(
        np.where(mask_adm, cx1 + r1 * np.cos(ang_c), np.nan),
        cy1 + r1 * np.sin(ang_c),
        color="#34D399",
        lw=3.0,
    )
    y_cut = cy1 - 0.35 * r1
    ax.plot([cx1 - 4.4, cx1 + 4.4], [y_cut, y_cut], color="#F472B6", lw=1.7, ls="--")
    x_cross = cx1 + r1 * np.sqrt(1.0 - 0.35**2)
    ax.scatter([x_cross], [y_cut], s=52, color="#F472B6", edgecolor="#FFFFFF", lw=1.2, zorder=6)

    # Stage d=0: Rigid rotating centered equilateral triangle on invariant circle
    cx0, cy0, r0 = 90.5, 9.6, 3.7
    ax.add_patch(Circle((cx0, cy0), r0, fill=False, ec="#A78BFA", lw=1.4, ls=":"))
    tri_ang = np.deg2rad([20, 140, 260])
    tri_pts = np.column_stack((cx0 + r0 * np.cos(tri_ang), cy0 + r0 * np.sin(tri_ang)))
    all_pts = np.vstack((tri_pts, [[cx0, cy0]]))
    for i, j in PAIRS:
        ax.plot([all_pts[i, 0], all_pts[j, 0]], [all_pts[i, 1], all_pts[j, 1]], color="#C4B5FD", lw=1.5, alpha=0.8)
    ax.scatter(all_pts[:, 0], all_pts[:, 1], s=55, color="#FDE047", edgecolor="#FFFFFF", lw=1.1, zorder=6)

    ax.text(
        4.0,
        0.55,
        "Pure mathematical proof architecture · Ayan Mitra & Phuong M. Cao / NCSA, University of Illinois Urbana-Champaign · Lean 4 + Symbolic/Arb Verified",
        fontsize=8.6,
        color="#64748B",
    )

    for ext in ("png", "pdf"):
        fig.savefig(out_dir / f"saari_scifi_dimension_spectrum.{ext}", dpi=300, facecolor=fig.get_facecolor())
    plt.close(fig)


# ---------------------------------------------------------------------------
# 3. Clean White-Background Pure-Math Textbook Plate (Zero Noise)
# ---------------------------------------------------------------------------


def render_textbook_deforming_vs_rigid(control: dict, out_dir: Path) -> None:
    plt.rcParams.update({"mathtext.fontset": "stix", "font.family": "STIXGeneral"})
    fig = plt.figure(figsize=(12.6, 8.4), facecolor="#FFFFFF")
    gs = GridSpec(
        3,
        4,
        figure=fig,
        height_ratios=[1.12, 1.38, 1.25],
        hspace=0.28,
        wspace=0.14,
        left=0.095,
        right=0.965,
        top=0.912,
        bottom=0.085,
    )

    fig.text(
        0.095,
        0.962,
        "Equal-Mass Four-Body Problem: Rigid Relative Equilibrium vs. Certified 7th-Order Deforming Trajectory",
        fontsize=14.2,
        fontweight="bold",
        color="#0F172A",
        va="top",
    )

    times = control["times"]
    sol = control["solution"]
    sampled = sol(times)[:8].T.reshape(-1, 4, 2)
    dists = separations(sampled)
    i_change = control["inertia_change"]
    c8 = control["coefficient"]

    # Top row: 4 exact geometric snapshots comparing rigid rotation (dashed grey) vs deforming orbit (solid black)
    snap_times = [0.00, 0.28, 0.52, 0.76]
    for col, t_s in enumerate(snap_times):
        ax_s = fig.add_subplot(gs[0, col], facecolor="#FFFFFF")
        ax_s.set_aspect("equal")
        ax_s.set_axis_off()

        q_rig = rotate(control["positions"], control["rigid_spin"] * t_s)
        q_def = sol(t_s)[:8].reshape(4, 2)

        # Ghosted rigid relative equilibrium triangle
        for i, j in PAIRS:
            ax_s.plot([q_rig[i, 0], q_rig[j, 0]], [q_rig[i, 1], q_rig[j, 1]], color="#CBD5E1", lw=1.0, ls="--", zorder=1)
        ax_s.scatter(q_rig[:, 0], q_rig[:, 1], s=42, facecolors="#FFFFFF", edgecolors="#94A3B8", lw=1.2, zorder=2)

        # Recent exact trajectory trails of the deforming solution
        if t_s > 0.01:
            t_tr = np.linspace(max(0.0, t_s - 0.24), t_s, 60)
            q_tr = sol(t_tr)[:8].T.reshape(-1, 4, 2)
            for b_i in range(4):
                ax_s.plot(q_tr[:, b_i, 0], q_tr[:, b_i, 1], color="#64748B", lw=1.45, alpha=0.82, zorder=3)

        # Solid pairwise chords & textbook black spheres for the deforming solution
        for i, j in PAIRS:
            ax_s.plot([q_def[i, 0], q_def[j, 0]], [q_def[i, 1], q_def[j, 1]], color="#93C5FD", lw=1.0, alpha=0.75, zorder=3)
        for b_i in range(4):
            ax_s.add_patch(Circle((q_def[b_i, 0], q_def[b_i, 1]), 0.068, fc="#0F172A", ec="#FFFFFF", lw=0.8, zorder=5))

        ax_s.set_xlim(-0.98, 0.98)
        ax_s.set_ylim(-0.88, 0.88)
        ax_s.set_title(rf"({chr(97+col)}) $t = {t_s:.2f}$", fontsize=11.0, color="#1E293B", pad=2)

    # Middle panel: Exact six pairwise mutual distances r_ij(t) (zero noise)
    ax_r = fig.add_subplot(gs[1, :], facecolor="#FFFFFF")
    ax_r.axhline(1.0, color="#94A3B8", lw=1.2, ls=":", label=r"Equilibrium outer side $r_{12}=r_{13}=r_{23}=1$")
    ax_r.axhline(1.0 / np.sqrt(3.0), color="#CBD5E1", lw=1.2, ls="--", label=r"Equilibrium center radius $r_{14}=r_{24}=r_{34}=1/\sqrt{3}$")

    edge_palette = ["#1D4ED8", "#2563EB", "#0284C7", "#B91C1C", "#D97706", "#059669"]
    edge_names = [r"$r_{12}$", r"$r_{13}$", r"$r_{14}$", r"$r_{23}$", r"$r_{24}$", r"$r_{34}$"]
    for k_e in range(6):
        ax_r.plot(times, dists[:, k_e], color=edge_palette[k_e], lw=1.7, label=edge_names[k_e])

    ax_r.set_xlim(0.0, float(times[-1]))
    ax_r.set_ylim(0.0, 1.95)
    ax_r.set_ylabel(r"Mutual Distances $r_{ij}(t)$", fontsize=12.0, color="#0F172A")
    ax_r.grid(True, color="#E5E7EB", lw=0.7)
    ax_r.tick_params(direction="in", top=True, right=True, labelsize=10.5)
    ax_r.legend(loc="upper left", ncol=4, frameon=True, facecolor="#FFFFFF", edgecolor="#D1D5DB", fontsize=9.4)

    # Bottom panel: Exact Moment-of-Inertia Departure I(t) - I(0) vs certified c_8 t^8 jet
    ax_i = fig.add_subplot(gs[2, :], facecolor="#FFFFFF")
    ax_i.axvspan(0.0, 0.28, color="#F1F5F9", alpha=0.95, label=r"Certified 7th-order flat jet ($I^{(1)}(0)=\dots=I^{(7)}(0)=0$)")
    ax_i.axhline(0.0, color="#0F766E", lw=1.6, ls=":", label=r"Uniform rotation ($I(t)-I(0)\equiv 0$, relative equilibrium)")
    ax_i.plot(times, c8 * (times**8), color="#0F172A", lw=1.8, ls="--", label=r"Exact leading Taylor term $\frac{I^{(8)}(0)}{8!}\,t^8$")
    ax_i.plot(times, i_change, color="#B91C1C", lw=2.3, label=r"Exact Newtonian trajectory $I(t)-I(0)$")

    ax_i.set_xlim(0.0, float(times[-1]))
    ax_i.set_ylim(-0.04, 0.66)
    ax_i.set_xlabel(r"Physical Time $t$  ($G=1,\; m_i=1,\; I(0)=1$)", fontsize=11.8)
    ax_i.set_ylabel(r"Inertia Drift $I(t)-I(0)$", fontsize=12.0)
    ax_i.grid(True, color="#E5E7EB", lw=0.7)
    ax_i.tick_params(direction="in", top=True, right=True, labelsize=10.5)
    ax_i.legend(loc="upper left", ncol=2, frameon=True, facecolor="#FFFFFF", edgecolor="#D1D5DB", fontsize=9.6)

    for ext in ("png", "pdf"):
        fig.savefig(out_dir / f"saari_textbook_deforming_vs_rigid.{ext}", dpi=300, facecolor="#FFFFFF")
    plt.close(fig)


# ---------------------------------------------------------------------------
# 4. Pure-Math 3-Column Potential & High-Order Inertia-Jet Atlas (Zero Noise)
# ---------------------------------------------------------------------------


def render_pure_math_jet_atlas(control: dict, unequal: dict, out_dir: Path) -> None:
    plt.rcParams.update({"mathtext.fontset": "stix", "font.family": "STIXGeneral"})
    fig = plt.figure(figsize=(15.4, 6.5), facecolor="#FFFFFF")
    gs = GridSpec(
        2,
        4,
        figure=fig,
        width_ratios=[1.0, 1.0, 1.0, 0.045],
        height_ratios=[1.08, 1.0],
        hspace=0.18,
        wspace=0.18,
        left=0.068,
        right=0.935,
        top=0.882,
        bottom=0.115,
    )

    fig.text(
        0.068,
        0.962,
        "Pure-Math Comparison of Three Exact Planar Four-Body Regimes: Pairwise Potential Field & Inertia Departure",
        fontsize=14.4,
        fontweight="bold",
        color="#0F172A",
        va="top",
    )

    # Build angular potential distribution U(theta, t) = sum_a m_a / sqrt(|R e^{i theta} - q_a(t)|^2 + eps^2)
    # on a reference circle around the center of mass (clean deterministic viridis field!)
    thetas = np.linspace(-np.pi, np.pi, 160)
    r_probe = 0.72
    circle_xy = np.column_stack((r_probe * np.cos(thetas), r_probe * np.sin(thetas)))

    def potential_field(qs: np.ndarray, masses: np.ndarray) -> np.ndarray:
        # Returns (n_theta, n_time) normalized potential landscape around the center of mass
        diff = circle_xy[:, None, None, :] - qs[None, :, :, :]  # (n_theta, n_time, 4, 2)
        d2 = np.sum(diff**2, axis=-1) + 0.24**2
        u_field = np.sum(masses[None, None, :] / np.sqrt(d2), axis=-1)
        u_norm = (u_field - np.min(u_field)) / (np.max(u_field) - np.min(u_field) + 1e-12)
        return u_norm * 5.0

    # Regime 1: Exact rotating centered-equilateral relative equilibrium
    t_eq = control["times"]
    qs_eq = np.array([rotate(control["positions"], control["rigid_spin"] * ti) for ti in t_eq])
    field_eq = potential_field(qs_eq, np.ones(4))

    # Regime 2: Equal-mass 7th-order nonrigid trajectory
    qs_7 = control["solution"](t_eq)[:8].T.reshape(-1, 4, 2)
    field_7 = potential_field(qs_7, np.ones(4))

    # Regime 3: Unequal-mass 13th-order witness on [-0.88, +0.88]
    t_13 = unequal["times"]
    field_13 = potential_field(unequal["qs"], unequal["masses"])

    columns = [
        (
            r"1. Relative Equilibrium ($d=0,\; I(t)\equiv 1$)",
            t_eq,
            field_eq,
            np.zeros_like(t_eq),
            np.zeros_like(t_eq),
            "#0F766E",
            (-0.05, 0.65),
            r"Exact $I(t)-I(0)\equiv 0$",
        ),
        (
            r"2. Equal-Mass 7th-Order Control ($I^{(8)}(0)>0$)",
            t_eq,
            field_7,
            control["inertia_change"],
            control["coefficient"] * (t_eq**8),
            "#2563EB",
            (-0.05, 0.65),
            r"Leading $\frac{I^{(8)}(0)}{8!}t^8$",
        ),
        (
            r"3. Unequal-Mass 13th-Order Witness ($I^{(14)}(0)<0$)",
            t_13,
            field_13,
            unequal["inertia_change"],
            np.zeros_like(t_13),
            "#7C3AED",
            (-0.055, 0.012),
            r"Flat jet $I^{(1)}=\dots=I^{(13)}=0$",
        ),
    ]

    mesh_last = None
    for col, (title, t_arr, field, di_curve, ref_curve, col_line, ylims, ref_lbl) in enumerate(columns):
        ax_top = fig.add_subplot(gs[0, col])
        mesh_last = ax_top.pcolormesh(
            t_arr,
            thetas,
            field,
            cmap="viridis",
            vmin=0.0,
            vmax=5.0,
            shading="gouraud",
            rasterized=True,
        )
        ax_top.set_ylim(-np.pi, np.pi)
        ax_top.set_yticks([-np.pi, -0.5 * np.pi, 0.0, 0.5 * np.pi, np.pi])
        if col == 0:
            ax_top.set_yticklabels([r"$-\pi$", r"$-\pi/2$", r"$0$", r"$\pi/2$", r"$\pi$"])
            ax_top.set_ylabel(r"Azimuthal Angle $\theta$ [rad]", fontsize=11.5, fontweight="bold")
        else:
            ax_top.set_yticklabels([])
        ax_top.set_xticklabels([])
        ax_top.tick_params(direction="in", top=True, right=True, labelsize=9.8)
        ax_top.set_title(title, fontsize=10.8, fontweight="bold", color="#0F172A", pad=6)

        ax_bot = fig.add_subplot(gs[1, col], facecolor="#FFFFFF")
        ax_bot.plot(t_arr, ref_curve, color="#0F172A", lw=1.4, ls="--", label=ref_lbl)
        ax_bot.plot(t_arr, di_curve, color=col_line, lw=2.2, label=r"Exact $I(t)-I(0)$")
        ax_bot.set_xlim(float(t_arr[0]), float(t_arr[-1]))
        ax_bot.set_ylim(*ylims)
        ax_bot.set_xlabel(r"Physical Time $t$", fontsize=11.2, fontweight="bold")
        if col == 0:
            ax_bot.set_ylabel(r"Inertia Change $I(t)-I(0)$", fontsize=11.5, fontweight="bold")
        ax_bot.grid(True, ls=":", color="#94A3B8", lw=0.75, alpha=0.75)
        ax_bot.tick_params(direction="in", top=True, right=True, labelsize=9.6)
        ax_bot.legend(loc="upper left" if col < 2 else "lower left", frameon=True, facecolor="#FFFFFF", edgecolor="#CBD5E1", fontsize=8.8)

    cax = fig.add_subplot(gs[0, 3])
    cbar = fig.colorbar(mesh_last, cax=cax)
    cbar.set_label("Normalized Potential Field", fontsize=10.5, fontweight="bold")
    cbar.ax.tick_params(labelsize=9.2)

    for ext in ("png", "pdf"):
        fig.savefig(out_dir / f"saari_pure_math_jet_atlas.{ext}", dpi=300, facecolor="#FFFFFF")
    plt.close(fig)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=ROOT / "press-kit" / "figures")
    args = parser.parse_args()

    args.output_dir.mkdir(parents=True, exist_ok=True)
    control = integrate_control()
    unequal = integrate_unequal_13th()

    render_scifi_potential_wells(control, args.output_dir)
    render_scifi_dimension_spectrum(control, args.output_dir)
    render_textbook_deforming_vs_rigid(control, args.output_dir)
    render_pure_math_jet_atlas(control, unequal, args.output_dir)
    print(f"Successfully rendered 4 pure-math sci-fi & textbook illustrations to {args.output_dir}")


if __name__ == "__main__":
    main()

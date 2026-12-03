"""Render a scientific animation of the equal-mass planar Saari proof.

Run from the repository root with python -m animations.animate_saari.
The inputs are the reversing-sector certificate and the shape potential
in verification/. The script integrates Newton's
equations, computes the geometric examples, and writes MP4 and WebM
videos, a poster, and numerical diagnostics to --output-dir.
--preview renders stills.

Requires NumPy, SciPy, Matplotlib, and ffmpeg with libx264 and libvpx-vp9.
The animated panels use smaller type than the paper figures to fit
the side-by-side views in a 16:9 frame.
"""

import argparse
from itertools import combinations
import json
from math import factorial
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import matplotlib

matplotlib.use("Agg")

from matplotlib.animation import FFMpegWriter
from matplotlib import pyplot as plt
from matplotlib.ticker import AutoMinorLocator, NullFormatter
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

from verification.plot_parallelogram_levels import level_curve


ROOT = Path(__file__).resolve().parents[1]
PAPER = "#F4F5F7"
WHITE = "#FFFFFF"
INK = "#13294B"          # Illinois Blue
MUTED = "#42464D"
GRID = "#D4D8DF"
BLUE = "#1D58A7"         # Industrial Blue
ORANGE = "#FF5F05"       # Illinois Orange
ALTGELD = "#C84113"      # Dark orange for legible labels on white
BODIES = (BLUE, ORANGE, INK, "#007E8E")
EDGES = tuple(combinations(range(4), 2))
LEFT, RIGHT = np.array(EDGES).T
TIME_MAX = 0.78
SIZE = (16, 9)
FIG_STYLE = {
    "font.family": "TeX Gyre Heros",
    "mathtext.fontset": "custom",
    "mathtext.rm": "TeX Gyre Heros",
    "mathtext.it": "TeX Gyre Heros:italic",
    "mathtext.bf": "TeX Gyre Heros:bold",
    "mathtext.bfit": "TeX Gyre Heros:bold:italic",
    "mathtext.sf": "TeX Gyre Heros",
    "mathtext.cal": "TeX Gyre Heros:italic",
    "mathtext.tt": "TeX Gyre Heros",
    "mathtext.fallback": "stixsans",
    "axes.labelcolor": INK,
    "text.color": INK,
    "xtick.color": MUTED,
    "ytick.color": MUTED,
    "axes.edgecolor": MUTED,
    "axes.facecolor": WHITE,
    "figure.facecolor": PAPER,
    "savefig.facecolor": PAPER,
}


def separations(positions):
    return np.linalg.norm(positions[..., LEFT, :] - positions[..., RIGHT, :], axis=-1)


def newton(_, state):
    positions, velocities = state.reshape(2, 4, 2)
    displacements = positions[None, :, :] - positions[:, None, :]
    squares = np.sum(displacements**2, axis=2)
    np.fill_diagonal(squares, np.inf)
    accelerations = np.sum(displacements * squares[..., None] ** -1.5, axis=1)
    return np.concatenate((velocities.ravel(), accelerations.ravel()))


def integrate_control():
    certificate_path = ROOT / "verification" / "central_triangle_reversing_certificate.json"
    controls = json.loads(certificate_path.read_text())["seventh_order_nonrigid_controls"]
    # The smaller r root gives a longer well-separated interval. Read the
    # exact quadratic, then evaluate its ingredients stably in double precision.
    h = np.sqrt(3)
    coefficients = [1, (891018 - 262424 * h) / 94237,
                    -20804065 * h / 282711 + 74288273 / 565422]
    ratio = float(min(np.roots(coefficients)))
    record = min(controls["numerical_illustrations_only"], key=lambda row: float(row["r"]))
    np.testing.assert_allclose(ratio, float(record["r"]), rtol=2e-14)
    kappa = 10 - 14 * h / 3
    lam = 1 + 1 / h
    mean = np.sqrt(lam / (ratio**2 + kappa**2 + 4))
    shear, spin = kappa * mean, ratio * mean
    vertices = np.array([[1, 0], [-0.5, h / 2], [-0.5, -h / 2], [0, 0]])
    velocity_map = np.array([[0, shear - spin], [shear + spin, 0]])
    velocities = vertices @ velocity_map.T + [0, mean]
    velocities[-1] = [0, -3 * mean]
    scale = 1 / h
    positions = scale * vertices
    velocities /= np.sqrt(scale)
    initial = np.concatenate((positions.ravel(), velocities.ravel()))
    times = np.linspace(0, TIME_MAX, 3201)

    def solve(limit, relative, absolute):
        result = solve_ivp(newton, (0, TIME_MAX), initial, method="DOP853",
                           dense_output=True, max_step=limit, rtol=relative, atol=absolute)
        if not result.success:
            raise RuntimeError(result.message)
        return result.sol

    solution = solve(0.012, 2.4e-14, 6e-16)
    crosscheck = solve(0.006, 2.4e-14, 3e-16)
    sampled = solution(times).T.reshape(-1, 2, 4, 2)
    q, v = sampled[:, 0], sampled[:, 1]
    distances = separations(q)
    energy = np.sum(v**2, axis=(1, 2)) / 2 - np.sum(1 / distances, axis=1)
    momentum = np.sum(q[..., 0] * v[..., 1] - q[..., 1] * v[..., 0], axis=1)
    inertia = np.sum(q**2, axis=(1, 2))
    coefficient = float(record["eighth_derivative"]) * scale**-10 / factorial(8)
    rigid_spin = -np.sqrt(lam / scale**3)
    rigid_acceleration = newton(0, np.r_[positions.ravel(), np.zeros(8)])[8:]
    np.testing.assert_allclose(rigid_acceleration, (-rigid_spin**2 * positions).ravel(),
                               rtol=1e-13, atol=1e-13)
    np.testing.assert_allclose(np.sum(velocities**2), np.sum(1 / separations(positions)),
                               rtol=1e-13)
    early_time = 0.04
    early_q = solution(early_time)[:8].reshape(4, 2)
    early_ratio = (np.sum(early_q**2) - 1) / (coefficient * early_time**8)
    diagnostics = {
        "G": 1,
        "mass": 1,
        "initial_inertia": float(inertia[0]),
        "maximum_time": TIME_MAX,
        "minimum_sampled_pair_distance": float(distances.min()),
        "maximum_absolute_energy_drift": float(np.max(np.abs(energy - energy[0]))),
        "maximum_absolute_angular_momentum_drift": float(np.max(np.abs(momentum - momentum[0]))),
        "maximum_absolute_center_of_mass": float(np.max(np.linalg.norm(q.mean(axis=1), axis=1))),
        "maximum_absolute_state_difference_between_integrations":
            float(np.max(np.abs(solution(times) - crosscheck(times)))),
        "certified_zero_inertia_derivative_orders": list(range(1, 8)),
        "certificate_velocity_ratio": ratio,
        "leading_inertia_difference_coefficient": coefficient,
        "early_asymptotic_check_time": early_time,
        "integrated_to_leading_asymptotic_ratio": float(early_ratio),
        "final_inertia_difference": float(inertia[-1] - 1),
    }
    if (diagnostics["minimum_sampled_pair_distance"] < 0.07
            or max(diagnostics[key] for key in (
                "maximum_absolute_energy_drift", "maximum_absolute_angular_momentum_drift",
                "maximum_absolute_center_of_mass", "maximum_absolute_state_difference_between_integrations",
            )) > 1e-9 or abs(early_ratio - 1) > 0.02):
        raise RuntimeError(f"The demonstration failed its accuracy checks: {diagnostics}")
    return {
        "positions": positions, "solution": solution, "coefficient": coefficient,
        "rigid_spin": rigid_spin, "times": times, "inertia_change": inertia - 1,
        "diagnostics": diagnostics,
    }


def rotate(positions, angle):
    cosine, sine = np.cos(angle), np.sin(angle)
    return positions @ np.array([[cosine, sine], [-sine, cosine]])


def figure_text(fig, x, y, text, size=20, color=INK, **kwargs):
    return fig.text(x, y, text, fontsize=size, color=color, **kwargs)


def header(fig, title, subtitle):
    figure_text(fig, 0.055, 0.956, "SAARI’S CONJECTURE  /  FOUR EQUAL PLANAR MASSES",
                12, color=INK, weight="bold", va="top")
    figure_text(fig, 0.055, 0.911, title, 35, weight="bold", va="top")
    figure_text(fig, 0.057, 0.838, subtitle, 18, color=MUTED, va="top")


def footer(fig, text):
    figure_text(fig, 0.055, 0.059, text, 13, color=MUTED, va="top")


def smooth_progress(progress, start=0.08, stop=0.90):
    return np.clip((progress - start) / (stop - start), 0, 1)


def setup_axes(fig, rect, *, aspect="auto"):
    ax = fig.add_axes(rect, aspect=aspect)
    ax.tick_params(which="major", direction="in", length=5, width=1,
                   labelsize=16, top=True, right=True, pad=7)
    ax.tick_params(which="minor", direction="in", length=3, width=1, top=True, right=True)
    ax.set_axisbelow(True)
    ax.grid(color=GRID, linewidth=0.7)
    return ax


def physical_axes(fig, rect, radius, show_scale=True):
    ax = setup_axes(fig, rect, aspect="equal")
    ax.set(xlim=(-radius, radius), ylim=(-radius, radius))
    if show_scale:
        ax.set_xticks([-0.5, 0, 0.5])
        ax.set_yticks([-0.5, 0, 0.5])
        ax.xaxis.set_minor_locator(AutoMinorLocator(2))
        ax.yaxis.set_minor_locator(AutoMinorLocator(2))
        ax.set_xlabel("$x$", fontsize=21, labelpad=7)
        ax.set_ylabel("$y$", fontsize=21, labelpad=5)
    else:
        ax.set_xticks([])
        ax.set_yticks([])
        ax.spines[:].set_visible(False)
        ax.set_facecolor(PAPER)
    ax.plot(0, 0, "+", color=MUTED, markersize=8, markeredgewidth=1,
            zorder=2, alpha=0.6)
    return ax


def body_artists(ax, positions, edges=EDGES, with_trails=False, size=120):
    """Draw labelled-by-color mass points and straight separation guides."""
    guides = [ax.plot(*positions[[i, j]].T, color=MUTED, alpha=0.34,
                      lw=1.05, zorder=2)[0] for i, j in edges]
    dots = ax.scatter(*positions.T, color=BODIES, s=size, linewidth=1.3,
                      edgecolor=WHITE, zorder=5)
    trails = []
    if with_trails:
        trails = [ax.plot([], [], color=color, lw=1.9, alpha=0.60, zorder=3)[0]
                  for color in BODIES]

    def update(new_positions, histories=None):
        dots.set_offsets(new_positions)
        for line, (i, j) in zip(guides, edges, strict=True):
            line.set_data(*new_positions[[i, j]].T)
        if histories is not None:
            for i, line in enumerate(trails):
                line.set_data(*histories[:, i].T)
    return update


def opening(fig, example):
    figure_text(fig, 0.068, 0.867, "NEWTONIAN FOUR-BODY PROBLEM", 14, INK, weight="bold")
    figure_text(fig, 0.064, 0.764, "Saari’s conjecture", 54, weight="bold")
    figure_text(fig, 0.067, 0.663, "Four equal masses in the plane", 27, MUTED)
    figure_text(fig, 0.069, 0.474, "Constant moment of inertia", 26, weight="bold")
    figure_text(fig, 0.069, 0.415, "about the center of mass", 22)
    figure_text(fig, 0.069, 0.330, "forces uniform rotation of a fixed shape.", 22)
    footer(fig, "Collision-free trajectories under Newtonian gravity")
    ax = physical_axes(fig, (0.607, 0.23, 0.339, 0.55), 0.74, show_scale=False)
    drawing = body_artists(ax, example["positions"], size=215)

    def update(progress):
        drawing(rotate(example["positions"], 1.25 * progress))

    return update


def motion(fig, example):
    header(fig, "The same shape, two different motions",
           "Four unit masses start at the vertices and center of an equilateral triangle.")
    footer(fig, r"$G=1$, $m_i=1$, $I(0)=1$   •   Dots are masses. Trails show recent motion.")
    rigid = physical_axes(fig, (0.074, 0.235, 0.228, 0.44), 1.04)
    deform = physical_axes(fig, (0.341, 0.235, 0.228, 0.44), 1.04)
    figure_text(fig, 0.188, 0.741, "Uniform rotation", 20, INK, ha="center", weight="bold")
    figure_text(fig, 0.455, 0.741, "Deforming solution", 20, ALTGELD, ha="center", weight="bold")
    figure_text(fig, 0.188, 0.691, "Exact relative equilibrium", 13, MUTED, ha="center")
    figure_text(fig, 0.455, 0.691, "Numerical Newtonian integration", 13, MUTED, ha="center")
    initial = example["positions"]
    move_rigid = body_artists(rigid, initial, with_trails=True)
    move_deform = body_artists(deform, initial, with_trails=True)
    ax = setup_axes(fig, (0.644, 0.254, 0.302, 0.428))
    ax.set(xlim=(0, TIME_MAX), ylim=(-0.036, 0.65), xticks=[0, 0.2, 0.4, 0.6],
           yticks=[0, 0.2, 0.4, 0.6])
    ax.xaxis.set_minor_locator(AutoMinorLocator(2))
    ax.yaxis.set_minor_locator(AutoMinorLocator(2))
    ax.set_xlabel("Physical time $t$", fontsize=21, labelpad=7)
    ax.set_ylabel(r"$I(t)-I(0)$", fontsize=21, labelpad=6)
    ax.axhline(0, color=INK, lw=2.1, label="Uniform rotation")
    curve, = ax.plot([], [], color=ORANGE, lw=2.8, label="Deforming solution")
    marker, = ax.plot([], [], "o", ms=6.5, color=ORANGE)
    ax.legend(loc="upper left", fontsize=13, frameon=False)
    clock = figure_text(fig, 0.465, 0.143, "", 20, ha="center", weight="bold")

    def update(progress):
        time = TIME_MAX * smooth_progress(progress)
        past = np.linspace(max(0, time - 0.24), time, 75)
        rigid_history = np.array([rotate(initial, example["rigid_spin"] * instant) for instant in past])
        deform_history = example["solution"](past)[:8].T.reshape(-1, 4, 2)
        move_rigid(rigid_history[-1], rigid_history)
        move_deform(deform_history[-1], deform_history)
        end = np.searchsorted(example["times"], time)
        change = np.sum(deform_history[-1]**2) - 1
        curve.set_data(np.r_[example["times"][:end], time],
                       np.r_[example["inertia_change"][:end], change])
        marker.set_data([time], [change])
        clock.set_text(rf"$t={time:.3f}$")

    return update


def jets(fig, example):
    header(fig, "Seven flat derivatives can hide a changing shape",
           "A close-up of the deforming solution near its initial time")
    ax = setup_axes(fig, (0.125, 0.218, 0.463, 0.525))
    times = np.geomspace(0.032, 0.19, 180)
    positions = example["solution"](times)[:8]
    inertia_change = np.sum(positions**2, axis=0) - 1
    coefficient = example["coefficient"]
    ax.set(xscale="log", yscale="log", xlim=(0.029, 0.213), ylim=(2.8e-11, 1.9e-4),
           xticks=[0.03, 0.05, 0.10, 0.20], xticklabels=["0.03", "0.05", "0.10", "0.20"])
    ax.xaxis.set_minor_formatter(NullFormatter())
    ax.set_xlabel("Physical time $t$  (log scale)", fontsize=21, labelpad=7)
    ax.set_ylabel(r"$I(t)-I(0)$  (log scale)", fontsize=21, labelpad=8)
    ax.plot(times, coefficient * times**8, color=INK, ls=(0, (4, 3)), lw=1.8,
            label=r"Exact leading term $c\,t^8$")
    dots, = ax.plot([], [], linestyle="none", marker="o", ms=4.3, color=ALTGELD,
                    label="Integrated solution")
    ax.legend(loc="upper left", fontsize=14, frameon=False)
    figure_text(fig, 0.651, 0.654, "Certified at the initial time", 20, INK, weight="bold")
    figure_text(fig, 0.649, 0.547, r"$I^{(1)}(0)=…=I^{(7)}(0)=0$", 24)
    figure_text(fig, 0.649, 0.442, r"$I^{(8)}(0)>0$", 28, ALTGELD, weight="bold")
    figure_text(fig, 0.650, 0.324, "The eighth-order term is the first\nchange in inertia.",
                18, MUTED, linespacing=1.45)
    footer(fig, "Exact derivatives come from the reversing-sector certificate. Dots come from time integration.")

    def update(progress):
        end = int(smooth_progress(progress, 0.03, 0.68) * (len(times) - 1))
        dots.set_data(times[:end + 1:5], inertia_change[:end + 1:5])

    return update


def parallelogram(x, y):
    s = 0.5
    z = np.sqrt(np.maximum(1 - x**2 - y**2, 0))
    ux = np.sqrt(s * (1 + x) / 2)
    u = np.stack((ux, np.zeros_like(ux)), axis=-1)
    v = np.stack((s * y / (2 * ux), s * z / (2 * ux)), axis=-1)
    return np.stack((u, v, -u, -v), axis=-2)


def potential_level(fig):
    header(fig, r"$d=3$  •  A rectangle on the same potential level",
           "A two-dimensional slice shows how different shapes can share one value of the potential.")
    target = 8.5
    a, b = level_curve(target / np.sqrt(2))
    x, y = np.sqrt(a[::-1]), np.sqrt(b[::-1])
    shapes = parallelogram(x, y)
    np.testing.assert_allclose(np.sum(1 / separations(shapes), axis=1), target, atol=2e-11, rtol=0)
    ax = setup_axes(fig, (0.110, 0.245, 0.417, 0.487))
    angle = np.linspace(0, np.pi / 2, 201)
    ax.fill(np.r_[0, np.cos(angle), 0], np.r_[0, np.sin(angle), 0], color="#E1E7F1")
    ax.plot(np.cos(angle), np.sin(angle), color=MUTED, lw=1.1, ls=(0, (4, 3)))
    ax.plot(x, y, color=INK, lw=3.4)
    ax.plot(x[-1], y[-1], "o", ms=8, color=WHITE, markeredgecolor=INK, markeredgewidth=2)
    focus, = ax.plot([], [], "o", ms=8, color=ALTGELD, markeredgecolor=WHITE, markeredgewidth=1.2)
    ax.text(0.625, 0.61, "Collinear boundary", rotation=-28, color=MUTED, fontsize=13)
    ax.text(0.045, 0.60, r"$U=8.5$", fontsize=17, color=INK, weight="bold")
    ax.set(xlim=(-0.016, 1.04), ylim=(-0.016, 1.04), xticks=[0, 0.25, 0.5, 0.75, 1],
           yticks=[0, 0.25, 0.5, 0.75, 1])
    ax.set_xlabel(r"$X=(|u|^2-|v|^2)/s$", fontsize=21, labelpad=7)
    ax.set_ylabel(r"$Y=2u\,·\,v/s$", fontsize=21, labelpad=8)
    ax.xaxis.set_minor_locator(AutoMinorLocator(2))
    ax.yaxis.set_minor_locator(AutoMinorLocator(2))
    drawing_ax = physical_axes(fig, (0.648, 0.365, 0.256, 0.361), 0.66, show_scale=False)
    draw_shape = body_artists(drawing_ax, shapes[0], edges=((0, 1), (1, 2), (2, 3), (0, 3)))
    figure_text(fig, 0.778, 0.745, "Unit-inertia parallelograms", 17, ha="center", weight="bold")
    name = figure_text(fig, 0.778, 0.326, "", 20, ALTGELD, ha="center", weight="bold")
    figure_text(fig, 0.778, 0.187, "At the rectangle, exact inertia tests\nexclude every complex velocity direction.",
                15, MUTED, ha="center", linespacing=1.4)
    footer(fig, r"The marker traces a shape family. Here $d$ is the complex algebraic dimension of the distance closure.")

    def update(progress):
        fraction = smooth_progress(progress, 0.08, 0.75)
        index = round(fraction * (len(shapes) - 1))
        focus.set_data([x[index]], [y[index]])
        draw_shape(shapes[index])
        if index == len(shapes) - 1:
            name.set_text("Nonsquare rectangle")
        elif index == 0:
            name.set_text("Rhombus")
        else:
            name.set_text("Parallelogram")

    return update


GRAPH_POINTS = np.array([[-1, 0.60], [1, 0.60], [1, -0.60], [-1, -0.60]])


def boundary_graph(fig, rect, zeros, poles=(), true=()):
    ax = fig.add_axes(rect, aspect="equal")
    ax.set(xlim=(-1.3, 1.3), ylim=(-0.9, 0.9))
    ax.axis("off")
    for edge in EDGES:
        color, width, style = GRID, 1.1, "-"
        if edge in poles:
            color, width = BLUE, 2.7
        if edge in zeros:
            color, width, style = ALTGELD, 3.0, (0, (3.0, 1.8))
        if edge in true:
            style = "-"
        ax.plot(*GRAPH_POINTS[list(edge)].T, color=color, lw=width, ls=style)
    ax.scatter(*GRAPH_POINTS.T, s=68, color=INK, zorder=4, edgecolor=WHITE, linewidth=1)
    return ax


def divisor(fig):
    header(fig, r"$d=2$  •  A pole selects a tangential divisor",
           "The boundary of a hypothetical distance surface is tested through complementary edge pairs.")
    figure_text(fig, 0.065, 0.728, r"$C_j=1/r_j+1/b_j$", 25, INK, weight="bold")
    figure_text(fig, 0.066, 0.672, r"Some $C_j$ has a pole", 17)
    figure_text(fig, 0.379, 0.728, r"$\rightarrow$", 23, MUTED)
    figure_text(fig, 0.448, 0.728, "Tangential divisor", 23, INK, weight="bold")
    figure_text(fig, 0.448, 0.672, "Transverse approaches are excluded", 17)
    figure_text(fig, 0.064, 0.576, "Shape infinity", 19, weight="bold")
    figure_text(fig, 0.064, 0.333, "Finite shape", 19, weight="bold")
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
        ax = boundary_graph(fig, (left, bottom, 0.112, 0.145), zeros, poles, true)
        label = figure_text(fig, left + 0.056, bottom - 0.024, name, 13.5, ha="center")
        drawings.append((ax, label))
    figure_text(fig, 0.064, 0.121, "Blue  largest pole", 13, BLUE, weight="bold")
    figure_text(fig, 0.281, 0.121, "Dashed orange  nontrue zero", 13, ALTGELD, weight="bold")
    figure_text(fig, 0.607, 0.121, "Solid orange  true coincidence", 13, ALTGELD, weight="bold")
    footer(fig, "A nontrue zero has zero bilinear square and nonzero complex separation.")

    def update(progress):
        for i, (ax, label) in enumerate(drawings):
            show = progress >= (0.22 if i < 2 else 0.46)
            ax.set_visible(show)
            label.set_visible(show)

    return update


def conic(fig):
    header(fig, r"$d=1$  •  A conic gives a square obstruction",
           "With only complementary double zeros, the normalized pair sums would lie on a conic.")
    total, sum_squares = 21.0, 171.5
    radius = np.sqrt(sum_squares - total**2 / 3)
    angle = np.linspace(0, 2 * np.pi, 1001)
    x, y = radius * np.cos(angle), radius * np.sin(angle)
    basis = np.array([[0, 1, -1]]) / np.sqrt(2)
    vertical = np.array([[2, -1, -1]]) / np.sqrt(6)
    sums = total / 3 + x[:, None] * basis + y[:, None] * vertical
    np.testing.assert_allclose(np.sum(sums, axis=1), total, atol=2e-13)
    np.testing.assert_allclose(np.sum(sums**2, axis=1), sum_squares, atol=2e-13)
    cut = (4 - total / 3) / vertical[0, 0]
    cross_x = np.sqrt(radius**2 - cut**2)
    crossing = total / 3 + cross_x * basis[0] + cut * vertical[0]
    assert np.all(crossing[1:] > 4) and cross_x > 0
    ax = setup_axes(fig, (0.100, 0.207, 0.447, 0.526), aspect="equal")
    ax.set(xlim=(-5.65, 5.8), ylim=(-5.6, 5.6), xticks=[-4, -2, 0, 2, 4],
           yticks=[-4, -2, 0, 2, 4])
    ax.set_xlabel(r"$(z_2-z_3)/\mathrm{√}2$", fontsize=20, labelpad=8)
    ax.set_ylabel(r"$(2z_1-z_2-z_3)/\mathrm{√}6$", fontsize=20, labelpad=8)
    ax.plot(x, y, lw=1.8, color=MUTED, label="Illustrative real conic")
    admissible = np.all(sums > 4, axis=1)
    ax.plot(np.where(admissible, x, np.nan), y, color=INK, lw=3.7, label=r"All $z_j>4$")
    ax.axhline(cut, color=ALTGELD, lw=1.7, ls=(0, (3, 2)))
    ax.text(-5.3, cut - 0.65, r"$z_1=4$", fontsize=16, color=ALTGELD)
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.18), ncols=2,
              fontsize=12, frameon=False)
    point, = ax.plot([], [], "o", color=ALTGELD, mec=WHITE, mew=1.2, ms=9)
    figure_text(fig, 0.574, 0.666, r"$z_1(z_1-4)\,z_2(z_2-4)\,z_3(z_3-4)$", 25, color=INK)
    figure_text(fig, 0.574, 0.567, "Gram determinant requires a square.", 18)
    consequence = figure_text(fig, 0.574, 0.472, "A simple zero has odd order.", 18, ALTGELD, weight="bold")
    triangle = boundary_graph(fig, (0.575, 0.222, 0.124, 0.204),
                              ((0, 1), (0, 2), (1, 2)))
    conclusion = figure_text(fig, 0.710, 0.334, "Forces a finite\nnontrue triangle", 19,
                             weight="bold", linespacing=1.35, va="center")
    detail = figure_text(fig, 0.710, 0.241, "Four local profiles excluded", 13, MUTED)
    footer(fig, r"Illustration with $\sum z_j=21$ and $\sum z_j^2=171.5$. The parity argument holds for every degree.")

    def update(progress):
        show_crossing = progress >= 0.29
        point.set_data([cross_x], [cut])
        point.set_visible(show_crossing)
        consequence.set_visible(show_crossing)
        end = progress >= 0.57
        for artist in (triangle, conclusion, detail):
            artist.set_visible(end)

    return update


def closing(fig, example):
    figure_text(fig, 0.067, 0.862, "EQUAL-MASS PLANAR THEOREM", 14, INK, weight="bold")
    figure_text(fig, 0.064, 0.745, "Constant inertia forces\nrelative equilibrium",
                43, weight="bold", linespacing=1.26, va="top")
    figure_text(fig, 0.067, 0.454, "Algebraic dimensions of a changing shape", 17, MUTED)
    figure_text(fig, 0.067, 0.360, r"$d=3$", 23, INK, weight="bold")
    figure_text(fig, 0.067, 0.300, r"$d=2$", 23, INK, weight="bold")
    figure_text(fig, 0.067, 0.240, r"$d=1$", 23, INK, weight="bold")
    figure_text(fig, 0.147, 0.360, "Nonsquare rectangle", 18)
    figure_text(fig, 0.147, 0.300, "Tangential divisor", 18)
    figure_text(fig, 0.147, 0.240, "Finite nontrue triangle", 18)
    footer(fig, "Source  •  Saari’s conjecture for four equal masses in the plane  •  Research manuscript, 0943aa7")
    ax = physical_axes(fig, (0.632, 0.235, 0.291, 0.53), 0.69, show_scale=False)
    draw = body_artists(ax, example["positions"], size=190)

    def update(progress):
        draw(rotate(example["positions"], -1.15 * progress))

    return update


def scenes(fig, example):
    def branded(setup):
        def build():
            fig.add_artist(plt.Line2D([0.055, 0.109], [0.985, 0.985],
                                      transform=fig.transFigure, color=ORANGE,
                                      lw=3.5, solid_capstyle="butt"))
            return setup()
        return build

    timeline = (
        ("theorem", 6, lambda: opening(fig, example), 0.25),
        ("motion", 22, lambda: motion(fig, example), 0.96),
        ("short_time", 11, lambda: jets(fig, example), 0.90),
        ("potential_level", 15, lambda: potential_level(fig), 0.90),
        ("divisor", 16, lambda: divisor(fig), 0.90),
        ("conic", 16, lambda: conic(fig), 0.90),
        ("conclusion", 6, lambda: closing(fig, example), 0.55),
    )
    return [(name, duration, branded(setup), pose) for name, duration, setup, pose in timeline]


def render(directory, fps, dpi, preview, ffmpeg):
    directory.mkdir(parents=True, exist_ok=True)
    example = integrate_control()
    (directory / "numerical_diagnostics.json").write_text(
        json.dumps(example["diagnostics"], indent=2) + "\n")
    with plt.rc_context({**FIG_STYLE, "animation.ffmpeg_path": ffmpeg}):
        fig = plt.figure(figsize=SIZE, dpi=dpi)
        timeline = scenes(fig, example)
        for name, _, setup, pose in timeline:
            if preview or name == "motion":
                fig.clear()
                setup()(pose)
                filename = f"{name}.png" if preview else "saari_equal_mass_poster.png"
                fig.savefig(directory / filename, dpi=dpi)
        if not preview:
            writer = FFMpegWriter(fps=fps, codec="libx264", bitrate=-1,
                                  extra_args=["-vf", "pad=ceil(iw/2)*2:ceil(ih/2)*2",
                                              "-pix_fmt", "yuv420p", "-crf", "18",
                                              "-preset", "fast", "-threads", "2",
                                              "-movflags", "+faststart"],
                                  metadata={"title": "Saari's conjecture for four equal planar masses"})
            movie = directory / "saari_equal_mass.mp4"
            with TemporaryDirectory(prefix=".render-", dir=directory) as temp:
                draft = Path(temp) / movie.name
                with writer.saving(fig, draft, dpi):
                    for name, duration, setup, _ in timeline:
                        fig.clear()
                        update = setup()
                        print(f"Rendering {name} ({duration} s)", flush=True)
                        for progress in np.linspace(0, 1, duration * fps):
                            update(progress)
                            writer.grab_frame()
                webm = directory / "saari_equal_mass.webm"
                web_draft = Path(temp) / webm.name
                subprocess.run(
                    [ffmpeg, "-nostdin", "-hide_banner", "-loglevel", "error",
                     "-i", str(draft), "-an", "-c:v", "libvpx-vp9", "-crf", "29",
                     "-b:v", "0", "-row-mt", "1", "-cpu-used", "5", "-threads", "4",
                     str(web_draft)],
                    check=True,
                )
                draft.replace(movie)
                web_draft.replace(webm)
        plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--fps", type=int, default=24)
    parser.add_argument("--dpi", type=int, default=120)
    parser.add_argument("--ffmpeg", default="ffmpeg", help="path to an FFmpeg with libx264 and libvpx-vp9")
    parser.add_argument("--preview", action="store_true")
    args = parser.parse_args()
    if args.fps < 1 or args.dpi < 20:
        parser.error("fps must be positive and dpi must be at least 20")
    render(args.output_dir, args.fps, args.dpi, args.preview, args.ffmpeg)


if __name__ == "__main__":
    main()

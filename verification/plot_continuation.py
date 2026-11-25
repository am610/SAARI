"""Show the scope of exact family proofs and individual shape certificates."""

import argparse
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
import sympy as sp

from plot_rectangles import BLUE, GREEN, INK, ORANGE, save_figure


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parents[1] / "manuscript" / "figures")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    load = lambda name: json.loads((root / name).read_text())
    original = load("parallelogram_survey.json")
    gram = load("parallelogram_gram_survey.json")
    generic = load("configuration_generic_certificate.json")
    rhombi = load("rhombus_global_certificate.json")
    rectangles = load("rectangle_global_certificate.json")
    assert generic["generic_equal_mass_shape_exclusion_proved"]
    assert rhombi["rhombus_family_exclusion_complete"] and rectangles["rectangle_family_exclusion_complete"]
    # The saved survey has its own provenance fields; only its shape records
    # are plotted. Plotting never supplies a missing exclusion certificate.
    records = original["geometries"]
    assert all(row["status"] == "excluded" for row in records + gram["cases"])
    plt.rcdefaults()
    plt.rcParams.update({"font.size": 10, "font.family": "DejaVu Sans", "text.color": INK,
                         "axes.labelcolor": INK, "xtick.color": INK, "ytick.color": INK,
                         "pdf.fonttype": 42, "ps.fonttype": 42})
    figure, (ax, detail) = plt.subplots(1, 2, figsize=(11, 5.4), gridspec_kw={"width_ratios": [1.15, 1]})
    ax.plot([0, 0], [0, 1], color=GREEN, lw=5, solid_capstyle="butt", clip_on=False)
    ax.plot([0, 1], [1, 1], color=GREEN, lw=5, solid_capstyle="butt", clip_on=False)
    for rows, marker, color in ((records, "o", BLUE), (gram["cases"], "D", ORANGE)):
        shapes = [row.get("geometry", row) for row in rows]
        xs = [float(sp.Rational(row["absolute_angle_cosine"])) for row in shapes]
        ys = [float(sp.Rational(row["short_to_long_side_ratio"])) for row in shapes]
        ax.scatter(xs, ys, marker=marker, s=35, color=color, edgecolors="white", linewidths=.4, zorder=4)
    ax.scatter([0], [1], marker="s", s=65, color=INK, zorder=6, clip_on=False)
    ax.text(.04, .06, "Rectangles\nComplete family: order ten", color=GREEN, fontsize=9)
    ax.text(.36, .94, "Rhombi: complete family, order ten", color=GREEN, fontsize=9)
    ax.annotate("Square: rigid rotation", xy=(0, 1), xytext=(.04, 1.065), fontsize=9, color=INK)
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.set_xlabel("Absolute cosine of the side angle")
    ax.set_ylabel("Short side / long side")
    ax.grid(alpha=.15)
    ax.spines[["right", "top"]].set_visible(False)
    ax.set_title("Equal mass parallelograms", loc="left", weight="bold", pad=36)
    ax.legend(handles=[Line2D([0], [0], marker="o", color="none", markerfacecolor=BLUE,
                              markeredgecolor="none", label="8 Cartesian exact shapes"),
                       Line2D([0], [0], marker="D", color="none", markerfacecolor=ORANGE,
                              markeredgecolor="none", label="12 oblique exact shapes")],
              loc="lower right", fontsize=9, frameon=False)
    detail.axis("off")
    detail.text(0, 1.10, "What the calculations establish", transform=detail.transAxes,
                weight="bold", fontsize=12)
    blocks = [(1.0, "Every rectangle and every rhombus", "All centered real velocities included.\nNonsquare shapes excluded by order ten."),
              (.74, "General equal mass shapes", "Open dense exclusion through order seven.\nThe analytic exceptional set is unclassified."),
              (.48, "Positive masses and general shapes", "Open dense exclusion in the joint parameter\nspace. One unequal mass example: order eight."),
              (.22, "Scope of the interior points", "Each mark is an exact order eight certificate.\nThe unsampled interior is not classified here.")]
    for y, title, description in blocks:
        detail.text(0, y, title, weight="bold", va="top", fontsize=10, transform=detail.transAxes)
        detail.text(0, y - .075, description, va="top", linespacing=1.5, fontsize=9.5, transform=detail.transAxes)
    figure.text(.08, .025, "Boundaries at zero side ratio or unit angle cosine are degenerate limits and are outside the physical domain.",
                fontsize=9, color=INK)
    figure.subplots_adjust(left=.08, right=.98, bottom=.15, top=.84, wspace=.29)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    save_figure(figure, args.output_dir, "continuation_scope")
    print(f"Saved continuation scope as PDF and PNG in {args.output_dir}")


if __name__ == "__main__":
    main()

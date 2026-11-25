"""Create scientific figures from the verified rectangle certificates."""

import argparse
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import sympy as sp


BLUE = "#1764a0"
GREEN = "#208060"
ORANGE = "#bb681d"
INK = "#253245"


def side_ratio(parameter):
    value = float(parameter)
    ratio = (1 - value**2) / (2 * value)
    return min(ratio, 1 / ratio)


def save_figure(figure, directory, name):
    figure.savefig(directory / (name + ".pdf"), bbox_inches="tight")
    figure.savefig(directory / (name + ".png"), dpi=220, bbox_inches="tight")
    plt.close(figure)


def coverage_figure(survey, certificate, directory, resolved=None):
    bounds = [float(sp.Rational(value)) for value in certificate["closed_short_to_long_side_interval"]]
    sampled = [min(float(sp.Rational(row["half_sides"][0]) / sp.Rational(row["half_sides"][1])),
                   float(sp.Rational(row["half_sides"][1]) / sp.Rational(row["half_sides"][0])))
               for row in survey["rectangles"]]
    exceptions = {}
    for branch in ("p_zero", "q_zero"):
        values = []
        for factor in certificate["branches"][branch]["resultant_factors"]:
            # The square is covered by its separate rigid rotation theorem.
            if factor["degree"] in (1, 2):
                continue
            for interval in factor["isolated_roots_in_physical_parameter_domain"]:
                midpoint = sum(sp.Rational(value) for value in interval) / 2
                values.append(side_ratio(midpoint))
        exceptions[branch] = values
    resolved_ratios, remaining = [], []
    if resolved:
        for branch in ("p_zero", "q_zero"):
            for item in resolved["branches"][branch]["mixed_branch_root_intervals"]:
                midpoint = sum(sp.Rational(value) for value in item["interval"]) / 2
                ratio = side_ratio(midpoint)
                if not any(abs(ratio - value) < 1e-7 for value in resolved_ratios):
                    resolved_ratios.append(ratio)
            for item in certificate["branches"][branch]["resultant_factors"]:
                if item["degree"] in (1, 2, 347):
                    continue
                for root_bounds in item["isolated_roots_in_physical_parameter_domain"]:
                    midpoint = sum(sp.Rational(value) for value in root_bounds) / 2
                    remaining.append(side_ratio(midpoint))
    figure, axes = plt.subplots(2, 1, figsize=(10, 5.6), gridspec_kw={"height_ratios": [1.3, 1]})
    for ax in axes:
        ax.fill_between(bounds, 2.68, 3.32, color=GREEN, alpha=.25)
        ax.plot(bounds, [3, 3], color=GREEN, lw=5, solid_capstyle="butt")
        ax.scatter(sampled, [2] * len(sampled), marker="D", color=BLUE, s=42, zorder=3)
        if resolved:
            ax.scatter(resolved_ratios, [1] * len(resolved_ratios), marker="|", color=GREEN,
                       s=220, linewidths=1.8)
            ax.scatter(remaining, [0] * len(remaining), marker="|", color=ORANGE,
                       s=220, linewidths=1.6)
            labels = ["Other resultant roots", "Exact order ten cases", "Exact survey", "Exact interval proof"]
        else:
            for branch, height in (("p_zero", 1), ("q_zero", 0)):
                ax.scatter(exceptions[branch], [height] * len(exceptions[branch]), marker="|",
                           color=ORANGE, s=220, linewidths=1.6)
            labels = [r"Exceptions: $q=0$", r"Exceptions: $p=0$", "Exact survey", "Exact interval proof"]
        ax.set_yticks([0, 1, 2, 3], labels)
        ax.set_ylim(-.55, 3.65)
        ax.grid(axis="x", alpha=.18)
        ax.spines[["top", "right", "left"]].set_visible(False)
        ax.tick_params(axis="y", length=0, pad=10)
        ax.set_xlabel("Short side / long side")
    axes[0].set_xlim(0, 1.025)
    axes[0].set_title("Rectangle coverage", loc="left", weight="bold", pad=12)
    axes[0].scatter([1], [3], marker="s", s=45, color=INK)
    axes[0].annotate("Square: rigid rotation only", xy=(1, 3), xytext=(.98, 3.52),
                     ha="right", color=INK, fontsize=9)
    axes[1].set_xlim(.68, .82)
    axes[1].set_title("Detail of the continuous interval", loc="left", fontsize=11)
    axes[1].text(sum(bounds) / 2, 3.42, "7399/10200 to 7599/9800", ha="center", fontsize=9, color=GREEN)
    caption = ("Green ticks have exact order ten exclusions. Orange marks are remaining roots of the order eight resultants."
               if resolved else "Orange marks are algebraic elimination exceptions. They are not established physical candidates.")
    figure.text(.18, .015, caption,
                fontsize=9, color=INK)
    figure.subplots_adjust(left=.2, right=.97, top=.91, bottom=.13, hspace=.64)
    save_figure(figure, directory, "rectangle_coverage")


def branch_figure(survey, directory):
    records = sorted(survey["rectangles"], key=lambda row:
                     sp.Rational(row["half_sides"][0]) / sp.Rational(row["half_sides"][1]), reverse=True)
    labels = [":".join(record["half_sides"]) for record in records]
    counts = {branch: [len(row["branches"][branch]["ratio_chart"]["feasible_sixth_roots"])
                       for row in records] for branch in ("p_zero", "q_zero")}
    figure, ax = plt.subplots(figsize=(10, 4.7))
    locations = np.arange(len(records))
    ax.bar(locations - .18, counts["p_zero"], width=.34, color=BLUE, label=r"After order six: $p=0$")
    ax.bar(locations + .18, counts["q_zero"], width=.34, color=ORANGE, label=r"After order six: $q=0$")
    ax.scatter(locations, [0] * len(records), marker="o", facecolors="white", edgecolors=INK,
               s=32, zorder=4, label="After order eight: zero in both branches")
    ax.set_xticks(locations, labels, rotation=35, ha="right")
    ax.set_yticks(range(5))
    ax.set_ylim(-.23, 5.35)
    ax.set_ylabel(r"Feasible isolated ratios $t=c/b$")
    ax.set_xlabel("Rectangle side ratio")
    ax.set_title("Higher derivatives remove the surviving ratios", loc="left", weight="bold", pad=12)
    ax.spines[["top", "right"]].set_visible(False)
    ax.set_axisbelow(True)
    ax.grid(axis="y", alpha=.18)
    ax.legend(loc="upper right", frameon=False, fontsize=9)
    figure.text(.12, .018, r"Counts concern the $b\ne0$ chart. Zero velocity charts and the mixed branch are checked separately.",
                fontsize=9, color=INK)
    figure.subplots_adjust(left=.1, right=.97, top=.88, bottom=.25)
    save_figure(figure, directory, "rectangle_branch_survivors")


def global_coverage_figure(survey, certificate, directory):
    sampled = [min(float(sp.Rational(row["half_sides"][0]) / sp.Rational(row["half_sides"][1])),
                   float(sp.Rational(row["half_sides"][1]) / sp.Rational(row["half_sides"][0])))
               for row in survey["rectangles"]]
    checked = []
    for branch in ("p_zero", "q_zero"):
        for factor in certificate["branches"][branch]["resultant_factors"]:
            if factor["degree"] not in (12, 347):
                continue
            for bounds in factor["isolated_roots_in_physical_parameter_domain"]:
                ratio = side_ratio(sum(sp.Rational(value) for value in bounds) / 2)
                if not any(abs(ratio - value) < 1e-7 for value in checked):
                    checked.append(ratio)
    figure, ax = plt.subplots(figsize=(10, 4.3))
    ax.plot([0, 1], [2, 2], color=GREEN, lw=7, solid_capstyle="butt", zorder=2)
    ax.scatter([0, 1], [2, 2], s=65, facecolors="white", edgecolors=GREEN, linewidths=1.5, zorder=3)
    ax.scatter([1], [2], marker="s", s=50, color=INK, zorder=4)
    ax.annotate("Square: rigid rotation only", xy=(1, 2), xytext=(.99, 2.4), ha="right", fontsize=10)
    ax.text(.48, 2.18, "Constant inertia excluded for every nonsquare rectangle", ha="center", color=GREEN)
    ax.scatter(sampled, [1] * len(sampled), color=BLUE, marker="D", s=45)
    ax.scatter(checked, [0] * len(checked), color=GREEN, marker="|", s=250, linewidths=1.8)
    ax.set_yticks([0, 1, 2], ["Algebraic branch checks", "Exact survey checks", "Complete family proof"])
    ax.set_xlim(-.01, 1.025)
    ax.set_ylim(-.6, 2.8)
    ax.set_xlabel("Short side / long side")
    ax.set_title("Four equal masses: every rectangle is covered", loc="left", weight="bold", pad=12)
    ax.spines[["top", "right", "left"]].set_visible(False)
    ax.tick_params(axis="y", length=0, pad=10)
    ax.grid(axis="x", alpha=.18)
    figure.text(.21, .025, "The zero ratio is a degenerate limit. The theorem concerns rectangles with positive side lengths.",
                fontsize=9, color=INK)
    figure.subplots_adjust(left=.22, right=.97, top=.87, bottom=.2)
    save_figure(figure, directory, "rectangle_coverage")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parents[1] / "manuscript" / "figures")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    survey = json.loads((root / "rectangle_survey.json").read_text())
    certificate = json.loads((root / "rectangle_interval_certificate.json").read_text())
    exception_file = root / "rectangle_exception_certificate.json"
    resolved = json.loads(exception_file.read_text()) if exception_file.exists() else None
    global_file = root / "rectangle_global_certificate.json"
    global_result = json.loads(global_file.read_text()) if global_file.exists() else None
    args.output_dir.mkdir(parents=True, exist_ok=True)
    plt.rcdefaults()
    plt.rcParams.update({"font.size": 10, "font.family": "DejaVu Sans", "font.weight": "normal", "axes.labelcolor": INK,
                         "text.color": INK, "xtick.color": INK, "ytick.color": INK,
                         "pdf.fonttype": 42, "ps.fonttype": 42})
    if global_result and global_result.get("rectangle_family_exclusion_complete") is True:
        global_coverage_figure(survey, certificate, args.output_dir)
    else:
        coverage_figure(survey, certificate, args.output_dir, resolved)
    branch_figure(survey, args.output_dir)
    print(f"Saved two figures as PDF and PNG in {args.output_dir}")


if __name__ == "__main__":
    main()

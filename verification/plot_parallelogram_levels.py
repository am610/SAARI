"""Plot two potential level curves from the invariant parallelogram proof.

The inputs are the analytic functions F(a), G(b) and two illustrative levels.
The solid curves satisfy a+b<=1. Save a PDF and PNG in the figures directory.
"""

import argparse
from pathlib import Path

import matplotlib.pyplot as plt
from matplotlib.ticker import MultipleLocator
import numpy as np


def even_pair(value):
    root = np.sqrt(value)
    return 1/np.sqrt(1 + root) + 1/np.sqrt(1 - root)


def inverse_pair(value):
    """Invert the strictly increasing even_pair on the plotting interval."""
    lower = np.zeros_like(value, dtype=float)
    upper = np.ones_like(lower) - 1e-12
    for _ in range(53):
        midpoint = (lower + upper)/2
        move_lower = even_pair(midpoint) < value
        lower = np.where(move_lower, midpoint, lower)
        upper = np.where(move_lower, upper, midpoint)
    return (lower + upper)/2


def level_curve(level):
    intercept = inverse_pair((level - 4)*np.sqrt(2))
    a = np.linspace(0, intercept, 3000)
    b = inverse_pair((level - even_pair(a)/np.sqrt(2))/2)
    b[-1] = 0
    return a, b


def plot(directory):
    with plt.rc_context({"font.family": "DejaVu Sans", "pdf.fonttype": 42}):
        fig, ax = plt.subplots(figsize=(12, 8), layout="constrained")
        ax.fill([0, 1, 0], [0, 0, 1], color="#EAF2F7", zorder=0)
        ax.plot([0, 1], [1, 0], color="#586775", linestyle="--", linewidth=1.5,
                label="Collinear boundary", zorder=1)
        for level, color in ((6.5, "#166789"), (8.5, "#B65332")):
            a, b = level_curve(level)
            physical = a + b <= 1
            ax.plot(a, np.where(~physical, b, np.nan), color=color, alpha=0.45,
                    linestyle=(0, (2, 3)), linewidth=2.1, zorder=2)
            ax.plot(a, np.where(physical, b, np.nan), color=color, linewidth=2.7,
                    label=rf"$\sqrt{{s}}U={level:g}$", zorder=3)
            ax.scatter(a[[0, -1]], b[[0, -1]], s=100, facecolors="white", edgecolors=color,
                       linewidths=2, zorder=4)
        ax.text(0.033, 0.25, "Rectangles", rotation=90, fontsize=16, color="#40515E")
        ax.text(0.31, 0.036, "Rhombi", fontsize=16, color="#40515E")
        ax.set(xlim=(-0.022, 1.016), ylim=(-0.026, 1.016), xticks=np.linspace(0, 1, 5),
               yticks=np.linspace(0, 1, 5))
        ax.xaxis.set_minor_locator(MultipleLocator(0.05))
        ax.yaxis.set_minor_locator(MultipleLocator(0.05))
        ax.tick_params(which="major", direction="in", length=5, width=1, labelsize=32, top=True, right=True)
        ax.tick_params(which="minor", direction="in", length=3, width=1, top=True, right=True)
        ax.set_xlabel(r"$a=X^2$", fontsize=40)
        ax.set_ylabel(r"$b=Y^2$", fontsize=40)
        ax.legend(loc="upper right", fontsize=16, frameon=False)
        directory.mkdir(parents=True, exist_ok=True)
        fig.savefig(directory / "parallelogram_potential_levels.pdf")
        fig.savefig(directory / "parallelogram_potential_levels.png", dpi=180)
        plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=Path(__file__).resolve().parents[1] / "manuscript" / "figures")
    plot(parser.parse_args().directory)


if __name__ == "__main__":
    main()

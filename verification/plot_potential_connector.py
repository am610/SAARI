"""Plot a signed-potential connector using its exact conic parametrization.

Use unit masses and the circular edge differences 1 and 2, which give
H1 squared equal to twice the sum of F squared and G squared. Normalize
the reciprocal sum to one, sample both signs of H1, and save PDF and PNG.
"""

import argparse
from pathlib import Path

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt
from matplotlib.ticker import MultipleLocator
import numpy as np


def reciprocal_arc(angle, sign):
    sine, cosine = np.sin(angle), np.cos(angle)
    scale = sine + cosine + sign*sine*cosine/np.sqrt(2)
    return sine/scale, cosine/scale


def plot(directory):
    angles = np.linspace(0, np.pi/2, 1001)
    colors = ("#166789", "#B65332")

    with plt.rc_context({"font.family": "DejaVu Sans", "pdf.fonttype": 42}):
        figure, axis = plt.subplots(figsize=(12, 8), layout="constrained")
        axis.plot((0, 1), (1, 0), color="#87939C", lw=1.1, ls="--", zorder=0)
        for sign, color, label in zip((1, -1), colors, (r"$H_1>0$", r"$H_1<0$"), strict=True):
            first, second = reciprocal_arc(angles, sign)
            axis.plot(first, second, color=color, lw=3, label=label)
        axis.scatter((0, 1), (1, 0), s=118, facecolor="white", edgecolor="#263843", linewidth=2.2, zorder=4)
        arrow = {"arrowstyle": "-", "color": "#536472", "linewidth": 1.4, "shrinkB": 7}
        axis.annotate("Adjacent limit", (0, 1), xytext=(0.15, 1.075), fontsize=18,
                      color="#263843", arrowprops=arrow)
        axis.annotate("Disjoint limit", (1, 0), xytext=(0.54, 0.065), fontsize=18,
                      color="#263843", arrowprops=arrow)
        axis.set(xlim=(-0.045, 1.12), ylim=(-0.045, 1.125), aspect="equal")
        for direction in (axis.xaxis, axis.yaxis):
            direction.set_major_locator(MultipleLocator(0.25))
            direction.set_minor_locator(MultipleLocator(0.05))
        axis.tick_params(which="major", direction="in", length=5, width=1,
                         labelsize=32, top=True, right=True)
        axis.tick_params(which="minor", direction="in", length=3, width=1, top=True, right=True)
        axis.set_xlabel(r"Disjoint reciprocal $1/F$", fontsize=40)
        axis.set_ylabel(r"Adjacent reciprocal $1/G$", fontsize=40)
        axis.legend(loc="lower left", bbox_to_anchor=(0.06, 0.11), fontsize=16, frameon=False)
        directory.mkdir(parents=True, exist_ok=True)
        figure.savefig(directory / "potential_connector.pdf")
        figure.savefig(directory / "potential_connector.png", dpi=180)
        plt.close(figure)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=Path(__file__).resolve().parents[1] / "manuscript" / "figures")
    plot(parser.parse_args().directory)


if __name__ == "__main__":
    main()

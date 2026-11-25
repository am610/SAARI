"""Plot the two certified candidate crossings on the mass slice (1, 2, x, 6).

Evaluate the cycle invariant formulas on a dense grid near the crossings.
Save the annotated numerical view as a PDF and PNG. The exact crossing
and rigidity certificates are produced by tied_partition_slice.py.
"""

import argparse
from pathlib import Path

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt
from matplotlib.ticker import MultipleLocator
import numpy as np

from tied_partition_slice import partition_values


def plot(directory):
    x = np.linspace(2.021, 2.034, 1201)
    candidates = partition_values((1, 2, x, 6), np.cbrt)
    reference = candidates[0][0]
    gaps = [1000*(candidate-reference)/reference for candidate in candidates[1][1:]]
    colors = ("#166789", "#B65332")
    labels = (r"$1$–$3$ pair faster", r"$2$–$4$ pair faster")

    with plt.rc_context({"font.family": "DejaVu Sans", "pdf.fonttype": 42}):
        figure, axis = plt.subplots(figsize=(12, 8), layout="constrained")
        axis.axhline(0, color="#536472", lw=1.6, ls="--", label="Equal-index reference")
        for gap, color, label in zip(gaps, colors, labels, strict=True):
            axis.plot(x, gap, color=color, lw=3, label=label)
            crossing = np.flatnonzero(gap[:-1]*gap[1:] < 0)[0]
            location = x[crossing]-gap[crossing]*(x[crossing+1]-x[crossing])/(gap[crossing+1]-gap[crossing])
            axis.scatter(location, 0, s=115, facecolor="white", edgecolor=color,
                         linewidth=2.4, zorder=4)
        axis.set(xlim=(x[0], x[-1]), ylim=(-12, 12))
        axis.xaxis.set_major_locator(MultipleLocator(0.003))
        axis.xaxis.set_minor_locator(MultipleLocator(0.001))
        axis.yaxis.set_major_locator(MultipleLocator(5))
        axis.yaxis.set_minor_locator(MultipleLocator(1))
        axis.tick_params(which="major", direction="in", length=5, width=1,
                         labelsize=32, top=True, right=True)
        axis.tick_params(which="minor", direction="in", length=3, width=1, top=True, right=True)
        axis.set_xlabel(r"Third mass $x$", fontsize=40)
        axis.set_ylabel(r"$10^3(J-J_0)/J_0$", fontsize=40)
        axis.legend(loc="upper right", fontsize=16, frameon=False)
        directory.mkdir(parents=True, exist_ok=True)
        figure.savefig(directory / "invariant_ties.pdf")
        figure.savefig(directory / "invariant_ties.png", dpi=180)
        plt.close(figure)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=Path(__file__).resolve().parents[1] / "manuscript" / "figures")
    plot(parser.parse_args().directory)

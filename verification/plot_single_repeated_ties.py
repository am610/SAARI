"""Plot the adjacent mass required by each repeated-mass invariant tie.

Use the normalized invariant equation in single_repeated_tie_exclusion.py
with the repeated mass set to one. Solve it on a logarithmic grid of
remote masses and save the two curves as a paper PDF and a PNG preview.
"""

import argparse
from pathlib import Path

from flint import arb, ctx
import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt
from matplotlib.ticker import LogLocator, MultipleLocator
import numpy as np
from scipy.optimize import brentq

from single_repeated_tie_exclusion import tie_value


def adjacent_mass(remote, unequal_fast, constants):
    lower, upper = (1, 1.006) if unequal_fast else (0.994, 1)
    return brentq(lambda value: float(tie_value(arb(value), arb(remote), unequal_fast, constants)),
                  lower, upper, xtol=1e-14)


def plot(directory):
    remote = np.geomspace(1e-4, 1e7, 520)
    cases = (True, False)
    with ctx.workprec(128):
        cube_root_two = arb(2).root(3)
        constants = 5*cube_root_two/2, 2*cube_root_two**2
        offsets = [1000*(np.array([adjacent_mass(value, case, constants) for value in remote])-1)
                   for case in cases]

    colors = ("#166789", "#B65332")
    labels = (r"Faster pair $(b,c)$", r"Faster pair $(1,1)$")
    with plt.rc_context({"font.family": "DejaVu Sans", "pdf.fonttype": 42}):
        figure, axis = plt.subplots(figsize=(12, 8), layout="constrained")
        axis.axvspan(remote[0], 2**-9, color="#A7B8C7", alpha=0.2, lw=0)
        axis.axvspan(2**20, remote[-1], color="#A7B8C7", alpha=0.2, lw=0)
        axis.axhline(0, color="#536472", lw=1.2, ls="--", zorder=1)
        for gap, color, label in zip(offsets, colors, labels, strict=True):
            axis.plot(remote, gap, color=color, lw=3, label=label, zorder=2)
        axis.set(xscale="log", xlim=(remote[0], remote[-1]), ylim=(-2.55, 2.55))
        axis.xaxis.set_major_locator(LogLocator(base=10, numticks=7))
        axis.xaxis.set_minor_locator(LogLocator(base=10, subs=(2, 4, 6, 8), numticks=60))
        axis.yaxis.set_major_locator(MultipleLocator(1))
        axis.yaxis.set_minor_locator(MultipleLocator(0.25))
        axis.tick_params(which="major", direction="in", length=5, width=1,
                         labelsize=32, top=True, right=True)
        axis.tick_params(which="minor", direction="in", length=3, width=1, top=True, right=True)
        axis.set_xlabel(r"Remote mass $r$", fontsize=40)
        axis.set_ylabel(r"$10^3(u-1)$", fontsize=40)
        axis.legend(loc="upper right", fontsize=16, frameon=False)
        directory.mkdir(parents=True, exist_ok=True)
        figure.savefig(directory/"single_repeated_ties.pdf")
        figure.savefig(directory/"single_repeated_ties.png", dpi=180)
        plt.close(figure)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=Path(__file__).resolve().parents[1] / "manuscript" / "figures")
    plot(parser.parse_args().directory)

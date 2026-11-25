"""Plot the two analytic length corrections at a coincident-center cycle.

Use the short bounded length and the first polar coefficient as units.
Evaluate the conservation and binary-force formulas over the allowed
rotation residues. Save a vector PDF and a PNG in the figures directory.
"""

import argparse
from pathlib import Path

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt
from matplotlib.ticker import MultipleLocator
import numpy as np


def length_corrections(residue):
    long_length = ((1 + residue)/(1 - residue))**(2/3)
    time_squared = -(1 + residue)**2/2
    minus_operator = (2 - residue)**2
    plus_operator = (2 + residue)**2
    potential = 4*time_squared*(1/minus_operator + 1/plus_operator)
    square_sum = -16*time_squared**2/(minus_operator*plus_operator)
    conservation = (square_sum/2 - potential)/(long_length - 1/long_length**2)

    index = 1 - residue
    exterior_force = -8*time_squared*(1/minus_operator + 3/plus_operator)/long_length**2
    order = 4
    relative_sum = (time_squared*exterior_force*(order - 2*index)
                    / (order*(order**2 - index**2)))
    binary_equation = long_length*relative_sum/2
    return conservation, binary_equation


def common_cycle_residue():
    beta = np.cbrt(4)
    bounded_sum = 6 + 3*beta + 9*beta**2/4
    difference = np.sqrt(bounded_sum**2 - 4*bounded_sum)
    length_ratio = (bounded_sum + difference)/(bounded_sum - difference)
    index_ratio = length_ratio**1.5
    return (index_ratio - 1)/(index_ratio + 1)


def plot(directory):
    residues = np.linspace(0.75, 0.9995, 1400)
    conservation, binary = length_corrections(residues)
    shared_residue = common_cycle_residue()
    selected = length_corrections(shared_residue)
    colors = ("#166789", "#B65332")

    with plt.rc_context({"font.family": "DejaVu Sans", "pdf.fonttype": 42}):
        figure, axis = plt.subplots(figsize=(12, 8), layout="constrained")
        axis.axhline(0, color="#87939C", lw=1.1, zorder=0)
        axis.plot(residues, conservation, color=colors[0], lw=3,
                  label="Conservation of inertia and potential")
        axis.plot(residues, binary, color=colors[1], lw=3,
                  label="Binary Newton equation")
        axis.axvline(shared_residue, color="#536472", ls="--", lw=1.5,
                     label=r"Common cycle value $\theta_*$", zorder=1)
        for correction, color in zip(selected, colors, strict=True):
            axis.scatter(shared_residue, correction, s=115, facecolor="white",
                         edgecolor=color, linewidth=2.4, zorder=4)
        axis.set(xlim=(0.746, 1.003), ylim=(-0.23, 0.94))
        axis.xaxis.set_major_locator(MultipleLocator(0.05))
        axis.xaxis.set_minor_locator(MultipleLocator(0.01))
        axis.yaxis.set_major_locator(MultipleLocator(0.2))
        axis.yaxis.set_minor_locator(MultipleLocator(0.05))
        axis.tick_params(which="major", direction="in", length=5, width=1,
                         labelsize=32, top=True, right=True)
        axis.tick_params(which="minor", direction="in", length=3, width=1, top=True, right=True)
        axis.set_xlabel(r"Rotation residue $\theta$", fontsize=40)
        axis.set_ylabel(r"Length correction $r_4$", fontsize=40)
        axis.legend(loc="center left", bbox_to_anchor=(0.03, 0.49), fontsize=16, frameon=False)
        directory.mkdir(parents=True, exist_ok=True)
        figure.savefig(directory / "curve_force_signs.pdf")
        figure.savefig(directory / "curve_force_signs.png", dpi=180)
        plt.close(figure)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=Path(__file__).resolve().parents[1] / "manuscript" / "figures")
    plot(parser.parse_args().directory)


if __name__ == "__main__":
    main()

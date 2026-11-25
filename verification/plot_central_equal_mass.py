"""Plot exact rank diagnostics from central_equal_mass_certificate.json.

Run central_equal_mass.py to regenerate the input. The
script divides each residue-field quotient dimension by its order-nine
characteristic-zero lower bound and saves the vector PDF and a PNG preview.
"""

import argparse
import json
from pathlib import Path

import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, NullFormatter, ScalarFormatter


ROOT = Path(__file__).resolve().parent


def plot(certificate, directory):
    with plt.rc_context({"font.family": "DejaVu Sans", "pdf.fonttype": 42}):
        fig, ax = plt.subplots(figsize=(12, 8), layout="constrained")
        ax.set_yscale("log")
        ax.axhline(1, color="#6D7581", linewidth=1.4, linestyle="--", zorder=1)
        ax.text(4.02, 1.16, "Characteristic-zero bound", fontsize=16, color="#4D5561")
        for key, label, color, marker, size, face in (
            ("isosceles", "Concave isosceles", "#175E83", "o", 11, "white"),
            ("collinear", "Collinear", "#BA552F", "D", 6.5, "#BA552F"),
        ):
            record = certificate[key]
            bound = record["characteristic_zero_quotient_lower_bound"]
            profile = record["residue_quotient_dimension_by_order"]
            orders = [result["order"] for result in profile]
            if orders != list(range(4, record["inertia_derivative_order"] + 1)):
                raise ValueError("Regenerate the certificate with central_equal_mass.py")
            ax.plot(orders, [result["quotient_dimension"] / bound for result in profile],
                    label=label, color=color, marker=marker, markerfacecolor=face,
                    markeredgewidth=1.8, markersize=size, linewidth=2.6, zorder=3)

        ax.set(xlim=(3.8, 9.2), ylim=(0.83, 94), xticks=range(4, 10))
        ax.yaxis.set_major_locator(FixedLocator([1, 2, 5, 10, 20, 50]))
        ax.yaxis.set_major_formatter(ScalarFormatter())
        ax.yaxis.set_minor_formatter(NullFormatter())
        ax.minorticks_on()
        ax.tick_params(which="major", direction="in", length=5, width=1, labelsize=32, top=True, right=True)
        ax.tick_params(which="minor", direction="in", length=3, width=1, top=True, right=True)
        ax.grid(axis="y", which="major", color="#DDE2E8", linewidth=0.8, zorder=0)
        ax.set_xlabel("Highest derivative order", fontsize=40)
        ax.set_ylabel("Quotient / bound", fontsize=40)
        ax.legend(loc="upper right", fontsize=16, frameon=False)
        directory.mkdir(parents=True, exist_ok=True)
        fig.savefig(directory / "equal_mass_central_ranks.pdf")
        fig.savefig(directory / "equal_mass_central_ranks.png", dpi=180)
        plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=ROOT / "central_equal_mass_certificate.json")
    parser.add_argument("--directory", type=Path, default=ROOT.parent / "manuscript" / "figures")
    args = parser.parse_args()
    plot(json.loads(args.certificate.read_text()), args.directory)


if __name__ == "__main__":
    main()

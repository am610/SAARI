"""Exact shape survey using rational Gram metrics and physical radii."""

import argparse
import json
from pathlib import Path

from parallelogram_gram import calculate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("parallelogram_gram_survey.json"))
    args = parser.parse_args()
    result = {"schema": 1, "scope": "Exact fixed geometries, not the complete parallelogram family",
              "all_parallelograms_proved": False, "cases": []}
    for s in ("1/8", "1/4", "1/2", "3/4"):
        for k in ("2", "5/2", "3"):
            data = calculate(s, k)
            result["cases"].append(data)
            args.output.write_text(json.dumps(result, indent=2) + "\n")
            matrix = data["algebraic_certificate"]
            print(s, k, data["status"], matrix["rank_mod_prime"], matrix["modular_prime"], flush=True)
    if any(data["status"] != "excluded" for data in result["cases"]):
        raise SystemExit(1)


if __name__ == "__main__":
    main()

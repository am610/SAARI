"""Continue exact calculations across skew parallelogram geometries."""

import argparse
import json
from pathlib import Path
from time import perf_counter

import sympy as sp

from macaulay_certificate import certify, verify_saved
from parallelogram_pilot import VARIABLES, calculate


GEOMETRIES = ((28, 8, 15), (33, 42, 40), (35, 55, 48), (21, 39, 80),
              (52, 88, 105), (99, 48, 140), (195, 15, 112), (152, 208, 105))


def retry_rank(record):
    if record["status"] == "excluded":
        return record
    generators = []
    for item in record["algebraic_certificate"]["generators"]:
        polynomial = sp.Poly.from_dict({tuple(term["powers"]): sp.Integer(term["coefficient"])
                                        for term in item["terms"]}, VARIABLES, domain=sp.ZZ)
        generators.append((polynomial, item["homogeneous_degree"], item["inertia_derivative_order"]))
    attempts = []
    for degree, prime in ((9, 103), (9, 107), (10, 101), (10, 103)):
        proof = certify(generators, VARIABLES, degree, prime)
        attempts.append({"degree": degree, "prime": prime, "rank": proof["rank_mod_prime"],
                         "rows": proof["matrix_shape"][0]})
        if proof["status"] == "excluded":
            verify_saved(proof)
            record["algebraic_certificate"] = proof
            record["status"] = "excluded"
            break
    record["additional_rank_attempts"] = attempts
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("parallelogram_survey.json"))
    args = parser.parse_args()
    started = perf_counter()
    records = []
    for geometry in GEOMETRIES:
        record = retry_rank(calculate(*geometry))
        records.append(record)
        artifact = {"schema": 1, "scope": "Each listed geometry with all centered real planar velocities",
                    "all_parallelograms_proved": False, "geometries": records}
        args.output.write_text(json.dumps(artifact, indent=2) + "\n")
        proof = record["algebraic_certificate"]
        print(f"{geometry}: {record['status']}; rank {proof['rank_mod_prime']} of {proof['matrix_shape'][0]} modulo {proof['modular_prime']}", flush=True)
    print(f"Saved {args.output}; elapsed {perf_counter() - started:.2f} seconds")
    if any(record["status"] != "excluded" for record in records):
        raise SystemExit(1)


if __name__ == "__main__":
    main()

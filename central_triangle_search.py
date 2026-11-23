"""Search the unrestricted central mass family inside Phi=0 using Singular.

Finite characteristic output is diagnostic only. The default export uses
exact Q(sqrt(3)) coefficients, including every centered velocity. A blown
up mean velocity removes the rigid branch from the search direction.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess

import sympy as sp

from central_triangle import H, VARIABLES, W, A, T, P, Q
from rectangle_pilot import require


def quadratic_parts(value):
    value = sp.expand(value)
    radical = value.coeff(H)
    rational = sp.simplify(value-radical*H)
    require(rational.is_Rational and radical.is_Rational, "A search coefficient lies outside Q(sqrt(3))")
    return rational, radical


def singular_coefficient(value, prime=0):
    rational, radical = quadratic_parts(value)
    require(prime == 0 or rational.q % prime != 0 and radical.q % prime != 0,
            "A coefficient denominator is not a unit at the selected modular prime")
    return (f"(number({rational.p})/number({rational.q})"
            f"+number({radical.p})/number({radical.q})*h)")


def export_search(equations_path, order=8, prime=0, method="slimgb"):
    data = json.loads(equations_path.read_text())
    mass = sp.sympify(data["central_mass"])
    require(mass.is_positive and data["computed_through_order"] >= order,
            "The search needs complete positive mass equations at the requested order")
    require(6 <= order <= 10, "Use search orders six through ten")
    require(prime == 0 or sp.isprime(prime) and prime not in (2, 3), "Choose characteristic zero or a prime above three")
    require(prime == 0 or pow(3, (prime-1)//2, prime) == prime-1,
            "This modular exporter needs h**2-3 irreducible over the selected prime field")
    rational_mass, radical_mass = quadratic_parts(mass)
    singular_coefficient(mass, prime)
    require(prime == 0 or rational_mass.p % prime != 0 or radical_mass.p % prime != 0,
            "The central mass vanishes at the selected modular prime")
    require(method in ("std", "slimgb"), "Use an exact Singular basis algorithm")
    derivatives = {}
    for record in data["derivatives"]:
        n = record["inertia_derivative_order"]
        if n > order:
            continue
        expression = sum(sp.sympify(term["coefficient"])*sp.prod(variable**power for variable, power in
                         zip(VARIABLES, term["powers"])) for term in record["terms"])
        derivatives[n] = sp.Poly(expression, W, A, T, P, Q, extension=H)
    generators = []
    for n in (2, *range(4, order+1)):
        polynomial = derivatives[n] if n == 2 else derivatives[n].rem(derivatives[2])
        terms = []
        for (iw, ia, it, ip, iq), coefficient in polynomial.terms():
            if not coefficient:
                continue
            mean_power = ia+it+ip+iq-(0 if n == 2 else 2)
            require(mean_power >= 0, "A derivative does not permit the claimed mean velocity blowup")
            powers = (ia, it, iq, iw, mean_power)
            monomial = "*".join(variable+("^"+str(power) if power != 1 else "")
                                for variable, power in zip(("u", "v", "r", "w", "p"), powers) if power)
            terms.append(singular_coefficient(coefficient, prime)+("*"+monomial if monomial else ""))
        generators.append("+".join(terms) or "0")
    script = (f"ring search_ring=({prime},h),(u,v,r,w,p),dp;\nminpoly=h^2-3;\nshort=0;\noption(redSB);\nideal I="
              +",\n".join(generators)+f";\nprint(\"START\");\nideal G={method}(I);\n"
              +'print("BASIS");G;\nprint("POSITIVE_REMAINDER");reduce(r^2+1,G);\nprint("SEARCH_COMPLETED");\nquit;\n')
    return script, {"source_equations": equations_path.name,
                    "source_sha256": hashlib.sha256(equations_path.read_bytes()).hexdigest(),
                    "central_mass": str(mass),
                    "characteristic": prime, "derivative_order": order, "method": method,
                    "transformation": "a=u*p, t=v*p, q=r*p; reduce by the second derivative, then divide higher conditions by p**2",
                    "coverage": "Every real nonrigid candidate has nonzero mean velocity; one triangle rotation makes p nonzero",
                    "p_zero_boundary": "Retained in the blown up system, so excluding its real closure is sufficient",
                    "positive_obstruction_test": "Membership of r**2+1 in the exact characteristic zero derivative ideal excludes all real candidates",
                    "modular_output_is_proof": False, "all_centered_velocities_proved": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--equations", type=Path, default=Path("central_triangle_certificate.json"))
    parser.add_argument("--order", type=int, default=8)
    parser.add_argument("--prime", type=int, default=0)
    parser.add_argument("--method", choices=("std", "slimgb"), default="slimgb")
    parser.add_argument("--script", type=Path, default=Path("audit/central_triangle_search.sing"))
    parser.add_argument("--output", type=Path, default=Path("central_triangle_search_certificate.json"))
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--timeout", type=float, default=1800)
    args = parser.parse_args()
    script, result = export_search(args.equations, args.order, args.prime, args.method)
    args.script.parent.mkdir(parents=True, exist_ok=True)
    args.script.write_text(script)
    result["script_sha256"] = hashlib.sha256(script.encode()).hexdigest()
    result["status"] = "exported"
    if args.run:
        executable = shutil.which("Singular")
        require(executable is not None, "Install Singular before running the exported search")
        try:
            completed = subprocess.run([executable, "-q", str(args.script)], capture_output=True, text=True, timeout=args.timeout)
            failed = completed.returncode != 0 or re.search(r"^\s*\?", completed.stdout, flags=re.M) is not None
            complete = "SEARCH_COMPLETED" in completed.stdout
            result.update(status=("cas_error" if failed else "incomplete_calculation" if not complete else "modular_diagnostic_only" if args.prime else "exact_calculation_completed"),
                          stdout=completed.stdout, stderr=completed.stderr, exit_code=completed.returncode)
            result["positive_obstruction_remainder_zero"] = (complete and not failed and re.search(
                r"POSITIVE_REMAINDER\s+0(?:\s|$)", completed.stdout) is not None)
            # No automatic scope upgrade: inspect the completed basis and
            # verify an exact membership witness before claiming exclusion.
        except subprocess.TimeoutExpired as exc:
            result.update(status="timeout", timeout_seconds=args.timeout,
                          partial_stdout=(exc.stdout or b"").decode() if isinstance(exc.stdout, bytes) else (exc.stdout or ""))
    args.output.write_text(json.dumps(result, indent=2)+"\n")
    print(f"Saved {args.script}")
    print(f"Search status: {result['status']}; saved {args.output}")


if __name__ == "__main__":
    main()

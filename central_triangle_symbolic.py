"""Parameter dependent central triangle equations with all mass exceptions retained.

Exact dynamics are read over Q(sqrt(3))(mu). Only powers of the positive
mass and nonzero constants are cleared. The radical is an ordinary CAS
variable constrained by h**2=3, permitting a comprehensive mass cover.
"""

import argparse
from functools import reduce
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess

import sympy as sp

from central_triangle import H, MU, VARIABLES, W, A, T, P, Q
from central_triangle_search import quadratic_parts
from rectangle_pilot import require


RATIO_VARIABLES = sp.symbols("u v r w p", real=True)
RADICAL = sp.Symbol("h")


def polynomial_generators(equations_path, order=8):
    data = json.loads(equations_path.read_text())
    require(data["central_mass"] == "mu" and data["computed_through_order"] >= order,
            "The family exporter needs symbolic mass equations at the requested order")
    base = sp.QQ.algebraic_field(H)
    field = base.frac_field(MU)
    derivatives = {}
    for record in data["derivatives"]:
        n = record["inertia_derivative_order"]
        if n > order:
            continue
        terms = {tuple(term["powers"]): sp.sympify(term["coefficient"], locals={"mu": MU})
                 for term in record["terms"]}
        polynomial = sp.Poly.from_dict(terms, VARIABLES, domain=field)
        derivatives[n] = sp.Poly(polynomial.as_expr(), W, A, T, P, Q, domain=field)
    generators, records = [], []
    u, v, r, w, p = RATIO_VARIABLES
    for n in (2, *range(4, order+1)):
        reduced = derivatives[n] if n == 2 else derivatives[n].rem(derivatives[2])
        terms = []
        for (iw, ia, it, ip, iq), raw in reduced.rep.to_dict().items():
            if not raw.numer:
                continue
            mean_power = ia+it+ip+iq-(0 if n == 2 else 2)
            require(mean_power >= 0, "A symbolic derivative has an untreated mean velocity case")
            denominators = raw.denom.terms()
            require(len(denominators) == 1, "A symbolic coefficient has a mass denominator beyond a power of mu")
            (denominator_power,), denominator_unit = denominators[0]
            for (numerator_power,), value in raw.numer.terms():
                coefficient = base.to_sympy(value/denominator_unit)
                rational, radical = quadratic_parts(coefficient)
                terms.append(((ia, it, iq, iw, mean_power), numerator_power-denominator_power, rational, radical))
        mass_power = max(0, -min((term[1] for term in terms), default=0))
        rational_denominator = sp.ilcm(*[int(value.q) for _, _, a, b in terms for value in (a, b)])
        integers = [int(value*rational_denominator) for _, _, a, b in terms for value in (a, b)]
        content = reduce(sp.igcd, integers) or sp.S.One
        scale = sp.Rational(rational_denominator, content)
        expression = sp.S.Zero
        for powers, exponent, rational, radical in terms:
            monomial = sp.prod(variable**power for variable, power in zip(RATIO_VARIABLES, powers))
            expression += scale*(rational+radical*RADICAL)*MU**(exponent+mass_power)*monomial
        polynomial = sp.Poly(sp.expand(expression), *RATIO_VARIABLES, RADICAL, MU, domain=sp.QQ)
        require(all(value.is_Integer for value in polynomial.coeffs()), "The cleared family generator is not integral")
        generators.append(polynomial.as_expr())
        records.append({"inertia_derivative_order": n, "cleared_mass_power": mass_power,
                        "constant_multiplier": str(scale), "degree_in_mass": polynomial.degree(MU),
                        "velocity_degree_after_blowup": sp.Poly(expression, *RATIO_VARIABLES).total_degree(),
                        "polynomial": str(polynomial.as_expr())})
    return generators, records


def singular_expression(expression):
    return str(expression).replace("**", "^").replace("mu", "m")


def export_family(equations_path, order=8, prime=0, cover=False, method="slimgb", polynomial_mass=False):
    require(6 <= order <= 10, "Use family orders six through ten")
    require(prime == 0 or sp.isprime(prime) and prime > 3, "Choose characteristic zero or a prime above three")
    require(not cover or prime == 0, "The comprehensive cover is reserved for exact characteristic zero")
    require(not (cover and polynomial_mass), "Choose a comprehensive parameter system or polynomial mass elimination")
    require(not polynomial_mass or not prime or pow(3, (prime-1)//2, prime) == prime-1,
            "Polynomial mass elimination needs an irreducible quadratic coefficient field at the chosen prime")
    generators, records = polynomial_generators(equations_path, order)
    if prime:
        for record in records:
            multiplier = sp.Rational(record["constant_multiplier"])
            require(multiplier.p % prime != 0 and multiplier.q % prime != 0,
                    "A normalization constant vanishes at the selected diagnostic prime")
    body = ",\n".join(singular_expression(value) for value in generators)
    if polynomial_mass:
        script = (f"ring parameter_ring=({prime},h),(u,v,w,p,r,m),(dp(4),dp(2));\n"
                  f"minpoly=h^2-3;\nshort=0;\nideal I={body};\n")
    else:
        script = f"ring parameter_ring=({prime},m),(u,v,r,w,p,h),dp;\nshort=0;\nideal I={body},\nh^2-3;\n"
    if cover:
        script += ('LIB "grobcov.lib";\nprint("COVER_START");\n'
                   'list C=cgsdr(I,"can",2,"out",1,"nonnull",ideal(m),"comment",1);\n'
                   'print("COMPREHENSIVE_SYSTEM");C;\nprint("COVER_COMPLETED");\nquit;\n')
    else:
        script += (f'option(redSB);\nprint("FAMILY_START");\nideal G={method}(I);\n'
                   'print("GENERIC_BASIS");G;\nprint("POSITIVE_REMAINDER");reduce(r^2+1,G);\n')
        if polynomial_mass:
            script += ('print("ELIMINATION_RELATIONS");\nint i;\nfor(i=1;i<=size(G);i++){\n'
                       ' if(subst(subst(subst(subst(G[i],u,0),v,0),w,0),p,0)==G[i]){G[i];}\n'
                       '}\n')
        script += 'print("FAMILY_COMPLETED");\nquit;\n'
    metadata = {"schema": 1, "source_equations": equations_path.name,
                "source_sha256": hashlib.sha256(equations_path.read_bytes()).hexdigest(),
                "physical_domain": "mu>0, h=sqrt(3)>0", "order": order, "characteristic": prime,
                "coefficient_field_for_computation": (("Q(sqrt(3))" if not prime else f"GF({prime})(sqrt(3))")
                    if polynomial_mass else "Q(m)" if not prime else f"GF({prime})(m)"),
                "radical_constraint": "h**2-3=0", "radical_is_a_CAS_variable": not polynomial_mass,
                "mass_is_a_CAS_variable": polynomial_mass,
                "mass_denominators_cleared_only_at_mu_zero": True, "generators": records,
                "comprehensive_cover_requested": cover, "all_positive_masses_proved": False,
                "parameter_method": "cgsdr without homogenization" if cover else method,
                "polynomial_mass_elimination": polynomial_mass,
                "generic_basis_alone_classifies_all_masses": False,
                "scope": "Exact parameter dependent equations; no physical mass exception is discarded by clearing denominators"}
    return script, metadata


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--equations", type=Path, default=Path("central_triangle_symbolic_equations.json"))
    parser.add_argument("--order", type=int, default=8)
    parser.add_argument("--prime", type=int, default=0)
    parser.add_argument("--cover", action="store_true")
    parser.add_argument("--polynomial-mass", action="store_true")
    parser.add_argument("--method", choices=("std", "slimgb"), default="slimgb")
    parser.add_argument("--script", type=Path, default=Path("audit/central_triangle_symbolic.sing"))
    parser.add_argument("--output", type=Path, default=Path("central_triangle_symbolic_certificate.json"))
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--timeout", type=float, default=1800)
    args = parser.parse_args()
    script, data = export_family(args.equations, args.order, args.prime, args.cover, args.method, args.polynomial_mass)
    args.script.parent.mkdir(parents=True, exist_ok=True)
    args.script.write_text(script)
    data["script"] = str(args.script)
    data["script_sha256"] = hashlib.sha256(script.encode()).hexdigest()
    data["status"] = "exported"
    args.output.write_text(json.dumps(data, indent=2)+"\n")
    if args.run:
        executable = shutil.which("Singular")
        require(executable is not None, "Install Singular for the parameter calculation")
        log_path = args.script.with_suffix(".log")
        data.update(status="running", output_log=str(log_path))
        args.output.write_text(json.dumps(data, indent=2)+"\n")
        try:
            with log_path.open("w") as stream:
                result = subprocess.run([executable, "-q", str(args.script)], stdout=stream, stderr=subprocess.STDOUT, text=True, timeout=args.timeout)
            output = log_path.read_text()
            failed = result.returncode != 0 or re.search(r"^\s*\?", output, flags=re.M) is not None
            complete = ("COVER_COMPLETED" in output) if args.cover else ("FAMILY_COMPLETED" in output)
            data.update(status="cas_error" if failed else "incomplete_calculation" if not complete else "modular_diagnostic_completed" if args.prime else "exact_calculation_completed",
                        stdout=output, exit_code=result.returncode)
            data["generic_positive_obstruction_found"] = complete and not failed and re.search(r"POSITIVE_REMAINDER\s+0(?:\s|$)", output) is not None
            data["cover_completed"] = not failed and "COVER_COMPLETED" in output
        except subprocess.TimeoutExpired as exc:
            data.update(status="timeout", timeout_seconds=args.timeout,
                        partial_stdout=log_path.read_text())
        args.output.write_text(json.dumps(data, indent=2)+"\n")
    print(f"Saved {args.script}; status {data['status']}")
    print(f"Saved {args.output}")


if __name__ == "__main__":
    main()

"""Exact real mean velocity frame using the triangle's threefold symmetry.

For a nonzero mean velocity rho*(cos(theta),sin(theta)), set
a=rho*(X*cos(theta)+Y*sin(theta)), t=rho*(Y*cos(theta)-X*sin(theta)).
Use b=rho*cos(3*theta), c=rho*sin(3*theta). Fourier reduction is exact.
It removes the complex isotropic orientation branch from the old chart.
"""

import argparse
from collections import defaultdict
from functools import lru_cache
import hashlib
import json
try:
    from math import comb
except ImportError:  # Python < 3.8 compatibility
    import sympy as _sp
    def comb(n, k):
        return int(_sp.binomial(n, k))
from pathlib import Path
import re
import shutil
import subprocess

import sympy as sp
from sympy.polys.domains import QQ_I

from central_triangle import H, MU
from central_triangle_symbolic import polynomial_generators, RATIO_VARIABLES, RADICAL
from rectangle_pilot import require


FRAME = sp.symbols("X Y b c w", real=True)
HALF = QQ_I.from_sympy(sp.Rational(1, 2))
I_HALF = QQ_I.from_sympy(sp.I/2)


def multiply_fourier(first, second):
    result = defaultdict(lambda: QQ_I.zero)
    for a, value in first.items():
        for b, other in second.items():
            powers = tuple(x+y for x, y in zip(a, b))
            result[powers] += value*other
    return {powers: value for powers, value in result.items() if value}


@lru_cache(maxsize=None)
def direction(ia, it, ip, iq):
    # Exponents encode X, Y, and the signed Fourier frequency in z=exp(i*theta).
    bases = ({(1, 0, 1): HALF, (0, 1, 1): -I_HALF, (1, 0, -1): HALF, (0, 1, -1): I_HALF},
             {(0, 1, 1): HALF, (1, 0, 1): I_HALF, (0, 1, -1): HALF, (1, 0, -1): -I_HALF},
             {(0, 0, 1): HALF, (0, 0, -1): HALF},
             {(0, 0, 1): -I_HALF, (0, 0, -1): I_HALF})
    result = {(0, 0, 0): QQ_I.one}
    for base, power in zip(bases, (ia, it, ip, iq)):
        for _ in range(power):
            result = multiply_fourier(result, base)
    return result


@lru_cache(maxsize=None)
def amplitude_terms(rho_power, frequency):
    require(frequency % 3 == 0, "A Fourier frequency violates exact triangle symmetry")
    multiple = frequency//3
    remainder = rho_power-abs(multiple)
    require(remainder >= 0 and remainder % 2 == 0, "The real mean frame has an untreated amplitude denominator")
    radial = remainder//2
    result = defaultdict(lambda: QQ_I.zero)
    sign = 1 if multiple >= 0 else -1
    phase_degree = abs(multiple)
    for j in range(radial+1):
        for k in range(phase_degree+1):
            powers = (2*j+phase_degree-k, 2*(radial-j)+k)
            result[powers] += QQ_I.convert(comb(radial, j)*comb(phase_degree, k))*QQ_I.from_sympy((sign*sp.I)**k)
    return dict(result)


def frame_generators(equations_path, order=8):
    old, old_records = polynomial_generators(equations_path, order)
    output, records = [], []
    for expression, record in zip(old, old_records):
        n = record["inertia_derivative_order"]
        shift = 0 if n == 2 else 2
        fourier = defaultdict(lambda: QQ_I.zero)
        polynomial = sp.Poly(expression, *RATIO_VARIABLES, RADICAL, MU, domain=sp.QQ)
        for (ia, it, iq, iw, rho_power, ih, im), coefficient in polynomial.terms():
            ip = rho_power+shift-ia-it-iq
            require(ip >= 0, "The source polynomial cannot be reconstructed before its original mean velocity division")
            for (ix, iy, frequency), value in direction(ia, it, ip, iq).items():
                key = (ix, iy, frequency, iw, rho_power, ih, im)
                fourier[key] += QQ_I.convert(coefficient)*value
        transformed = defaultdict(lambda: QQ_I.zero)
        for (ix, iy, frequency, iw, rho_power, ih, im), value in fourier.items():
            if not value:
                continue
            require(frequency % 3 == 0, "The exact equations contain a noninvariant angular harmonic")
            for (ib, ic), amplitude in amplitude_terms(rho_power, frequency).items():
                transformed[(ix, iy, ib, ic, iw, ih, im)] += value*amplitude
        terms = {}
        for powers, value in transformed.items():
            if not value:
                continue
            require(value.y == 0, "A transformed physical scalar has an imaginary coefficient")
            terms[powers] = sp.QQ.to_sympy(value.x)
        result = sp.Poly.from_dict(terms, (*FRAME, RADICAL, MU), domain=sp.QQ)
        denominator, integral = result.clear_denoms()
        content, primitive = integral.primitive()
        multiplier = sp.Rational(denominator, content)
        output.append(primitive.as_expr())
        records.append({"inertia_derivative_order": n, "frame_constant_multiplier": str(multiplier),
                        "source_mass_power": record["cleared_mass_power"],
                        "source_constant_multiplier": record["constant_multiplier"],
                        "polynomial": str(primitive.as_expr())})
    return output, records


def export_frame(equations_path, order=8, mass=None, prime=0, method="slimgb", polynomial_mass=False, cover=False, saturate=False):
    expressions, records = frame_generators(equations_path, order)
    require(prime == 0 or sp.isprime(prime) and prime > 3 and pow(3, (prime-1)//2, prime) == prime-1,
            "The chosen finite coefficient field needs h**2-3 irreducible")
    require(mass is None or sp.sympify(mass).is_positive, "The fixed central mass must be positive")
    require(not cover or mass is None and not polynomial_mass and prime == 0,
            "The exact comprehensive frame system uses a free mass parameter in characteristic zero")
    if prime:
        for record in records:
            for key in ("frame_constant_multiplier", "source_constant_multiplier"):
                value = sp.Rational(record[key])
                require(value.p % prime != 0 and value.q % prime != 0, "A frame normalization has a bad modular prime")
        if mass is not None:
            require(mass.is_Rational and mass.p % prime != 0 and mass.q % prime != 0,
                    "The fixed mass is not a nonzero unit at the selected modular prime")
    if mass is not None:
        expressions = [sp.Poly(value.subs(MU, mass), *FRAME, RADICAL, domain=sp.QQ).clear_denoms()[1].primitive()[1].as_expr()
                       for value in expressions]
        declaration = f"ring frame_ring=({prime},h),(Y,X,b,c,w{',z' if saturate else ''}),dp;\nminpoly=h^2-3;\n"
    elif polynomial_mass:
        declaration = f"ring frame_ring=({prime},h),(Y,X,b,c,w{',z' if saturate else ''},m),(dp({6 if saturate else 5}),dp(1));\nminpoly=h^2-3;\n"
    else:
        declaration = f"ring frame_ring=({prime},m),(Y,X,b,c,w{',z' if saturate else ''},h),dp;\n"
    body = ",\n".join(str(value).replace("**", "^").replace("mu", "m") for value in expressions)
    if mass is None and not polynomial_mass:
        body += ",\nh^2-3"
    saturation_factor = "b**2+c**2" if mass is not None else "(b**2+c**2)*mu*(mu+3)*(3*mu+sqrt(3))"
    if saturate:
        body += ",\nz*(b^2+c^2)"+("*m*(m+3)*(3*m+h)" if mass is None else "")+"-1"
    script = declaration+f"short=0;\noption(redSB);\nideal I={body};\n"
    if cover:
        script += ('LIB "grobcov.lib";\nprint("FRAME_COVER_START");\n'
                   'list C=cgsdr(I,"can",2,"out",1,"nonnull",ideal(m),"comment",1);\n'
                   'print("FRAME_COMPREHENSIVE_SYSTEM");C;\n')
    else:
        script += f'print("FRAME_START");\nideal G={method}(I);\nprint("FRAME_BASIS");G;\n'
    if polynomial_mass and mass is None:
        projection = "subst(subst(subst(subst(subst(G[j],Y,0),X,0),b,0),c,0),w,0)"
        if saturate:
            projection = "subst("+projection+",z,0)"
        script += ('print("MASS_ELIMINATION_RELATIONS");\nint j;\nfor(j=1;j<=size(G);j++){\n'
                   f' if({projection}==G[j]){{G[j];}}\n}}\n')
    script += 'print("FRAME_COMPLETED");\nquit;\n'
    return script, {"schema": 1, "source_equations": equations_path.name,
                    "source_sha256": hashlib.sha256(equations_path.read_bytes()).hexdigest(),
                    "characteristic": prime, "order": order, "mass": str(mass) if mass is not None else "mu",
                    "polynomial_mass": polynomial_mass, "frame_generators": records,
                    "comprehensive_system_requested": cover,
                    "saturation_requested": saturate, "saturation_factor": saturation_factor if saturate else None,
                    "saturation_coverage": "On the nonrigid real branch b**2+c**2=rho**2>0; mu>0 and h=sqrt(3)>0 make every additional factor positive",
                    "physical_mean_norm": "rho>0", "frame_variables": "X,Y,b=rho*cos(3*theta),c=rho*sin(3*theta),omega",
                    "definition": "p=rho*cos(theta),q=rho*sin(theta),a=rho*(X*cos(theta)+Y*sin(theta)),t=rho*(Y*cos(theta)-X*sin(theta))",
                    "coverage": "Every nonrigid real candidate has a nonzero mean and therefore a real point in this frame",
                    "division": "Higher derivative remainders are divided only by rho**2, which is positive on the nonrigid branch",
                    "all_positive_masses_proved": False, "generic_unit_alone_proves_all_masses": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--equations", type=Path, default=Path("central_triangle_symbolic_equations.json"))
    parser.add_argument("--order", type=int, default=8)
    parser.add_argument("--mass")
    parser.add_argument("--prime", type=int, default=0)
    parser.add_argument("--method", choices=("std", "slimgb"), default="slimgb")
    parser.add_argument("--polynomial-mass", action="store_true")
    parser.add_argument("--cover", action="store_true")
    parser.add_argument("--saturate", action="store_true")
    parser.add_argument("--script", type=Path, default=Path("audit/central_triangle_frame.sing"))
    parser.add_argument("--output", type=Path, default=Path("central_triangle_frame_certificate.json"))
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--timeout", type=float, default=1800)
    args = parser.parse_args()
    mass = sp.Rational(args.mass) if args.mass is not None else None
    script, data = export_frame(args.equations, args.order, mass, args.prime, args.method, args.polynomial_mass, args.cover, args.saturate)
    args.script.parent.mkdir(parents=True, exist_ok=True)
    args.script.write_text(script)
    data["script_sha256"] = hashlib.sha256(script.encode()).hexdigest()
    data["status"] = "exported"
    args.output.write_text(json.dumps(data, indent=2)+"\n")
    if args.run:
        executable = shutil.which("Singular")
        require(executable is not None, "Install Singular for the frame calculation")
        log = args.script.with_suffix(".log")
        data.update(status="running", output_log=str(log))
        args.output.write_text(json.dumps(data, indent=2)+"\n")
        try:
            with log.open("w") as stream:
                result = subprocess.run([executable, "-q", str(args.script)], stdout=stream, stderr=subprocess.STDOUT, timeout=args.timeout)
            output = log.read_text()
            failed = result.returncode != 0 or re.search(r"^\s*\?", output, flags=re.M) is not None
            complete = "FRAME_COMPLETED" in output
            data.update(status="cas_error" if failed else "incomplete_calculation" if not complete else "modular_diagnostic_completed" if args.prime else "exact_calculation_completed",
                        stdout=output, exit_code=result.returncode)
            basis_part = output.split("FRAME_BASIS", 1)[1].split("MASS_ELIMINATION_RELATIONS", 1)[0].split("FRAME_COMPLETED", 1)[0].strip() if "FRAME_BASIS" in output else ""
            data["unit_basis_found"] = complete and not failed and re.fullmatch(r"G\[1\]=1", basis_part) is not None
        except subprocess.TimeoutExpired:
            data.update(status="timeout", timeout_seconds=args.timeout, partial_stdout=log.read_text())
        args.output.write_text(json.dumps(data, indent=2)+"\n")
    print(f"Saved {args.script}; status {data['status']}")


if __name__ == "__main__":
    main()

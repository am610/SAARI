"""Generate the independent profile's remaining linear and quadratic certificates.

Build each used power by squaring in Z[r]/(H). For every positive row order,
export an integer quotient and carry. Lean checks the product before mapping
it to the physical profile field. Input rows and orders come from the Lean
sources. Run with python-flint, optionally passing --output DIRECTORY.
"""

import argparse
from ast import literal_eval
from math import lcm
from pathlib import Path

from flint import fmpq_poly as Poly

from check_triangle_angular_boundary import SOURCE, boundary_factors, coefficient_row
from generate_triangle_angular_quartic import coefficients, data, divide, module, multiply, norm


PREFIX = "FiniteTriangleIndependentExactAngular"
PARAMS = """{K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0)"""


def boundary(i):
    return ("finiteTriangleScaleBoundaryFactor (triangleChartTNum true a / triangleChartDen true a)\n"
            f"      (triangleChartZNum true a / triangleChartDen true a) {i}")


def source_name(i, k):
    return f"{PREFIX}Factor{i}Power{k}"


def integral_rows(polys):
    return [coefficients(x) for x in polys]


def certificate(result, divisor, exponent, quotient, scale, modulus):
    raw = [Poly([1])]
    for _ in range(exponent):
        raw = multiply(raw, divisor)
    raw = multiply(raw, quotient)
    carry = []
    for left, right in zip(result, raw, strict=True):
        q, r = divmod(scale*left - right, modulus)
        if r:
            raise ArithmeticError("Inexact division by the defining polynomial")
        carry.append(q)
    bound = (scale*norm(integral_rows(result)) + norm(integral_rows(divisor))**exponent * norm(integral_rows(quotient))
             + norm([coefficients(modulus)]) * norm(integral_rows(carry)))
    return integral_rows(carry), len(raw), bound.bit_length()


def proof_args(result, divisor, quotient, carry, weight, power, step, bits):
    return (f"AngularPackedRow.product true a ha {result} {divisor} {quotient} {carry} {weight} {power} {step} (2 ^ {bits})\n"
            + "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
            + "    (by decide +kernel) (by decide +kernel)")


def powers(out, i, low, modulus, exponents):
    scalar = lcm(*(int(v.denom()) for v in low))
    base = [p*scalar for p in low] + [Poly([scalar])]
    cache = {1: base}
    namespace = f"{PREFIX}.Factor{i}"
    module(out, source_name(i,1), ["FiniteTriangleAngularPackedRows"], namespace,
           data("p1", integral_rows(base)) + f"""
theorem normalized {PARAMS} :
    triangleAngularExactRow a p1 = C (({scalar} : ℤ) : K) * {boundary(i)} :=
  AngularPackedRow.normalized true a ha {i} p1 {scalar} (by decide +kernel)

theorem power1 {PARAMS} :
    triangleAngularExactRow a p1 = (triangleAngularExactRow a p1)^1 := (pow_one _).symm""")

    def build(k):
        if k in cache:
            return cache[k]
        half = build(k//2)
        right = base if k%2 else [Poly([1])]
        raw = multiply(multiply(half,half),right)
        result = [v % modulus for v in raw]
        carry, step, bits = certificate(result,half,2,right,1,modulus)
        qname = "p1" if k%2 else "[[1]]"
        product = proof_args(f"p{k}",f"p{k//2}",qname,"carry",1,2,step,bits)
        # The power law is discharged with an abstract ring element, keeping
        # the kernel from unfolding the coefficient data during normalization.
        simpl = ("\n  have hone : triangleAngularExactRow a [[1]] = 1 := by\n"
                 "    simp [triangleAngularExactRow, polynomialOfCoefficients]\n"
                 "  rw [hone, mul_one] at he" if k%2==0 else "")
        congr = "(fun y : K[X] => y^2 * triangleAngularExactRow a p1)" if k%2 else "(fun y : K[X] => y^2)"
        rhs = f"(x^{k//2})^2" + ("*x" if k%2 else "")
        body = (data(f"p{k}",integral_rows(result)) + "\nnamespace Proof" + str(k) + "\n" + data("carry",carry)
                + f"\nend Proof{k}\nopen Proof{k}\n\n"
                + f"""theorem power{k} {PARAMS} :
    triangleAngularExactRow a p{k} = (triangleAngularExactRow a p1)^{k} := by
  have he := {product}
  rw [Int.cast_one, map_one, one_mul] at he{simpl}
  have hp (x : K[X]) : {rhs} = x^{k} := by ring
  exact he.trans ((congrArg {congr} (power{k//2} a ha)).trans (hp _))""")
        module(out, source_name(i,k), [source_name(i,k//2)], namespace, body)
        cache[k] = result
        return result
    for k in exponents:
        if k: build(k)
    return scalar, cache


def generate(out):
    text = (SOURCE/"FiniteTriangleScaleBoundaryWeights.lean").read_text()
    weights = literal_eval(text.split("let data :=",1)[1].split("let rows :=",1)[0].strip().replace("#[","["))[1]
    modulus, factors = boundary_factors(True)
    for i in range(2,6):
        low = factors[i]
        scalar, pows = powers(out,i,low,modulus,{k for group in weights[i] for k in group})
        for j, orders in enumerate(weights[i],3):
            imports, cases = [f"{PREFIX}{j}"], []
            for n,k in enumerate(orders):
                if not k:
                    cases.append("  · exact one_dvd _")
                    continue
                row = coefficient_row("Independent",j,n)
                quotient = row
                for _ in range(k):
                    quotient = divide(quotient,low,modulus)
                quotient = [v/scalar**k for v in quotient]
                weight = lcm(*(int(v.denom()) for v in quotient))
                quotient = [v*weight for v in quotient]
                carry, step, bits = certificate(row,pows[k],1,quotient,weight,modulus)
                name = f"{PREFIX}{j}Factor{i}Row{n}"
                imports.append(name)
                local_ns = f"Row{j}Factor{i}_{n}"
                product = proof_args(f"row{j}_{n}",f"Factor{i}.p{k}","quotient","carry",weight,1,step,bits)
                body = ("namespace "+local_ns+"\n\n"+data("quotient",integral_rows(quotient))+"\n"+data("carry",carry)
                        +f"\nend {local_ns}\n\nopen {local_ns}\n\n"
                        +f"""theorem factor{i}_row{j}_{n} {PARAMS} :
    {boundary(i)} ^ {k} ∣ triangleAngularExactRow a row{j}_{n} := by
  apply AngularPackedRow.dvd_of_product _ _ (triangleAngularExactRow a Factor{i}.p{k})
    (triangleAngularExactRow a quotient) {k} {weight} (({scalar} : ℤ)^{k}) (by decide)
  · rw [Factor{i}.power{k} a ha, Factor{i}.normalized a ha, mul_pow, Int.cast_pow, map_pow]
  · simpa only [pow_one] using ({product})""")
                module(out,name,[source_name(i,k),f"{PREFIX}{j}Row{n}"],PREFIX,body)
                cases.append(f"  · exact factor{i}_row{j}_{n} a ha")
            body = (f"theorem g{j}_factor{i}_orders {PARAMS} (n : ℕ) (hn : n ≤ {len(orders)-1}) :\n"
                    +f"    {boundary(i)} ^ triangleAngularBoundaryOrder true {i} {j-3} n ∣ (g{j} a).coeff n := by\n"
                    +f"  rw [g{j}, coeff_polynomialOfCoefficients]\n  interval_cases n\n"+"\n".join(cases))
            module(out,f"{PREFIX}{j}Factor{i}Orders",imports,PREFIX,body)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",default=SOURCE,type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    generate(args.output)

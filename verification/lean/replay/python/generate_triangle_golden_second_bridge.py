"""Relate the eight normalized golden coefficients to the integral second-jet rows.

Read the checked GoldenPolynomialIdentityExpr definitions, recover their common
quotient, and export a profile-polynomial carry proving its boundary factorization.
Lean independently checks the integer identities and the coefficient scales.
"""
import ast
import re
from math import lcm
from pathlib import Path
from flint import fmpq_poly as Poly
from check_triangle_angular_boundary import SOURCE, boundary_factors
from generate_triangle_quadratic_jet_replay import carry_rows, coeff_data, module, multiply

base = 'FiniteTriangleGoldenSecondNormalization'
jets = 'FiniteTriangleGoldenQuadraticInput'
ns = 'GoldenSecondNumerator'
params = '{K : Type*} [Field K] [CharZero K] (a q : K)\n    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0)'
pairs = [(4,0),(4,1),(4,2),(5,0),(5,1),(5,2),(6,0),(7,0)]
profile, factors = boundary_factors(False)
powers = [13,13,14,10,8,8,13]
raw = [Poly([1])]
expr = '(.rows [[1]])'
for idx, (low, exponent) in enumerate(zip(factors, powers, strict=True)):
    den = lcm(*(int(x.denom()) for x in low))
    fac = [x * den for x in low] + [Poly([den])]
    for _ in range(exponent):
        raw = multiply(raw, fac)
    name = 'factor2' if idx == 2 else jets+'.factor'+str(idx)
    expr = f'(.mul {expr} (.pow (.rows {name}) {exponent}))'

def parse_quotient(text):
    match = re.search(r'private noncomputable def quotient [^\n]*?:= .coeffs (\[[^\n]*?\]) (\[[^\n]*?\])', text)
    x,y = (ast.literal_eval(v) for v in match.groups())
    return [Poly([x[i] if i<len(x) else 0,y[i] if i<len(y) else 0]) for i in range(max(len(x),len(y)))]

qrows = parse_quotient((SOURCE/(base+'40.lean')).read_text())
carry = carry_rows(qrows, raw, profile)
pre = '''private def numerator : GoldenPolynomialIdentityExpr → GoldenPolynomialIdentityExpr
  | .mul x _ => x
  | x => x

private def divisor : GoldenPolynomialIdentityExpr → GoldenPolynomialIdentityExpr
  | .mul _ y => y
  | x => x

noncomputable def common := divisor FiniteTriangleGoldenSecondNormalization40.right

def factor2 : List (List ℤ) := [[1,-1],[1]]
'''
checks = f'''theorem common_factorization {params} :
    common.evaluateAt (Int.castRingHom K) a q = value a q {expr} := by
  rw [← GoldenJetRowConversion.evaluate_convert]
  apply packed_value_eq a q [-1,-1,1] ha _ _ (.rows factorizationCarry) 180 (2^768)
  all_goals decide +kernel
'''
old = (SOURCE/(jets+'BoundaryNonzero.lean')).read_text()
proof = old.split('  intro t z hb\n')[1].split('  have h := boundary_identity')[0]
proof = proof.replace('  have h3 :', '''  have h2 : (triangleAngularExactRow a factor2).eval q ≠ 0 := by
    have he : triangleAngularExactRow a factor2 = C ((1 : ℤ) : K) * finiteTriangleScaleBoundaryFactor t z 2 :=
      AngularPackedRow.normalized false a ha 2 factor2 1 (by decide +kernel)
    rw [he, eval_mul, eval_C]
    exact mul_ne_zero (by norm_num) (hn 2)
  have h3 :''')
nonzero='(one_ne_zero : (1 : K) ≠ 0)'
for i,k in enumerate(powers):
    nonzero = f'(mul_ne_zero {nonzero} (pow_ne_zero {k} h{i}))'
checks+=f'''
open {jets} in
theorem common_ne_zero {params} :
    let t := triangleChartTNum false a / triangleChartDen false a
    let z := triangleChartZNum false a / triangleChartDen false a
    (finiteTriangleScaleBoundary t z).eval q ≠ 0 → common.evaluateAt (Int.castRingHom K) a q ≠ 0 := by
  intro t z hb
{proof}  rw [common_factorization a q ha]
  simp only [value_mul, value_pow, value_scalar, Int.cast_one]
  simp only [value_rows]
  exact {nonzero}
'''
body=[pre,coeff_data('factorizationCarry',carry),checks]
for index,(h,w) in enumerate(pairs):
    name = base+str(h)+str(w)
    buf=(SOURCE/(name+'.lean')).read_text()
    assert parse_quotient(buf)==qrows
    scale=int(re.search(r'def coefficientScale : ℕ := (\d+)',buf)[1])
    row=jets+'.jet2'+'CBA'[w]+'_'+str(h-4)
    body.append(f'''theorem row{index} {params} :
    (860934420 : K) * (goldenSecondPotentialNormalizationReplayTerm (Rat.castHom K) a q true {index}).2.2 =
      common.evaluateAt (Int.castRingHom K) a q * (triangleAngularExactRow a {row}).eval q := by
  have hnum : value a q (.mul (.rows [[860934420]]) (GoldenJetRowConversion.convert (numerator {name}.right))) =
      value a q (.mul (.rows [[{scale}]]) (.rows {row})) := by
    apply packed_value_eq a q [-1,-1,1] ha _ _ (.rows []) 128 (2^384)
    all_goals decide +kernel
  simp only [value_mul, value_scalar, GoldenJetRowConversion.evaluate_convert] at hnum
  rw [value_rows] at hnum
  have he : {name}.right.evaluateAt (Int.castRingHom K) a q =
      (numerator {name}.right).evaluateAt (Int.castRingHom K) a q * common.evaluateAt (Int.castRingHom K) a q := by rfl
  change (860934420 : K) * ((Rat.castHom K) (({scale} : ℚ)⁻¹) * {name}.right.evaluateAt _ a q) = _
  rw [he, map_inv₀]
  norm_num only [map_ofNat, Int.cast_ofNat] at hnum ⊢
  linear_combination (({scale} : K)⁻¹ * common.evaluateAt (Int.castRingHom K) a q) * hnum''')
module(SOURCE/'FiniteTriangleGoldenSecondNumeratorRows.lean',
       ['FiniteTriangleGoldenJetRowConversion',jets+'BoundaryNonzero','FiniteTriangleGoldenSecondNormalization'],ns,'\n\n'.join(body))

"""Export the polynomial resultant for a quadratic and a quartic angular jet.

Generate the universal formula, then the profile-specific data for orders 4
and 5. Lean checks the identity at 23 distinct scales by exact bivariate
arithmetic, then interpolates in the scale. The normalized second jet, slope
boundary and the recorded angular polynomials are shared with the other checks.
"""

import argparse
from pathlib import Path
import re
from flint import fmpz_mpoly_ctx
from sympy import Poly as SymPoly, resultant, symbols
from check_triangle_angular_boundary import SOURCE, boundary_factors, coefficient_row
from generate_triangle_quadratic_jet_replay import (read_jet,coeff_data,val,module,carry_rows,coefficients)
from flint import fmpq_poly as Poly
from math import lcm,prod


VARS='a b c d e f g j'.split()
SYMS=symbols(' '.join(VARS))
ANGLE=symbols('angle')
A,B,C,D,E,F,G,J=SYMS
FORM=SymPoly(resultant(A*ANGLE**2+B*ANGLE+C,D*ANGLE**4+E*ANGLE**3+F*ANGLE**2+G*ANGLE+J,ANGLE),*SYMS).terms()
CTX=fmpz_mpoly_ctx.get(('q','al'))


def formula_source(out):
    expressions=[]; baseproofs=[]; combined_proof=''
    # Build each monomial and its degree bound from the same powers.
    for n,(exps,weight) in enumerate(FORM):
        parts=[(v,k) for v,k in zip(VARS,exps,strict=True) if k]
        x=''; e=''; proof=''
        for v,k in parts:
            xp=v if k==1 else f'({v}^{k})'
            ep=v if k==1 else f'(.pow {v} {k})'
            de=f'h{v}' if k==1 else f'(natDegree_pow_le_of_le {k} h{v})'
            x=f'({x}*{xp})' if x else xp
            e=f'(.mul {e} {ep})' if e else ep
            proof=f'(natDegree_mul_le.trans (Nat.add_le_add {proof} {de}))' if proof else de
        baseproofs.append(f'  have t{n} : ({x}).natDegree ≤ 22 := {proof}')
        times=abs(int(weight))
        xx,ee,dd=x,e,f't{n}'
        for _ in range(1,times):
            xx=f'({xx}+{x})';ee=f'(.add {ee} {e})';dd=f'((natDegree_add_le _ _).trans (max_le {dd} t{n}))'
        if not expressions:
            assert weight>0; full=xx; full_e=ee; combined_proof=dd
        elif weight>0:
            full=f'({full}+{xx})';full_e=f'(.add {full_e} {ee})';combined_proof=f'((natDegree_add_le _ _).trans (max_le {combined_proof} {dd}))'
        else:
            full=f'({full}-{xx})';full_e=f'(subExpr {full_e} {ee})';combined_proof=f'((natDegree_sub_le _ _).trans (max_le {combined_proof} {dd}))'
        expressions.append(xx)
    args=' '.join(VARS)
    vals=' '.join('(value r q '+v+')' for v in VARS)
    decls='\n    '.join(f'(h{v} : {v}.natDegree ≤ {3 if i<3 else 5})' for i,v in enumerate(VARS))
    body=f'''def quarticResultant {{R : Type*}} [CommRing R] ({args} : R) : R :=
  {full}

def quarticExpr ({args} : BivariateIdentityExpr) : BivariateIdentityExpr :=
  {full_e}

theorem value_quartic {{K : Type*}} [Field K] (r q : K) ({args} : BivariateIdentityExpr) :
    value r q (quarticExpr {args}) = quarticResultant {vals} := by
  simp only [quarticExpr, quarticResultant, subExpr, value_add, value_mul, value_pow, value_scalar,
    Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg]

theorem quartic_zero {{K : Type*}} [Field K] ({args} w : K)
    (h2 : a*w^2+b*w+c = 0) (h4 : d*w^4+e*w^3+f*w^2+g*w+j = 0) :
    quarticResultant {args} = 0 := by
  have hc : c = -(a*w^2+b*w) := by linear_combination h2
  have hj : j = -(d*w^4+e*w^3+f*w^2+g*w) := by linear_combination h4
  rw [hc, hj, quarticResultant]
  ring

theorem quartic_degree {{K : Type*}} [Field K] {{{args} : K[X]}}
    {decls} :
    (quarticResultant {args}).natDegree ≤ 22 := by
{chr(10).join(baseproofs)}
  exact {combined_proof}'''
    rows=' '.join(VARS)
    inputs=' '.join(f'(atScale h {v})' for v in VARS)
    ps=' '.join(f'(QuadraticJetReplay.scalePolynomial r q {v})' for v in VARS)
    lens='\n    '.join(f'(h{v} : {v}.length ≤ {4 if i<3 else 6})' for i,v in enumerate(VARS))
    ds=' '.join(f'(scale_degree _ _ _ {3 if i<3 else 5} h{v})' for i,v in enumerate(VARS))
    body+=f'''

theorem assemble24 {{K : Type*}} [Field K] [CharZero K] (r q : K) ({rows} recorded : List (List (List ℤ)))
    (boundary : List (List ℤ)) (L R : ℤ)
    {lens} (hr : recorded.length ≤ 15)
    (hs : ∀ i : Fin 23, let h : ℤ := i.val
      value r q (.mul (.rows [[L]]) (quarticExpr {inputs})) =
      value r q (.mul (.rows [[R]]) (.mul (.pow (.rows boundary) 2) (atScale h recorded)))) :
    C (L : K) * quarticResultant {ps} =
      C ((R : K) * (triangleAngularExactRow r boundary).eval q ^ 2) * QuadraticJetReplay.scalePolynomial r q recorded := by
  apply interpolate _ _ 22
  · apply (natDegree_C_mul_le _ _).trans
    exact quartic_degree {ds}
  · exact (natDegree_C_mul_le _ _).trans ((scale_degree _ _ _ 14 hr).trans (by decide))
  · intro i
    have hh := hs i
    dsimp only at hh
    simp only [value_mul, value_quartic, atScale_value, value_scalar, value_pow, Int.cast_natCast] at hh
    rw [value_rows] at hh
    simpa only [quarticResultant, eval_pow, eval_mul, eval_add, eval_sub, eval_C, mul_assoc] using hh'''
    module(out/'FiniteTriangleQuarticJetReplay.lean',['FiniteTriangleQuadraticJetReplay'],'QuarticJetReplay',body)


def mp(xs):
    return CTX.from_dict({(j,k):int(c) for j,p in enumerate(xs) for k,c in enumerate(p) if c})


def dense(poly):
    d=poly.to_dict()
    ans=[Poly([]) for _ in range(max((q for q,k in d),default=0)+1)]
    for (q,k),v in d.items():ans[q][k]=int(v)
    return ans


def generate(out,inputs,profile,order):
    m=profile=='independent'; mode='true' if m else 'false'; prof=profile.capitalize()
    ns=f'FiniteTriangle{prof}JetPair{order}'; baseNS=f'FiniteTriangle{prof}QuadraticInput'; exact=f'FiniteTriangle{prof}ExactAngular'
    source=(inputs/f'{profile}6.sing').read_text().splitlines()
    jets={i:read_jet(next(t for t in source if t.startswith(f'poly f{i}=')).split('=',1)[1].removesuffix(';'),2 if i==2 else 4) for i in (2,order)}
    H,fs=boundary_factors(m)
    ps=[2,2,0,8,8,8,1]
    raw=CTX.constant(1);den=1
    for f,k in zip(fs,ps,strict=True):
        s=lcm(*(int(x.denom()) for x in f));den*=s**k
        if k:raw*=mp([v*s for v in f]+[Poly([s])])**k
    bound=mp([v%H for v in dense(raw)])
    num,div={(False,4):(1,29295685125),(False,5):(1,430467210000),(True,4):(16,3661960640625),(True,5):(1,10761680250000)}[m,order]
    lhs=den**2*div;rhs=jets[2][0]**4*jets[order][0]**2*num
    data=[];names=[f'{baseNS}.jet2{c}' for c in 'ABC']
    for c,rows in zip('ABCDE',jets[order][1],strict=True):
        name=f'jet{order}{c}';names.append(name);parts=[]
        for h,row in enumerate(rows):
            dn=name+'_'+str(h);parts.append(dn);data.append(coeff_data(dn,row))
        data.append(f'def {name} : List (List (List ℤ)) := ['+', '.join(parts)+']')
    data.append(f'def recorded : List (List (List ℤ)) := ['+', '.join(f'{exact}.row{order}_{n}' for n in range(15))+']')
    args=' '.join('(atScale h '+n+')' for n in names)
    data.append(f'def left (h : ℤ) : BivariateIdentityExpr := .mul (.rows [[{lhs}]]) (QuarticJetReplay.quarticExpr {args})')
    data.append(f'def right (h : ℤ) : BivariateIdentityExpr := .mul (.rows [[{rhs}]]) (.mul (.pow (.rows {baseNS}.boundaryRows) 2) (atScale h recorded))')
    data.append(f'def rightClearing : ℕ := {jets[order][0]}')
    module(out/(ns+'Data.lean'),['FiniteTriangleQuarticJetReplay',baseNS+'Data',exact+str(order)],ns,'\n\n'.join(data))
    recorded=[coefficient_row(prof,order,h) for h in range(15)]
    modulus='['+', '.join(str(int(c)) for c in H)+']'
    params=f'{{K : Type*}} [Field K] [CharZero K] (a q : K)\n    (ha : (triangleTerminalProfilePolynomial {mode}).eval₂ (Int.castRingHom K) a = 0)'
    for h in range(23):
        vv=[mp(val(rr,h)) for j in (2,order) for rr in jets[j][1]]
        powers=[[v**k for k in range(5)] for v in vv]
        value=sum((int(weight)*prod(pp[k] for k,pp in zip(exps,powers,strict=True) if k) for exps,weight in FORM),CTX.constant(0))
        diff=lhs*value-rhs*bound**2*mp(val(recorded,h))
        carry=carry_rows(dense(diff),[],H)
        cn=f'carry{h}'
        carry_data, expr = coeff_data(cn,carry), f"(.rows {cn})"
        checker = "packed_value_eq_balanced" if m else "packed_value_eq"
        body=carry_data+f'''\ntheorem sample{h} {params} : value a q (left {h}) = value a q (right {h}) := by
  apply {checker} a q {modulus} ha (left {h}) (right {h}) {expr} 384 (2^{896 if m else 768})
  all_goals decide +kernel'''
        module(out/(ns+f'Sample{h}.lean'),(['FiniteTriangleBalancedPackedJets'] if m else [])+[ns+'Data'],ns,body)
    ps=' '.join('(QuadraticJetReplay.scalePolynomial a q '+n+')' for n in names)
    sample='\n'.join(f'  · exact sample{i} a q ha' for i in range(23))
    body=f'''theorem numerator_identity {params} :
    C (({lhs} : ℤ) : K) * QuarticJetReplay.quarticResultant {ps} =
      C ((({rhs} : ℤ) : K) * (triangleAngularExactRow a {baseNS}.boundaryRows).eval q ^ 2) *
        QuadraticJetReplay.scalePolynomial a q recorded := by
  apply QuarticJetReplay.assemble24 a q {' '.join(names)} recorded {baseNS}.boundaryRows {lhs} {rhs}
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro i
  fin_cases i
{sample}'''
    module(out/(ns+'.lean'),[ns+f'Sample{h}' for h in range(23)],ns,body)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('directory',type=Path)
    p.add_argument('--profile',choices=['golden','independent']);p.add_argument('--order',type=int,choices=(4,5))
    p.add_argument('--output',type=Path,default=SOURCE);p.add_argument('--formula',action='store_true')
    a=p.parse_args()
    if a.formula:formula_source(a.output)
    else:generate(a.output,a.directory,a.profile,a.order)

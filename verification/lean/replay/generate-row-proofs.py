from pathlib import Path
import sys
root=Path('SaariVerification')
scale,angle,order=map(int,sys.argv[1:4])
tag=f'FiniteTriangleIndependentScale{scale}Angle{angle}Jet'
ns=f'SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale{scale}Angle{angle}'
head=f'namespace {ns}\nopen TriangleJetCoefficients\nnoncomputable section\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
fields=['x','y','wPlus','wMinus','r','e']
for i in range(order+1):
    right=f'(ofSeed (seedAt {scale-1} {angle})).rowAt 0' if i==0 else f'(stepWith scalars (seedAt {scale-1} {angle}) (ofReplayTable table) {i-1}).rowAt {i}'
    stem=f'row{i}_check'
    checks=[]
    eq='''apply PowerDenominatorFraction.eq_of_aligned
    apply ProfileSlope.eq_of_sample (w := radius) (b := radix) (by decide +kernel) (by decide +kernel)
    all_goals decide +kernel'''
    for f in fields:
        if f in ['wPlus','wMinus']:
            checks.append('  · '+eq)
        else:
            checks.append('  · apply Prod.ext\n    · '+eq.replace('\n    ','\n      ')+'\n    · apply Prod.ext <;> (\n        '+eq.replace('\n    ','\n        ')+')')
    body=f'theorem {stem} : (ofReplayTable table).rowAt {i} = {right} := by\n  apply row_eq\n'+'\n'.join(checks)
    (root/f'{tag}Row{i}.lean').write_text(f'import SaariVerification.{tag}Data\n\n{head}\n{body}\nend\nend {ns}\n')

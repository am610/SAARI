from pathlib import Path
import sys
h,t=map(int,sys.argv[1:3])
src=Path('SaariVerification'); tag=f'FiniteTriangleIndependentScale{h}Angle{t}Jet'
ns=f'SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale{h}Angle{t}'
def write(name,body):
    p=src/(name+'.lean')
    if not p.exists() or p.read_text()!=body:p.write_text(body)
s=(src/(tag+'Local2Positions.lean')).read_text()
a=s.index('theorem local2_x');b=s.index('theorem local2_y');e=s.index('\nend\n',b)
write(tag+'Local2NonresonantPositions',s[:a]+s[b:])
v=s[:b]+s[e:]
v=v.replace('theorem local2_x','theorem affine_local2_x').replace('import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck','import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck\nimport SaariVerification.FiniteTriangleIndependentAffineSeed')
v=v.replace('  fin_cases i',f'  change (seedAt {h-1} {t}).x₂ i = _\n  rw [seedAt_x2_affine]\n  fin_cases i')
write(tag+'Local2AffineX',v)
group=tag+'Local2Certified'
imports='\n'.join('import SaariVerification.'+tag+'Local2'+v for v in ['PairingX','NonresonantPositions','Inner','Exterior'])
write(group,imports+f'''

namespace {ns}
open TriangleJetCoefficients
theorem certified2_row : (ofReplayTable table).rowAt 2 =
    (stepWith scalars (seedAt {h-1} {t}) (ofReplayTable table) 1).rowAt 2 := by
  rw [stepWith_eq_of_localTerms _ _ _ _ pairing_local2_x local2_y local2_wPlus local2_wMinus local2_r local2_e]
end {ns}
''')
r1,f1=('Row1','row1_check') if (src/(tag+'Row1.lean')).is_file() and h==1 and t==0 else ('Local1','local1_row')
n=f'FiniteTriangleIndependentIntegerOrder2Scale{h}Angle{t}Prefix'
imports='\n'.join('import SaariVerification.'+x for x in ['FiniteTriangleIndependentPotentialPrefix',tag+'Row0',tag+r1,group,tag+'Local3Positions',tag+'Local3Inner',tag+'Potential2Assembly'])
write(n,imports+f'''

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
open TriangleJetCoefficients Scale{h}Angle{t}
theorem prefix_order2_scale{h}_angle{t} : lhs 0 {h-1} {t} = rhs 0 {h-1} {t} := by
  apply cell_of_inner_prefix 0 {h-1} {t} table
  · apply replay_of_rows {h-1} {t} table 2 row0_check
    intro m hm
    interval_cases m
    · exact {f1}
    · exact certified2_row
  · exact local3_x
  · exact local3_y
  · exact local3_r
  · exact potential2_assembled
end SaariVerification.IndependentPhysicalShape.IntegerGrid
''')
parts=[tag+'Potential2'+s for s in ('Archive','Product','Sum')]
write(tag+'Potential2Assembly','\n'.join('import SaariVerification.'+p for p in parts)+f'''

namespace {ns}
open TriangleJetCoefficients
theorem potential2_assembled : multiplierValue 0 * ((rational (({h-1} : ℚ)+1))^3 *
    (ofReplayTable table).potentialCoeff 2) = rhs 0 {h-1} {t} := by
  rw [← denseMultiplier2_eq,potential2_Sum,potential2_Product,← compactRhs_eq,potential2_Archive]
end {ns}
''')

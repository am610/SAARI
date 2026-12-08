from pathlib import Path
import sys
h,t=map(int,sys.argv[1:3]);tag=f'FiniteTriangleIndependentScale{h}Angle{t}Jet'
src=Path('SaariVerification');ns=f'SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale{h}Angle{t}'
r1,thm=('Row1','row1_check') if (h,t)==(1,0) else ('Local1','local1_row')
imports=[tag+'Row0',tag+r1,tag+'Local2NonresonantPositions','FiniteTriangleIndependentCheckedResonance']
source='\n'.join('import SaariVerification.'+p for p in imports)+f'''

namespace {ns}
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem prefix1_checked : AgreeThrough 1 (ofReplayTable table) (calculateWith scalars (seedAt {h-1} {t}) 1) := by
  apply replay_of_rows {h-1} {t} table 1 row0_check
  intro m hm
  interval_cases m
  exact {thm}

theorem known_local2_x (i : Fin 3) :
    (localTerms scalars (seedAt {h-1} {t}) (ofReplayTable table) 1).x i = (ofReplayTable table).x i 2 := by
  change (seedAt {h-1} {t}).x₂ i = _
  rw [seedAt_x2_of_table {h-1} {t} table prefix1_checked local2_y local2_wPlus local2_wMinus]
  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel

end {ns}
'''
p=src/(tag+'Local2KnownX.lean')
if not p.exists() or p.read_text()!=source:p.write_text(source)

"""Generate the higher-order Newtonian prefix and potential proofs for one simplex point."""
from pathlib import Path
import sys,subprocess
h,t=map(int,sys.argv[1:3]);l=Path(__file__).parent.resolve();src=Path('SaariVerification')
tag=f'FiniteTriangleIndependentScale{h}Angle{t}Jet';ns=f'SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale{h}Angle{t}';ig='SaariVerification.IndependentPhysicalShape.IntegerGrid'
def write(mod,imports,body,namespace=ns):
    data='\n'.join('import SaariVerification.'+m for m in imports)+f'\n\nnamespace {namespace}\nopen TriangleJetCoefficients\n'+body+f'\nend {namespace}\n'
    p=src/(mod+'.lean')
    if not p.exists() or p.read_text()!=data:p.write_text(data)
seed=f'(seedAt {h-1} {t})'
r1,f1=('Row1','row1_check') if (h,t)==(1,0) else ('Local1','local1_row')
p3=f'''theorem high_prefix3 : AgreeThrough 3 (ofReplayTable highTable) (calculateWith scalars {seed} 3) := by
  apply append_verified_prefix scalars {seed} table #[row4,row5,row6] 3 (by decide)
  apply replay_of_rows {h-1} {t} table 3 row0_check
  intro m hm
  interval_cases m
  · exact {f1}
  · exact certified2_row
  · rw [stepWith_eq_of_localTerms _ _ _ _ staged3_x staged3_y staged3_wPlus staged3_wMinus local3_r local3_e]'''
write(tag+'HighPrefix3',[tag+p for p in ['HighData','Row0',r1,'Local2Certified','Local3DensePositions','Local3Inner','Local3Exterior']],p3)
last = int(sys.argv[3])
for k in range(3, last + 1):
    j=k+1; loc=tag+f'Local{j}Dense'
    subprocess.run([sys.executable,l/'make-dense-positions.py',str(h),str(t),str(j)],check=True)
    for p,f in [('Inner','r'),('Exterior','e')]:
        mod=loc+p
        names=[loc+f.upper()+str(i) for i in range(3)]
        check='\n'.join(f'  · exact dense{j}_{f}{i}' for i in range(3))
        write(mod,names,f'theorem staged{j}_{f} (i : Fin 3) : (localTerms scalars {seed} (ofReplayTable highTable) {k}).{f} i = (ofReplayTable highTable).{f} i {j} := by\n  fin_cases i\n'+check)
    if k<5:
        write(tag+f'HighPrefix{j}',[tag+f'HighPrefix{k}',loc+'Positions',loc+'Inner',loc+'Exterior'],f'''theorem high_prefix{j} : AgreeThrough {j} (ofReplayTable highTable) (calculateWith scalars {seed} {j}) := by
  apply extend_verified_row scalars {seed} (ofReplayTable highTable) {k} high_prefix{k}
  rw [stepWith_eq_of_localTerms _ _ _ _ staged{j}_x staged{j}_y staged{j}_wPlus staged{j}_wMinus staged{j}_r staged{j}_e]''')
    if k != last:
        continue
    pot=tag+f'Potential{k}'
    write(pot+'Assembly',[pot+p for p in ['Archive','Product','Sum']],f'''theorem potential{k}_assembled : multiplierValue {k-2} * ((rational (({h-1} : ℚ)+1))^{k+1} *
    (ofReplayTable highTable).potentialCoeff {k}) = rhs {k-2} {h-1} {t} := by
  rw [← denseMultiplier{k}_eq,potential{k}_Sum,potential{k}_Product,← compactRhs_eq,potential{k}_Archive]''')
    cell=f'FiniteTriangleIndependentIntegerOrder{k}Scale{h}Angle{t}'
    write(cell+'Prefix',['FiniteTriangleIndependentPotentialPrefix',tag+f'HighPrefix{k}',loc+'Positions',loc+'Inner',pot+'Assembly'],f'''open Scale{h}Angle{t}
theorem prefix_order{k}_scale{h}_angle{t} : lhs {k-2} {h-1} {t} = rhs {k-2} {h-1} {t} :=
  cell_of_inner_prefix {k-2} {h-1} {t} highTable high_prefix{k} staged{j}_x staged{j}_y staged{j}_r potential{k}_assembled''',ig)

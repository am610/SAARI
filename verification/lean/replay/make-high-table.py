"""Append rows four to six to the existing symbolic Newtonian table."""
from pathlib import Path
from tempfile import TemporaryDirectory
from generate_triangle_independent_jet_checkpoints import write_table
import sys
l=Path(__file__).parent.resolve()
h,w=map(int,sys.argv[1:3]);tag=f'FiniteTriangleIndependentScale{h}Angle{w}Jet';src=Path('SaariVerification')
p=src/(tag+'HighData.lean')
if p.is_file():
    sys.exit(0)
with TemporaryDirectory() as d:
    output=Path(d)/'table.lean'
    write_table(h,w,6,output)
    full=output.read_text()
low=(src/(tag+'Data.lean')).read_text()
assert full[full.index('def row0'):full.index('def row4')]==low[low.index('def row0'):low.index('def table')]
start=full[:full.index('def row0')].replace('SaariVerification.FiniteTriangleIndependentCheckpointData','SaariVerification.'+tag+'Data')
tail=full[full.index('def row4'):]
tail=tail.replace('def table : Array (Row Frac) := #[row0,row1,row2,row3,row4,row5,row6]','def highTable : Array (Row Frac) := table ++ #[row4,row5,row6]')
assert 'def highTable ' in tail
def write(path,text):
    if path.exists() and path.read_text()==text:return
    from tempfile import NamedTemporaryFile
    with NamedTemporaryFile(mode='w',dir=path.parent,prefix='.lean-stage-',delete=False) as tmp:
        tmp.write(text); saved=Path(tmp.name)
    saved.chmod(0o660)
    saved.replace(path)
if (h,w)==(1,0):
    write(p,start+tail)
else:
    close=full[full.index('end\nend '):]
    for degree in [4,5,6]:
        a=full.index(f'def row{degree}'); b=full.index('def table' if degree==6 else f'def row{degree+1}')
        write(src/(tag+f'HighRow{degree}.lean'),start+full[a:b]+close)
    imports='\n'.join(f'import SaariVerification.{tag}HighRow{degree}' for degree in [4,5,6])
    assembled=start[start.index('namespace '):]+tail[tail.index('def highTable'):]
    write(p,imports+'\n\n'+assembled)

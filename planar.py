"""Check all vector lags. Emit explicit disjoint pairs and Lean 4 inputs."""
from pathlib import Path
import csv
from collections import Counter
from itertools import product,combinations
from math import comb
import sys
if not __debug__: raise RuntimeError("Enable assertions.")
sys.set_int_max_str_digits(0)
ROOT = Path(__file__).resolve().parent
OUT = Path(sys.argv[1]) if len(sys.argv)>1 else Path('.')
S = [0,1,2,3,5,6,7,16,18,19,20,26,27,28,29]
C = [0,1,2,3,4,5,8,12,13,17,21,22,26,27,28]
def pairs(layout,d,e):
    used=set()
    found=[]
    for x,y in sorted(layout,reverse=(d,e)<(0,0)):
        p=(x,y)
        q=(x+d,y+e)
        if q in layout and p not in used and q not in used:
            used.update((p,q))
            found.append((p,q))
    return found

def code(p): return 30*p[0]+p[1]

def verify(layout,n,name,export):
    W=n+3
    assert all(0<=x<W and 0<=y<W for x,y in layout)
    rows=[]
    freq=Counter()
    edges=[]
    for d in range(n+1):
        row=0
        for e in range(-n,n+1):
            if (d,e)==(0,0):continue
            matches=pairs(layout,d,e)
            if (d,e)>(0,0): freq[len(matches)]+=1
            a=matches[:9]
            assert len(a)==9
            assert len({z for p,q in a for z in (p,q)})==18
            for j,(p,q) in enumerate(a):
                assert p in layout and q in layout and (q[0]-p[0],q[1]-p[1])==(d,e)
                if (d,e)>(0,0): edges.append((d,e,j,*p,*q))
            block=sum((code(p)+1024*code(q))<<(20*j) for j,(p,q) in enumerate(a))
            row += block << (180*(e+27))
        rows.append(row)
    print(f'{name}: {len(layout)} sites, radius {n}, {2*sum(freq.values())} signed displacements, minimum {min(freq)} disjoint pairs, {2*freq[9]} signed displacements attain it.')
    assert sum(freq.values())*2==(2*n+1)**2-1 and min(freq)==9
    if not export:return
    with (OUT/(name+'.csv')).open('w',newline='') as out:
        w=csv.writer(out)
        w.writerow(['dx','dy','number','start_x','start_y','end_x','end_y'])
        w.writerows(edges)
    return rows

def force(n):
    # At lag n on [0,n+3), all three start and end positions are forced.
    # Any smaller feasible set could be extended to 14 by adding marks.
    width=n+3
    total=0
    fixed=7|(7<<n)
    for a in combinations(range(3,n),8):
        total+=1
        s=fixed+sum(1<<x for x in a)
        assert any((s&(s>>d)).bit_count()<3 for d in range(n-1,0,-1)),a
    assert total==comb(width-6,8)
    print(f'M_3({n}) >= 15. Checked {total:,} endpoint-forced candidates of size 14.')

def concrete(marks,n):
    name=f'planar{marks}'
    layout={tuple(map(int,line.split())) for line in (ROOT/(name+'.txt')).read_text().splitlines()}
    assert len(layout)==marks
    print('Row sizes:',[sum(x==i for x,y in layout) for i in range(n+3)])
    rows=verify(layout,n,name,True)
    mask=sum(1<<code(p) for p in layout)
    rows += [0]*(28-len(rows))
    r=','.join(str(v) for v in rows)
    # The generic checker uses the bias 27 for either grid size.
    if n in (26,27):
        src=f"""import PanelCheck
namespace Ruler.Square{n}
open Ruler.Square
def layoutMask : Nat := {mask}
private def pairs : List Nat := [{r}]
set_option maxRecDepth 8000
set_option maxHeartbeats 20000000
private theorem checked : valid layoutMask {n} pairs = true := by decide +kernel
private theorem room : fits layoutMask {n+3} = true := by decide +kernel
def field : List Point := sites layoutMask
theorem planar{marks} : field.Nodup ∧ field.length = {marks} ∧
    (∀ z ∈ field, z.1 < {n+3} ∧ z.2 < {n+3}) ∧
    RectRobust (· ∈ field) 9 {n} {n} ∧ ¬ RectRobust (· ∈ field) 10 {n} {n} := by
  refine ⟨uniq _, by decide +kernel, fits_ok room, sound (by decide) checked, ?_⟩
  intro bad
  have := corner_bound (g:=3) (h:=3) (a:={n}) (b:={n}) (fits_ok room) (by decide) bad
  omega

theorem radius_limit (T : Point → Prop) (fit : ∀ z, T z → z.1 < {n+3} ∧ z.2 < {n+3}) :
    ¬ RectRobust T 9 {n+1} {n+1} := by
  intro bad
  have := corner_bound (g:=2) (h:=2) (a:={n+1}) (b:={n+1}) fit (by decide) bad
  omega

#print axioms planar{marks}
#print axioms radius_limit
end Ruler.Square{n}
"""
        (OUT/f'Square{n}.lean').write_text(src)

if __name__=='__main__':
    concrete(218,27)
    concrete(211,26)
    for axis,n in [(C,26),(S,27)]:
        assert len(set(axis))==15 and min(axis)==0 and max(axis)==n+2
        assert min(sum(x+d in axis for x in axis) for d in range(1,n+1))==3
        print('Weak lags of the factor:',[d for d in range(1,n+1) if len(pairs({(x,0) for x in axis},d,0))<3])
        verify(set(product(axis,repeat=2)),n,'Cartesian',False)
        force(n)

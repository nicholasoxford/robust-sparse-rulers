"""Small, stand-alone witness checker for the two data sets. Python 3.11+.

No search, optimization, maximum matching, or Lean installation is needed.
Run from any directory with assertions enabled.
"""
from pathlib import Path
from collections import defaultdict
from itertools import product
import csv
import re

if not __debug__:
    raise RuntimeError("Run without -O.")
root=Path(__file__).resolve().parent

for radius, count in ((26,211),(27,218)):
    rows=(root/f'planar{count}.txt').read_text().splitlines()
    sites={tuple(map(int, s.split())) for s in rows}
    assert len(rows)==len(sites)==count
    assert all(0 <= x < radius+3 and 0 <= y < radius+3 for x,y in sites)
    # Confirm the public coordinate table and Lean bit mask describe the same field.
    src=(root/f'Square{radius}.lean').read_text()
    mask=int(re.search(r'def layoutMask : Nat := (\d+)',src).group(1))
    assert mask==sum(1 << (30*x+y) for x,y in sites)
    directions=set(product(range(-radius,radius+1),repeat=2))-{(0,0)}
    endpoints=defaultdict(set)
    with (root/f'planar{count}.csv').open(newline='') as f:
        for row in list(csv.reader(f))[1:]:
            dx,dy,_,x,y,u,v=map(int,row)
            assert (dx,dy)==(u-x,v-y) and (dx,dy)>(0,0)
            assert (x,y) in sites and (u,v) in sites
            used=endpoints[dx,dy]
            assert (x,y) not in used and (u,v) not in used
            used.update(((x,y),(u,v)))
    assert all(len(v)==18 for v in endpoints.values())
    assert set(endpoints)|{(-dx,-dy) for dx,dy in endpoints}==directions
    corner={(x,y) for x,y in sites if (x+radius,y+radius) in sites}
    assert corner==set(product(range(3),repeat=2))
    print(f'{count} sites, {len(directions)} signed vectors, nine disjoint pairs each. OK')

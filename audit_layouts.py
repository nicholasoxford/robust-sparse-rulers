"""Cross-check the figures, lab and sharpness claims without importing the generators."""
import json
import re
from collections import Counter
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use Python without -O")
root = Path(__file__).resolve().parent
tex = (root / "Robust-Rulers.tex").read_text()
lab = (root / "Planar-Lab.html").read_text()


def capacity(sites, dx, dy):
    """Sum floor(path order / 2), starting only at vertices with no predecessor."""
    total = 0
    for x, y in sites:
        if (x - dx, y - dy) in sites:
            continue
        order = 1
        while (x + dx, y + dy) in sites:
            order += 1
            x, y = x + dx, y + dy
        total += order // 2
    return total


def check_grid(sites, n, tight):
    assert all(0 <= x < n + 3 and 0 <= y < n + 3 for x, y in sites)
    hist = Counter(capacity(sites, d, e)
                   for d, e in product(range(-n, n + 1), repeat=2) if d or e)
    assert min(hist) == 9 and hist[9] == tight
    corner = [(i % 3, i // 3) for i in range(9)]
    assert capacity(sites - set(corner[:8]), n, n) == 1
    assert capacity(sites - set(corner), n, n) == 0
    print(f"{len(sites)} sites, radius {n}: {hist[9]} of {hist.total()} signed vectors attain nine.")


def verify_panels():
    data, axes = re.search(r'data=(\{.*?\}), axes=(\[.*?\]);', lab).groups()
    panels = json.loads(data)
    factors = json.loads(axes)
    drawings = re.findall(r'\\foreach \\x/\\y in \{([0-9/,]+)\}', tex)
    assert len(drawings) == 4
    for i, (n, count, tight, cart_tight) in enumerate([(26, 211, 318, 1024), (27, 218, 430, 1296)]):
        pts = [tuple(map(int, line.split())) for line in
               (root / f"planar{count}.txt").read_text().splitlines()]
        fig = [tuple(map(int, z.split("/"))) for row in drawings[2*i:2*i+2]
               for z in row.split(",")]
        assert len(set(pts)) == count and sorted(fig) == sorted(pts)
        assert sorted(map(tuple, panels[str(count)])) == sorted(pts)
        check_grid(set(pts), n, tight)
        axis = factors[i]
        assert len(set(axis)) == len(axis) == 15
        assert ",".join(map(str, axis)) in tex
        line = {(x, 0) for x in axis}
        weak = {}
        for d in range(1, n + 1):
            edges = [(x, x + d) for x in axis if x + d in axis]
            assert len(edges) >= 3
            if capacity(line, d, 0) < 3:
                weak[d] = edges
        assert weak == ({} if n == 26 else {11: [(5, 16), (7, 18), (16, 27), (18, 29)]})
        check_grid(set(product(axis, repeat=2)), n, cart_tight)


def check_repair():
    # Offset j is absent exactly for j = 2 (mod 3) before repair.
    # Intersect bit masks of surviving offsets after reflection about (s-1)/2.
    cases = 0
    for g in range(1, 161):
        width = 3*g - 2
        holes = list(range(2, width, 3))
        left = sum(1 << i for i in range(width) if i % 3 != 2)
        right = sum(1 << (width-1-i) for i in range(width) if i % 3 != 2)
        for r in range((2*g)//3 + 1):
            if r % 2:
                left |= 1 << holes[r//2]
            elif r:
                right |= 1 << (width - 1 - holes[r//2-1])
            cutoff = max(g, 3*(g-r)-2)
            for s in range(width, cutoff-1, -1):
                assert (left & (right >> (width-s))).bit_count() >= g
            if cutoff > g:
                assert (left & (right >> (width-cutoff+1))).bit_count() == g-1
                assert (cutoff-1)//3 + r == g-1
            cases += 1
    print(f"Checked {cases} repair cutoffs up to g = 160.")


if __name__ == "__main__":
    verify_panels()
    check_repair()

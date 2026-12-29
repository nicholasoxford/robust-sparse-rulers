"""Exact deterministic examples for robust difference rulers. Python 3.10+.

Run "python3 examples.py" with assertions enabled. Standard library only.
Three separate checks use explicitly constructed witnesses, maximum path
matchings, and, on small instances, literal site deletions.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Please run Python without -O so checks execute.")

# Patwari, Bhattacharyya and Nagarajan, arXiv:2509.07442v2, Section V.A.
REFERENCE = (0, 1, 2, 6, 7, 8, 15, 16, 17, 24, 25, 26, 27, 28, 29)
DIGITS = {3: (0, 1), 7: (0, 1, 3), 13: (0, 1, 3, 9),
          21: (0, 1, 4, 14, 16), 31: (0, 1, 3, 8, 12, 18)}


def starts(sites, d):
    """Lower endpoints at distance d, including self-pairs for d = 0."""
    return [x for x in sorted(sites) if x+d in sites]


def matching(sites, d):
    """Ascending starts take alternate edges on each path of step d."""
    taken = set()
    selected = []
    for x in starts(sites, d):
        if x not in taken:
            selected.append(x)
            taken.add(x+d)
    return selected


def prefix(sites, k):
    return next(d-1 for d in range(1, max(sites)+2)
                if len(matching(sites, d)) < k)


def losses(sites, k):
    """Direct deletions and literal differences, without using matchings."""
    hist = Counter()
    for lost in combinations(sorted(sites), k-1):
        remaining = sorted(sites.difference(lost))
        diffs = {y-x for x, y in combinations(remaining, 2)}
        first = next(d for d in range(1, max(sites)+2) if d not in diffs)
        hist[first-1] += 1
    assert sum(hist.values()) == comb(len(sites), k-1)
    assert min(hist) == prefix(sites, k)
    return dict(sorted(hist.items()))


def check_edges(sites, d, edges, k):
    assert len(edges) == k
    assert all(y-x == d for x, y in edges)
    ends = {z for e in edges for z in e}
    assert len(ends) == 2*k and ends <= sites


def lift(seed, a, g, b, m, digits):
    """Thicken by b, then lift via a modular difference cover.

    The seed has g representations at every lag 1..a. At every lag
    through m*b*a, explicitly construct b*g disjoint pairs in the lift.
    """
    assert min(seed) == 0 and max(seed) <= a+g-1 and min(a, b, g) >= 1
    assert all(len(starts(seed, d)) >= g for d in range(1, a+1))
    assert m >= 2 and len(set(digits)) == len(digits)
    assert 0 == min(digits) < max(digits) < m
    rep = {(v-u) % m: (u, v) for u, v in product(digits, repeat=2)}
    assert set(rep) == set(range(m))
    wide = {b*x+j for x in seed for j in range(b)}
    k = b*g
    coarse = [starts(wide, d) for d in range(b*a+1)]
    assert min(map(len, coarse)) >= k
    sites = {m*x+j for x in wide for j in digits}
    assert len(sites) == len(seed)*b*len(digits)
    for d in range(1, m*b*a+1):
        q, r = divmod(d, m)
        if r:
            u, v = rep[r]
            h = q + (v < u)
            edges = [(m*x+u, m*(x+h)+v) for x in coarse[h][:k]]
        else:
            # A coarse vertex shared by two q-edges gets distinct digits.
            edges = []
            for x in coarse[q][:k]:
                j = digits[(x//q) % 2]
                edges.append((m*x+j, m*(x+q)+j))
        check_edges(sites, d, edges, k)
    return sites


def patch(sites, core, n, k):
    """Generic endpoint construction for target n, physical span n+k-1."""
    H = n-core
    assert H >= 1 and max(sites) <= n+k-1
    h = isqrt(k*H-1)+1
    assert h+k-2 < core+1
    left = set(range(h+k-1))
    right = {n-h*j+i for j in range((H+h-1)//h) for i in range(k)}
    result = sites | left | right
    assert (min(result), max(result)) == (0, n+k-1)
    assert len(result-sites) <= h+k-1+k*((H+h-1)//h)
    for u in range(H):
        j, r = divmod(u, h)
        pairs = [(r+i, n-h*j+i) for i in range(k)]
        check_edges(result, n-u, pairs, k)
    assert prefix(result, k) == n
    return result


def repair3(sites, a, g):
    """Check the entire optimum prefix curve for the fixed 3A+{0,1} lift."""
    L = 3*(a+g-1)+1
    n = L-g+1
    assert a >= max(1, g-1) and max(sites) == L
    cost = (2*(g-1)+2)//3
    assert cost == 2*(g//3) + (g % 3 == 2)
    patched = set(sites)
    for r in range(cost+1):
        if r:
            # Alternate left and right, starting at the first free hole.
            offset = 2+3*((r-1)//2)
            patched.add(offset if r % 2 else L-offset)
        target = min(n, 3*a+1+3*r)
        assert len(patched-sites) == r
        assert prefix(patched, g) == target
        d = target+1
        # At this long lag, each added site can contribute at most one
        # pair. The second bound counts all pairs in the entire grid.
        assert 2*d > L
        assert min(len(starts(sites, d))+r, L-d+1) < g
    assert prefix(patched, g) == n
    return patched


def demonstration():
    a, g = 27, 3
    ref = set(REFERENCE)
    X = lift(ref, a, g, 1, 3, DIGITS[3])
    Y = repair3(X, a, g)
    assert Y-X == {2, 86} and prefix(X, 3) == 82
    print("Reference A and digit set {0,1} modulo 3")
    for name, sites in [('A', ref), ('X = 3A+{0,1}', X), ('Y = X with two additions', Y)]:
        hist = losses(sites, 3)
        print(f"{name}: {len(sites)} sites, span {max(sites)}, "
              f"two-loss prefix {min(hist)}, {sum(hist.values())} attacks")
        print("  Exact surviving prefix counts:", hist)
    print("  Missing marks forced at lag 86:", sorted(Y-X))
    print("  Ternary optimum prefix at budgets 0, 1, 2:", [prefix(T, g) for T in (X, X|{2}, Y)])
    print("  Repaired locations:", sorted(Y))
    print("  A: all lag-13 pairs:", [(x, x+13) for x in starts(ref, 13)])
    e = [(3*x+((x//13) % 2), 3*(x+13)+((x//13) % 2))
         for x in starts(ref, 13)]
    check_edges(X, 39, e, 3)
    print("  X: disjoint lag-39 witnesses:", e)
    print()
    print("Generic patch with seed A and k=3; n=30m-3, span=n+2")
    print("m  core  raw_size  raw_prefix  added  final_size  protected  span")
    for m, D in DIGITS.items():
        raw = lift(ref, 27, 3, 1, m, D)
        n = 30*m-3
        full = patch(raw, 27*m, n, 3)
        print(f"{m:2} {27*m:5} {len(raw):9} {prefix(raw, 3):11} "
              f"{len(full-raw):6} {len(full):11} {n:10} {max(full):5}")


def grid_tests():
    seeds = [({0, 1, 4, 6}, 6, 1), ({0, 1, 2, 4, 5, 6}, 5, 2),
             (set(REFERENCE), 27, 3), (set(range(10)), 6, 4)]
    cases = Counter()
    for (seed, a, g), b, m in product(seeds, (1, 2, 3, 5), DIGITS):
        raw = lift(seed, a, g, b, m, DIGITS[m])
        assert prefix(raw, b*g) >= m*b*a
        cases['lift'] += 1
        for k in sorted({b*g, (b-1)*g+1}):
            for extra in (0, 3):
                n = m*b*(a+g)-k+extra
                patch(raw, m*b*a, n, k)
                cases['patch'] += 1
    print()
    print("Four seeds, four thickening factors, five moduli")
    print("  Lift tests:", cases['lift'])
    print("  Generic patch tests:", cases['patch'])


def exhaustive_small():
    counts = Counter()
    direct = 0
    curves = 0
    budgets = 0
    for span in range(1, 13):
        for mask in range(1 << (span-1)):
            seed = {0, span} | {x for x in range(1, span) if mask & (1 << (x-1))}
            for g in range(1, span+1):
                a = span-g+1
                if a < max(g-1, 1):
                    continue
                if any(len(starts(seed, d)) < g for d in range(1, a+1)):
                    continue
                X = lift(seed, a, g, 1, 3, DIGITS[3])
                Y = repair3(X, a, g)
                counts[g] += 1
                cost = len(Y-X)
                budgets += cost+1
                if span <= 6:
                    choices = sorted(set(range(max(X)+1))-X)
                    for r in range(cost+1):
                        best = max(prefix(X.union(subset), g)
                                   for subset in combinations(choices, r))
                        assert best == min(max(X)-g+1, 3*a+1+3*r)
                    curves += 1
                if span <= 6 and g <= 3:
                    assert min(losses(Y, g)) == max(Y)-g+1
                    direct += 1
    print()
    print("All admissible (seed, g) with 1 <= span <= 12 and a >= max(1,g-1)")
    print("  Fixed-base exact repair tests:", sum(counts.values()))
    print("  Repair budgets tested:", budgets)
    print("  Curves independently optimized by enumeration (span <= 6):", curves)
    print("  Counts by g:", dict(sorted(counts.items())))
    print("  Also checked by literal deletions (span <= 6, g <= 3):", direct)
    X = lift({0, 1, 2}, 1, 2, 1, 3, DIGITS[3])
    Y = repair3(X, 1, 2)
    assert Y-X == {2} and min(losses(Y, 2)) == 6
    print("  Edge case a=1, g=2: add 2 to", sorted(X), "to protect 1..6")


if __name__ == '__main__':
    demonstration()
    grid_tests()
    exhaustive_small()
    print("All checks passed.")

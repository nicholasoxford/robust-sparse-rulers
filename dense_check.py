"""Exact dense-regime checks on {0,...,n+g-1}. Python 3.10+, stdlib.

Run python3 dense_check.py > rerun.txt and compare with dense_check.txt.
M tests g starts at each lag. R tests protection against g-1 deletions.
The small optimum scans enumerate every mask, without endpoint assumptions,
reflection pruning, formula-based cutoffs or stopping at a target size.
The longer construction checks establish feasibility only.
"""
from itertools import combinations
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O to enable all checks.")


def matching(s, d):
    """Count disjoint edges by removing the first two nodes of each path."""
    edges = s & (s >> d)
    size = 0
    while edges:
        first = edges & ~(edges << d)
        size += first.bit_count()
        edges &= ~(first | (first << d))
    return size


def optimum(g, n, robust):
    nslots = n + g
    best = nslots + 1
    tested = 1 << nslots
    winners = 0
    # The highest lag has at most g possible starts. Apply its ordinary
    # multiplicity test directly to every mask, even for the robust scan.
    for s in range(tested):
        if (s & (s >> n)).bit_count() < g:
            continue
        for d in range(n - 1, 0, -1):
            if (s & (s >> d)).bit_count() < g:
                break
        else:
            if robust and any(matching(s, d) < g for d in range(1, n+1)):
                continue
            size = s.bit_count()
            if size < best:
                best, winners = size, 1
            elif size == best:
                winners += 1
    assert winners, (g, n, robust)
    return best, tested, winners


def nominal(g, n):
    return 2*g + (n-g+1)//2


def strict(g, n):
    return 3*g + (n-2*g+1)//3


def scan(robust):
    label = 'R' if robust else 'M'
    print(f'{label} optimum by increasing n (both reflections counted)')
    total = cases = 0
    for g in range(1, 5 if robust else 7):
        lo, hi = (2*g, 5*g+1) if robust else (g, 3*g)
        values = []
        for n in range(lo, hi+1):
            best, tested, winners = optimum(g, n, robust)
            expected = strict(g, n) if robust else nominal(g, n)
            assert best == expected, (label, g, n, best, expected)
            total += tested
            cases += 1
            values.append(str(best))
        print(f'  g={g} n={lo}..{hi}:', ' '.join(values))
    print(f'  {cases} minima agree, {total:,} masks visited')


def run(start, length):
    return ((1 << length) - 1) << start


def construct(g, n):
    t = (n - 2*g + 1)//3
    e = n - 2*g - 3*t
    a = g+t
    assert 0 <= t <= g and -1 <= e <= 1 and t+e >= 0
    x = run(0, a) | run(a+t+e, g) | run(2*a+t+e, g)
    assert x.bit_length() == n+g and x.bit_count() == strict(g, n)
    return x


def brute_losses(s, g, n):
    """Check every attack on this explicit witness, using literal differences."""
    sites = {i for i in range(n+g) if (s >> i) & 1}
    required = set(range(1, n+1))
    attacks = 0
    for lost in combinations(sorted(sites), g-1):
        alive = sites.difference(lost)
        assert required <= {y-x for x in alive for y in alive}, (g, n, lost)
        attacks += 1
    assert attacks == comb(len(sites), g-1)
    return attacks


def stress():
    cases = tests = attacks = fixtures = 0
    for g in range(1, 101):
        for n in range(2*g, 5*g+2):
            s = construct(g, n)
            for d in range(1, n+1):
                assert matching(s, d) >= g, (g, n, d)
                tests += 1
            cases += 1
            if g <= 5:
                attacks += brute_losses(s, g, n)
                fixtures += 1
    print(f'R construction, g=1..100, all 2g <= n <= 5g+1')
    print(f'  {cases:,} layouts, {tests:,} lag matchings checked')
    print(f'  g=1..5: {attacks:,} literal attacks on {fixtures} layouts')
    print('All checks passed.')


if __name__ == '__main__':
    scan(False)
    scan(True)
    stress()

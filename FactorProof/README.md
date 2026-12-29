# Exact threefold multiplicity minima for 26 and 27 lags

This stand-alone Lean 4.19.0 package proves M₃(26) = M₃(27) = 15. In the first instance the available integer sites are 0 through 28. In the second they are 0 through 29.

Run from this directory with Lean 4.19.0 on PATH, Bash and xargs.

```sh
bash verify.sh
```

The script compiles in a new temporary directory with two parallel workers by default. Set JOBS=1 for a lower memory footprint. It prints the axiom dependencies of all four named theorems and replays the project declarations through Lean's own kernel over Init and Std. The last line should confirm all four results. See verification.log for a recorded run.

## Interpretation

Results.lean contains Factor.lower26, Factor.lower27, Factor.optimum26 and Factor.optimum27. Factor.Triple requires a pair at each positive lag through n whose lower endpoint avoids any two specified starts. This is equivalent to at least three distinct starting points. Pairs may overlap. The lower bounds even permit repetitions in a list of sites and apply in particular to duplicate-free lists. Attainment.lean verifies 15 distinct sites and explicit triples of starts at every required lag for both instances.

The 27-lag example is the 3FRA of Patwari, Bhattacharyya and Nagarajan, [arXiv:2509.07442v2](https://arxiv.org/abs/2509.07442v2), Section V.A. The formal claims here concern multiplicity only.

## Certificate structure

Kernel.lean accepts an encoded binary case tree. Each split considers exclusion or inclusion of an integer site. Once the budget runs out, only previously selected sites can remain. Every leaf certifies that all starts for some required lag lie in a supplied two-element list. Sound.lean proves the checker sound with no reliance on the order of splits or correctness of the producer. Roots.lean combines the subtrees, each reduced by decide +kernel inside a Checks module. For lag target 27 the tree has 12,481 leaves. For 26 it has 12,461 leaves. Each is divided into 188 subtrees and their connecting splits.

The generators are optional for checking the proof. To regenerate all certificate modules away from the original files, use Python 3.10 or later.

```sh
d=$(mktemp -d)
cp generate.py "$d/"
(cd "$d" && python3 generate.py)
for f in Checks*.lean Roots.lean; do cmp "$f" "$d/$f" || exit 1; done
```

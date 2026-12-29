# What the checks establish

Nicholas Oxford · 29 December 2026 · Version 1.0.0

The [paper](../Robust-Rulers.pdf) compares separate minima on a fixed grid.
It makes no claim that adding a small number of marks to an arbitrary
prescribed nominal design makes that design robust. The repair result fixes
a particular ternary product.

## Formal statements

* [Counts and Safe](../Lift.lean) use a function from a finite index set to
  starts. Injectivity gives different starts and therefore different ends.
  Safe also excludes every start/end collision. Counts includes the zero
  row, automatic from a positive row. Cyclic includes the digit range.
  For a zero residue the parity of the quotient alternates the digits of
  consecutive edges. For a nonzero residue the two endpoint residues differ.
* [Robust](../Lower.lean) quantifies over every failure list shorter than
  the multiplicity. Any actual failure set has a listing. Conversely removing
  repetitions or empty sites can only shorten a list without changing the
  surviving occupied sites. The formal upper bounds use matchings or direct
  witnesses. The converse by vertex covers of paths is a written argument.
* [NominalMinimum](../Nominal.lean) and [Minimum](../Dense.lean) combine an
  attaining list with a lower bound for all competing lists. Since occupancy
  uses membership, removing a duplicate would contradict minimality.
  [Short](../Short.lean) supplies the small cases and the feasibility
  obstruction. The constructions meet at the indicated inclusive boundaries.
* [Upgrade and footprint](../General.lean) use explicit grid, size and
  separation hypotheses. The hypotheses include a cyclic cover. The estimate
  for the number of added sites and the existence of Singer covers are outside
  these statements.
* [RectRobust](../Plane.lean) uses two signed integers, includes axis
  displacements and excludes only the zero vector. [PanelCheck](../PanelCheck.lean)
  checks the positive horizontal half and both signs of the vertical axis.
  Reversal treats the other half. The checker tracks used endpoints by a bit
  set. Its soundness proof recurses after charging a struck pair to one failure.
  [Square26](../Square26.lean) and [Square27](../Square27.lean) prove distinct
  site counts, footprint and survival. The corner bounds give the separate
  radius and failure obstructions.
* [Cartesian](../Cartesian.lean) deletes the two prohibited starts crossed with
  three possible starts in the other coordinate. Thus some start must avoid
  any two prescribed values. This is precisely the three-start test in
  [FactorProof](../FactorProof/README.md). Taking duplicate-free lists for the
  factors turns the product length into occupied cardinality.

## Written arguments and additional checks

1. **Theorem 5.** For s admissible offsets each end initially has floor(s/3)
   holes. Splitting the budget as evenly as possible exhausts the available
   repairs on both ends or uses every addition. At the first unprotected lag
   before saturation, the two missing residue classes cannot coincide in a
   pair. The end windows are disjoint even at a = g − 1. The independent
   mask check in [audit_layouts.py](../audit_layouts.py) exercises 8,693
   cutoffs for g from 1 through 160.
2. **Theorem 8.** The seed length and multiplicities stay fixed during the
   prime-number-theorem limit. The positive limiting fraction covered by
   the product dominates the square-root patch width. Only then is the seed
   length sent to infinity along the nominal liminf.
3. **Theorem 9.** The missing width in the lower bound is k/(n+k).
   The added atom and strip contribute density one in both missing tails.
   After smoothing, the relative quadrature error is of order 1/k. It is
   smaller than the sampling margin. Independence is needed within each
   alternating matching. A union bound suffices between matchings and
   between lags. Taking B = 8 in the paper gives a bound of 8/k. The two
   possible scales for L account for both terms in the final patch estimate.
   The limit for sublinear budgets does not use the conditional identification
   of the constants.
4. **Theorem 11.** The radius-27 factor has precisely the two lag-11 paths
   through 16 and 18. With two or more active exceptional coordinates,
   deleting the outgoing edge at each shared vertex separates all endpoints.
   Zero coordinates replicate the matching. The radius-27 Cartesian upper
   bound and the higher-dimensional argument are written proofs in this
   release. The independent check counts path lengths directly for every
   signed displacement on both witnesses and both Cartesian grids. It also
   compares Figure 3 and the offline lab to the coordinate files.

## Reproduction record

The supplied 4.19.0 Lean sources, generators, certificates and original logs
are preserved. The shell runner explicitly retains the leading zeros in
Checks00 through Checks09 on older Bash. A clean Apple silicon rerun compiled
28 proof modules and replayed them over Init and Std. It found 19 named
results and 21 axiom reports. The standalone run replayed 16 modules with
four reports. The latter overlap the full run. All dependencies reported
are among propext, Classical.choice and Quot.sound. The search and both
certificate generators reproduced the checked files byte for byte.

The [Linux workflow](../.github/workflows/check.yml) independently reruns
the scripts in a fresh checkout. To check your own logs, redirect the two
proof runs to separate files and pass them to
`python3 audit_log.py full.log factors.log` with the log files outside the
source directory. Check command exit codes as well. The archived log files
refer to the initial runs. Axiom sets and endpoints matter, while the order
of messages from concurrent jobs may differ.

The research, additional audit and writing relied extensively on OpenAI
ChatGPT and Codex. The author reports partial human checking and
understanding. No independent human verification of the whole manuscript or
peer review is claimed.

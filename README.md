# The cost of fault tolerance in restricted sparse rulers

[Nicholas Oxford](https://orcid.org/0009-0002-1234-468X) · [v1.0.0](https://github.com/nicholasoxford/robust-sparse-rulers/releases/tag/v1.0.0) · [Verification DOI 10.5281/zenodo.25770000](https://doi.org/10.5281/zenodo.25770000) · 29 December 2026

[Hexagon preprint 2612.11589v1](https://hexagonmath.org/2612.11589v1) · [PDF](Robust-Rulers.pdf) · [TeX](Robust-Rulers.tex) · [Claim audit](docs/verification.md) · [Linux checks](https://github.com/nicholasoxford/robust-sparse-rulers/actions/workflows/check.yml) · [Cite](CITATION.cff)

**Review status.** OpenAI ChatGPT and Codex developed the mathematical arguments, searches, formal proofs and manuscript under Nicholas Oxford's direction. Codex also prepared the release and additional verification. The author reports partial human review. Independent mathematical review is invited. No priority claim is made.

**Verification records.** The [archived revision](https://github.com/nicholasoxford/robust-sparse-rulers/tree/434d5377abde220ecfec7f528e31163661e39750) passed [both Linux jobs](https://github.com/nicholasoxford/robust-sparse-rulers/actions/runs/52619747740). The [Zenodo record](https://zenodo.org/records/25770000) preserves the exact source ZIP, paper, TeX and citation file. The manuscript and verification scope below describe that 4.19.0 release.

**Additional formalization.** A [separate Lean 4.35.0 branch](https://github.com/nicholasoxford/robust-sparse-rulers/tree/8dcba91eba3cd029e629e0c720d94c362f148694) adds a direct certificate for the radius-27 Cartesian upper bound. The [Linux comparison](https://github.com/nicholasoxford/robust-sparse-rulers/actions/runs/52620065075) passed for [nine theorems and four definitions](https://github.com/nicholasoxford/robust-sparse-rulers/blob/8dcba91eba3cd029e629e0c720d94c362f148694/Challenge.lean). This is a candidate for Palomar. No registry acceptance is claimed.

Download [the offline lab](https://github.com/nicholasoxford/robust-sparse-rulers/releases/download/v1.0.0/Planar-Lab.html) and open it in a browser. No server or network connection is needed for the lab. Select a layout, choose *Target eight*, and then choose *Break with nine*. You can also click individual sensors and select any nonzero displacement in the map.

## Main results

On a line with n+g sites, M counts the least number of marks for g representations of each positive lag through n. R counts the least number retaining the same lags after any g−1 site losses. Both endpoints may fail. The paper gives exact formulas for M through n=3g and R through n=5g+1, including the infeasible range. It gives a product that separates shared endpoints, a sharp repair curve for one family, and proofs of asymptotic equivalence when g=o(n).

In the plane the target includes all signed nonzero vectors with both components of magnitude at most n. Each vector must survive every set of eight failed points, even when a failure pattern affects multiple rows and columns. Each nominal coordinate lies in 0 through n+2.

| Grid | n | Signed vectors | Minimum for a Cartesian product of two axis sets | Constructed | Fewer sites |
| --- | ---: | ---: | ---: | ---: | ---: |
| 29 × 29 | 26 | 2,808 | 225 | 211 | 14 |
| 30 × 30 | 27 | 3,024 | 225 | 218 | 7 |

Each design reaches both the radius ceiling at eight failures and the failure ceiling at that radius. The unrestricted minimum sensor count is unknown. The exponential gap in Theorem 11 compares to products of one-dimensional factors. It does not bound every way of combining higher-dimensional arrays.

## Reproduction

Run these commands from a clean checkout on Linux. On macOS use `shasum -a 256 -c SHA256SUMS` for the first command.

```sh
sha256sum -c SHA256SUMS
python3 audit_pairs.py
python3 audit_layouts.py
bash reproduce.sh
bash verify.sh
bash FactorProof/verify.sh
```

* **Quick audit** requires only Python 3.11+. The small script audit_pairs.py reads the two sets of coordinates, checks them against the Lean masks, and verifies all 26,244 explicit pairs in the CSVs without running a search. The second audit independently counts path lengths, checks the drawings and lab, and tests the repair cutoffs.
* **Data** requires Bash, a C++17 compiler, Python 3.11+ with assertions enabled, and standard Unix utilities. The compiler defaults to g++ and can be changed using CXX. No Python packages are needed. The script reruns the search, regenerates the certificate tables and exact exclusion trees, scans nominal factor candidates and checks small dense and repair cases. See replication.log. The search is a heuristic. A formal checker verifies the resulting points independently of how they were found.
* **Proof** requires Lean 4.19.0 on PATH, Bash and xargs. An elan installation can read lean-toolchain. No Mathlib or external solver is used. The script compiles into a fresh temporary directory. Allow several minutes, including quiet intervals during proof reduction and replay. The exit code must be zero. The final line must confirm all 19 named results. The log is verification.log. The FactorProof subdirectory can also be checked alone using its own instructions.
* **Typesetting** requires pdfLaTeX, Latin Modern, TikZ and the packages specified by Robust-Rulers.tex. Run pdfLaTeX twice on that file. The PDF and all exact drawings are supplied.
* **Provenance** and the closest sources are in the paper and its bibliography. The results are mathematical statements about integer coordinates and complete site failures. Hardware performance has not been measured.

## Verification map

| File | Checked content |
| --- | --- |
| Lift.lean | Definitions of Counts and Safe, disjoint witnesses at every product lag, including the alternating two-digit case |
| Extend.lean | Thickening, tail pairs, and the implication from disjointness to survival |
| Lower.lean, Dense.lean | Robust lower bound via explicit deletion sets and matching upper bound by three blocks |
| Nominal.lean, Short.lean | Minimum nominal counts and full-grid feasibility, necessity and impossibility for short ranges |
| General.lean | Robustness of the composite construction and containment in the prescribed grid |
| Plane.lean | Two-factor matching, survival, universal corner obstruction and the 225-site product at radius 26 |
| FactorProof/ | M₃(26)=M₃(27)=15, with direct witnesses and kernel-checked exclusion trees |
| Cartesian.lean | Projection using forbidden starts and the 225-site lower bound at both radii |
| PanelCheck.lean | A soundness proof for a checker of disjoint pairs on grids up to 30 × 30 |
| Square26.lean, Square27.lean | Exact point counts and footprint, arbitrary eight-deletion survival, and impossibility of improving the radius or the failure threshold while fixing the other |
| Replay.lean | Replay of project declarations over Init and Std and presence checks for the 19 named results |

Competitors in the minimum-length theorems may be lists with repeated locations. This strengthens the lower bounds. Explicit layouts attain them with distinct sites. Counts includes lag zero via distinct loops. For a positive target this follows from any one positive lag. Failure lists may include empty sites or repetitions, which can only reduce the damage.

The axiom reports contain only propext, Classical.choice and Quot.sound. Replay uses Lean's own kernel. It is an additional check in a fresh environment and does not supply an independently written proof checker. The written arguments for product cardinality, the ternary repair optimum, the patch size estimates, asymptotic analysis, the radius-27 Cartesian upper bound and the general tensor-power comparison remain outside the formal proof statements. The two ordinary-ruler preprints are used only for a clearly labeled conditional consequence.

## Inspecting the data

* planar211.txt and planar218.txt contain zero-based x y coordinates, one point per line. The first coordinate runs horizontally in the lab and figures.
* planar211.csv and planar218.csv contain nine disjoint pairs per vector up to reversal. Swapping the two endpoints gives the opposite vector. The first line gives column names. To check a vector, subtract start from end, test membership in the point list, and check that its 18 endpoints are distinct.
* planar.py generates the two Square modules. It encodes (x,y) by 30x+y, including for width 29. The layout is a bit mask of these codes. In a pair record the low ten bits store the start and the next ten store the end. Nine records occupy 180 bits. A row is indexed by nonnegative horizontal displacement, with the vertical displacement biased by 27. The soundness theorem converts the finite check into survival for every failure list of length below nine. Verification includes both signs of vertical shifts when the horizontal component is zero.
* search.cpp begins with the full grid. It removes or adds one site at a time, scoring shortfalls in matching counts and small reserves near the threshold. For each affected displacement, one insertion joins two paths. The matching number increases exactly when at least one of the two adjacent runs has odd length. Short temporary bans discourage immediate reversals. The fixed seed is 12345. The first 5,000 moves reproduce both supplied witnesses.
* dense_check.py enumerates 48 nominal and 38 robust minima with 103,955,332 mask visits in total. It also checks 3,595,700 individual matchings and 56,740 literal deletion patterns. See dense_check.txt.
* examples.py checks the 15-site starting example, product and repair witnesses, 2,613 ternary seeds with multiplicity specifications, 3,420 budgets and 49 small repair curves by direct optimization. See examples.txt.


## Reuse

The code, documentation and proof development use [Apache 2.0](LICENSE). The paper and numerical layout and certificate tables use [CC BY 4.0](PAPER-LICENSE.md). See [NOTICE](NOTICE) for credits. The [paper](Robust-Rulers.pdf) identifies the earlier vulnerability analysis. No instrument performance or global minimum for the two unrestricted planar problems is claimed.

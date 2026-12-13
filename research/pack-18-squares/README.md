# Eighteen unit squares

**Result verified in Lean on December 12, 2026.** The minimum side of a square container for eighteen unit squares is $H=(7+\sqrt7)/2$. Hämäläinen's 1980 construction attains this side. We independently verified the continuous geometry in Mira Cult's 2026 computer-assisted optimality proof. All translations and rotations are allowed, and tiles may meet along their boundaries. Lean proves the minimum in the real plane, including existence at equality. [Lean theorem](../../ConjectureLab/SquarePacking18.lean) · [Proof guide and reproduction](formal/README.md) · [Attribution and independent verification](follow-up/endpoint.md)

![Hämäläinen's construction, with the 21 rack marks](layouts/hamalainen-rack.svg)

In the pictured packing, a dot is the rack mark assigned to a tile. Crosses show the three unassigned marks. This example belongs to class 53. The proof covers all 187 symmetry classes of unused triples and arbitrary real tile poses inside every class. [Exact coordinates and provenance](layouts/)

## Formal proof

The theorem `exact_side` characterizes exactly which real side lengths admit a packing. The [coordinate definition](../../ConjectureLab/Pack18/Coordinates.lean) uses a separate real angle for every tile. The kernel checks the 21-point cover and the reduction from 1,330 unused triples to 187 symmetry classes. Shared obstructions exclude 169 classes, covering 178 regions. The proofs for the other 18 classes cover 250 more regions. Together these establish `CenteredSupport`. The upper bound uses exact arithmetic in $\mathbb Q(\sqrt7)$ for all 153 pairs.

[Public statements](../../ConjectureLab/SquarePacking18.lean) · [Build instructions](formal/README.md) · [Axiom audit](formal/Audit.lean) · [Recorded output](formal/verification.txt)

## Independent computation and earlier bounds

In the November 27, 2026 verification, separate programs exclude all 181 ordinary classes even at the larger test side $U=4.822876$. In the other six classes, every one of the 193 terminal regions is either empty or forces the actual container side to satisfy $L\ge H$. The complete replay begins with the exact upper construction and finishes by checking the identities and coverage of the regions. [Ordinary classes](follow-up/ordinary-empty/) · [All six exceptional classes](follow-up/endpoint.md) · [Composite verifier](follow-up/verify_endpoint.py)

The C++ and Python verification uses a different grouping of the same classes. The following files record the earlier formal checks of individual steps. [Formal endpoint lemmas](../../ConjectureLab/PackingEndpoint.lean) · [Wall probes](follow-up/endpoint-guards/WallProbes.lean)

Earlier unrestricted computations separately ruled out every packing at side 4.75 and then at side 4.80. The 4.80 verification includes a full replay and a separate aggregation audit. [Bound 4.75](follow-up/global-bound/) · [Bound 4.80](follow-up/global-bound/at480/) · [Audit](follow-up/global-bound/at480-review/)

## Prior claim

Hämäläinen's 1980 construction attains $H$. On November 20, 2026, Mira Cult published a computer-assisted proof claiming the matching unrestricted lower bound. An independent AI audit recorded by the Squares Project confirmed the construction, the covering by 21 marks, and the 187 symmetry classes. The author's implementation accepted all 428 terminal regions. The independent implementation was inconclusive on its six sampled terminals. The verdict was *partially verified, no gap found*. The earlier bounds $4.705\le s(18)\le H$ come from the Squares Project case register. The Lean proof here establishes $s(18)=H$. [Survey and historical layouts](https://erich-friedman.github.io/papers/squares/squares.html#figure7) · [Mira Cult's proof](https://github.com/Mira-Cult/math/tree/78bec6aacebf304d942a9225e16c2f18165778ff/notes/geometry/unit-square-packing-18) · [Independent audit](https://github.com/jlevy/squares/issues/1050#issuecomment-7059935258) · [Case register](https://squaremath.org/cases/18.html)

## Continuous search

We ran 29,407 local optimization starts. The runs comprise 18,700 starts seeded from several layouts and perturbation schemes, 5,497 symmetry representatives of a family of 5-by-5 grid masks, and 5,210 starts derived from published 17-, 19-, 20-, 21- and 22-square arrangements. Each run optimized the tile centres and angles. The finite list of grid masks seeds continuous optimization. It does not enumerate unrestricted packings. [Run counts](search-history/summary.json) · [Search and replay](search-history/README.md)

The best candidate after exact repair of the seven batch winners fits in a square with rational side

$$
L=\frac{48228756555323457}{10000000000000097}
=4.8228756555322989181061413367\ldots .
$$

It exceeds $H$ by $3.62285533345988\ldots\times10^{-15}$. The sign comes from an exact comparison. Lean checks that these particular 18 tiles fit, and that $H<L$. The two declarations are **feasible** and **largerThanTarget**. [Concrete positions and Lean proofs](Trial.lean) · [General checker and soundness theorem](../../ConjectureLab/SquarePacking.lean)

To repair a candidate, choose a rational approximation $t$ to each half-angle tangent and use the exact frame $((1-t^2)/(1+t^2),2t/(1+t^2))$. For each pair, compute how far apart its centres must be on each of the four possible separating axes. Choose the smallest sufficient dilation of the centres for that pair, then take the maximum of these dilations across all pairs. The bounding box of the repaired squares gives a certified enclosing side. This procedure calculates a side from the coordinates themselves and can reject a spurious improvement caused by floating-point arithmetic. [Standalone Python implementation](certify_candidate.py)

## Follow-up counterexample searches

The mark-conditioned search ran 20,744 continuous starts, covering all 187 symmetry classes as initial conditions. Seven archived candidates appeared to improve on $H$ before exact repair. The best valid finalist exceeded $H$ by approximately $2.18\times 10^{-15}$. [Methods, receipts and Lean check](follow-up/rack/)

Another 15,800 starts and contact-motion directions tested larger tile replacements, recombination and curved paths away from known configurations. The best certified finalist exceeded $H$ by approximately $6.70\times 10^{-16}$. Both searches have separate replayable Lean proofs for their selected finalists. [Methods and exact finalist](follow-up/patch/)

We also released the eighteenth tile completely. Lean certifies an exclusion around one reference layout even at side 4.85, with independent small translations and rotations of the other seventeen. Exact geometric searches examine another family of 128 sampled layouts, including arbitrary rotations of all eighteen squares. [Insertion experiments, exact scope and replay](insertion/)

The next searches also moved all 18 centres and angles. One started 7,200 times from random domain boundaries, stripes, shells and maximin points without using known layouts. The other used the geometry of 19- and 21-tile packings, allowing selected tiles to shrink gradually or exchange size with new tiles. None of the 6,572 transfer trajectories produced a strict improvement. [Independent starts](follow-up/global-starts/) · [Tile transfers](follow-up/ghost/)

An exact real-arithmetic formulation tests the full counterexample question without preassigning any tile, contact or rack mark. Its unrestricted run stopped at the solver time limit. The accompanying rounding argument explains why a strict improvement, if it exists, also admits a rational witness. [Global formulation and controls](unrestricted/)

## Exhaustive search within a finite placement pool

We also fixed a smaller rational container of side **4.8228756**. A pool of 7,140 prescribed individual poses combined historical layouts, rotations and reflections of the container, positions from other square counts, additional rational orientations and recombinations of coordinates of axis-aligned tiles. We allowed the search to mix tiles from different layouts. Two poses were declared incompatible if their interiors overlapped, as determined by exact integer projections.

In this pool **the maximum is exactly 17**. There is a feasible set of 17 positions. On the full graph, an independently generated SAT encoding of the existence of 18 compatible poses produced a contradiction. Replaying the LRAT file checked all 309,021 added clauses and the final empty clause. The nested 596-, 1,932- and 2,948-pose pools were also exhausted. The upper bound of 17 applies only to the positions and orientations in these files. [Exact poses](finite/poses.txt) · [SAT encoding and replay](finite/README.md) · [17-tile witness](finite/witness-17.txt)

For the 596-pose pool there is a second, short upper bound. A list of 46 groups of mutually overlapping poses covers every pose with weight at least 45, and the sum of the group weights is 780. A packing can contain at most one pose from each group. Its size is therefore at most $780/45=52/3$, hence at most 17. A separate program verifies each group and the matching 17-pose construction directly from the coordinates. [Weighted cover](small-pool/clique-pool-0-cover.json) · [Geometric verifier](small-pool/check_pool_cover.py)

## Exact contact constraints at five layouts

At each of the five specific placements below we obtained a short certificate in $\mathbb Q(\sqrt7)$. If a feasible motion starts there and the centres, orientations and enclosing side have right derivatives, then its initial side derivative satisfies $L'(0)\ge0$. This is a first-order obstruction. A different initial packing or a path with zero initial side derivative falls outside its conclusion.

| Starting placement | Nonzero weights in the certificate |
| --- | ---: |
| Hämäläinen | 14 |
| Gustafson, reconstruction | 12 |
| Cantrell, reconstruction | 13 |
| Gensane–Ryckelynck, reconstruction | 14 |
| Mira Cult, six tilted squares | 26 |

The three reconstructions realize the contact patterns in Friedman's Figure 7. Free tile positions may differ from the drawings. We checked that every supplied frame is a unit frame and every initial placement is feasible in exact arithmetic. [Exact input layouts and their provenance](layouts/README.md)

For a contact point $p$ on a tile centred at $c_i$, its instantaneous velocity is $v_i+\omega_i J(p-c_i)$, where $J$ rotates by a quarter turn. At a wall its normal component must respect the wall motion. At a vertex touching the open face of another tile, the normal velocity of the vertex relative to the face must point out of the tile or be zero. At a shared edge of positive length, apply the same constraint along its relative interior, then at the endpoints by continuity. An isolated corner-to-corner contact can allow alternative normals and is omitted.

These constraints have the form $Aq\ge0$, where $q$ consists of 36 centre velocities, 18 angular velocities and the side velocity. The LP proposes a sparse set of rows. Exact elimination supplies weights $y\ge0$ and a verifier checks $A^\mathsf{T}y=e_{55}$ entry by entry. Thus $L'(0)=y^\mathsf{T}Aq\ge0$. An independently written checker reconstructed the contact points and verified all five certificates. [Stress verifier](contact_stress.py) · [Independent checker](layouts/independent_stress_review.py)

## Targeted attempt to falsify the prior claim

We tried to route actual packings to branches where the published case analysis rules out a packing. In an independent calculation over the quadratic field, the Gustafson reconstruction lands in case 82, the Cantrell reconstruction in 137 and the other three in 53. The Gustafson packing follows the retained leaf 9.1 in case 82. Two symmetric representatives of Cantrell's packing reach leaves 2 and 0 in case 137. All 18 exact centres and their angle rows survive the enclosing polygons produced by the original kernel on these three routes. We also checked every rigid translation of the two exact layouts within the rational test box. Further feasible moves reached cases 92 and 115. No tested packing was falsely excluded. This is a check of specific witnesses, not independent verification of the 428 terminal implications. [Targeted audit and reproduction](audit/README.md) · [Exact routes](audit/receipts/exact-routes.txt) · [Rigid-translation checks](audit/receipts/rigid-slides.json)

## Reproduce the earlier searches

The following checks use the pinned Lean toolchain and the search data. The [complete theorem](formal/README.md) has its own verification command.

~~~sh
lake build ConjectureLab.SquarePacking
lake env lean -DwarningAsError=true research/pack-18-squares/Trial.lean
lake env leanchecker ConjectureLab.SquarePacking
lake env python3 research/pack-18-squares/finite/replay.py
python3 research/pack-18-squares/certify_candidate.py research/pack-18-squares/search-history/batches/batch-e/best.json
python3 research/pack-18-squares/contact_stress.py research/pack-18-squares/layouts/gustafson-exact.json --check research/pack-18-squares/gustafson-stress.json
~~~

These commands check individual rational witnesses and the field arithmetic for the first-order argument. The unrestricted lower bound is proved in [SquarePacking18.lean](../../ConjectureLab/SquarePacking18.lean).

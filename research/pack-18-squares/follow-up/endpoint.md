# The minimum side for eighteen unit squares

With arbitrary real centres and rotations, and with boundary contacts allowed, the smallest enclosing square for 18 unit squares has side
$$
s(18)=H=\frac{7+\sqrt7}{2}=4.822875655532295\ldots.
$$
Pertti Hämäläinen constructed a packing at this side in 1980. On November 20, 2026, Mira Cult posted a computer-assisted proof of optimality. The verification here uses Mira Cult's rack, case division and endpoint geometry. The [Lean proof](../../../ConjectureLab/SquarePacking18.lean) checks the full minimum, including the passage from arbitrary real packings to the finite cases. A separate C++ and Python implementation also verifies the optimum.

[Historical construction](https://erich-friedman.github.io/papers/squares/squares.html#figure7) · [Original optimality claim](https://github.com/Mira-Cult/math/tree/78bec6aacebf304d942a9225e16c2f18165778ff/notes/geometry/unit-square-packing-18) · [Prior external audit](https://github.com/jlevy/squares/issues/1050#issuecomment-7059935258)

## Formal theorem

Let $U=4.822876>H$. For every real $L$, `exact_side` proves that a packing exists if and only if $H\le L$. [Admissible](../../../ConjectureLab/Pack18/Coordinates.lean) maps each point of the closed unit square by a real rotation and translation. It requires containment in $[0,L]^2$ and prohibits coincidences between points in the interiors of two distinct tiles.

Lean checks Hämäläinen's construction and all 153 pairs. For the lower bound it proves that any packing with $4<L<H$ would belong to one of the 187 classes and reach a region in the [checked partition](../../../ConjectureLab/Pack18/Partition.lean). The formal proof excludes 169 classes by common subsets of occupied marks, covering 178 regions. In the remaining 18 classes it checks 250 regions using direct exclusions, chords, or separating faces. The cuts are closed on both sides, including equality.

The resulting lower bound in the test window gives the unit vector $((H-3)/2,(H-4)/2)$ witnessing `CenteredSupport`. A packing with $L\le4$ would also fit at $9/2<H$. For $L>U$ the lower bound follows from $H<U$. The theorems `centered_support` and `minimum_coordinates` have no remaining hypotheses. The kernel checks the geometric cuts proposed by the search programs. Their numerical output supplies no axiom.

[Proof guide](../formal/README.md) · [All 428 regions and the minimum](../../../ConjectureLab/SquarePacking18.lean) · [Axiom report](../formal/verification.txt)

## Independent C++ and Python proof

The earlier computation groups the same 187 classes differently. Its six exceptional classes and their 193 regions are listed below.

1. Suppose a packing existed in a square of side $L<H$. Area gives $L\ge\sqrt{18}>4$. Centre the container within the test box of side $U=4.822876>H$. The four true walls can move relative to the fixed marks when $L$ changes.
2. The verified 21-point rack has a mark strictly inside every unit square anywhere in the test box, in any orientation. Assign each tile a nearest mark in its own axis coordinates. Disjoint tile interiors force 18 distinct assignments. The three unused marks give 1,330 triples. The eight symmetries of the test square reduce these to 187 classes. Coordinates and angles still vary continuously in every class. [Rack verification](terminal-audit/)
3. Integer geometry excludes 181 entire classes even inside the larger box. Starting with the possible locations of each centre in each closed angular interval, the programs keep outer polygons for centres and inner polygons guaranteed to lie within the tile. Rounding enlarges the outer bounds. When no possible position remains for a required tile, or two guaranteed interiors overlap, the case is impossible. The last 45 of these 181 classes account for 91 checked terminal regions. [First 118 classes](terminal-audit/) · [Next 18](empty-cover/) · [Last 45](ordinary-empty/)
4. The other six classes split into 193 regions. The partition checker verifies their union up to symmetries, including boundary contacts. All 193 have independent geometry certificates, including the eight regions redundant for coverage. For 89 of them a direct contradiction agrees with the original empty label. The other 104 are accounted for below. [Partition](endpoint-cover/) · [89 emptiness proofs](endpoint-empty/)

| Class | Empty-labelled regions | Other regions | Independent proof for the other regions |
| ---: | ---: | ---: | --- |
| 53 | 43 | 71 | [Single-probe rows and bridge inequalities](row-guards/independent53/) |
| 55 | 8 | 7 | [Six guard proofs and one direct exclusion](row-guards/independent55/) |
| 82 | 14 | 6 | [Two-face guards and direct exclusions](endpoint-guards/independent-residual/) |
| 92 | 10 | 9 | [Two-face guards and direct exclusions](endpoint-guards/independent-residual/) |
| 115 | 14 | 5 | [Two-face guards and direct exclusions](endpoint-guards/independent-residual/) |
| 137 | 0 | 6 | [Double-probe two-face guards](endpoint-guards/independent137/) |
| **Total** | **89** | **104** | **193 regions accounted for** |

In every exceptional region that survives the direct exclusions, wall rows and the two intervening tiles force a positive unit direction $(a,b)$ with $2\le (L-3)a+(L-4)b$. Here $L$ is the side between the true walls. Cauchy–Schwarz gives $(L-3)^2+(L-4)^2\ge4$. Since $L>4$, the quadratic inequality implies $L\ge(7+\sqrt7)/2$, contradicting the assumed improvement. The upper bound is checked separately using exact quadratic-field coordinates for all 18 tiles and all 153 tile pairs. This proves the value of the minimum. Classifying all arrangements that attain it is a separate question. [Wall and bridge arguments](row-guards/) · [Lean lemmas](../../../ConjectureLab/PackingEndpoint.lean) · [Coordinates of the historical construction](../layouts/hamalainen-exact.json)

## Reproduction

For the Lean proof run the following from the repository root with the pinned Lean toolchain, Python 3.10 or later and a C++20 compiler supporting signed 128-bit integers.

~~~sh
python3 -B research/pack-18-squares/formal/verify.py --jobs 2
~~~

This generates proof hints, builds `ConjectureLab.SquarePacking18`, audits the axioms and replays the public module with `leanchecker`. Add `--replay-all` to replay every local dependency. The [proof guide](../formal/README.md#reproduce-the-proof) covers the Mathlib cache and offline use.

For the separate verification from this directory use Python 3.10 or later and a C++17 compiler supporting signed 128-bit integers.

~~~sh
python3 verify_endpoint.py --workers 3
~~~

For offline use add **--source /path/to/upstream/notes/geometry/unit-square-packing-18/replay**. The input consists of seven JSON tables checked against the pinned source digests. All point traces and independent geometry programs are local. The verifier starts with the exact packing, tests the rack, runs each ordinary and exceptional certificate, and compares the leaf identities against the partition. **--ordinary-only** stops after all 181 ordinary classes. For a quick inventory after geometry replay, run **python3 endpoint-cover/geometry_inventory.py --require-complete**. [Composite verifier](verify_endpoint.py) · [Recorded run](endpoint-replay.txt)

The earlier work was reviewed by AI agents. This formalization has not received external mathematical peer review.

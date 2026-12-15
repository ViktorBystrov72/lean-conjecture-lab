# O’Rourke’s three-dimensional sofa

[Joseph O’Rourke](https://mathoverflow.net/questions/246914) asked how large an object can pass through a corridor that turns twice, first in a horizontal plane and then in a vertical one. Each arm has a unit-square cross-section. The turns are far enough apart that moving them farther apart makes no difference.

<img src="corridor.svg" width="600" alt="Unit-square corridor with an entrance along x, a straight stretch of clear length M along y, and an exit along z.">

Write $M$ for the clear length between the inside corners. A body is a nonempty compact connected subset of $\mathbb R^3$. Its volume is Lebesgue measure. A continuous rigid motion must carry the entire body from the entry arm into the exit arm. Touching the walls is allowed, and both endpoint orientations are free. [Coordinates and sources](SOURCES.md)

## Theorem

For every $M\ge6$ the supremum of the volumes is the same number

$$
V=6-\sum_{k=0}^{\infty}\frac{8A_{2^k}-A_{2^{k+1}}}{8^{k+1}}.
$$

Each $A_n$ is an integer given by a [finite graph search](upper/REMOTE_GRID.md#definition-of-the-integers). For every positive integer $n$,

$$
\frac{A_n}{(n+4)^3}\le V\le\frac{A_n}{n^3},
\qquad A_{2n}\le8A_n.
$$

There is an explicit continuous passage at each lower endpoint. After $k$ terms the partial sum is $A_{2^k}/8^k$, an upper bound with error at most $72/2^k$. This gives an exact value with a computable error bound. The search is expensive even at modest resolutions.

**Attainment remains open.** There is a single compact connected body of volume $V$ for which every strictly smaller copy passes. At full size this body has a compact connected set of legal poses joining the arms. Such a set need not contain a continuous path between two specified poses. The proof leaves open whether *any* body of volume $V$ has a continuous passage. The series theorem applies to $M\ge6$. It gives no exact value for $M=4$.

[Paper (PDF)](orourke-distant-turns.pdf) · [LaTeX source](orourke-distant-turns.tex) · [Lean theorem](../../ConjectureLab/Orourke/Distant.lean) · [Proof guide](upper/REMOTE_LEAN.md)

The [follow-up notes on attainment](../../research/orourke-3d-sofa/attainment/) give geometric restrictions on maximizing bodies and study two ways the passage argument could fail. The [auxiliary Lean checks](../../research/orourke-3d-sofa/attainment/#verification) cover individual steps of these arguments.

## Proof

**Bound the diameter.** Follow a chord of the moving body. Before a long chord can turn, either its horizontal projection reaches a diagonal or the body reaches the second corner. Comparing the two linear forms $y+x$ and $y-x$ along a chord joining the entrance support planes rules out both events for a sufficiently long chord. A second application to arbitrary chords bounds the diameter by $\sqrt{33}<6$. The body therefore fits in a $6\times1\times1$ box at entry, and it cannot reach across the clear stretch. [Diameter proof](upper/REMOTE_NORMALIZATION.md#a-short-diameter-argument-for-the-distant-case)

**Eliminate translations.** At any orientation, move the body against the outer walls. For example, at the lower turn place the largest $x$ at one and the smallest $y,z$ at zero. The lower turn then requires a $z$ width at most one. Each material point must also lie within one unit of the largest $x$ or the smallest $y$. The upper turn has a corresponding test. When both tests hold, a straight translation joins the placements. This also works when a motion visits a turn more than once. [Two tests on rotations](upper/REMOTE_NORMALIZATION.md#two-tests-on-rotations)

**Count cubes.** Tile the entrance box by closed cubes of side $1/n$. Subdivide the facets of a four-dimensional cube to represent rotations by quaternions. Each vertex of the graph records a rotation cell and one of the two turns. Test the selected cube centers at the rotation cell center, allowing width $1+2/n$. A connected selection passes if a walk through intersecting cells joins the entry to an exit. Let $A_n$ be its largest possible size.

**Use the same error twice.** Rounding the material points and the rotation changes every coordinate difference by less than $2/n$. Thus every actual passage gives an accepted selection of all cubes that meet the body. Conversely, a walk gives rotation arcs through the cells. Along these arcs the entire selected cubes satisfy the tests at width $1+4/n$. Scaling the union by $n/(n+4)$ gives a legal passage at unit width and proves the lower bound. Refinement sends each fine cube to its parent and each walk to a coarser walk. This proves $A_{2n}\le8A_n$ and gives the series by telescoping from $A_1=6$. [Full argument](upper/REMOTE_GRID.md)

For example, the first two searches give the following intervals. The proof of $A_1=6$ is in Lean. The upper bound for $A_2$ uses a separate [C++ enumeration](upper/poses/remote_grid_second.cpp).

| $n$ | $A_n$ | Constructed volume | Upper bound |
| ---: | ---: | ---: | ---: |
| 1 | 6 | $6/125$ | $6$ |
| 2 | 44 | $11/54$ | $11/2$ |

**Pass to a single body.** Choose compatible selections along an infinite branch of the dyadic grids. Their unscaled unions decrease to a compact connected body of volume $V$. Each strictly smaller copy lies in a scaled union that has a continuous passage. [Limit body](upper/REMOTE_LIMIT.md) · [Equality criterion](upper/REMOTE_GRID.md#refinement-the-series-and-equality) · [Wall contact and clearance](upper/REMOTE_CLEARANCE.md)

## Numerical bounds

For $M\ge6$, we combine the extension of Khy Bolt’s gap-four passage with the upper bound from parallel sections to obtain

$$
1.929463 < \frac{208548717602189011}{108086391056891904}\le V\le\frac94=2.25.
$$

| Bound | Argument | Verification |
| --- | --- | --- |
| Lower, $M\ge4$ | [Khy Bolt’s free-end construction](https://doi.org/10.5281/zenodo.24747014) has diameter less than four. A continuous translation extends the passage to every longer corridor. | [Lengthening argument and volume check](../../research/orourke-3d-sofa/attainment/BOLT_EXTENSION.md) |
| Earlier lower, $M\ge4$ | A rational motion adapted from [Shane Fan’s double screw](variational/NOTICE.md) carries a connected union of cubes and triangular prisms of volume $82249929726018575/42717469848109056=1.9254401072553100\ldots$. | [Construction](variational/DOUBLE_SCREW.md#reproduction) · [Separate check of 48,897,159 cubes over 7,304 intervals](variational/DOUBLE_SCREW_REPLAY.md) |
| Upper, $M\ge6$ | A long section must cross the corner while the same pose accommodates every other section. Integrating the resulting constraints bounds the volume. | [Section comparison](upper/REMOTE_EXPOSURE.md) · [Two finite covers](upper/REMOTE_EXPOSURE.md#reproduction-and-scope-of-verification) |

The stronger lower bound uses Bolt’s published proof of the gap-four passage. The local code checks the volume sum and diameter estimate. Lean verifies the extension conditional on that passage. For the double screw and the upper bound, Lean checks supporting lemmas and the interval calculations, connectivity checks and counts use C++ and Python. The series theorem is independent of these computations.

## Verification

From the repository root with [Elan](https://lean-lang.org/install/) and Python 3.9 or later, run

```sh
lake exe cache get
python3 results/orourke-3d-sofa/verify.py
```

The [verifier](verify.py) builds the theorem in Lean 4.36.0, checks the [axiom reports](Audit.lean) for 219 named declarations and replays the proof export with `leanchecker`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. To run all six replay programs supplied by the pinned toolchain, append `--all-checkers`. See the [Lean guide](upper/REMOTE_LEAN.md#reproduce-the-proof) for details.

For the first two coefficients, sample motions and tests, use a C++17 compiler with 128-bit integers and run

```sh
r=results/orourke-3d-sofa
python3 "$r/upper/poses/remote_grid.py"
python3 "$r/upper/poses/remote_motion.py"
python3 -m unittest discover -s "$r/upper/poses" -p 'test_remote_*.py' -v
python3 "$r/variational/test_double_screw_replay.py" -v
```

The two full numerical checks have their own reproduction commands in the table above. The lower bound uses about 373 MiB of generated cell keys.

## Further reading

- [An arithmetic formula and signed binary digits](upper/REMOTE_DIGITS.md) and [a smaller search using 26 directions](upper/REMOTE_HEIGHTS.md)
- [A finite-witness criterion for ordinary attainment](upper/REMOTE_ATTAINMENT.md) and [contact conditions at the two turns](upper/REMOTE_CONTACTS.md)
- [Original question, related bounds and data attribution](SOURCES.md)

The proofs, formalization and verification programs were developed for this repository with AI assistance. The adapted trajectory data are available under [CC BY 4.0](variational/NOTICE.md).

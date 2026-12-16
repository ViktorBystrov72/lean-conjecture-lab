# O’Rourke’s three-dimensional sofa

[Joseph O’Rourke](https://mathoverflow.net/questions/246914) asked how large an object can pass through a corridor that turns twice, first in a horizontal plane and then in a vertical one. Each arm has a unit-square cross-section. The turns are far enough apart that moving them farther apart makes no difference.

<img src="corridor.svg" width="600" alt="Unit-square corridor with an entrance along x, a straight stretch of clear length M along y, and an exit along z.">

Write $M$ for the clear length between the inside corners. A body is a nonempty compact connected subset of $\mathbb R^3$. Its volume is Lebesgue measure. A continuous rigid motion must carry the entire body from the entry arm into the exit arm. Touching the walls is allowed, and both endpoint orientations are free. [Coordinates and sources](SOURCES.md)

## Theorem

For every $M\ge16/3$ the supremum of the volumes is the same number

$$
V=6-\sum_{k=0}^{\infty}\frac{8A_{2^k}-A_{2^{k+1}}}{8^{k+1}}.
$$

Each $A_n$ is an integer given by a [finite graph search](upper/REMOTE_GRID.md#definition-of-the-integers). For every positive integer $n$,

$$
\frac{A_n}{(n+4)^3}\le V\le\frac{A_n}{n^3},
\qquad A_{2n}\le8A_n.
$$

There is an explicit continuous passage at each lower endpoint. After $k$ terms the partial sum is $A_{2^k}/8^k$, an upper bound with error at most $72/2^k$. This gives an exact value with a computable error bound. The search is expensive even at modest resolutions.

**How far apart must the turns be?** The [original Lean proof](../../ConjectureLab/Orourke/Distant.lean) applies for $M\ge6$. The [physical transfer in Lean](upper/RemoteRigidTube.lean) extends the formula to $M\ge\sqrt{33}$. The [large-volume exclusion](upper/REMOTE_SEPARATION.md) lowers the sufficient threshold from [the earlier $5.67$](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/upper/AXIAL_CHORD.md) to $16/3$ using a written argument and an integer calculation. The least possible threshold is unknown.

**The maximum diameter is $\sqrt{33}$.** The [sharp example](upper/REMOTE_DIAMETER.md) passes at every $M\ge\sqrt{33}-2$, including four. A bent bar reaches the bound with two solid attachments and volume at least $\pi/1536$. Under a prescribed coordinate allowance $0\le r<1/2$ the maximum diameter at those gaps is $(1-2r)\sqrt{33}$. At zero allowance [equality forces a cut point](upper/REMOTE_PINCH.md). With connected dense interior the same diameter can only be approached.

**Attainment of the volume supremum remains open.** There is a single compact connected body of volume $V$ for which every strictly smaller copy passes. At full size this body has a compact connected set of legal poses joining the arms. Such a set need not contain a continuous path between two specified poses. The proof leaves open whether *any* body of volume $V$ has a continuous passage. This is the same question for every $M\ge16/3$.

At clear length four in the companion experiment, [compression](upper/REMOTE_SEPARATION.md#from-distant-turns-to-a-shorter-corridor), the [right limit](upper/REMOTE_MARGINS.md#the-open-corridor-gives-the-right-limit) and the [two diagonal sections](upper/NEARBY.md) give
$$
 V\le O(4)\le V(4)\le W(4)\le 2.30 .
$$
Here $O$ is the supremum with positive clearance, $V(M)$ the ordinary supremum and $W$ the relaxed maximum over compact connected sets of poses. Whether $V(4)=V$ remains open.

[Branch history and open questions](PROGRESS.md) · [Paper (PDF)](orourke-distant-turns.pdf) · [LaTeX source](orourke-distant-turns.tex) · [Lean theorem](../../ConjectureLab/Orourke/Distant.lean) · [Proof guide](upper/REMOTE_LEAN.md)

The [follow-up notes on attainment](../../research/orourke-3d-sofa/attainment/) give geometric restrictions on maximizing bodies and study two ways the passage argument could fail. The [auxiliary Lean checks](../../research/orourke-3d-sofa/attainment/#verification) cover individual steps of these arguments.

## Every positive clear length

The [one-sided limit theorem](upper/REMOTE_LIMITS.md) gives
$$
 0<O(M)=V(M+)\le V(M)\le V(M-)=W(M).
$$
All three agree except at most countably many lengths. The [exact volume sets](upper/REMOTE_VOLUME_SETS.md) are $[0,O(M))$ with clearance, $[0,W(M)]$ for compact connected traces, and either $[0,V(M))$ or $[0,V(M)]$ for continuous motions. [Finite unions of closed cubes](upper/REMOTE_SOLID.md) with connected dense interior attain precisely $(0,O(M))$ with clearance. One can reduce any body to zero volume while preserving all its legal poses and both arm tests at every positive gap. A [connected set of orientations](upper/REMOTE_INTERIOR.md) in the interior of the feasible rotation set joining the arms gives a continuous passage at full scale.

Every maximizer has a [connected boundary of volume zero](upper/REMOTE_SHELL.md) with exactly the same poses. [Ten directional views](upper/REMOTE_FACES.md) with exact depth data recover the whole maximizer. Six signed coordinate views determine its volume. [Stability and surface area](upper/REMOTE_STABILITY.md) give a boundary area of at most $6V\le13.14$ at a distant maximizer.

The [critical length](upper/REMOTE_FRONTIER.md) $C(r)$ answers an inverse question. At fixed $r>0$, a body of volume $(M+1)^3r$ has a passage with clearance exactly for $M<C(r)$. A compact connected trace realizes the exact target if and only if $M\le C(r)$. The boundary also gives the [largest translation allowance](upper/REMOTE_MARGINS.md) as a supremum.

The [ball comparison](upper/REMOTE_BALL.md) bounds how the cube root of the volume changes with the clear length. Its Lean proof includes Brunn–Minkowski for compact sets in three dimensions and a planar section inequality.

A [second finite search](upper/REMOTE_ENCLOSURES.md) uses integers $B_n(M)$ for **rational** positive gaps, without separating the turns. It computes $C(r)$ with a prescribed error for rational $r>0$. It also gives a series for $W(M)$ and lower approximations to $O(M)$. The pointwise gap between these approximations can persist at a jump.

[Finite time tables](upper/REMOTE_TIMED.md) test ordinary passage at exact rational volumes. One sequence of integer bounds on changes of pose must work at all resolutions. With these bounds fixed the maximal volume, if feasible, is attained and is given by a decreasing sequence of finite upper estimates. At six the criterion tests $A_n/(n+4)^3$ for all dyadic $n$. The [line algorithm](upper/REMOTE_TIMED.md#intersecting-line-sections) checks the walls of a supplied table in $O(n^3)$ operations.

## Proof

Start with the series at $M=6$. The paper and its Lean proof use the six-unit threshold throughout.

**Bound the diameter.** Follow a chord of the moving body. Before a long chord can turn, either its horizontal projection reaches a diagonal or the body reaches the second corner. Comparing the two linear forms $y+x$ and $y-x$ along a chord joining the entrance support planes rules out both events for a sufficiently long chord. A second application to arbitrary chords bounds the diameter by $\sqrt{33}<6$. The body therefore fits in a $6\times1\times1$ box at entry, and it cannot reach across the clear stretch. [Diameter proof](upper/REMOTE_NORMALIZATION.md#a-short-diameter-argument-for-the-distant-case)

**Eliminate translations.** At any orientation, move the body against the outer walls. For example, at the lower turn place the largest $x$ at one and the smallest $y,z$ at zero. The lower turn then requires a $z$ width at most one. Each material point must also lie within one unit of the largest $x$ or the smallest $y$. The upper turn has a corresponding test. When both tests hold, a straight translation joins the placements. This also works when a motion visits a turn more than once. [Two tests on rotations](upper/REMOTE_NORMALIZATION.md#two-tests-on-rotations)

**Count cubes.** Tile the entrance box by closed cubes of side $1/n$. Subdivide the facets of a four-dimensional cube to represent rotations by quaternions. Each vertex of the graph records a rotation cell and one of the two turns. Test the selected cube centers at the rotation cell center, allowing width $1+2/n$. A connected selection passes if a walk through intersecting cells joins the entry to an exit. Let $A_n$ be its largest possible size.

**Use the same error twice.** Rounding the material points and the rotation changes every coordinate difference by less than $2/n$. Thus every actual passage gives an accepted selection of all cubes that meet the body. Conversely, a walk gives rotation arcs through the cells. Along these arcs the entire selected cubes satisfy the tests at width $1+4/n$. Scaling the union by $n/(n+4)$ gives a legal passage at unit width and proves the lower bound. Refinement sends each fine cube to its parent and each walk to a coarser walk. This proves $A_{2n}\le8A_n$ and gives the series by telescoping from $A_1=6$. [Full argument](upper/REMOTE_GRID.md)

Here are the first four grids. The proof of $A_1=6$ is in Lean. The upper bound for $A_2$ uses a separate [C++ enumeration](upper/poses/remote_grid_second.cpp). [Compulsory sections of the first turn](upper/REMOTE_THIRD.md) give the third coefficient and bound the fourth. The fourth construction is a lower certificate. Its optimality is open.

| $n$ | $A_n$ | Constructed volume | Upper bound |
| ---: | ---: | ---: | ---: |
| 1 | 6 | $6/125$ | $6$ |
| 2 | 44 | $11/54$ | $11/2$ |
| 3 | 120 | $120/343$ | $40/9$ |
| 4 | $245\le A_4\le248$ | $245/512$ | $31/8$ |

Thus $104\le8A_2-A_4\le107$. The [general refinement theorem](upper/REMOTE_MULTIPLES.md) gives $A_{kn}\le k^3A_n$ for every positive integer factor $k$, so $A_3$ can start a series with a different sequence of denominators.

**Pass to a single body.** Choose compatible selections along an infinite branch of the dyadic grids. Their unscaled unions decrease to a compact connected body of volume $V$. Each strictly smaller copy lies in a scaled union that has a continuous passage. [Limit body](upper/REMOTE_LIMIT.md) · [Equality criterion](upper/REMOTE_GRID.md#refinement-the-series-and-equality) · [Wall contact and clearance](upper/REMOTE_CLEARANCE.md)

**Control the approximations.** For the outer covers of any relaxed maximizer at six, [one sequence of walks](upper/REMOTE_BUDGET.md) has rotation length $o(n^2)$ and $o(n^{3/2})$ changes of label, with summable normalized costs over dyadic levels. This leaves open the [uniform bounds needed for ordinary attainment](upper/REMOTE_ATTAINMENT.md).

**Change the gap.** At a visit of a specified point to the first corner, distances to a pair of material points exclude a ball about a point on their chord. At the mean entrance station this gives diameter at most $\sqrt{33}$ whenever $M>\sqrt{41}/2$. Moving each pose down just enough to clear the top wall shows that $V(M)$ is nonincreasing from $\sqrt{33}-2$ onwards. For $M\ge16/3$, combining the excluded balls with losses at two outer walls shows that any passing body of volume at least $1.924$ has diameter strictly less than $16/3$. The same proof works for connected sets of poses. Such bodies transfer in both directions, and all smaller nonnegative volumes already occur at six. [Diameter, transfer and integer cover](upper/REMOTE_SEPARATION.md)

## Numerical bounds

For $M\ge16/3$, we combine the extension of Khy Bolt’s gap-four passage with the upper bound from parallel sections to obtain

$$
1.929463 < \frac{208548717602189011}{108086391056891904}\le V\le\frac{219}{100}=2.19.
$$

| Bound | Argument | Verification |
| --- | --- | --- |
| Lower, $M\ge4$ | [Khy Bolt’s free-end construction](https://doi.org/10.5281/zenodo.24747014) has diameter less than four. A continuous translation extends the passage to every longer corridor. | [Lengthening argument and volume check](../../research/orourke-3d-sofa/attainment/BOLT_EXTENSION.md) |
| Earlier lower, $M\ge4$ | A rational motion adapted from [Shane Fan’s double screw](variational/NOTICE.md) carries a connected union of cubes and triangular prisms of volume $82249929726018575/42717469848109056=1.9254401072553100\ldots$. | [Construction](variational/DOUBLE_SCREW.md#reproduction) · [Separate check of 48,897,159 cubes over 7,304 intervals](variational/DOUBLE_SCREW_REPLAY.md) |
| Upper at six | A long section must cross the corner while the same pose accommodates every other section. This limits both slice lengths and the overlap of successive projections. | [Section comparison](upper/REMOTE_EXPOSURE.md) · [Two finite covers](upper/REMOTE_EXPOSURE.md#reproduction-and-scope-of-verification) |
| Upper for $M\ge3$ | Two partial turns give a common station in long sections even when the body can occupy both wings at once. The resulting bound is $W(M)\le23/10$. | [Half turns](upper/NEARBY.md) · [Finite covers](upper/NEARBY.md#reproduction-and-scope) |
| Transfer to $M\ge16/3$ | Excluded balls along a diameter and two disjoint wall regions force volume below $481/250$ for long bodies. The cubes of the double screw already exceed that volume. | [Separation argument](upper/REMOTE_SEPARATION.md) · [Two integer covers](upper/REMOTE_SEPARATION.md#integer-cover-and-reproduction) |

The stronger lower bound uses Bolt’s published proof of the gap-four passage. The local code checks the volume sum and diameter estimate. Lean verifies the extension conditional on that passage. For the double screw and the upper bound, Lean checks supporting lemmas. The interval calculations, connectivity checks and counts use C++ and Python. These estimates improve on the numerical comparison in the paper above. The series theorem for $M\ge\sqrt{33}$ is independent of these computations.

## Verification

From the repository root with [Elan](https://lean-lang.org/install/) and Python 3.9 or later, run

```sh
lake exe cache get
python3 results/orourke-3d-sofa/verify.py
```

The [verifier](verify.py) builds the theorem in Lean 4.36.0, checks the [axiom reports](Audit.lean) for 219 named declarations and replays the proof export with `leanchecker`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. To run all six replay programs supplied by the pinned toolchain, append `--all-checkers`. See the [Lean guide](upper/REMOTE_LEAN.md#reproduce-the-proof) for details.

For the first three coefficients, sample motions and tests, use a C++17 compiler with 128-bit integers and run

```sh
r=results/orourke-3d-sofa
python3 "$r/upper/poses/remote_grid.py" --third
python3 "$r/upper/poses/remote_motion.py"
python3 "$r/upper/poses/remote_gap.py"
python3 -m unittest discover -s "$r/upper/poses" -p 'test_remote_*.py' -v
python3 "$r/variational/test_double_screw_replay.py" -v
```

The [combined verifier](upper/verify_exposure.py) checks the sections, length changes, passage criteria, one-sided limits, volume intervals and finite searches. It matches public theorems and lemmas to their axiom reports and replays the export with both `leanchecker` and `lean4lean`. Run it with `python3 results/orourke-3d-sofa/upper/verify_exposure.py`. The full numerical checks have their own reproduction commands in the table above and in the [grid certificate](upper/REMOTE_THIRD.md#reproduction). The double-screw replay uses about 373 MiB of generated cell keys.

## Further reading

- [Original gap-four construction and certificates](GAP_FOUR.md) and [its follow-up on tied contacts](upper/REMOTE_TIED_ENDPOINT.md)
- [An arithmetic formula and signed binary digits](upper/REMOTE_DIGITS.md) and [a smaller search using 26 directions](upper/REMOTE_HEIGHTS.md)
- [A finite-witness criterion for ordinary attainment](upper/REMOTE_ATTAINMENT.md) and [contact conditions at the two turns](upper/REMOTE_CONTACTS.md)
- [Original question, related bounds and data attribution](SOURCES.md)

The proofs, formalization and verification programs were developed for this repository with AI assistance. The adapted trajectory data are available under [CC BY 4.0](variational/NOTICE.md).

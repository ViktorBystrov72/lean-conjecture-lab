# Lean Conjecture Lab

Proofs and counterexamples to published mathematical questions. Each entry links to the original statement, explains the argument, and identifies what Lean checked.

## Results

| No. | Question | Result | Publication | Lean verification |
| ---: | --- | --- | --- | --- |
| 1 | [OEIS A250346](#oeis-a250346) · Arrays with bounded entries and multiplicity | [Proof of Hardin’s recurrence for every length and Barker’s generating function](results/oeis-a250346/) | [aiXiv:2612.04087](https://aixiv.online/abs/2612.04087) | ✅ [Recurrence](ConjectureLab/ShiftedArrays.lean) · [Generating function](ConjectureLab/ShiftedArraysSeries.lean) |
| 2 | [Packing eighteen unit squares](#packing-eighteen-unit-squares) | Minimum container side $(7+\sqrt{7})/2$ · [Independent verification](research/pack-18-squares/follow-up/endpoint.md) | [aiXiv:2612.04117](https://aixiv.online/abs/2612.04117) | ✅ [Minimum for arbitrary real rotations](ConjectureLab/SquarePacking18.lean) |
| 3 | [O’Rourke’s three-dimensional sofa](#orourkes-three-dimensional-sofa) · Two distant turns | [Exact series for the volume supremum](results/orourke-3d-sofa/) for $M\ge16/3$ | — | ✅ [Series at six](ConjectureLab/Orourke/Distant.lean) and [transfer for $M\ge\sqrt{33}$](results/orourke-3d-sofa/upper/RemoteRigidTube.lean) · 🟢 [Extension to $16/3$](results/orourke-3d-sofa/upper/REMOTE_SEPARATION.md) and [numerical bounds](results/orourke-3d-sofa/#numerical-bounds) |
| 4 | [OEIS A250351](#oeis-a250351) · Shifted intervals of any width | [All 14 empirical formulas](results/oeis-a250351/#the-14-oeis-formulas) · Sharp row cutoff and cubic algorithm · Column recurrences of order $3\cdot 2^{k-2}$ for $k\ge2$ | — | ✅ [Row and column theorems, stabilization, both determinant signs, all 14 formulas and minimal orders for widths 1–7](results/oeis-a250351/#lean) |

### Verification symbols

- ✅ Full result checked in Lean.
- 🟢 Partial Lean verification with a computer-assisted proof of the full result.
- 🟡 Partial Lean verification of a written proof.
- ⬜ Proof or verification outside Lean.
- ★ Documented independent external confirmation of the result.

The symbols follow [Cinna Davis’s catalogue](https://github.com/1337isnot1337/solved-conjectures#results).

## OEIS A250346

How many arrays of length $n$ satisfy two rules? The entry at position $i$ must be one of $i,i+1,i+2,i+3$, and no integer may occur more than twice. For $n=3$, only $(3,3,3)$ and $(4,4,4)$ break the second rule. That leaves $4^3-2=62$ arrays.

This is the $k=3$ column of [OEIS A250351](#oeis-a250351).

**R. H. Hardin’s recurrence holds for every $n\ge0$.** Let $a_n$ count these arrays, with $a_0=1$ for the empty array. The first six counts are $1,4,16,62,235,888$. The rest follow from

$$
a_{n+6}+2a_{n+3}+5a_{n+2}=4a_{n+5}+a_n.
$$

Before filling position $i$, we only need to know how often $i$, $i+1$ and $i+2$ have appeared. The first two counts range from zero to two. Only the preceding position could have used $i+2$, and $i+3$ is always new. This gives $3\times3\times2=18$ states. We check the recurrence at $n=0$ for the number of continuations from each state. Summing over the allowed next entries proves the induction step.

Lean verifies the recurrence and Colin Barker’s generating function for the positive lengths listed in OEIS.

$$
\sum_{n\ge1} a_n x^n=\frac{x(4-2x^2-5x^3+x^5)}{1-4x+2x^3+5x^4-x^6}.
$$

[Original OEIS entry](https://oeis.org/A250346) · [Proof and state table](results/oeis-a250346/) · [Paper (PDF)](results/oeis-a250346/A250346-arxiv.pdf) · [Lean recurrence](ConjectureLab/ShiftedArrays.lean) · [Lean generating function](ConjectureLab/ShiftedArraysSeries.lean)

<a id="verify"></a>
<a id="verify-the-oeis-result"></a>

The repository pins Lean and Mathlib to version 4.36.0. On a fresh clone, `lake exe cache get` downloads precompiled Mathlib dependencies. To verify the result from the repository root with [Elan](https://lean-lang.org/install/) and Python 3, run

```sh
lake build
lake env lean results/oeis-a250346/Audit.lean
lake env leanchecker ConjectureLab.ShiftedArrays
lake env leanchecker ConjectureLab.ShiftedArraysSeries
python3 results/oeis-a250346/verify.py
```

The Python check runs offline. To compare the counts with the 210 published values, download the [OEIS table](https://oeis.org/A250346/b250346.txt) and pass its path to the script with `--b-file`.

## Packing eighteen unit squares

**We independently confirmed Mira Cult's optimality result for Hämäläinen's 1980 packing.** The smallest square that holds eighteen unit squares has side $(7+\sqrt7)/2 \approx 4.822875655532295$. Each tile can move and rotate freely, and tiles may touch. The construction below attains the minimum. [Historical construction](https://erich-friedman.github.io/papers/squares/squares.html#figure7) · [Mira Cult's 2026 proof](https://github.com/Mira-Cult/math/tree/78bec6aacebf304d942a9225e16c2f18165778ff/notes/geometry/unit-square-packing-18)

<img src="research/pack-18-squares/layouts/hamalainen-rack.svg" width="400" alt="Eighteen unit squares in Hämäläinen’s packing, with one assigned dot per tile and three crosses for the unassigned marks.">

The dots and crosses explain how the proof covers every arrangement. Each tile can be assigned a distinct point from the same set of 21. The three unused points, shown as crosses here, determine one of 187 cases up to rotation and reflection.

Lean checks Hämäläinen's exact construction and the lower bound for every real centre and angle. The proof uses Mira Cult's points, division into cases and geometric argument. It rules out a smaller container in all 428 regions. C++ and Python propose geometric cuts and bounds. The Lean kernel checks that they preserve every admissible position, including boundary contacts.

- [Theorems](ConjectureLab/SquarePacking18.lean) · [Packing definition](ConjectureLab/Pack18/Coordinates.lean) · [Proof guide](research/pack-18-squares/formal/README.md) · [Axiom report](research/pack-18-squares/formal/verification.txt)
- [Independent C++ and Python verification](research/pack-18-squares/follow-up/endpoint.md) · [Recorded output](research/pack-18-squares/follow-up/endpoint-replay.txt)

The default `lake build` omits `ConjectureLab.SquarePacking18`. To check the proof using Python 3.10 or later and the pinned Lean dependencies, follow the [prepared certificate instructions](research/pack-18-squares/formal/README.md#use-the-prepared-certificates). To generate the certificates locally with a C++20 compiler supporting signed 128-bit integers, run

~~~sh
python3 -B research/pack-18-squares/formal/verify.py --jobs 2
~~~

The full check generates about 870 MiB of proof hints and takes many CPU hours. Floating-point differences can change the proposed cuts. If the generated Lean files differ from the checked-in sources, the script stops before overwriting them. The [proof guide](research/pack-18-squares/formal/README.md#reproduce-the-proof) covers the Mathlib cache and replay of all local dependencies.

## O’Rourke’s three-dimensional sofa

[Joseph O’Rourke](https://mathoverflow.net/questions/246914) asked how large an object can be and still turn two corners in perpendicular planes. Each arm has a unit-square cross-section. The green part has clear length $M$. The object may rotate freely and touch the walls.

<img src="results/orourke-3d-sofa/corridor.svg" width="560" alt="The corridor turns from the x direction into the y direction, runs a clear length M, then turns upward along z.">

**For every $M\ge16/3$ the same computable series gives the supremum $V$.** First take $M=6$. At entry every passing body fits in a $6\times1\times1$ box. Divide this box into cubes of side $1/n$. Let $A_n$ be the size of the largest connected selection that passes a [finite test on rotations](results/orourke-3d-sofa/upper/REMOTE_GRID.md#definition-of-the-integers). Every passage at six gives a selection of at most $A_n$ cubes. Shrinking a largest selection by the factor $n/(n+4)$ gives a body with a continuous passage.

$$
\frac{A_n}{(n+4)^3}\le V\le\frac{A_n}{n^3},
\qquad
V=6-\sum_{k=0}^{\infty}\frac{8A_{2^k}-A_{2^{k+1}}}{8^{k+1}}.
$$

The gap is at most $72/n$. Lean verifies the [original series](ConjectureLab/Orourke/Distant.lean) for $M\ge6$ and [transfer](results/orourke-3d-sofa/upper/RemoteRigidTube.lean) for $M\ge\sqrt{33}$. A [computer-assisted diameter bound](results/orourke-3d-sofa/upper/REMOTE_SEPARATION.md) extends the formula to $M\ge16/3$.

Two separate geometric estimates give **$1.929463<V\le 2.19$**. The lower bound [extends Khy Bolt’s published gap-four passage](research/orourke-3d-sofa/attainment/BOLT_EXTENSION.md). The [upper bound](results/orourke-3d-sofa/upper/REMOTE_EXPOSURE.md) compares parallel sections at the instant the two arms of the corridor meet on one of them.

**What happens for closer turns?** At clear length four we have $V\le O(4)\le V(4)\le W(4)\le2.30$. The [upper bound](results/orourke-3d-sofa/upper/NEARBY.md) applies for every $M\ge3$. The [one-sided limits](results/orourke-3d-sofa/upper/REMOTE_LIMITS.md) identify the open supremum $O(M)$ and relaxed maximum $W(M)$ for every $M>0$. A [finite search](results/orourke-3d-sofa/upper/REMOTE_ENCLOSURES.md) computes the critical length for a prescribed normalized volume with a certified error. Whether $V(4)=V$ remains open.

**Attainment remains open.** Can a body of volume exactly $V$ make both turns by a continuous motion? [All smaller volumes](results/orourke-3d-sofa/upper/REMOTE_VOLUME_SETS.md) occur. At six, [finite time tables](results/orourke-3d-sofa/upper/REMOTE_TIMED.md) characterize attainment by a common bound on changes of pose at each accuracy, valid at every dyadic resolution. The [research notes](research/orourke-3d-sofa/attainment/) describe the remaining obstructions.

[Result and proof](results/orourke-3d-sofa/) · [Research history and open questions](results/orourke-3d-sofa/PROGRESS.md) · [Paper (PDF)](results/orourke-3d-sofa/orourke-distant-turns.pdf) · [Lean theorem](ConjectureLab/Orourke/Distant.lean) · [Numerical checks](results/orourke-3d-sofa/#numerical-bounds)

To verify the series from the repository root with Elan and Python 3.9 or later, run

```sh
lake exe cache get
python3 results/orourke-3d-sofa/verify.py
```

## OEIS A250351

[R. H. Hardin’s table](https://oeis.org/A250351) counts arrays of length $n$ with $i\le x_i\le i+k$ in which each value occurs at most twice. **All seven row polynomials and all seven column recurrences listed as empirical in OEIS hold throughout their stated ranges.** The [Lean proofs](results/oeis-a250351/#lean) include the finite calculations and establish the minimal orders $1,3,6,12,24,48,96$ for these seven columns.

For each $n\ge3$ a monic polynomial of degree $n$ gives the row from $k=n-2$ onward. One step earlier it strictly overcounts. The [row algorithm](results/oeis-a250351/#computing-a-row-polynomial) computes all coefficients in $O(n^3)$ arithmetic operations. [Lean](ConjectureLab/ShiftedArraysRowAlgorithm.lean) proves the formula and strict positivity of all forward differences through order $n$ in the polynomial range. The row generating function over positive widths has reduced denominator $(1-y)^{n+1}$.

For fixed $k$, process the possible values in order. A subset records which of the last $k$ positions are filled. For $k\ge2$ the $2^k$-state matrix has powers of rank $d=3\cdot 2^{k-2}$ from step $\lfloor k/2\rfloor$ onward over every field. Over every field of characteristic zero this is the [first step with rank $d$](ConjectureLab/ShiftedArraysIndex.lean). In characteristic $p$ the sharp bound over all widths is $1$ for $p=2$, $2$ for $p=3$ and $p-2$ for $p\ge5$. This gives a recurrence of order $d$ for every length, including the [earlier case of width 3](#oeis-a250346). In the generating function over lengths starting at zero, the denominator degree exceeds the numerator degree by $3(k-1)$.

**Is this order always minimal?** The [certificates](results/oeis-a250351/#certified-minimal-orders) prove it through width 24. For every $k\ge2$ the minimal order $L_k$ equals the rank over $\mathbb Q$ of $(T(i+j,k))_{0\le i,j<d}$. A [smaller determinant](results/oeis-a250351/#when-is-the-order-minimal) of size $d-3(k-1)$ gives an equivalent test in Lean. The [compressed transfer](ConjectureLab/ShiftedArraysCompression.lean) of the same size gives the numerator before cancellation. The [paper and binary certificates](results/oeis-a250351/#a-recurrence-for-every-column) give the lower bounds $24k/5$ and $5k-799$ for $k\ge5$, and $L_k\ge 9k-O(1)$ as $k$ grows. For the Hankel determinant, [Lean](ConjectureLab/ShiftedArraysSigns.lean) proves the exact sign in $\det H_k=\pm a_k^2$. Whether $a_k$ is always nonzero remains open.

The [follow-up notes](research/oeis-a250351/) prove **$L_k\ge c\,k\log k$** for some absolute $c>0$ and all sufficiently large $k$. They also give four tests for cancellation. For all sufficiently large widths, the reciprocals of the seven eigenvalues of largest modulus are poles of the generating function. These results are outside the Lean formalization.

With [independent weights for the allowed offsets](results/oeis-a250351/#weights-for-the-allowed-offsets), the paper proves minimality at every width. Specialization can lower the order even for positive symmetric weights, so this argument alone does not settle the unweighted case.

[Result and verification](results/oeis-a250351/) · [Paper (PDF)](results/oeis-a250351/A250351.pdf) · [Lean audit](results/oeis-a250351/Audit.lean)

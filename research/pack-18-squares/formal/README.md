# Packing 18 unit squares in Lean

**Optimal Packing of 18 Unit Squares in a Square: A Complete Lean Formalization**

Viktor Bystrov (2026) · [aiXiv:2612.04117](https://aixiv.online/abs/2612.04117) · [Paper (PDF)](pack18.pdf) · [LaTeX source](pack18.tex)

[Lean theorem](../../../ConjectureLab/SquarePacking18.lean) · [Verification script](verify.py) · [Verification record](verification.txt) · [Certificates](https://github.com/ViktorBystrov72/math/releases/tag/pack18-lean-v1.0.0)

The paper is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The [MIT license](../../../LICENSE) covers the proof and verification software.

The public statement is in [SquarePacking18.lean](../../../ConjectureLab/SquarePacking18.lean).
For every real side length $L$, the theorem `ConjectureLab.Pack18.exact_side` states

$$
\big(\exists x,y,\theta:\mathrm{Fin}\ 18\to\mathbb R,\;
   \mathrm{Admissible}(L,x,y,\theta)\big)
\quad\Longleftrightarrow\quad
\frac{7+\sqrt{7}}{2}\le L.
$$

[Admissible](../../../ConjectureLab/Pack18/Coordinates.lean) uses local coordinates
$-1/2\le u,v\le 1/2$. Tile $i$ maps a point to

$$
(x_i + u\cos\theta_i-v\sin\theta_i,\quad
 y_i + u\sin\theta_i+v\cos\theta_i).
$$

All such points must lie in $[0,L]^2$. Points of two distinct tiles must differ
when both pairs of local coordinates lie in the open square. This allows contacts
along edges and at vertices. There is no restriction on the real angles or centres.
The theorem `minimum_coordinates` expresses the result as an attained minimum.

[Minimum](../../../ConjectureLab/Pack18/Minimum.lean) isolates the implication
from `CenteredSupport` to optimality. The public module supplies its premise
as `centered_support` and states `minimum` without any hypotheses.
The [verification record](verification.txt) includes the definitions, theorem
types and the output of `#print axioms` for 17 declarations. The minimum uses
only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce the proof

Use the Lean toolchain and Mathlib revision pinned at the repository root, Python
3.10 or later, and a C++20 compiler with signed 128-bit integers. The Python
programs use the standard library. From the repository root, run

```sh
lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse \
  Mathlib.Basic.Sign.Basic Mathlib.Data.Nat.Basic Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.Linarith Mathlib.Tactic.LinearCombination Mathlib.Tactic.Ring
python3 -B research/pack-18-squares/formal/verify.py --jobs 2
```

`ConjectureLab.lean` omits `ConjectureLab.SquarePacking18`, so a regular
`lake build` can check the other results without the large traces. The script
generates the local hints, builds the Lean modules, prints the
definitions and axiom reports from [Audit.lean](Audit.lean), and runs
`leanchecker` on the public theorem module. Use `--jobs 1` for the smallest
memory footprint. The full proof is computationally expensive. The script
builds the large modules separately so a later run can reuse finished modules.

For a second kernel replay of every project module used by the proof, add
`--replay-all`.

### Use the prepared certificates

The [Pack18 release](https://github.com/ViktorBystrov72/math/releases/tag/pack18-lean-v1.0.0)
includes a copy of the source tree with all 276 certificates. GitHub's
automatic source archives omit these files. Download `packing18-lean.tar.xz`
and `packing18-lean.tar.xz.sha256` into an empty directory, then run

```sh
shasum -a 256 -c packing18-lean.tar.xz.sha256
tar -xJf packing18-lean.tar.xz
shasum -a 256 -c packing18-inputs.sha256
cd packing18
```

With Python and the pinned Lean dependencies installed, run the following
command from this directory. It skips the C++ search. Lean still checks the
geometric argument for every case. The first build can take many hours.

```sh
python3 -B research/pack-18-squares/formal/verify.py --prepared --jobs 1
```

The underlying commands for a prepared build are

```sh
lake build ConjectureLab.SquarePacking18
lake env lean research/pack-18-squares/formal/Audit.lean
lake env leanchecker -v ConjectureLab.SquarePacking18
```

On a first build use the script to limit the number of simultaneous checks.
A plain `leanchecker` invocation on one module checks the declarations of
that module relative to its imports. The `--replay-all` option invokes it
separately on the whole local import graph, including the geometric proofs.

### Data and trust

The generators reconstruct about 870 MiB of local `.p18` files in
`formal/certificates/`. To regenerate those files without building Lean, run
`python3 -B research/pack-18-squares/formal/prepare.py`. With `--check`, this
command regenerates the hints and Lean modules in a temporary directory and
compares their bytes to the existing files. A module name can select a single
case, for example `Leaf53_14`.

[search.cpp](search.cpp) uses floating point arithmetic to propose cuts.
[guards.py](guards.py) uses rational arithmetic to propose bounds on the
surviving cells. These programs supply candidate data. The Lean kernel checks
the inequalities, the coverage of whole closed intervals, the transitions
between polygons, and the final contradiction or lower bound. Replacing the
search by another program requires producing valid proofs of the same claims.

To test how the verifier responds to a false conclusion, run
`python3 -B research/pack-18-squares/formal/reject.py`. It creates a trace
with one occupied mark, eight initial boxes and no geometric cuts. The trace
claims that the boxes are all empty. This test requires an error from
the Lean kernel for each of the two row representations.

A different floating point implementation may lead to different search hints.
If this changes generated Lean text, `prepare.py` lists the affected files
and stops before installing the generated files. To check the published
proof unchanged, use the [prepared certificates](#use-the-prepared-certificates).
Use `--rewrite-lean` only if you intend to replace the generated Lean files.
After changing the hints, use a clean build
of the affected Lean modules to test the new data. Lake can reuse a compiled
theorem when only an external hint file changes.

[Decode.lean](../../../ConjectureLab/Pack18/Decode.lean),
[SparseRead.lean](../../../ConjectureLab/Pack18/SparseRead.lean), and
[BranchRead.lean](../../../ConjectureLab/Pack18/BranchRead.lean)
build proof terms. Each step applies a proved lemma with equalities witnessed
by reflexivity. A successful search, a digest, or the return value of a C++
or Python program supplies no premise to the final theorem. The axiom audit
allows only `propext`, `Classical.choice`, and `Quot.sound`.

## How the lower bound works

Let $H=(7+\sqrt7)/2$ and $U=4822876/10^6$. The proof centres the side-$L$
container in the side-$U$ test box. The distance from its walls to the test
box is $(U-L)/2$. The wall estimates use the actual container.

1. [Construction](../../../ConjectureLab/Pack18/Construction.lean) checks
   Hämäläinen's placement using integer pairs for $a+b\sqrt7$. It verifies
   containment and all 153 pairs. [Models](../../../ConjectureLab/Pack18/Models.lean)
   and [Coordinates](../../../ConjectureLab/Pack18/Coordinates.lean) relate
   real unit directions, real angles, and unscaled local coordinates.
2. [RackGeometry](../../../ConjectureLab/Pack18/RackGeometry.lean) proves that
   every tile in the test box contains a strict interior mark from a fixed
   set of 21. A quarter turn and the chart
   $((1-t^2)/(1+t^2), 2t/(1+t^2))$, $0\le t\le1$, cover all orientations.
   The strip bounds apply to entire intervals of $t$.
   [Scene](../../../ConjectureLab/Pack18/Scene.lean) uses disjoint interiors
   to obtain 18 distinct owners. [OrbitData](../../../ConjectureLab/Pack18/OrbitData.lean)
   checks the symmetry witnesses for all 1,330 possible triples of unused marks.
3. [Reduction](../../../ConjectureLab/Pack18/Reduction.lean) sends each packing
   to one of 187 classes. [Partition](../../../ConjectureLab/Pack18/Partition.lean)
   checks the count of 428 regions and proves coverage using closed cuts.
   A cut includes equality on both sides. For 169 classes the proof rules out
   an occupied subset of the rack directly, which also rules out all 178 of
   their listed regions. For the other 18 classes it checks 250 regions.
   The theorem `all_428_regions` pairs the count with the conclusion for every
   entry of the partition.
4. [Separation](../../../ConjectureLab/Pack18/Separation.lean) proves the
   separating-axis criterion for disjoint open squares.
   [Band](../../../ConjectureLab/Pack18/Band.lean) and
   [Weights](../../../ConjectureLab/Pack18/Weights.lean) turn it into bounds
   valid over closed angular cells. [Plane](../../../ConjectureLab/Pack18/Plane.lean)
   and [Fan](../../../ConjectureLab/Pack18/Fan.lean) prove the vertex tests for
   halfplanes. [Step](../../../ConjectureLab/Pack18/Step.lean) and
   [Ledger](../../../ConjectureLab/Pack18/Ledger.lean) show that each edit
   preserves every real pose satisfying the hypotheses. The fast integer
   comparisons and sparse rows have separate soundness lemmas.
5. If a required tile has no live cell, the region is impossible. Otherwise
   [Envelope](../../../ConjectureLab/Pack18/Envelope.lean) checks that the
   surviving polygons lie in the proposed boxes. The wall and bridge argument
   uses either [two full chords](../../../ConjectureLab/Pack18/Chord.lean)
   or [the possible separating faces](../../../ConjectureLab/Pack18/Faces.lean).
   [Span](../../../ConjectureLab/Pack18/Span.lean) and
   [Tickets](../../../ConjectureLab/Pack18/Tickets.lean) combine the verified
   inequalities to force $H\le L$.
6. [AllClasses](../../../ConjectureLab/Pack18/AllClasses.lean) checks that
   the family of exclusions covers every class. Consequently a centred packing
   with $4<L\le U$ has $H\le L$. The fixed vector
   $((H-3)/2,(H-4)/2)$ is a unit vector and witnesses `CenteredSupport`.
   For $L\le4$ an alleged packing would also fit at $9/2<H$. For $L>U$ the
   lower bound follows from $H<U$. The upper construction completes the proof.

## Certificate inventory

| Input | Role |
| --- | --- |
| [masks.json](masks.json) | 45 obstructions shared by 169 classes, checked by [Subsets](../../../ConjectureLab/Pack18/Subsets.lean) |
| [seeds.json](seeds.json) | 8 reusable systems of bounds, inherited only after the [refinement check](../../../ConjectureLab/Pack18/Inheritance.lean) |
| [plan.json](plan.json) | 223 traces for 250 regions, with the applicability to each region proved separately |
| [assemble.py](assemble.py) | Generates the import list and terms accepted by [Complete](../../../ConjectureLab/Pack18/Complete.lean) |

Of the 250 regions, 151 use a direct contradiction, 39 use the chord
argument, and 60 use the face argument. A single trace may close several
regions when their inequalities imply the same restrictions. The proof
of coverage does not depend on the inventory counts reported by Python.

The construction, control points, case division, and geometric ideas come
from the work cited in the [endpoint report](../follow-up/endpoint.md).
The static tables [RackData](../../../ConjectureLab/Pack18/RackData.lean),
[OrbitData](../../../ConjectureLab/Pack18/OrbitData.lean), and
[PartitionData](../../../ConjectureLab/Pack18/PartitionData.lean) are included
in the source. The kernel checks them against their specifications.
The 78 angular slabs of the rack use 1,344 columns and 5,276 mark intervals.
The three tables can be regenerated with [generate_rack.py](generate_rack.py),
[generate_orbits.py](generate_orbits.py), and
[generate_partition.py](generate_partition.py). Only the last command needs
the seven pinned upstream tables. Use `--source DIR` with a local copy.
The proof itself can run offline once the toolchain and dependencies are installed.

[Reading a certificate](FORMAT.md) describes the input records and follows
two examples in class 53 from their traces to the class theorem.

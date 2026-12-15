# One contact distribution for a whole maximizing trace

Fix a relaxed maximizer $B$ of volume $V$ and a compact connected
rotation trace $S$ with entrance and exit marks as in
[the variation inequality](PRESSURE.md). Use the conventions there
for active contacts $(R,a,b,n)$, including the requirement that the
outer point $a$ is a true support point. The following results apply
to every such pair $(B,S)$.

## A common probability on balanced packets

Call a list of four active contacts at one rotation with nonnegative
weights of sum one a packet if
$$
                 \sum_{i=1}^4 t_i(a_i-b_i)\times n_i=0 .
$$
Repetitions and zero weights are allowed. Retain the finite labels
of each contact, including its type, and both outer witnesses of a
gate. The space $K$ of packets is compact. Indeed the defining
relations are closed in products of the compact parameter sets used
in [the proof of the variation inequality](PRESSURE.md).
For a $C^1$ field $X$ write
$$
  F_X(k)=\sum_i t_i n_i\cdot(X(a_i)-X(b_i)).
$$

**Theorem.** There is one regular probability $\mu$ on $K$ with
$$
       \int_B \operatorname{div}X\,dp=3V\int_K F_X\,d\mu
       \qquad\text{for every }C^1\text{ field }X. \tag{1}
$$
No differentiability of the body or of a motion is assumed. In
particular, torques balance separately in every packet, including on
the support of the probability.

**Proof.** In the real Banach space of continuous functions on $K$ form
the linear subspace of the functions
$$
 G_X=F_X-\frac1{3V}\int_B\operatorname{div}X\,dp.
$$
It is disjoint from the open convex cone of functions strictly negative
everywhere, by the variation inequality. Separation gives a continuous
linear functional $L$ and a real $u$ with $L(f)<u\le L(G_X)$ on that
cone and subspace. The subspace is linear, so $L(G_X)=0$ and $u\le0$.
Thus $L$ is strictly positive on strictly positive functions. Adding
arbitrarily small positive constants gives positivity on all nonnegative
functions. Divide by $L(1)>0$. The Riesz representation theorem now
gives the claimed probability. In particular it is the linearity in
$X$ that allows us to move the choice of distribution outside the
universal quantifier.

## Surface area and force transmission

Let $\lambda$ be the probability on single labeled contacts obtained
by sampling a packet and then a branch with its specified weight.
Denote the support of $\lambda$ by $J$. Every contact in $J$ occurs
in some packet in the support of $\mu$, possibly with zero weight at
a limiting packet. In fact $\lambda$ is concentrated on contacts
occurring with positive weight. These two assertions are different.

In the sense of vector measures on material space,
$$
        -D\mathbf 1_B=3V\left(a_\#(n\lambda)-b_\#(n\lambda)\right). \tag{2}
$$
Indeed both sides give the same integral on smooth fields of compact
support by (1). This proves that $B$ has finite perimeter and gives
$$
  P(B;U)\ \le\ 3V\big(\lambda(a\in U)+\lambda(b\in U)\big),\qquad
  P(B)\le 6V. \tag{3}
$$
Here $P(B;U)=|D\mathbf 1_B|(U)$ and $U$ can be any Borel set. For
$U\subset\operatorname{int}H$, where $H=\operatorname{conv}B$,
only the second term survives. For a reduced boundary point of $B$
the measure on the left of (2) has the outward sign. Equation (2)
is an equality of **resultants**. The sum of the magnitudes of the
individual applied forces can exceed the perimeter.

A point where every ball meets both $B$ and its complement in positive
volume belongs to $a(J)\cup b(J)$. Otherwise a ball about it misses
these compact images and $\mathbf 1_B$ has zero distributional
gradient there, hence is constant almost everywhere there. At such a
point in the interior of $H$ the contact is necessarily a gate contact
at $b$. More quantitatively, the field of the
[missing-ball argument](PRESSURE.md#a-field-directed-toward-the-missing-ball)
gives, for $\rho=1/840$,
$$
       \lambda(b\in H_\rho)>\frac{3}{4\cdot38102400}.
$$
Indeed its average work is $>3/4$ and the only nonzero work has
$b\in H_\rho$ and is at most $216\cdot420^2$.

For a unit vector $e$ let $A_e(s)$ denote the two-dimensional measure
of $B\cap\{p:e\cdot p=s\}$. For almost every real $s$,
$$
 \frac{A_e(s)}{3V}=
 \int (n\cdot e)\left(
    \mathbf 1_{\{e\cdot b<s<e\cdot a\}}
    -\mathbf 1_{\{e\cdot a<s<e\cdot b\}}
 \right)d\lambda . \tag{4}
$$
For a continuous compactly supported function $q$ on the line take a
primitive $Q$ and set $X(p)=Q(e\cdot p)e$. The divergence is
$q(e\cdot p)$. Fubini on both sides of (1) proves (4). In
particular the mass crossing the cut in either direction is at least
$A_e(s)/(3V)$, counting both directions together. Testing all affine
fields also gives
$$
                 \int n\otimes(a-b)\,d\lambda=\tfrac13 I_3 .
$$

## Which constraints are needed for the volume?

For a contact in $J$ retain its entire original normalized wall clause
in material space. For a full width include both walls of the closed
unit slab. For a gate retain its outer walls and the disjunction,
including **both** alternatives even when the packet uses only one.
Use the original support constants of $B$ at that rotation. Every
contact endpoint is on the boundary of its clause, including at a tie.
Let $E$ be the intersection of all retained closed sets. Then $B\subset E$
and
$$
              D\mathbf 1_B=0\quad\text{in }\operatorname{int}E. \tag{5}
$$
Indeed every endpoint belongs to the boundary of $E$ and (2) applies.
On each connected component of $\operatorname{int}E$ either $B$ is
null or it contains the component, by constancy almost everywhere
and closedness. An unbounded component cannot be contained in $B$.
The same test holds if one adds other clauses containing $B$.

In fact the boundary of $B$ has zero volume. For this assertion use
the full normalized mask $E_0$ of the whole trace, including endpoint
widths and all walls. It is bounded by the entrance and exit and
intermediate constraints, or one may intersect it with a closed
material box strictly containing $B$. Use the same box throughout
this argument. The component $C$ of $E_0$ containing $B$ is a
permitted connected enlargement of $B$. The original placements and
endpoint slides work on it, so $|C\setminus B|=0$. Any point of $B$
in the interior of $E_0$ has a small ball in $C$ and thus in $B$ by
closedness. Every point of $\partial E_0$ lies on an active wall
clause by compactness of the index sets and continuity of the walls.
A forbidden open half-space or right-angle wedge at that point removes
at least one quarter of every sufficiently small ball centered there.
The density theorem gives $|\partial E_0|=0$ and hence
$|\partial B|=0$. Thus the components of $\operatorname{int}E$
contained in $B$ recover its entire volume, because
$\operatorname{int}B\subset\operatorname{int}E$.

This last conclusion concerns the material set up to volume zero. It
does not license dropping null connectors of $B$ or omitting the
remaining rotations from a passage. In particular (5) does not imply
that the supporting rotations themselves form a path.

## Formal scope

[CommonPressure.lean](CommonPressure.lean) proves the functional
analytic step from the pointwise packet inequality to a single regular
probability annihilating a linear space of tests. The argument that
the packet inequality holds for the sofa and the consequences of (1)
are written proofs.

From the repository root, run the commands below with the pinned
toolchain. The export check can use a large temporary file.

```sh
d=research/orourke-3d-sofa/attainment
lake build Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real Mathlib.Analysis.LocallyConvex.Separation
mkdir -p .lake/build/lib/lean
lake env lean -DwarningAsError=true -R "$d" -o .lake/build/lib/lean/CommonPressure.olean "$d/CommonPressure.lean"
tmp=$(mktemp -d)
lake env leanexport CommonPressure -- OrourkeSofa.Pressure.common_probability > "$tmp/common.ndjson"
bin=$(lean --print-prefix)/bin
"$bin/leanchecker" --from-export "$tmp/common.ndjson"
"$bin/lean4lean" --import "$tmp/common.ndjson"
```

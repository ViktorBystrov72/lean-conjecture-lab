# Contact mass near the ends of a tube

Fix a relaxed maximizer $B$ and its compact connected marked rotation
trace, with the [original support conventions](PRESSURE.md#a-local-alternative-for-every-volume-variation).
Choose any enclosing unit square tube and take either end plane of
the axial range of $B$. Let $E$ be the material on this plane.

**Theorem.** One can choose a [common probability on packets](FORCES.md)
for $B$ so that, for some neighborhood $U$ of $E$, the induced
single-contact law $\lambda$ satisfies
$$
 \lambda(a\in Q)+\lambda(b\in Q)
           \le C(r_1r_2+r_1r_3+r_2r_3)                         \tag{1}
$$
for every rectangular box $Q\subset U$ of positive side lengths
$r_1,r_2,r_3$. The choice of probability works for every such
tube and end, with $U,C$ allowed to depend on them. This controls
individual endpoint masses including possible cancellations in
the resultant. No condition at a height threshold is required.

## Restricting the endpoints while keeping the old supports

Take an [inclusion-minimal](LINE_DIRECTIONS.md#removing-a-terminal-segment)
compact connected $B'\subset B$ of volume $V$. The probability can
be chosen on packets for the **old** body in which both endpoints
of each weighted branch belong to $B'$. A witness recorded only
for the companion need not belong to $B'$.

Indeed restrict the allowed contacts to $a,b\in B'$, keeping all
other requirements on the original body. The restriction is closed.
Use the proof of the [variation inequality](PRESSURE.md#a-local-alternative-for-every-volume-variation)
with these sets. Failure would again give a continuous angular field
and a strict first-order decrease on every restricted active branch.
Deform only $B'$. Its integral of the divergence is unchanged from
$B$, as are the volume and the strict first-order gain.

Here is the check for gates. Suppose deformations fail along a
sequence tending to zero. At each failing gate pick the preimages in
$B'$ of the violating point and both deformed outer witnesses. In
the **old** rotation at this index choose a branch that holds at the
point against the entire body $B$. Keep its type fixed on a subsequence.
Its value against the chosen witness, in the convention of a difference
bounded above by one, starts at most one and ends above one. Pass to
limits of the indices and all three points. The starting difference
limits to one. The original support difference on $B$ was between
this starting difference and one, so the limiting witness of this
branch is an original extremizer. The other starting difference has
limit at least one, hence the original companion support weakly fails.
We can use any original extremizer for that companion. This produces
a restricted active branch, contradicting strict decrease by uniform
first-order expansion. The full widths and endpoint tests use just
two points and the same argument. Thus the deformed $B'$ would be
feasible with larger volume. This proves the restricted variation
inequality. The separation and representation in the common law proof
now give the claimed choice of probability. In particular all projected
identities on the free boxes are still those for $B$.

## Directions on the end plane

At every point of $E\cap B'$ all the original active inward normals
have a common strictly improving direction. Use both outer and inner
walls and include the endpoint widths. For the outer walls this uses
the inward sign at $a$, for the inner walls the inward sign at $b$.

Suppose otherwise. By compactness of activity and separation a finite
positive combination of active inward normals is zero. Every active
inequality in this combination is locally compulsory on $B'$, since
[no tied gate can occur on the end](TUBE_END.md). Hence all must be
equalities on $B'$ near the point. Rank one is impossible by the
[opposite normals exclusion](TWO_CUBES.md), and rank three would
isolate the point. In rank two the local material of $B'$ is contained
in a line. It must have points on both sides arbitrarily close, since
otherwise a small sphere meets $B'$ in just one point and collapsing
the part inside to that point contradicts minimality. Thus the line
lies in the end plane.

Follow the line in either direction along the maximal closed segment
in $B'$ starting at the point. All the chosen inequalities remain
equalities on the segment. Each paired one keeps a strictly failing
companion, since a first zero would be a tie in the end plane. At the
last point the same dependence therefore confines $B'$ locally to
the same line. In this neighborhood choose an arbitrarily small
positive radius at which the forward point of the line is missing,
using maximality of the segment. The argument includes a segment of
length zero. Connectedness and positive volume force a point on the
sphere, necessarily the backward point alone. Collapsing the inside
again contradicts minimality. This proves strict improvement.

## Localizing the vector identity

By closedness of the original active data the directions just obtained
work on open balls with a fixed positive margin on each. Cover the
compact $E\cap B'$ by finitely many smaller balls and use smooth
nonnegative cutoffs supported in the original balls and one on the
smaller balls. The sum $Z$ of the directions times their cutoffs
has nonnegative inward pairing at every active endpoint, and a
uniform positive pairing on the smaller balls. Some neighborhood of
$E$ meets $B'$ only in their union, by compactness. This also handles
$E\cap B'=\varnothing$ by taking a neighborhood disjoint from $B'$.

For a box as in (1) multiply $Z$ by a smooth cutoff equal to one
on $Q$, supported on the doubled box, taking values in $[0,1]$ and
with derivatives $O(1/r_i)$ in its three directions. The product
$Z_Q$ still has nonnegative inward pairings everywhere. The signs
in the common probability identity give
$$
 c\big(\lambda(a\in Q)+\lambda(b\in Q)\big)
 \le -\int_B\operatorname{div} Z_Q
 \le C r_1r_2r_3(1+1/r_1+1/r_2+1/r_3).
$$
Take $U$ bounded. This proves (1). In particular a region of widths
$O(T), O(T^2), O(T^2)$ shrinking to the end carries at most $O(T^3)$
endpoint mass, even if the body is not inclusion-minimal.

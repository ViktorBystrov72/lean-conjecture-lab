# Six, ten and twelve directional views

A view in a nonzero material direction $k$ includes the first depth
along each line of sight. For a compact set $B$ it is the closed set
$$
 H_k(B)=\{p:p+tk\in B\text{ for some }t\ge0\},\qquad
 H_D(B)=\bigcap_{k\in D} H_k(B).
$$
Thus a pair $k,-k$ records the two ends of the set on each parallel
line, including which lines miss it. The same two views come from
$\partial B$ since a ray through the interior eventually reaches the
boundary. No discretization of the image plane is involved.

The following results concern compact connected bodies. The pose data
include **all** corridor placements and both arm predicates at every
positive gap. Call $B$ *volume maximal* if no compact connected
enlargement with the same pose data has greater volume. Call it
*inclusion maximal* if no such proper enlargement exists. The latter
condition implies the former. Any ordinary or relaxed maximizer is
volume maximal.

| Data | Conclusion |
| --- | --- |
| Six signed coordinate axes | Preserve every pose for arbitrary $B$. Recover the volume of any volume maximal $B$, and recover $B$ exactly if inclusion maximal. |
| Ten directions from five explicit lines | Recover every volume maximal $B$ exactly. Five is the least number of pairs meeting every open right-angle wedge. |
| Twelve signed face diagonals | Allow a uniform error in the direction tests with sharp unnormalized margin $(\sqrt2-1)/2$. Give twelve Lipschitz height functions. |
| [Twenty-six directions](REMOTE_SHELL.md#what-the-26-views-determine) | Recover $B$ under the weaker saturation hypothesis in that theorem. Also supply a common direction for three simultaneous signs. |

The distinction between volume and inclusion matters when additions of
zero volume are possible. If a connected body has a relaxed passage
at even one gap, there is an inclusion maximal enlargement with the
same poses. Indeed, take the component through the body in the closed
set of all material points respecting its pose data. This set is compact
by the [fixed-trace bound](REMOTE_VOLUME_SETS.md#fixed-traces-and-exact-pose-classes).
Any connected enlargement preserving these data must stay in the
same component.

The [stability estimates](REMOTE_STABILITY.md) use the face diagonals
to bound the change in the boundary and volume. For a distant
maximizer they also give a surface area bound of $6V$.

## The two wedge tests

Let $a,b$ be nonzero perpendicular vectors. The open wedge requires
$a\cdot k>0$ and $b\cdot k>0$. Its closed version allows equality
in either or both places. Let $D$ meet every closed wedge. Then
$H_D(B)$ preserves every clause of the form
$$
                 a\cdot x\le c\quad\text{or}\quad b\cdot x\le d.    \tag{1}
$$
In fact for $p\in H_D(B)$ and a direction in that wedge, $q=p+tk$
in $B$ has both scalar products at least as large as those of $p$.
The same proof with one normal and any perpendicular companion
preserves a single half-space, and hence every supporting plane.
Thus $H_D(B)$ is compact and lies in the closed convex hull of $B$.
The [wall tests](REMOTE_NORMALIZATION.md) have exactly this form.

For the six axes, $\sum_i a_i b_i=0$, so some product is nonnegative.
Choose a sign on that axis which makes both entries nonnegative.
This works even when a coordinate is zero. Two pairs of nonzero
directions $x,y$ always miss some closed wedge. Choose a vector $u$
having both scalar products nonzero, and a vector $v$ perpendicular
to $x,y$ of length $|u|$. The two normals $v+u,v-u$ are nonzero
and orthogonal. Their products on $x$ and on $y$ are strictly negative.

There is a direct obstruction to preserving poses with any two pairs.
Normalize those normals, and rotate the material so that they measure
$-X$ and $Y$. Then on each of the two lines the changes of $X,Y$ have
the same strict sign. Place a proposed point at $(-\varepsilon,1+\varepsilon,1/2)$
just outside the lower corner. On each line through it, move a short
distance in the positive sense of both coordinates until $X=0$, and
in the other sense until $Y=1$. All four endpoints lie in the corridor
for sufficiently small $\varepsilon$. Join each by a straight segment
to $(0,1,1/2)$. These segments stay in the corridor, and both views
on both lines see the proposed point. Their union has diameter tending
to zero, so it can itself pass. The extra point fails the indicated
placement.

If $D$ meets every **open** wedge and $p\in H_D(B)\setminus B$, then
each witnessing $t$ is strictly positive. In every frame with coordinates
$X,Y,Z$ there are three witnesses in $B$, one per row,
$$
 \begin{array}{cc}
 X(q)<X(p), & Y(q)>Y(p),\\
 Y(q)<Y(p), & Z(q)>Z(p),\\
 Z(q)<Z(p), & X(q)>X(p).
 \end{array}                                                       \tag{2}
$$
Write $U_2(B)$ for the set defined by (2) in all frames. This is open.
For a fixed frame the strict inequalities persist locally in the point
and the frame with the witnesses unchanged. Use compactness of $SO(3)$
to get a neighborhood of the point working for all frames. The first
two rows handle the two inner corners and the third supplies the
remaining outer bounds. Consequently $B\cup U_2(B)$ preserves all poses.
The set $U(B)$ from [the boundary theorem](REMOTE_SHELL.md) is contained
in $U_2(B)$.

## Recovering the component

Let $D$ meet every closed wedge and let $T$ be the component of
$H_D(B)$ through any point of $B$. It contains $B$, is compact
and connected, and has all the same poses. A starting point can be
found from $H_D(B)$ alone. Fix $k\in D$ and maximize $p\mapsto k\cdot p$
over the intersection. A maximizing point has to belong to $B$,
since a strictly positive step in direction $k$ would reach a point
of $B$ with larger value.

For inclusion maximal $B$ this gives $T=B$. For volume maximal $B$
we have $|T\setminus B|=0$. If $D$ also meets every open wedge,
$T\setminus B$ is contained in the open set $U_2(B)\setminus B$.
At a point in the difference we could attach a small closed ball
in that open set to $T$, preserving all poses and gaining positive
volume. This gives $T=B$ under volume maximality alone. The same
ball argument shows that $B\cap U_2(B)$ is interior. Hence **at every
boundary point of a volume maximal body some open right-angle wedge
misses the body**.

All these operations can start from the views of the boundary.
They require no information about a particular motion or trace.
The intersection alone suffices even if it has other components.
Each retained view is unchanged on $H_D(B)$ by appending two steps
along the same ray. In particular this operation is idempotent.

## Five lines for strict inequalities

Take both signs of the following vectors, with the indicated weights.

| $j$ | $v_j$ | $w_j$ |
| ---: | --- | ---: |
| 1 | $(0,1,-1)$ | 12 |
| 2 | $(1,-1,0)$ | 5 |
| 3 | $(1,-1,-1)$ | 6 |
| 4 | $(2,1,0)$ | 4 |
| 5 | $(1,1,2)$ | 3 |

Any three vectors are linearly independent. Expanding the six matrix
entries gives
$$
                \sum_{j=1}^5 w_j v_j v_j^t=30 I_3.               \tag{3}
$$
For nonzero perpendicular $a,b$, the weighted sum of
$(a\cdot v_j)(b\cdot v_j)$ is zero. If all products were nonpositive,
all would vanish. One of $a,b$ would be orthogonal to at least three
vectors, which is impossible. A positive product lets us choose the
common sign for the strict wedge.

Conversely, given four lines, choose a nonzero $a$ perpendicular
to the first two, then a nonzero $b$ perpendicular to $a$ and
the third line. Choose the sign of $b$ so that the product on the
fourth line is nonpositive. No signed direction is strictly positive
for both normals. This proves minimality **for the open wedge test
with opposite pairs**. It leaves room for a different recovery
principle requiring fewer views.

## A sharp margin for the face diagonals

Let $D_2$ consist of the twelve vectors with two entries in
$\{-1,1\}$ and the other zero. For every orthogonal pair of unit
vectors $a,b$,
$$
    \max_{k\in D_2}\min(a\cdot k,b\cdot k)
                 \ \ge\ \frac{\sqrt2-1}{2}\ >\ \frac15 .           \tag{4}
$$
The directions in (4) have length $\sqrt2$. Signed permutations allow
us to write $a+b=(x,y,z)$ with $x$ largest and all three entries
nonnegative. Put $a-b=(u,v,w)$. Both triples have length $\sqrt2$
and they are orthogonal. Since $y^2+z^2\le x(y+z)$,
$$
                2x+y+z\ge x+2/x\ge2\sqrt2 .
$$
Also
$$
 \begin{aligned}
 |u+v|+|u+w| &=\max\{|v-w|,|2u+v+w|\}\\
             &\le |v|+|w|\le2 .
 \end{aligned}
$$
For the second absolute value use
$2u+v+w=(1-2y/x)v+(1-2z/x)w$ with both coefficients in $[-1,1]$.
Adding $x+y-|u+v|$ and $x+z-|u+w|$ now gives at least $2\sqrt2-2$.
The larger summand is twice the better minimum for $(1,1,0)$ and
$(1,0,1)$. This proves (4). Equality holds for
$a=(\sqrt2/2,1/2,1/2)$ and $b=(\sqrt2/2,-1/2,-1/2)$.
Directions without the first coordinate give a nonpositive minimum,
and the other eight give at most the claimed bound.

If all twelve cones
$$
             \bigcup_{t>0}\overline B(p+tk,t/5),\qquad k\in D_2,
$$
meet $B$, then (4) implies (2). Therefore at least one entire cone
misses $B$ at each boundary point of a volume maximal body. This also
gives [stability under geometric errors](REMOTE_STABILITY.md).

## Two smaller integer encodings

For the grid $G_n$ of dimensions $6n,n,n$, a line of $d$ sites has
$R(d)=1+d(d+1)/2$ possible extrema records, counting the empty line.
By the six-view theorem it suffices to use
$$
                     R(6n)^{n^2}R(n)^{12n^2}                       \tag{5}
$$
words. For each of the three coordinate directions, keep the points
in the indicated intervals and take the intersection. The canonical
word for a set $S$ retains every site of $S$. Every view of the resulting
mask has the same extrema as the corresponding view of $S$. In particular,
the canonical encoding is unchanged on a second application. This
scheme requires $O(n^2\log n)$ bits.

A separate encoding uses only $O(n^2)$ bits. On each of the twelve
face diagonals take the first nonzero height axis $h$ in the order
$y,z,x$ and put
$$
 \ell_k(p)=k_h p_h,\quad w_k(p)=(p_i-k_i\ell_k(p))_{i\ne h},\quad
 F_k(w)=\max_{q\in S}\bigl(\ell_k(q)-5\|w-w_k(q)\|_1\bigr).
$$
Use $\ell_k(p)\le F_k(w_k(p))$ for every $k$ as the mask test.
A witness satisfies $q-p=tk+e$, $e_h=0$, $t\ge5\|e\|_1$.
If $p\notin S$ then $t>0$. By (4) this preserves all desired clauses.
The construction also works in continuous space for nonempty compact
$S$. The functions are 5-Lipschitz, and the triangle inequality shows
that adjoining points of the mask leaves all the functions unchanged.

On the integer grid, the four $yz$ directions need $6n(2n-1)$ locations
each in the projected rectangles. The eight $xy,xz$ directions need
$n(7n-1)$ each. Thus $D'_n=104n^2-32n$ locations suffice. The height
axis is always transverse. For positive height sign clip $F_k$ from
below at $-1$, and for negative sign at $-n$. Such clipping preserves
the test at every grid site and the Lipschitz bound. Each clipped height
has $n+1$ possibilities. In each rectangle use alternating row directions
to get unit steps between consecutive entries. After the first entry
one can also encode a difference between $-5$ and $5$. The word count is
$$
                 C'_n=(n+1)^{12}\min(n+1,11)^{D'_n-12}.            \tag{6}
$$

For either scheme the extrema of linear functionals and all clauses
(1) agree on the decoded canonical mask and the original set. This
preserves the two labels, first and last tests, and every placement
in the [padded graph](REMOTE_ENCLOSURES.md). For instance the largest
$Y$ subject to $X_+-X>w$ is fixed by testing the clause
$X_+-X\le w$ or $Y\le t$ for every $t$. The equivalent assertion at
the upper corner gives its conditional minimum. The component containing
an optimal connected set thus cannot gain a single site. In the
[finite arithmetic formula](REMOTE_HEIGHTS.md#a-finite-arithmetic-coefficient)
one can replace the original word count by (5) or (6), with the
corresponding decoder. All words may be included, because the resulting
components are independently checked for a walk. For $B_n(M)$ use the
padded graph in that formula.

| $n$ | Subset bits | 26 heights | 12 heights | Six exact views |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 6 | 476 | 72 | 17 |
| 2 | 48 | 2247 | 558 | 122 |
| 3 | 162 | 5367 | 1680 | 371 |
| 4 | 384 | 9842 | 3567 | 796 |

Each entry is the ceiling of the binary logarithm of the word count.
For these small levels even the shortest of the view encodings exceeds
the direct subset length. For large $n$, (6) has leading coefficient
$104\log_2(11)$ on $n^2$, compared with $242\log_2(7)$ for the
26 heights. The smaller of (5), (6) and the direct enumeration
can be chosen separately at each resolution.

## Verification

The [combined Lean check](verify_exposure.py) includes the following proofs.

| Result | Source |
| --- | --- |
| Sharp bound (4) and extremizing frame | [RemoteFaceDiagonals](RemoteFaceDiagonals.lean) |
| Open safe region (2), inheritance of poses, cones | [RemoteWedges](RemoteWedges.lean) |
| Volume maximality, extensions and missing cones | [RemoteMaxWedge](RemoteMaxWedge.lean) |
| Integer frame, (3), open wedge covering and minimality | [RemoteFiveLines](RemoteFiveLines.lean), [RemoteFourLines](RemoteFourLines.lean) |
| General open and closed wedge tests | [RemoteViews](RemoteViews.lean) |
| Recovery, common point, null difference and ten views | [RemoteViewRecovery](RemoteViewRecovery.lean) |
| Six views and impossibility of covering all closed wedges with two pairs | [RemoteAxes](RemoteAxes.lean), [RemoteTwoLines](RemoteTwoLines.lean) |

The small body showing the obstruction with two lines and the grid
word counts are the arguments given here. The integer implementations
are [remote_axes.py](poses/remote_axes.py) and
[remote_heights.py](poses/remote_heights.py). Run from the repository root.

```sh
u=results/orourke-3d-sofa/upper/poses
python3 -B "$u/remote_axes.py"
python3 -B "$u/remote_heights.py"
python3 -B "$u/test_remote_axes.py" -v
python3 -B "$u/test_remote_heights.py" -v
```

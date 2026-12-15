# Replacing repeated passages through a strip of slab normals

Consider an actual compact connected trace of a relaxed maximizer.
This note rules out a class of accumulating pieces of that trace
under a rolling-ball condition on **either** of two moving faces.
The choice of face can vary from point to point. No common slab
center, smooth support functions, or area balance between the
faces is required.

We first give an estimate which does not need rolling balls or
optimality. The loss for a short transverse connection is of fourth
order in its length. The estimate applies even if the section
profiles are nonsmooth and a different point supplies the support
at each intermediate direction.

## A transverse connection

Use the slope chart of [the paired face argument](MOVING_SLABS.md)
and write $w(q)=\sqrt{1+|q|^2}$. Let $P$ be any nonempty compact
set of material points $Z=(X,h)$, $X\in\mathbb R^2$. Write
$L_q(Z)=h+q\cdot X$. Say that a slope is allowed if the range of
$L_q$ on $P$ has length at most $w(q)$.

In slope coordinates $(s,t)$ let $p$ and $p+d e_t$ be allowed,
$d>0$. Suppose also that two slopes
$$
               p\pm d e_s+k_\pm d e_t,\qquad |k_\pm|\le K,
$$
are allowed. Reversing the $t$ axis is harmless. For every
$q=p+\theta d e_t$, $0\le\theta\le1$, impose the two bounds
$$
        C_P(q)-w(q)\le L_q(Z)\le C_P(q),\qquad
        C_P(q)=\max_{P} L_q.                                  \tag{1}
$$
**Lemma.** The volume lost from $P$ by imposing (1) for the entire
segment is at most $C(K)d^4$.

For a lost point $Z$ choose a violating parameter $0<\theta<1$ and
an upper witness $Z'$ in $P$. Put $p_i=p+i d e_t$ and
$$
 u_i=w(p_i)-L_{p_i}(Z'-Z)\ge0\quad(i=0,1).
$$
Since $\nabla^2 w\le I$ and $L_q$ is affine in $q$,
$$
  (1-\theta)u_0+\theta u_1
       <(1-\theta)w(p_0)+\theta w(p_1)-w(q)
       \le \tfrac12\theta(1-\theta)d^2 .
$$
In particular both endpoint deficits are at most $d^2/2$. Each
is the sum of the unused width at that endpoint, the deficit of
$Z'$ from its maximum and that of $Z$ from its minimum.
Consequently **every** lost point is within $d^2/2$ of the minimum
value of $L_p$.

Fix one upper witness $Z_*$ from any one violation. Pair it with
an arbitrary lost point $Z$, even if their original parameters
differed. At both endpoints the deficits for $Z_*-Z$ are now
between zero and $d^2$, by adding the two old deficits. With
$$
                 A=X_*-X-\nabla w(p)
$$
the difference of the endpoint inequalities gives $|A_t|\le 3d/2$,
using the Taylor remainder of $w$. At either of the two extra
allowed slopes the upper width inequality gives
$$
       \pm d A_s+k_\pm d A_t\le d^2+
                               \tfrac12(1+K^2)d^2 .
$$
Hence $|A_s|\le (3+3K+K^2)d/2$. All lost points project into
a single rectangle of area $O_K(d^2)$, while their interval of
values of $L_p$ has length at most $d^2/2$. These three coordinates
have Jacobian one. This proves the lemma. In particular the
possible continuum of upper witnesses costs no additional factor.

## A patch of the trace

Use conditions 1 and 2 of [Moving slabs](MOVING_SLABS.md#the-local-assumptions)
on $O$, with actual normal set $W$. Condition 3 is unnecessary here.
Thus the affected rotations have only the one label, a strict gate
and no endpoint marks. At material contacts there is a common local
inward direction for all active tests. The tests and the choice of
the slightly larger chart are as in that note. Work in a small
rectangle with closure inside $O$. Make it small enough that changing
a used normal anywhere in the rectangle to another one in it, with
the angle in the trivialization unchanged, preserves a strict gate on
a fixed small neighborhood of $B$. This follows from uniform continuity
and condition 1 after first choosing a compact subpatch.

Let $I$ be a closed interval of positive length in the horizontal
coordinate $s$. Consider two graphs
$$
        t=f(s),\qquad t=g(s),\qquad h(s)=g(s)-f(s)>0
$$
in $W$, extending a fixed positive distance past each end of $I$.
Both have Lipschitz constant at most $K$. The portion between
them above $I$ lies in the rectangle. Assume that for each $s\in I$
at least one point of $W$ lies strictly between the two graphs.
No graph hypothesis is made on these intermediate points.

Here is the extra quantitative contact assumption. For each such
intermediate $q$ choose one sign of $N(q)$ with the following
properties, using constants $\rho,\gamma>0$ independent of $q$.

* At a point $z_q\in B$ supporting this signed normal, the convex
  hull $H=\operatorname{conv}B$ contains the closed ball of radius
  $\rho$ tangent there on the inner side.
* The ball of radius $\gamma$ about $z_q$ satisfies all the fixed
  tests in the chosen system.

It is enough to assume these properties at the points attaining
the maxima in (2) below. In particular this assumption only
controls one side at a time.

**Strip theorem.** With these uniform data, there cannot be a
sequence of these strips over the same $I$ with $\sup_I h\to0$.
In particular, a family of disjoint graphs with a common Lipschitz
bound, converging uniformly to a graph in $W$ on a fixed interval
with room at both ends, cannot satisfy these contact conditions
with uniform constants. For the latter assertion take a subsequence
on one side ordered by height, and use the limit graph and one
of the other graphs as boundaries with a third graph between them.

The proof works for the upper label by the same proper change of
coordinates as in the paired face argument.

## Profiles and cuts

For a single strip define
$$
 \begin{split}
 m(s)&=\max_{(s,t)\in W,\ f(s)\le t\le g(s)}
                   \min(t-f(s),g(s)-t),\\
 G(s)&=\max_{v\in I}\big(m(v)-A|s-v|\big),\qquad A=4(1+K).
 \end{split}                                                     \tag{2}
$$
The first function is upper semicontinuous by compactness and
positive by assumption. The second is positive and $A$-Lipschitz,
with $m\le G\le h/2$ since $h/2$ is $K$-Lipschitz. Put
$$
                   F=\{s\in I:G(s)\ge h(s)/4\}.
$$
Take a subinterval $[a,b]\subset I$ of positive length. We use it
in either of two situations.

* Both endpoints are in $F$.
* The open interval misses $F$.

Erase all moving tests in $a<s<b$, $f(s)<t<g(s)$. Keep the
boundary and all the other tests. Reconnect as follows. At each cut
$s=a,b$ insert a vertical segment from the lower graph to the
highest used point in the closed lower half of the gap, and a
vertical segment from the upper graph to the lowest used point in
the closed upper half. Each has length at most $G(s)$ and two
retained endpoints. If both endpoints of $[a,b]$ are in $F$, also
use a full vertical connection at $a$ of length $h(a)\le4G(a)$.
Otherwise no midline point of the open strip can be used, since that
would give $m=h/2$.

Every one of these connections has the two extra slopes of the
lemma on its starting graph, using the fixed extension past $I$
and sufficiently small $\sup h$. Thus for **any** compact trial
body $P$ satisfying the retained tests the cost of imposing (1)
on all these segments is at most
$$
                   C_1\big(G(a)^4+G(b)^4\big).                 \tag{3}
$$
Use $C_P$ for the same $P$ in all the connections. A zero-length
connection does not need the lemma.

To justify the trace, first suppose the full vertical connection
was used. On the closed strip use the network consisting of both
boundary graphs restricted to $[a,b]$, the two pairs of short
connections and that full connection. Replace each source rotation
over the closed strip by the whole connected network, with its
sign and original angle unchanged. On the boundary the replacements
include the old rotation. Leave rotations outside unchanged.
If there is no full connection, use the lower and upper networks
separately, assigning by the corresponding closed half of the strip.
If the closed halves meet a used midline point at an end cut,
assign both networks there. The short connections then meet at the
midline point and the union is connected. There is no such point
in the open strip. In all cases the relation over $S$ has closed
graph and connected nonempty fibers. This uses the absence of the
other label at the affected source rotations. Its compact graph is
connected and hence so is its image. The bounds on the rectangle
ensure the gate test, and the marks are preserved. This argument
makes no assumption about the order or number of visits.

## Volume released in the strip

We claim that for both types of interval there is a constant $C_2$
independent of the strip and the interval such that
$$
                \int_a^b G(s)^3\,ds
                   \le C_2\big(G(a)^4+G(b)^4\big).             \tag{4}
$$
The comparison is uniform along any sequence with $\sup_I h\to0$.
The need for a uniform estimate is why the profile uses a Lipschitz
majorant.

Call $v$ a center if $G(v)=m(v)$. At a center with $a<v<b$ and
$$
             \min(v-a,b-v)>m(v)/(2A)
$$
put $d=m(v)>0$ and take a maximizing intermediate point $p_v$
at that height difference in (2). Its distance in the slope plane
from every retained slope is at least $\sigma d$ with a fixed
$\sigma>0$. For slopes outside $[a,b]$ use the last strict inequality.
For points above or below the strip use the Lipschitz bound on
the two graphs, for instance
$d\le |t-t'|+K|s-s'|$ for a point on the other side of the
nearer graph, with the same bound for the farther one.
Decrease $\sigma$ if necessary so that $\sigma<1/(4A)$.

Let $n$ be the chosen signed normal at $p_v$ and $z=z_{p_v}$.
A material point in the following small closed cylinder satisfies
all retained tests for sufficiently small $\sup h$:
$$
 z+u+\lambda n,\qquad u\perp n,\quad
 |u|\le\beta d,\qquad \beta d^2/2\le\lambda\le\beta d^2.          \tag{5}
$$
Indeed for either signed normal $n'$ of a retained moving test the
support margin at $z$ is at least
$\rho(1-n'\cdot n)=\rho |n'-n|^2/2$ by the ball inside $H$.
The chart and its inverse on the compact cap are Lipschitz, and
the two signs lie in separated caps. Thus $|n'-n|\ge c_0 d$
for a uniform $c_0>0$ whenever the slope distance is at least
$\sigma d$. The displacement towards that plane is at most
$\beta d|n'-n|+\beta d^2$, strictly smaller than the margin
for small fixed $\beta>0$. The fixed tests hold by the radius
$\gamma$. The cylinder is outside $B$ since it violates the old
plane at $p_v$. Its volume is $\pi\beta^3d^4/2$.

Take a maximal disjoint collection of intervals
$$
             (v-d/(4A),v+d/(4A))
$$
over the eligible centers just described. The collection is finite
for each strip since $G$ is positive and continuous on $I$.
It can be taken greedily in decreasing order of radii, choosing at
each step a radius at least half the current supremum, then deleting
all intersecting intervals. The cylinders for the chosen $v_i$,
with $d_i=m(v_i)$, are pairwise disjoint. In fact two selected
slopes are at horizontal distance at least $(d_i+d_j)/(4A)$.
The cylinder at one therefore satisfies the original supporting
inequality at the other by the very same ball estimate.

We have the elementary covering estimate
$$
        \int_a^b G(s)^3\,ds
           \le C_3\big(G(a)^4+G(b)^4+\sum_i d_i^4\big).        \tag{6}
$$
To see it, a maximizer $v$ for $s$ in (2) is a center by the
triangle inequality. If $v$ is outside $[a,b]$ then $G(s)$ is
bounded above by the cone from the nearer endpoint between $s$
and $v$, for example $G(a)-A(s-a)$ if $v<a$. This contributes
$O(G(a)^4+G(b)^4)$. If $v$ is within $m(v)/(2A)$ of an endpoint,
then $m(v)$ is at most twice $G$ there, and $s$ is within
$3G/A$ of that endpoint since $|s-v|\le m(v)/A$. The same bound
results. Otherwise the interval of $v$ was selected or met a selected
one with $d_i\ge m(v)/2$. Hence $G(s)\le2d_i$ and
$|s-v_i|\le 3d_i/A$. Integrating these bounds proves (6).

Use $P$ equal to the union of $B$ and the finite family of cylinders
(5). Before the new connections this set satisfies all retained
tests. The cost (3) bounds the loss from the entire union after the
new tests are imposed. We explain why there is a single compact
connected competitor containing the remaining part of $P$.
Use the [local component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
at all moving contacts in a compact subpatch containing the rectangle.
The retained families converge back to the original ones uniformly
as $\sup h\to0$, since every erased normal is close to one of the
two retained graphs and the two old support functions are continuous.
Also $P$ lies within $O(\sup h)$ of $B$. Every limit of a new upper
plane is an old support plane. A new lower plane limits to the old
one or to a strictly weaker one because $C+D\le w$. Strictly weaker
limits cannot be active near a limiting point of $B$. These are
precisely the convergence and inward-direction properties needed
for the local epigraph and shift argument. In particular the old
retained material is joined by the shifted image of $B$, and every
surviving added point, lying near a contact in the subpatch, joins
it inside a local box. All changed bodies may be confined to an
arbitrarily small fixed closed neighborhood of $B$. The trace
constructed after (3) works on that component for a sufficiently
small such neighborhood. The choices are uniform over all the cuts
in a late strip. Otherwise a sequence of contrary choices with
$\sup h\to0$ gives the very same convergence and local boxes.

By maximality, (3) must pay for at least
$\pi\beta^3\sum_i d_i^4/2$. Inserting this in (6) proves (4).

## Why the interval cannot be long

Here we only use $G>0$, its Lipschitz constant $A$, the closed set
$F$ and (4) for the two stated kinds of intervals. We prove
$$
                          |I|\le C_4\max_I G .                  \tag{7}
$$
All constants can depend on $A,C_2$. First, for any closed
interval $J\subset I$ on whose every subinterval (4) holds,
$|J|\le C_5\max_J G$. Indeed put $H=\max_J G$. For each
$\alpha=2^{-j}H$, $j\ge0$, take the first and last points with
$G\le\alpha$, if any. Their interval contains the entire set
$\alpha/2<G\le\alpha$. By (4) that set has length at most
$16C_2\alpha$, including the case of equal first and last points.
Sum the geometric series.

In such an interval $J$ the maximum itself is at most a constant
times the larger of the endpoint values. Otherwise, if the maximum
is more than twice this larger value, the Lipschitz bound gives
a subinterval of length at least $H/(2A)$ with $G\ge H/2$.
Compare its integral with (4) on all of $J$. Consequently each
component interval of $I\setminus F$ has length bounded by a
constant times the larger endpoint value on its closure. This
already proves (7) if $F$ is empty.

For the other case take the set of centers consisting of $F$ and
the two ends of $I$. The intervals about these points of radius
$C_6G(s)$, with $C_6$ large and fixed, cover $I$ by the component
interval bound. From the smaller intervals of radii $G(s)/(8A)$
select a disjoint subfamily greedily as above. The cover by the
larger intervals is still a cover after restriction to the chosen
centers and a fixed enlargement factor.

There are at most a fixed number of selected centers per dyadic
range $\alpha/2<G(s)\le\alpha$. Ignore the two ends of $I$ and
use (4) between the first and last of the remaining centers in
that range, which belong to $F$. Each disjoint interval at an
intermediate center contributes at least $c_1\alpha^4$ to the
integral by the Lipschitz bound. The integral is at most
$2C_2\alpha^4$. This bounds their number including the two extreme
centers. Summing the lengths of the enlarged intervals over all
dyadic ranges gives (7). Since $G\le h/2$, (7) contradicts a
fixed positive length and $\sup_I h\to0$. This proves the theorem.

## Scope

The fourth-order connection estimate is unconditional for material
sets satisfying its four given widths. The matched lower bound
used in (5) has a uniform contact hypothesis. Also, arbitrary
accumulating continua need not be graphs with a common Lipschitz
bound. Active planar gates and repeated changes of label can
present separate obstacles. The strip theorem gives a local exclusion
and leaves the full attainment question open.

## Formal check of the connection estimate

[SlabBridge.lean](SlabBridge.lean) proves the rectangular enclosure
for the entire family of inserted planes. The theorem `enclosure`
bounds pairwise differences of lost points in the coordinates
$(L_p,Y,X)$ by $d^2/2$, $d$ and $(3+3K+K^2)d$, respectively.
The hypotheses are exactly the four allowed slopes, the slope bounds
and $d>0$. No finiteness or convexity of the material is needed in
that theorem. The unit Jacobian, the strip comparison and the passage
arguments are written proofs.

```sh
d=research/orourke-3d-sofa/attainment
mkdir -p .lake/build/lib/lean
lake env lean -DwarningAsError=true -R "$d" -o .lake/build/lib/lean/SlabBridge.olean "$d/SlabBridge.lean"
tmp=$(mktemp -d)
lake env leanexport SlabBridge -- OrourkeSofa.SlabBridge.enclosure > "$tmp/bridge.ndjson"
bin=$(lean --print-prefix)/bin
"$bin/leanchecker" --from-export "$tmp/bridge.ndjson"
"$bin/lean4lean" --import "$tmp/bridge.ndjson"
```

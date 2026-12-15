# A supporting cone at each exceptional threshold point

Use a unit switch of a relaxed maximizer. In the coordinates of
[the weak witness theorem](WIDE_GATE.md), take a material point
$b=(0,0,w)$ and an opposite point $o=(1,0,z)$. Here $y=Y-1$.
Either transverse coordinate may be reversed. Write
$(X,y,U-w)$ for a displacement from $b$.

**Theorem.** Suppose the convex hull of the active inward normals
at $b$ contains $(-A,B,0)$ with $A,B\ge0$ and $A+B>0$.
There is a sign $\sigma$ and a finite $K>0$ such that on the
**entire** material
$$
                  \sigma(U-w)\ge-K(X+|y|).                       \tag{1}
$$
In particular this conclusion holds at both points in
[the two edge theorem](EDGE_TIES.md), using $1-X$ at the other end.
It strengthens extremality on the line to a bound on the rate of
approach from the missing side. Equivalently, the obstruction
is impossible even if the two witnesses straddling $w$ are only
limiting directions parallel to that line. Each of the two
directions may come from actual displacements or limits of
normalized displacements.

## Proof

Test normals on $(1,-1,1/2-w)$. There is one with strictly
negative pairing. A normal $(a,d,0)$ of an unconditional
inequality has $a\ge0$ by $o$ and $a\ge d$ if $d>0$ by
a point with $y=-1$. A paired normal with zero last component
cannot have negative pairing either. For nonpositive axial
component use the unit support, and for positive axial component
use the planar and roof exclusions in
[the single displacement argument](THRESHOLD_GATE.md#a-single-displacement)
with [weak witnesses](WIDE_GATE.md). At the switch itself the
transverse tests are unconditional, the primary height points
down and the other height cannot be tight.

Thus after reflecting $U$ if necessary the selected normal
is $f=(a,d,s)$ with $s>0$. Use $w$ for the reflected coordinate
too. This reflection preserves the test pairing. If $f$ is
unconditional then $s(U-w)\ge-aX-dy$ gives (1).

Otherwise the unit support and the nonpositive axial coefficient
estimate of the same displacement argument give $d>0$.
Write the companion as $g=(c,j,t)$ and its threshold relative
to $b$ as $e\ge0$. Thus on the material
$$
   aX+dy+s(U-w)\ge0\quad\text{or}\quad cX+jy+t(U-w)\ge e.          \tag{2}
$$
We claim that
$$
                        t>0 \quad\text{or}\quad e>(-t)w .        \tag{3}
$$
Indeed if $t\le0$ and $e\le(-t)w$, put $E=-t$ and
$\ell=Ew-e$. These are exactly the sign and offset hypotheses
in (4) of [the first gate test](THRESHOLD_GATE.md#coordinates-of-the-first-calculation).
In particular $0\le\ell\le Ew$. The rest of the first cover
and [the second cover](WIDE_GATE.md#the-changed-witness) use
only the tube, the support points, the volume bound, the weak
outer witnesses and the compulsory pose. The point $o$ supplies
both outer witnesses. This excludes the selected branch. No
other use of the two neighbors on the threshold line is made
in those covers.

The first alternative in (2) gives $U-w\ge-(X+|y|)/s$. When
$t>0$ the second gives $U-w\ge-(X+|y|)/t$. Otherwise set
$\delta=e+tw>0$. The second requires
$X+|y|\ge cX+jy\ge e+tw=\delta$, since $U\ge0$ and $t\le0$.
Thus $U-w\ge-1\ge-(X+|y|)/\delta$ there. Taking the larger
constant and undoing the reflection proves (1).

In particular, if a point of the material on the threshold line
has $U>w$, then $\sigma=+1$ is forced. In this case every
negative-pairing normal has positive last component. The opposite
assertion holds with reversed signs. If two such normals have
opposite last components, both bounds apply and
$|U-w|\le K(X+|y|)$ on the whole material.

## A distinction between two tests for displacement

It is insufficient to obstruct just the displacements
$(1,-1,m)$ for all $m$. The following exact example concerns
a relaxation with two poses and no compulsory intermediate pose.

Put $s=36/325$, $c=323/325$, so $c^2+s^2=1$. In
$0\le X,U\le1$, $-1\le y\le4.745$ take the two pairs
$$
  (f_1,g_1)=(U,-y),\qquad
  (f_2,g_2)=(cy-sU,sy+cU).
$$
Both cross products give the $X$ axis. Impose $f_i,g_i\le1$,
$0\le X\le1$, and $f_i\ge0$ or $g_i\ge0$ for each pair.
Both alternatives are tight at $b=(0,0,0)$ in each pose.
The two tests $f_i\ge0$ on $(1,-1,m)$ would require
$m\ge0$ and $-c-sm\ge0$ simultaneously. Yet $(1,0,0)$
satisfies all four homogeneous inequalities.

For fixed $X,U$ the allowed interval in $y$ is
$$
 \left[-\min(1,cU/s),\quad
           \min((1+sU)/c,(1-cU)/s)\right].
$$
The lower bound comes from the second gate for negative $y$.
At nonnegative $y$ its second alternative holds. The graph
contains the whole square at $y=0$, so it gives a compact
connected body. At $U=c-s$ the two upper bounds meet at
$y=c+s>1.1$, attaining both second outer supports. The lower
graph reaches $-1$, and $U=1$ is present. Thus the first
outer supports are attained too. Integration of the two
linear pieces on each side gives volume
$$
  1-\frac{s}{2c}
    +\frac{c-s}{2}(1/c+c+s)
    +\frac{1-c+s}{2}(c+s+(1-c)/s)
   =\frac{11303}{5814}>1.9294.
$$
Nevertheless the first affine upper bound gives mean tube
length $1+(1+s/2)/c=666/323<2.092$ and slope
$s/c=36/323<.165$. The first row of
[the roof theorem](ROOF.md) rules out even a connected
marked rotation trace for this body. This example makes
no assertion about displacements at an actual maximizing switch.

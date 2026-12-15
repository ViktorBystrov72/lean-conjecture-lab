# A free endpoint of the horizontal normal interval

Consider the [isolated slab setting](MOVING_SLABS.md#the-local-assumptions)
at a used normal $e_z$. Use coordinates $(X,Y,z)$ for both $H$, the
convex hull of the material, and its reflection $-H$. Assume that for
some $a>0$ and all $-a<s\le0$ we have
$$
 C(s,0)=0,\qquad D(s,0)=w_0(s)=\sqrt{1+s^2},\qquad
 P=0\in B,\qquad Q(s)=(s,0,1)/w_0(s)\in -B .
$$
Here $B$ is the material and the two support functions use the
non-unit normals $(s,t,1)$. Assume the fixed tests are strict at
$P$ and $-Q(0)$. Suppose also that

* every supporting unit normal $m$ of $H$ at $P$ has $m_Y\le0$,
  and among the ones with $m_Y=0$ all have $m_X\le0$,
* the face of $H$ at $e_z$ contains no point $(0,Y,0)$ with $Y>0$.

These are the endpoint conditions when the [straight vertex
arc](STRAIGHT_VERTEX.md) reaches the right end of the horizontal
normal interval at the vertex, after a rotation in the horizontal
normal plane. Indeed the absence of positive tilts at $P$ follows
from the [support argument](VERTEX_ENERGY.md#the-graph-at-positive-heights)
before imposing any restriction on nearby regular normals. A
horizontal support with positive $X$ component would extend the
interval by taking positive combinations with $e_z$. A point
$(0,Y,0)$ with $Y>0$ would force $C(s,t)\ge tY$, contradicting
the positive allowed approaches at any one fixed $s<0$.
The free slab and strict tests at the endpoint are additional
hypotheses. Reversing the $X$ axis treats the other endpoint.

**Theorem.** Both faces are singletons. The face of $H$ at
$e_z$ is $P$ and that of $-H$ is $Q(0)$. The proof does not
assume that the fixed tests are strict on the entire faces of $H$.

## A local use of the conditional means

Write $U,V$ for the two faces in the statement, in that order.
Both have $X\ge0$. On $U$ this follows by testing $s<0$.
On $V$ use $1+sX\le w_0(s)$ and let $s$ increase to zero.
Each face has dimension at most one. A two-dimensional face
would have a patch of positive projected area arbitrarily close
to the given strict contact. This would give an atom, contrary
to the [area theorem](MOVING_SLABS.md#consequences-for-the-normal-set).
We use here and below that near a strict material contact the
hull is material. Indeed the hull satisfies all moving support
inequalities and a small closed ball intersected with it attaches
to the contact. Strictness of the fixed tests permits the entire
intersection by maximality. At a regular point in that neighborhood
a moving plane is active by the same attachment argument.

We give a rule for using the mean identity at a limiting face.
Let $l$ be a linear functional in the two projected coordinates
with $l\ge0$ on **both** $U,V$. In one of the strict neighborhoods
there cannot be a point $p$ of either face with $l(p)>0$ at which
the ray of $e_z$ is extreme in the supporting normal cone.

Indeed at such a point $e_z$ is a limit of regular outward normals
in arbitrarily small neighborhoods even after a surface-null set
is discarded. For the reflected face all normals in this argument
are taken on $-H$. To see the limit assertion use a local convex
Lipschitz graph over a plane, with vertical direction pointing
towards an interior ball. The graph is determined by its tangent
planes at differentiability points outside the null set by density.
The subgradient set at the point is the closed convex hull of the
limits of the slopes of these planes at points tending to it. For
example its support in any direction equals the one-sided directional
derivative, obtained as a limit by taking regular points within
$o(h)$ of the point translated by $h$ in that direction and using
the supporting inequalities. Normalizing the normals to a common
vertical component therefore proves the assertion about extreme rays.

Take regular samples tending to $p$ with slopes tending to $(0,0)$,
outside the exceptions to the paired area law. For every small
$\epsilon>0$ all points of both faces at these nearby slopes
satisfy $l\ge-\epsilon$ eventually by compactness. Yet a fixed
positive fraction of the conditional law on the selected side
has $l\ge l(p)/2$. Here is the justification of that fraction.

At almost every label the projected face is a segment, with
regular relative interior, and the density of the conditional
law on the sampled portion is proportional to a nonnegative
affine function of distance on the segment. This follows from
the [line parametrization](FIXED_VERTEX.md#a-pointwise-version-on-full-faces).
For a partially sampled segment use the same lines, first on
their whole relative interiors. In the area formula for the
projected samples multiply the affine Jacobian by the indicator
of the sampled portion. The countable groups can be chosen
disjoint in the space of labels. Thus normalization on the sampled
portion can only increase the probability of a fully sampled
subinterval compared with normalization on the whole segment.
In a fixed small ball about $p$ the entire relative interior
is sampled wherever present, and $l\ge l(p)/2$. For a segment
meeting the concentric half-ball the part in the ball has a
fixed positive fraction of the total length by bounded diameter.
Projection changes lengths by bounded factors for these normals.
A subinterval of relative length $d$ has at least fraction $d^2$
of the integral of any nonnegative affine density. This follows
by decomposing it into the two linear endpoint weights.

The two conditional means now sum to a vector with $l$ bounded
away from zero, contrary to their sum $\nabla w(s,t)\to0$ for
$w(s,t)=\sqrt{1+s^2+t^2}$. This proves the rule.

## The two horizontal coordinates

The ray of $e_z$ is extreme at $P$. Indeed in a decomposition
into two supporting normals both $Y$ components would have to
vanish, then both $X$ components as well. The negative vertical
normal is impossible by the interior of the hull. At every point
of an open segment from $P$ to a point of $U$, every support
there also supports at $P$. Thus the same extreme ray property
holds there. The rule with $l=X$ gives $X=0$ on $U$ by taking
points of such segments arbitrarily close to $P$.

At $Q(0)$ every normal to $-H$ has $m_X\ge0$, by testing on
$Q(s)$ as $s\uparrow0$. Suppose $V$ contains a point with
$X>0$ and $Y\ne0$. On the open segment to it from $Q(0)$ every
support annihilates $(X,Y,0)$ and supports at $Q(0)$. Hence a
decomposition of $e_z$ first forces both $X$ components to
vanish and then both $Y$ components. This again contradicts
the rule with $l=X$.

## Excluding a vertical segment on the reflected face

Suppose $(0,Y_*,1)\in V$ for some $Y_*\ne0$. By shortening
the segment we may take it inside a strict neighborhood of
$Q(0)$ on the reflection. Consider the reflected sections
$$
 F(Y,s)=\max\{z+sX:(X,Y,z)\in-H\}.
$$
For $Y=\lambda Y_*$ with $0\le\lambda\le1$ and $-a<s<0$,
$$
        1\le (1-\lambda)w_0(s)+\lambda\le F(Y,s)\le w_0(s).
$$
Use the segment between $Q(s)$ and $(0,Y_*,1)$. In particular
on $1/4\le\lambda\le1/2$ and for small $h>0$ we have
$F(Y,-h)\ge1+h^2/6$.

Every $-h/6<X<0$ on each such section occurs on a supporting
face at a slope
$$
                 -h\le s<0,\qquad |t|\le K s^2 .                 \tag{1}
$$
Indeed minimize $F(Y,s)-sX$ on $[-h,0]$. Its value at $-h$
is strictly above the value at zero. Its left derivative at
zero is $-X>0$ by the quadratic bounds. The minimizer is
interior, and $X$ belongs to the interval of maximizing
coordinates there by one-dimensional convexity. Choose $-t$
as a supergradient of the concave function $F(\cdot,s)$ at
$Y$. The secants to $0,Y_*$ give (1), and concavity gives
the full supporting inequality. All these points have $z$
tending uniformly to one by the bounds on $F$. Thus they are
in the strict neighborhood for small $h$. Almost every such
projection is regular and gives a sample by local filling.
The projected area in (1) on this side is at least $c h$
with a fixed $c>0$.

On the other side every sample at a slope in (1) has
$$
          z+sX+tY=C(s,t)\ge0,\qquad z\le0,\qquad z+2sX\le0 .
$$
Hence $|X|\le K_1|s|$ by boundedness of $Y$. Its $Y$ coordinate
tends in distance uniformly to the interval $I$ of $Y$ coordinates
of $U$. If $Y\in I$, then $(0,Y,0)\in U$ because $X=0$ on $U$.
Testing that point gives $z+sX\ge0$, so the two bracketing
inequalities give $X=0$. These projections are area-null.
The remaining projections have area $o(h)$ since the length
of the shrinking neighborhood outside $I$ tends to zero.
This contradicts equality of the two projected areas.

## What a horizontal segment would imply

We now have $V$ horizontal. Since $U$ is on $X=0$ with
$Y\le0$, the rule with $l=-Y$ excludes every point of $U$
other than the vertex, by using open segments as above.

Suppose $V=\{(X,0,1):0\le X\le L\}$ with $L>0$. Choose a
point on the open segment of
$V$ in the strict neighborhood. The rule with $l=X$ implies
that $e_z$ is **not** extreme there. All supports there have
zero $X$ component and support at $Q(0)$. In a nontrivial
decomposition of $e_z$ the two $Y$ components have opposite
strict signs. Taking positive combinations with $e_z$ gives
an open interval of supporting slopes $(0,t)$ at $Q(0)$.
In particular $D(0,t)=1$ for $|t|\le\delta$ for some $\delta>0$.

At any nearby slope $(s,t)$ with $s>0$, every reflected
contact has $X\ge L$. Indeed $D(s,t)\ge1+sL$ and comparison
with $(0,t)$ gives the assertion. Since $U$ is a singleton,
all the upper contacts tend uniformly to $P$ as $(s,t)\to0$.
The paired mean equation in the first coordinate is impossible
at these slopes. Thus in a neighborhood of $(0,0)$ the labels
with $s>0$ have zero area measure.

## A sector of the vertex surface

We show that the last two properties contradict one another.
In fact the argument only needs $D(0,t)=1$ for $0\le t\le\delta$
and absence of area at $s>0$ for **both** tilt signs.

At $P$ take the compact set of limiting normals from regular
points of $H$ tending to $P$, outside the surface-null exceptions
to the preceding area conclusions. Use only a strict neighborhood
of $P$. Among these limits the ones with $m_X>0$ stay outside
a fixed neighborhood of $e_z$ by absence of area. They satisfy
$m_Y\le-\eta$ for some $\eta>0$ if present. Otherwise a limit
with $m_Y=0$ would have $m_X\ge0$, so the endpoint hypotheses
would give $m_X=0$ and then $m=e_z$.

Choose $k>0$ sufficiently small. For every $k\le r\le2k$ the
only limiting normal having nonnegative pairing with $(r,1,0)$
is $e_z$. Indeed the limits with $m_X\le0$ satisfy $m_Y\le0$,
and the strict negative bound handles the rest. For every small
fixed $\epsilon>0$, the directions $(r,1,-\epsilon)$ therefore
point strictly inside the hull at $P$, uniformly in $r$. To
check this, near $e_z$ the vertical correction improves the
pairing. Away from it there is already a uniform strict sign.
The limiting normals generate the normal cone as in the extreme
ray argument. Strict inward pairing with that cone puts a short
open segment inside by compactness of the supporting inequalities.

It follows that at $X=rY$, $k\le r\le2k$, $Y\downarrow0$,
the upper graph exists with $z=o(Y)$ uniformly. Indeed it lies
between $-\epsilon Y$ and zero for every fixed small $\epsilon$
eventually. Regular normals on this sector outside the exceptional
set tend uniformly to $e_z$. Any limit pairs nonnegatively with
the limiting $(r,1,0)$ by testing on $P$. These graph points
are material, and almost every point of the projected sector
is a regular sample.

Take such a sample. Its slope $(s,t)$ has $s\le0$, and
$z+sX+tY=C(s,t)\ge0$ implies $t\ge k|s|$. We may take $t>0$,
since $U$ is a singleton. At these slopes
$$
 w_0(s)\le D(s,t)\le
 (1-t/\delta)w_0(s/(1-t/\delta))+t/\delta
                 \le w_0(s)+K t s^2.                         \tag{2}
$$
Use $Q(s)$ and convexity with the point $(0,\delta)$. For
the last inequality differentiate $\sqrt{\lambda^2+s^2}-\lambda$
in $\lambda\in[1/2,1]$. The absolute derivative is $O(s^2)$.
Consequently $C(s,t)=w(s,t)-D(s,t)\ge t^2/4$ for small $t$
since $|s|\le t/k$. In particular
$$
                         Y\ge t/4,\qquad X\ge kt/4 .            \tag{3}
$$

Every reflected contact at this label has $Y'\ge0$ by the
comparison with $(s,0)$. Moreover its first coordinate satisfies
$$
                        X'\ge w_0'(s)-K_1 |s|\sqrt t .
$$
For $s<0$ take the left secant in (2) with step $|s|\sqrt t$,
using $w_0''\le1$. At zero take a limit of left secants.
The two paired mean equations now give for the upper samples
$$
             \bar Y\le t,\qquad \bar X\le K_2 t^{3/2}.
$$
Here $w_s(s,t)-w_0'(s)=O(|s|t^2)$.

On the entire upper face $Y\ge0$ by comparison with $(s,0)$,
and $X+K_3 tY\ge0$ by comparison with a fixed negative horizontal
slope, for a uniform $K_3$. For example subtract the bound
$z-(a/2)X\le0$ from the contact equation and use $s+a/2\ge a/4$.
All points on this face are in the strict neighborhood of $P$.
The nonnegative affine coordinate $X+K_3 tY$ on a segment with
nonnegative affine density is everywhere at most three times
its conditional mean, by integration of the two endpoint weights.
Thus even the selected sample satisfies
$$
                 X\le3(\bar X+K_3 t\bar Y)=O(t^{3/2}),
$$
contradicting (3). This proves the theorem.

[The scalar checks](ConeEndpoint.lean) cover the affine mass
bound, the comparison of means, the gain in a reflected section,
the two upper localization bounds and the sector estimates.
The conditional area
and limiting arguments are written proofs. The theorem leaves
open the rate at which nearby regular normals approach the
endpoint, and an arc may end before the horizontal normal
interval does.

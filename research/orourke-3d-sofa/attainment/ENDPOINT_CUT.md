# Recovering small tilts at a free endpoint

This argument concerns the [straight vertex](STRAIGHT_VERTEX.md)
and assumes the limiting horizontal arc extends to a
[free endpoint](CONE_ENDPOINT.md). Use the chart of that endpoint.
In particular the fixed tests are strict at $P=0$ and $-Q(0)$,
the endpoint is in the open isolated slab patch and the approaching
continua are on the $t>0$ side. All horizontal slopes $-a<s\le0$
are used, for some $a>0$, with
$$
 C(s,0)=0,\quad Q(s)=(s,0,1)/w_0(s)\in-B,\quad D(s,0)=w_0(s).
$$
The estimates of the straight vertex setting hold on compact
subintervals of $(-a,0)$. No uniformity up to zero is assumed
for these estimates.

We impose the following **angular condition** on the actual used
slopes near zero. There is an $\eta>0$ such that
$$
              (s,t)\in W,\quad s>0
                    \quad\Longrightarrow\quad t\le-\eta s .     \tag{1}
$$
For instance it suffices that the used normals do not extend past
the endpoint in horizontal slope anywhere in a neighborhood.
The other endpoint has the same convention after reversing the
horizontal axis.

**Endpoint estimate.** For every sufficiently small fixed $d>0$
and every sufficiently small $h>0$ depending on $d$ there exists
$s\in[-d,0]$ such that
$$
                       C(s,h)\le w(s,h)-w_0(s),                  \tag{2}
$$
where $w(s,h)=\sqrt{1+s^2+h^2}$. The estimate is on the upper
support only. It does not say that $(s,h)$ is used.

**Consequence.** A separated approach is impossible if the arc
extends to both ends of the horizontal normal interval and the
endpoint hypotheses including (1) hold at both ends. In fact
(2) at both ends is enough for a contradiction.

## An upper bound on the material height

There is a small $k>0$ such that for all sufficiently small $Y>0$
we have
$$
 (X,Y,z)\in H,\quad X\le kY
                 \quad\Longrightarrow\quad z\le-Y^2/8.          \tag{3}
$$
Here $H$ is the convex hull of the material. To see this, consider
the upper graph $z=-f(X,Y)$ in the sector $k\le X/Y\le4k$.
We justify its existence as in the
[sector argument](CONE_ENDPOINT.md#a-sector-of-the-vertex-surface)
with one modification. Among **active moving planes at $P$** the
only unit normal pairing nonnegatively with a direction $(r,1,0)$,
$k\le r\le4k$, is $e_z$. For $m_X\le0$ this uses $m_Y\le0$ and
exclusion of $-e_z$. For $m_X>0$ close to $e_z$ use (1) and
$4k<\eta$. For $m_X>0$ away from this neighborhood the $Y$ component
has a uniform strictly negative upper bound by compactness and
the endpoint conditions. Choose $k$ sufficiently small for this
last group too.

For each sufficiently small fixed $\epsilon>0$ the strict inward
directions $(r,1,-\epsilon)$ therefore put short initial segments
in the material, uniformly in $r$. Indeed they strictly improve
all the active moving tests, the fixed tests are strict and the
segments attach to $P$. The bound $z\le0$ now gives an upper graph
with $f=o(Y)$ uniformly in this sector. At regular points its
normals are moving normals and tend to $e_z$. Any limit is active
at $P$ and pairs nonnegatively with a limiting $(r,1,0)$ by
support at $P$. Thus (1) implies $s\le0$ at these points, since
$sX+tY+z=C(s,t)\ge0$. It follows also that $t>0$, using the
singleton upper face at zero from the
[endpoint theorem](CONE_ENDPOINT.md).

For almost every such projected sample, $Y\le3t$. Indeed $Y\ge0$
on the whole face by comparison with $(s,0)$, and the other
face has nonnegative reflected second coordinate by the same
comparison with $Q(s)$. Hence the mean upper coordinate is at
most $w_t\le t$. The upper face stays in a strict neighborhood
of $P$ by the singleton assertion, so the
[affine density estimate](FIXED_VERTEX.md#a-pointwise-version-on-full-faces)
applies. We have proved $f_Y\ge Y/3$ almost everywhere in the
sector. For $k<X/Y<2k$ integrate at fixed $X$ from $Y/2$ to $Y$.
The result is $f(X,Y)\ge Y^2/8$, first almost everywhere and
then everywhere by continuity, since $f\ge0$ and the graph is
locally convex. A supporting plane of nonpositive first slope
at any such regular point gives the same bound on the height of
all points at that $Y$ with smaller first coordinate. The graph
of $f$ has such subgradients throughout the open sector by
taking limits. This proves (3).

## Cutting at an interior horizontal slope

Choose $d$ so small that all the changes below stay in the open
patch with a uniform strict planar gate margin. We argue by
contradiction along a sequence $h\downarrow0$ violating (2).
For every $s\in[-d,0]$ we have
$$
           C(s,h)>w(s,h)-w_0(s)\ge h^2/3 .                      \tag{4}
$$
These slopes at height $h$ are forbidden since $D(s,h)\ge w_0(s)$.
By convexity in the second variable and $C(s,0)=0$ we obtain
$$
           C(s,t)\ge ht/3\qquad(t\ge h,\ -d\le s\le0).          \tag{5}
$$

Remove the moving tests over $(-d,d)\times(0,h)$ and retain
the others. The only used labels on the boundary of this
rectangle are on the bottom between $-d$ and zero and on
the left side, by (1) and (4). Insert the full left side
$(-d,t)$, $0\le t\le h$, with the two plane constants
$$
                  \min(C,w-D),\qquad D .
$$
These are the true constants at used slopes. At this fixed
interior horizontal parameter,
$D(-d,t)=w_0(-d)+O_d(t^{8/3})$ by the
[opposite support bound](STRAIGHT_VERTEX.md).
In particular the new upper constants are nonnegative for
small $h$.

The retained bottom and the new left side make a connected
network containing all used boundary slopes. Use the
[replacement of the rotation trace](MOVING_SLABS.md#the-disk-replacement)
by the entire network at each source pose over the closed
rectangle, keeping the sign and the angle in a local
trivialization. Include the original rotations elsewhere.
The relation is compact with connected fibers. Its image
retains the marks. The plane changes tend to zero in the
Hausdorff metric on families since every affected slope is
within $h$ of the retained bottom. The angular change can be
of order $d$ even as $h$ goes to zero. The uniform gate
margin at the endpoint and compactness allow fixing $d$
small enough first, then taking $h$ small. The other label
does not occur on the affected part.

## Loss on the new side

A lost point of the old body must violate an upper test at
$(-d,t)$, $0<t\le h$. In particular $z-dX+tY>0$.
Using $z\le0$ and $z-2dX\le0$ gives
$$
                   Y>0,\quad d|X|<hY,\quad 0\le-z<2hY .
$$
Thus $Y\to0$ uniformly on these losses. Otherwise a limit
would be $(0,Y,0)$ with $Y>0$. Since $h/d<k$ eventually,
(3) implies $Y\le16h$. The entire loss is therefore in a
box with side lengths $O_d(h^2),O(h),O(h^2)$, of volume
$O_d(h^5)$.

## Gain near the endpoint

Take the closed region
$$
 h/16\le Y\le h/8,\qquad kY\le X\le 2kY,\qquad
                  -Y^2/16\le z\le-Y^2/32 .
$$
Its volume is at least $c_k h^4$ with $c_k>0$. It is outside
the old body by the graph estimate on the sector, which was
proved for $k\le X/Y\le 2k$ as well as (3).

Every point of this region satisfies all the new tests for
small enough $h$. Otherwise take a sequence of violations.
All fixed tests are strict at $P$. A limiting moving plane
has to support at $P$ with nonnegative pairing against a
limiting $(r,1,0)$ as above, so its normal is $e_z$. For
this argument the inserted upper planes have nonnegative
constants and the inserted opposite planes have a uniform
strict margin at $P$. In particular neither can be the
violating sequence since $d$ is fixed. On the remaining
nearby upper planes with $s>0$ use (1) and $r\le2k$.
Those with $s\le0$ and $t\le0$ hold immediately.
At $s\le0$ and $t>0$ the remaining planes necessarily have
$t\ge h$, and (5) gives more than the required height.

The [material component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
keeps all surviving material and the local additions in one
component. In particular near $P$ the fixed tests are strict
and the new half-spaces contain $P$, so the added region also
attaches by segments. The gain of order $h^4$ exceeds the loss
of order $h^5$. This proves (2).

## Using two endpoint estimates

Work with unit horizontal normals in the plane perpendicular
to the positive tilt direction $e_Y$. Denote the two ends by
$n_1,n_2$ and fix an interior unit normal $n$. The horizontal
interval has length less than a semicircle because the normal
cone of a full-dimensional convex body is pointed. Thus
$$
                 n=A n_1+B n_2,\qquad A,B>0,\qquad A+B>1.
$$
The strict last inequality follows from the strict triangle
inequality. Choose $1<L<A+B$. In each endpoint chart write
$u_i=n_i+s_i e_i$, where $e_i$ is its horizontal coordinate
axis, oriented so $-d\le s_i\le0$ is inside the arc. Choose
$d>0$ small enough that for all such choices
$$
                       n=a u_1+b u_2,\qquad a,b>0,\quad a+b>L
$$
by continuity of the two coefficients.

Given $H_1>0$ small, take $h=H_1/L$ at both ends in (2).
Here $H_1$ denotes a tilt, not the convex hull. The homogeneous
upper support $h_H$ satisfies
$$
               h_H(u_i+h e_Y)\le
        \sqrt{|u_i|^2+h^2}-|u_i|\le h^2/2 .
$$
By subadditivity $h_H(n+(a+b)h e_Y)\le(a+b)h^2/2$.
Interpolate with $h_H(n)=0$ using $H_1\le(a+b)h$ to get
$$
                        h_H(n+H_1 e_Y)\le H_1^2/(2L).
$$
The opposite support at that same slope is
$1+O(H_1^{8/3})$ by the straight vertex bound at the
interior normal, in a chart centered there. Thus the width
is strictly less than one for every sufficiently small
positive $H_1$. The resulting allowed vertical segment meets
the approaching continua and contradicts separation.

The proof uses (1) at the ends in addition to the free slab
hypotheses. It does not show that an arbitrary horizontal arc
continues with free contacts to the ends of the full normal
interval.

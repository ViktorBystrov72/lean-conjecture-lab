# Volume variation and a balanced contact inside the convex hull

Fix $M\ge6$. Let $B$ be **any** relaxed maximizer of the
[volume series](../../../results/orourke-3d-sofa/upper/REMOTE_LIMIT.md).
Write $H=\operatorname{conv} B$, $V=|B|$, and
$H_s=\{p:p+\overline B(0,s)\subset H\}$ for $s>0$.
Distances and balls in material space are Euclidean. Consider any
compact connected rotation set $S$ meeting the entrance and exit tests
and contained in the union of the
[two labels](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
Fix one mark of each kind. The diameter bound $\sqrt{33}<6$ holds for $B$.

**Theorem.** There is a rotation in $S$ belonging to exactly one label,
with both widths in that bending plane at least $1+1/840$, admitting
a balance of at most four active branches. One branch with positive
weight touches an inner wall at a material point in $H_{1/840}$.
The other endpoint of this branch lies on the opposite outer wall.
This uses the [separate certified lower bound](../../../results/orourke-3d-sofa/variational/DOUBLE_SCREW.md)
only through $V>77/40$. The argument uses no boundary smoothness.

In particular the necessary balance cannot be accounted for solely
by the full transverse slabs, the endpoints, or the transfers. This
result concerns every maximizing trace. A balance in the middle of a
turn can still belong to a continuous path.

## A local alternative for every volume variation

Use all tests of each label present at $R\in S$, together with the
full entrance or exit widths at the corresponding mark.
Explicitly, in rotated coordinates these are
$$
\begin{array}{lll}
 A:&z_r-z_p\le1,&x_r-x_p\le1\ \lor\ y_p-y_s\le1,\\
 D:&x_r-x_p\le1,&z_p-z_s\le1\ \lor\ y_r-y_p\le1 .
\end{array}
$$
Include ordered pairs for the widths. For each gate point $p$ use
only extremizers of both outer coordinates as $r,s$. This is equivalent
to testing all triples, since the two outer witnesses can be chosen
independently. It dispenses with nonextremal contacts at ties.
A branch is active if its difference is one and its companion,
when present, has difference at least one. Both branches are retained
at a tie.

For each branch use the material normal $n=\pm R^Te_i$ and ordered
endpoints $a,b$ so that its difference is $n\cdot(a-b)$ and $a$
is on the outer side. For the lower gate use $+R^Te_x$ from $p$ to
$r$ and $-R^Te_y$ from $p$ to $s$. For the upper gate use
$-R^Te_z$ from $p$ to $s$ and $+R^Te_y$ from $p$ to $r$.
At every active branch,
$$
 n\cdot a=h_H(n),\qquad n\cdot b=h_H(n)-1,
 \qquad h_H(n)=\max_{u\in H}n\cdot u. \tag{1}
$$

For a $C^1$ field $X$ on material space set
$$
 f_X=n\cdot(X(a)-X(b)),\quad
 g=(a-b)\times n,\quad
 c_X=\frac{1}{3V}\int_B\operatorname{div}X(p)\,dp .
$$
A balance is a convex combination of active branches at a single
rotation, with $\sum_i t_i g_i=0$. The use of material coordinates
for angular velocity rotates all the torques at a pose by one common
orthogonal map.

**Variation inequality.** For every $X$ there is a rotation $R\in S$
and a balance of at most four active branches there satisfying
$$
                 \sum_i t_i f_{X,i}\ge c_X. \tag{2}
$$
The same conclusion holds with finitely many extra full width tests
at closed subsets of $S$ on which those tests hold. We shall only
need the two endpoint tests.

**Proof.** At each $R$ the active data form a compact set. They have
closed graph on $S$, since the labels and the marked sets are closed
and the extrema are continuous. If (2) fails even with arbitrary finite
balances, the convex hull of $(g,f_X-c_X)$ at each $R$ misses the ray
$\{(0,t):t\ge0\}$. Strict separation gives a vector $(u,\beta)$ with
$\beta\ge0$ and strictly negative pairing with every point of the hull.
When $\beta=0$ we can increase it slightly by compactness.
Divide by $\beta$ to obtain
$$
                f_X+g\cdot Y_R<c_X
$$
on all active branches there. In the empty case choose any $Y_R$.
The same vector works on a neighborhood in $S$ by the closed graph
and compact parameter spaces. A finite partition of unity gives a
continuous field $Y$ on $S$ and a common strict margin. Thus for some
real $c<c_X$ we have $f_X+g\cdot Y<c$ on the entire active set.

For small positive $t$ deform the material and the rotations by
$$
 p_t=p+t(X(p)-cp),\qquad R_t=R\exp(t[Y(R)]_\times).
$$
For a fixed branch its derivative at zero is
$f_X+g\cdot Y-c\,n\cdot(a-b)$. On active branches this is strictly
negative. The first-order expansion is uniform on all the compact
index sets. To check the extremal-witness convention, suppose a
sequence of deformed tests fails as $t\downarrow0$. At a gate choose
both **deformed** extremizers and a material point violating both
branches. At a width choose a violating pair. Pass to a subsequence
of the original indices, rotations and points. In each original
test at least one branch was at most one. Fix that branch on a
subsequence. It limits to a tight branch with companion at least
one. The limiting gate extremizers are original extremizers.
The chosen branch started at most one and ended above one, which
contradicts the strictly negative limiting derivative.

The deformed body is compact and connected. Its diameter stays below
$M$. The deformed rotation set is connected, and all the original
labels are preserved. The two support placements over the resulting
closed labeled pieces can be joined by full translation intervals
at every common rotation. Equivalently keep the original labels on
$S$ and attach intervals over their overlap before mapping to the
deformed poses. This compact space is connected because it projects
onto $S$ with connected fibers. A separation would project to a
separation by two compact sets. Attach the endpoint slides. The
result is a relaxed passage.

On a ball containing $B$ the deformation is injective for small $t$,
by the Lipschitz bound on $X$. The determinant expansion gives
$$
 |B_t|=V+t\left(\int_B\operatorname{div}X-3cV\right)+O(t^2)>V,
$$
contradicting the relaxed maximum.

Finally, a finite balance satisfying (2) can be reduced to at most
four terms. If more than four weights are positive, the vectors
$(1,g_i)\in\mathbb R^4$ are dependent. Choose the sign of a dependence
so that moving the weights along it does not decrease the left side
of (2). Stop when the first weight reaches zero and repeat.
This proves the variation inequality.

## A material region missed by the body

We record the volume comparison used below so that the numerical
threshold in the argument can be checked independently.

**A prism estimate.** Some lower-turn placement in the relaxed passage
has a point of its placed convex hull in
$$
                     x<-1/41,\qquad y>1+1/41. \tag{3}
$$
Here one can use the relaxed passage built from $S$ by the support
placements and endpoint slides. In fact the assertion holds on any
physical relaxed passage. Write $r=1/41$. Extend the starting slide
to a pose with all $x<-4$. For every pose with maximum height at most
three the full $z$ slab holds. Suppose (3) never occurs at such a pose.
Separate the horizontal projection of the convex hull from the open
quadrant in (3). There is a nonempty closed interval of parameters
$b\in[0,1]$ satisfying
$$
          -(1-b)(x+r)+b(y-1-r)\le0
$$
on the projection. The signs follow from the two unbounded rays of
the quadrant. At the deep entrance only $b>1/2$ works. At maximum
height three only $b<1/2$ works, by $x\le1$.
On the compact connected trace take the closed set of poses with
maximum height at most three admitting $b\ge1/2$. Take also the
union of the closed set of such poses admitting $b\le1/2$ with the
set of all poses of maximum height at least three. These form a
closed cover, with the deep entrance exclusive to the first and the
exit exclusive to the second. At a common pose the interval contains
$1/2$. This argument needs no parametrization of the trace.

At this pose the body fits the triangular prism
$$
 x\le1,\qquad y\ge0,\qquad y-x\le1+2r,\qquad 0\le z\le1 .
$$
Its volume is $2(1+r)^2$. Of the two orthogonal unit slab normals of
the transported entrance tube, one has absolute vertical component
$b\le1/\sqrt2$. A point uniform in the prism projects along that
normal as a sum of two independent random variables. The vertical
part is uniform on an interval of width $b$ (a point if $b=0$).
The horizontal part has a triangular density of width at least
$W=\sqrt{2-2b^2}$. Indeed the minimum width of the base is its shortest
altitude, and parallel slices of a triangle give a linear rise and
fall, allowing the peak at either endpoint.

The largest probability in a unit interval is bounded above by using
a symmetric centered triangular density of width $W$ and the centered
unit interval. To see this, the probability over the vertical part
as a function of the horizontal part is symmetric decreasing about
the tested center. Each superlevel interval of a triangular density
has the same length as that of the symmetric tent of the same width.
Center each separately and integrate over the levels. Decreasing
the width after centering moves each sample toward the center.

Integrating the two linear tails of that tent, the lost probability is
$$
 L=\frac{(W-1+b)^3-(W-1-b)_+^3}{6bW^2}
$$
for positive $b$, with limit $(W-1)^2/W^2$ at zero.
For $0\le b\le1/3$ we have $W-1\ge b$ and
$12W^2(L-1/12)=(3W-4)^2$.
For $1/3\le b\le1/\sqrt2$ put $s=(W-1)/b\in[0,1]$.
The identity $W^2+2b^2=2$ gives $W/b=2s+\sqrt{2+2s^2}$.
Then $L\ge1/12$ reduces to
$(\sqrt{s^2+1}+\sqrt2\,s)^2\le(1+s)^3$.
It suffices that $2\sqrt2\sqrt{1+s^2}\le3+s^2$,
whose squared difference is $(1-s^2)^2$.
The body would have volume at most
$$
 \frac{11}{6}(1+r)^2=\frac{3234}{1681}<\frac{77}{40},
$$
a contradiction. This proves (3).

**Two nested balls.** In the entrance coordinates $B$ lies in a box
of dimensions $6,1,1$. Its area of projection onto a plane of unit
normal $n$ is at most $|n_1|+6|n_2|+6|n_3|\le\sqrt{73}<9$,
by projecting the visible faces. Let $o$ be its volume centroid.
At most $9s$ of the volume lies within depth $s$ of any supporting
plane. Integrating $V-9s$ from zero to $V/9$ shows that the centroid
has depth at least $V/18>1/10$ in each support direction. Thus
$\overline B(o,1/10)\subset H$.

Pull a point of (3) back to a material point $p\in H$. Every point of
$H$ has placed coordinates $x\le1$ and $y\ge0$ in that same pose.
Consequently
$$
          \tfrac{41}{42}p+\tfrac1{42}H\ \subset H\setminus B .
$$
Indeed its points have placed $x<0$ and $y>1$, a forbidden pair.
In particular, with $v=(41p+o)/42$ and $\rho=1/840$,
$$
 \overline B(v,2\rho)\subset H\setminus B,\qquad
 |B\cap H_{2\rho}|\ge V-3/7>3V/4. \tag{4}
$$
For the volume estimate $H_{2\rho}$ contains
$(41/42)H+o/42$. The remaining shell has volume at most
$6(1-(41/42)^3)\le3/7$, since $H$ is in the entrance box.

## A field directed toward the missing ball

Choose a smooth function $\psi$ between zero and one, equal to one on
$H_{2\rho}$, supported in $H_\rho$, nonincreasing along each ray from
$v$. For example convolve the indicator of $H_{3\rho/2}$ with a
nonnegative smooth function of integral one supported in the open
ball of radius $\rho/2$. Every translated copy in the average is
convex and contains $v$, by (4). This proves the monotonicity.

Use the field
$$
 X(u)=\psi(u)\left(1-\frac{6^3}{|u-v|^3}\right)(u-v)
 \quad (|u-v|\ge 2\rho).
$$
Extend smoothly inside the missing ball, for instance by cutting off
the singular term near $v$. On $B$ the factor in parentheses is
negative since the diameter of $H$ equals that of $B$. The radial
field $(u-v)/|u-v|^3$ has zero divergence away from $v$. Thus
$$
 \operatorname{div}X\ge3\psi\quad\text{on } B,\qquad c_X>3/4.
$$
In (2) the outer endpoints are on $\partial H$, so $X(a)=0$.
Some branch with positive weight must satisfy
$$
  \tfrac34 < -n\cdot X(b)
   =\psi(b)\left(\frac{216}{|b-v|^3}-1\right)n\cdot(b-v). \tag{5}
$$
In particular $b\in H_\rho$. A full width branch would have both
ends on $\partial H$. This is a gate branch, with $b$ the point
at the inner wall. At the lower elbow its coordinates satisfy either
$x=0,\ y\ge1$ or $y=1,\ x\le0$, in the normalized placement with
outer walls $x=1,y=0$. The ball of radius $\rho$ about this point is
in the convex hull. Hence the two widths are at least $1+\rho$.
For the upper test apply the same argument in coordinates
$(1-z,M+2-y,1-x)$. This proves the theorem.

The same proof localizes in several ways.

* The inner point in (5) has $n\cdot(b-v)>1/21337344000$.
  The sum of the weights at inner points of depth at least $\rho$
  exceeds $3/(4\cdot38102400)$, since $|X|\le216\cdot420^2$ on $B$.
* The argument applies independently to any point $v$ with the
  missing-ball property in (4), including one obtained at the reverse
  turn. The rotation found by (2) need not be the one whose corner
  supplied the missing ball.
* More generally let an open ball $U$ in the interior of $H$ meet both
  $B$ and its complement in positive volume. Some smooth field supported
  in $U$ has $\int_B\operatorname{div}X>0$. Otherwise the distributional
  gradient of the indicator of $B$ vanishes there, so the indicator
  is constant almost everywhere on the ball. Applying (2) gives a
  balanced gate contact with inner point in $U$. Thus the entire
  essential boundary inside the hull is in the closure of such contact
  points for **each** relaxed trace.

All of these conclusions use the common volume of the relaxed and
ordinary suprema. They do not give local path connectedness of the
rotation labels or a bound on repeated transfers.

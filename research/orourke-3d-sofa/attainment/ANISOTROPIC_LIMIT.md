# A support bound from transverse displacements of the contacts

The [graph argument](GRAPH_SCALES.md) gives qualitative convergence
to two split quadratics. The error admits a **linear bound** in terms
of the displacement of each contact curve from its own line, with a
weight for errors on larger scales. We use a second magnification at
a point of large support error. In this magnification only one face
has a useful area law. A cut across one edge of a rectangle rules
out atoms of that law.

## A sequential statement

Use the setting, pairs, slope charts and functions $C_j,D_j,w_j$ of
[the scale argument](GRAPH_SCALES.md#statement), including the
isolated slab assumptions and strictness of the fixed tests at
the two limiting contacts. We use its localization of whole faces
and changes, explained [there](GRAPH_SCALES.md#localizing-finite-changes).
Let $\epsilon_j\downarrow0$ with $r_j^2=o(\epsilon_j)$. Suppose
that on each fixed compact set of slopes
$$
 \begin{split}
   -o(\epsilon_j)&\le C_j(x,t)-x^2/2\le O(\epsilon_j),\\
   -o(\epsilon_j)&\le D_j(x,t)-t^2/2\le O(\epsilon_j).
 \end{split}                                                       \tag{1}
$$
Then **both errors are uniformly $o(\epsilon_j)$ on compact sets**.

In fact we only need the following consequences of the curve
assumptions here. All finite limits of used slopes form a closed
set containing a graph as in the scale argument, with every point
of the graph approximable along the full sequence. The approximating
curves cross each bounded abscissa, and at abscissas tending to
$x_0$ they can be chosen with ordinates tending to the same $t_0$.
We need the analogous fact for ordinates. The original hypotheses
give these facts by uniform convergence and the intermediate value
theorem. The other inputs are local to the slab and the two free
limiting contacts.

## The narrow coordinate

Suppose the first error is at least $\eta\epsilon_j$ for a fixed
$\eta>0$ at bounded slopes $(x_j,t_j)$ tending to $(x_0,t_1)$.
Set $d=\sqrt{\epsilon_j}$, suppressing its index, and write
$$
 c_j(\xi,t)=
 \frac{C_j(x_j+d\xi,t)-x_j^2/2-dx_j\xi}{d^2}.
$$
Convexity and (1) give a subsequential finite convex limit $c$ on
the whole plane, locally uniformly, with
$$
       c(\xi,t)\ge \xi^2/2,\qquad c(\xi,t_0)=\xi^2/2,\qquad
                         c(0,t_1)\ge\eta .                       \tag{2}
$$
Indeed at every used slope in a fixed bounded set
$C_j=x^2/2+o(d^2)$ by (1) and $C_j+D_j\le w_j$. This proves the
middle assertion by using the curves at abscissas $x_j+d\xi$.
Every bounded limit of used labels in the new coordinates is
likewise in $Z=\{c=\xi^2/2\}$.

For the rescaled material coordinates $(X,Y,z)$ of the first
side, put
$$
   p=(X-x_j)/d,\qquad y=Y/d^2,\qquad
   u=(z+x_j X-x_j^2/2)/d^2 .
$$
Then $u+\xi p+ty\le c_j(\xi,t)$, and the volume factor to physical
units is $r_j^4 d^5$. The area factor is $r_j^2 d^3$ for the
orthogonal projection. For example the new upper hull over $(p,y)$
is the graph of $-c_j^*$ on its domain.

Let $\lambda=M_c$ be the Alexandrov measure, using Lebesgue area
on the interior of the domain of $c^*$ with labels given by its
gradient. Then
$$
        \operatorname{supp}\lambda\subset Z,\qquad
             \mathbb E_{\xi,t}p=\xi
                  \quad\text{for }\lambda\text{-almost every label}.
                                                                    \tag{3}
$$
For the support assertion use [marked area convergence](SLAB_LINE.md#the-projected-areas)
for $c_j$ alone. Every face over a compact set of the new slopes
belongs to the previously localized region. To see the mean
assertion, all opposite horizontal samples $(U,V)$ over a bounded
set of the old slopes satisfy $|U|\le K d^2$ by testing $D_j$ at
unit offsets in $x$. The first coordinate of $\nabla w_j$ is
$x+O(r_j^2)$. The [paired mean law](MOVING_SLABS.md#support-coordinates-and-the-paired-area-measures)
therefore gives $\mathbb E p=\xi+O(d)$ in the new coordinates.
This passes to the limit on compactly supported continuous tests
by the same marked convergence.

## Cutting across the bottom of a rectangle

We claim $\lambda$ has no atom. Otherwise at an atom $(a,b)$
the face $\partial c(a,b)$ has positive area and its centroid
is $(a,m)$ by (3). It also contains $(a,0)$ by the contact with
the lower bound in (2). The case $b=t_0$ is impossible, since
testing everywhere on that line forces $p=a$ on the face.
Reflect the $t$ coordinate if necessary to have $b>t_0$.
Then $y\ge0$ throughout the face, so $m>0$. For some $\gamma>0$
both $(a\pm\gamma,m)$ belong to the face, by interiority of
the centroid. At every $(a+v,b+w)\in Z$ this implies
$$
                      \gamma |v|+m w\le v^2/2 .                  \tag{4}
$$

Fix $L\ge1$ with $\gamma L>2m$. For every sufficiently small
**fixed** $h>0$ consider the rectangle
$$
                    |v|<Lh,\qquad |w|<h .
$$
Only its bottom side can meet $Z$ on the boundary, by (4).
For late $j$ the same exclusion of the other three sides
holds for used slopes by compactness. There are used labels
in the interior by area convergence at the atom. There is
at least one used label on the boundary, by connectedness of
the trace and absence of marks or switches in the patch.
More explicitly the set of rotations of this label over the
open rectangle would otherwise be a nonempty proper clopen subset.

Delete the tests in the rectangle and insert the segment $K_j$
from the leftmost to the rightmost used point on the bottom,
allowing a singleton. This segment contains all the used
boundary labels. In the original scaled coordinates the segment
is horizontal of length at most $2Lhd$. The Hessian of $w_j$
is bounded above by the identity. By convexity of $C_j+D_j$
and the width test at the two ends, the excess on the whole
segment satisfies
$$
               (C_j+D_j-w_j)_+\le L^2 h^2 d^2/2 .                \tag{5}
$$
Keep $D_j$ and reduce $C_j$ by this excess on the segment.
Use the entire segment above each old trace point over the
closed rectangle, keeping its sign and free angle, as in the
[connected replacement](SLAB_BYPASS.md#reconnecting-the-trace).
This works also for a singleton. The identity is retained
on the boundary.

The loss is at most $K h^2 r_j^4 d^5$ with $K$ independent of
small $h$. Indeed a loss must have $u+\xi p+ty$ within
$L^2 h^2/2$ of $c_j$ on the new segment. Testing at unit offsets
of these slopes bounds $p,y$ in a fixed box by local uniform
boundedness of $c_j$. On each fiber all lost heights together
have length at most $L^2 h^2/2$ in $u$ since the old top
satisfies every original true support. There is no opposite loss.

For the gain, fix a positive-area closed disk inside the face,
with distance at least $\kappa>0$ to its boundary. For every
$(p,y)$ in that disk and $q=(\xi,t)$ we have
$$
  c(q)-q\cdot(p,y)\ \ge\
       c(a,b)-(a,b)\cdot(p,y)+\kappa |q-(a,b)|.
$$
At all boundary slopes the gap is at least $\kappa h$.
Uniform convergence for fixed $h$ and (5) leave a gap of
at least $\kappa h/2$ for all the inserted planes when $h$
is small enough. The same lower bound holds for all original
upper supports outside the rectangle by convexity on rays
from $(a,b)$, comparing to the value there. Hence these fibers
can gain a length at least $\kappa h/3$ in $u$.

For clarity, the disk lies inside the limiting conjugate
domain. The strict gap on the boundary implies that the minimum
of $c_j(q)-q\cdot(p,y)$ occurs inside the rectangle and tends
uniformly on the disk to the old limiting height. A minimizing
slope gives an actual point of the upper hull. Those points
are material by localization and survive the changes. Increasing
their heights only improves any retained inequality facing away
from the upper chart. The opposite new tests are strict by unit
limiting separation. All additions are near the first contact,
where the fixed tests are strict. The [component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
joins them to the surviving material. All changed planes tend
in physical coordinates to original planes. Thus the gain is
at least $k h r_j^4 d^5$ with $k>0$ independent of $h$.
Taking $h$ small contradicts maximality, proving the claim.

## From the mean to a split support

For $\lambda$-almost every label, the convex face contains
$(\xi,0)$, has area zero and contains the conditional samples.
At $t=t_0$ we already have $p=\xi$. Otherwise all $y$ have
one weak sign, and almost every sample has $y\ne0$ since area
on the line $y=0$ vanishes. The conditional mean is therefore
$(\xi,m)$ with $m\ne0$ by (3). The face lies in the vertical
line through these two distinct points, since three noncollinear
points would give positive area. Thus $p=\xi$ at almost every
material sample.

The domain of $c^*$ contains the entire line $y=0$ with
$c^*(p,0)=p^2/2$ by (2). If it contains any point off this
line, its interior is a strip $\mathbb R\times J$ with $J$
a nonempty open interval. On the strip $\partial_p c^*=p$
almost everywhere by the sample assertion, so
$$
                       c^*(p,y)=p^2/2+B(y) .
$$
This follows first on almost every horizontal line by local
absolute continuity and then by continuity in the strip.

Such a strip contradicts the [rectangular estimate](RECTANGLE_CUT.md).
In fact for each fixed $T$ we have
$$
             \lambda((-R,R)\times(-T,T))\le K_T\sqrt{R+1}
                            \qquad(R\ge1).                     \tag{6}
$$
To see this take any fixed $R$ and then $j$ large enough
that $dR\le1$. All corresponding labels in the old coordinates
lie in a fixed square depending only on $T$ and the bounded
sequence $x_j$. On that square the section lengths in $Y$
satisfy $\int L_j(X)^2\,dX\le K_T' d^5$ by (1) and the
rectangular estimate, enlarging the original scale by a fixed
factor for that square. Its proof applies at individual scales
with the stated bounds, using the [same localization](GRAPH_SCALES.md#localizing-finite-changes)
in place of singleton limiting faces. Also
$|X-x|\le K_T''d$ by testing at offsets $\pm d$ in $x$.
The $X$ range for the indicated labels thus has length at most
$2d(R+K_T'')$. Apply Cauchy–Schwarz, divide the resulting
area by $d^3$ and pass to the limit on the open rectangle.
This proves (6), with constants independent of $R$.

On a closed interval of positive length inside $J$ the slopes
of $B$ are bounded, say in $(-T,T)$. Then all samples there
with $|p|<R$ up to null sets have labels in the rectangle
of (6), giving linear growth in $R$. This is impossible.
The domain is therefore the line alone, so $c=\xi^2/2$ by
conjugacy, contradicting (2). Interchanging the sides and
coordinates treats the other possible error. This proves
the sequential statement.

## A uniform estimate in terms of the curves

Use the [small cone setting](TURN_WITH_JUMPS.md#geometry-in-small-cones)
with the positive speed bounds and a compact inner interval of
bases $v$. The normal arc carries zero paired area. At each base
take an orthonormal frame $T_*,U_*,N(v)$ with first two axes
in the same small cones. This frame can depend on the base and
the starting scale, and is kept fixed in comparing larger scales
at that base. Define
$$
 \begin{aligned}
  e_v(s)&=s^2+\frac1s\max_{|u-v|\le s}
       \big(|U_*\cdot(P(u)-P(v))|+|T_*\cdot(Q(u)-Q(v))|\big),\\
  E_v(s)&=\max_{|x|,|t|\le1}
       \big(|C_{v,s}(x,t)-x^2/2|+|D_{v,s}(x,t)-t^2/2|\big).
 \end{aligned}
$$
Here the supports have the normalization of (1) at scale $s$.
Take any fixed $\alpha>0$ and sufficiently small fixed $s_*>0$
allowing the indicated parameter windows. There is a uniform
constant $K$ such that for $0<r\le s_*$,
$$
              E_v(r)\le K\max_{r\le s\le s_*}
                                  (r/s)^\alpha e_v(s).           \tag{7}
$$
Consequently the rectangular area and squared section estimates
hold with the right side of (7) plus $r^2$ as the error, up to
fixed factors and enlargement of the window for the bounding
square. In particular the power $5/4$ applies directly to the
weighted displacement error.

Suppose (7) fails along a sequence with the ratio tending to
infinity. For each starting scale choose $\rho\in[r,s_*]$
maximizing $s^{-\alpha}E_v(s)$ and put $\epsilon=E_v(\rho)$.
The quantities are continuous for $s>0$ at a fixed base and
frame. We then have at every fixed $R\ge1$, eventually,
$$
   \rho\to0,\qquad E_v(R\rho)\le R^\alpha\epsilon,\qquad
                         e_v(R\rho)=o(\epsilon).
                                                                    \tag{8}
$$
Indeed the ratio of the two weighted maxima tends to infinity,
the weighted error is uniformly bounded above on every compact
positive scale range, and
$s_*^{-\alpha}e_v(s_*)\ge s_*^{2-\alpha}$. This forces
$\rho\to0$ and proves both comparisons. The errors $\epsilon$
are bounded by [the uniform containing ball](TURN_WITH_JUMPS.md#geometry-in-small-cones).

Along a subsequence the bases converge. On parameter windows
$u=v+\rho\tau$ the projections of the first and second increments
along $T_*,U_*$ respectively, in units of $\rho$, are increasing
with common bi-Lipschitz bounds by the cones. They converge after
subselection to two such functions on the whole line. The
transverse increments are $o(\epsilon)$ in those units on
every bounded window by (8). The components along $N(v)$
are $O_R(\rho)$ by the diagonal estimates. Thus
[qualitative splitting](GRAPH_SCALES.md) applies, giving
$\epsilon\to0$. We also have $\rho^2=o(\epsilon)$ by (8).

For the lower estimates in (1), let $(x,t)$ denote slope
coordinates along these curves and $(X,Y),(U,V)$ the selected
horizontal samples in units of $\rho$. On each compact parameter
window,
$$
       |Y|+|U|=o(\epsilon),\qquad
               X=x+o(\epsilon),\qquad V=t+o(\epsilon).
$$
The last two follow by summing the samples to $\nabla w$.
The slope curves have uniformly bounded length there.
Along the curve $dC=X\,dx+Y\,dt$ almost everywhere by the
subgradient inequalities in both parameter directions. Hence
$C=x^2/2+o(\epsilon)$ along the curve by integration from
the origin. Similarly $D=t^2/2+o(\epsilon)$. For arbitrary
bounded $(x,t)$ test the first support at a curve point with
that same $x$, possible in a common compact window by the
limiting bi-Lipschitz bounds. This gives the lower estimate
in (1) by the bound on $Y$. Use the same $t$ for the second
support. The upper estimates in (1) follow from (8) by
rescaling the square, which contributes a further factor $R^2$.
The sequential statement now contradicts $E_v(\rho)=\epsilon$.
This proves (7).

The result controls deviations from two lines. It does not
assume bounded variation of the frame. It also does not give
that regularity, or a path through an accumulation of components.

[Lean](NarrowCut.lean) checks the coordinate identity, (4),
the exclusion of three sides, the scalar interpolation bound
in (5), the gain comparison and the powers in (6). The limiting
and geometric arguments are written proofs.

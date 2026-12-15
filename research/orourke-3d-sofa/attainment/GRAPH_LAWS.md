# The two transverse interval laws

This is the local calculation for [the graph theorem](GRAPH_LIMIT.md).
It uses only finite convexity, the two quadratic lower bounds, equality
on the closed set $W$, the common area law and the first moments.
Assume the common law $\mu$ is nonzero and atomless and $W$ has no
isolated points. Write the two labels in the same coordinates
$q=(x,t)$, and use $(X,Y)$ and $(U,V)$ for the material coordinates.
At almost every label the two conditional laws have means with sum
$q$. We will use conjugate domains with interior
$\mathbb R\times J_C$ and $J_D\times\mathbb R$, respectively.

## Lines at the labels

The points $(x,0)$ and $(0,t)$ belong to $\partial C(q)$ and
$\partial D(q)$ at every $q\in W$ by the two global lower bounds.
Each face has dimension at most one. Indeed a two-dimensional
subdifferential would give an atom. The displacements
$$
              \xi=(X-x,Y),\qquad \zeta=(U,V-t)
$$
obey, for $q'=(x',t')\in W$,
$$
 \xi\cdot(q'-q)\le (x'-x)^2/2,\qquad
 \zeta\cdot(q'-q)\le (t'-t)^2/2 .                               \tag{1}
$$
For any limiting unit secant both scalar products with that secant
are nonpositive. At a good label both vanish almost surely by the
zero sum of the means. Almost surely $Y\ne0$ and $U\ne0$ by the
two planar area laws. Thus at almost every label the two faces
are segments on parallel lines with common displacement direction
$(-k,1)$ for some finite nonzero $k$. There are displacements of
both signs among the two faces by the mean equation. In particular
$$
              |t'-t-k(x'-x)|\le L_q |q'-q|^2 \quad(q'\in W)     \tag{2}
$$
with finite $L_q$. These facts concern the whole faces, even when
one zero displacement is at an end of a segment.

Use $y=Y$ on the first face and $y=-kU$ on the second. Write
the two closed intervals and their parametrizations as
$$
 \begin{array}{c|c|c}
    & y & \text{material point}\\ \hline
   C&[-a,b] &(x-ky,y)\\
   D&[-d,e] &(-y/k,t+y/k^2).
 \end{array}                                                      \tag{3}
$$
All four lengths are nonnegative. On an increasing graph the
slope $k$ is positive. For a decreasing branch reflect one slope
coordinate and the corresponding material coordinates first.
In either case we use $k>0$ below.

## Density in a moving interval

At almost every such label there is a real number $\kappa$ such
that the following two measures have the same positive mass and
their first moments $I_C,I_D$ satisfy
$$
 \begin{aligned}
  dL&=(1-\kappa y)\mathbf1_{[-a,b]}\,dy, &
  dR&=(1-\kappa y/K^2)\mathbf1_{[-d,e]}\,dy,\qquad K=k^2,\\
                 I_D&=-K I_C .                                  \tag{4}
 \end{aligned}
$$
Both densities are nonnegative on the full intervals. At points
where the graph has a second-order Taylor expansion, $k,\kappa$
are its first and second Taylor derivatives, up to a $\mu$-null
set. The same is true for almost every label in a set of tangencies
to a smooth test function with a varying linear term, with the
corresponding one-sided curvature inequality.

Here are details. Group the good labels by integer bounds on
$L_q,|k|,1/|k|$, using sufficiently small squares. Inequality (2)
makes each group a Lipschitz graph over $x$ by absorption. Applying
it at both ends bounds the difference of the two $k$ values by
a constant times $|x'-x|$. On the projected group the height and
$k$ have a joint $C^{1,1}$ extension with $k$ as derivative. One
can extend continuously to the closure and interpolate height and
derivative by a cubic on each gap. On rescaling the gap to unit
length after subtracting the tangent, (2) and the derivative
bound give a uniform second derivative bound in original units.
Use affine tails. All sets needed here may be taken Borel, using
the closed subgradient graph, the endpoint extrema of compact
faces and countably many tests in (2). Work with disjoint
measurable pieces of the groups or exhaust by compact pieces.

On a group use $\kappa=k'$ at points of differentiability of the
extension derivative and density of the projected set. The maps
in (3) are locally Lipschitz on bounded parameter sets. Differentiating
them with respect to $(x,y)$ gives determinants $1-\kappa y$ and
$1-\kappa y/k^4$. Their signs follow also from (1) by approaching
the base along the group and using the second-order expansion with
coefficient $\kappa/2$. A failure of differentiability on a null
set of $x$ contributes zero area by the same Lipschitz maps.
The planar area formula counts each material point once up to
null sets, since almost everywhere in the open domain the conjugate
has a unique supporting label. The domain boundary is null. This
gives the two laws on the group with base measure $dx$, including
the entire segment on each side. Equality of masses and the
conditional mean equation give (4). Taylor coefficients from
any other description of the graph agree by restriction to
the group. For a smooth lower test touching at a good base,
comparison along the group gives $\kappa$ at least its second
derivative. The upper test gives the reverse bound.

### How to use a support at a prescribed point

Suppose on the open material domain the conjugate is the supremum
of the tests from $W$ (as [proved here](GRAPH_LIMIT.md#material-strips)).
A point with transverse coordinate in the open interval and
displacement satisfying (1) for every $q'\in W$ is then in the
face. If only one label maximizes among $W$, almost every nearby
material sample has label arbitrarily close to this label.
Indeed maximizing labels are locally bounded in the open domain
by convexity of the conjugate, and one can pass to the limit in
the maximizing inequalities. In particular any such material
point is approached by samples with all the preceding good
properties.

For a whole Lipschitz graph patch with a smooth lower test
$\phi$ touching strictly at an interior point, suppose its slope
is positive and all other portions of $W$ are separated near
the contact. If $J_D$ contains positive heights, small linear
perturbations of this test can be used to find good labels with
$k$ close to $\phi'$ and $\kappa\ge\phi''$ at contact. We give
the precise argument used below, which also works on a continuous
strictly increasing patch without Lipschitz bounds.

Take a closed interval with all contacts of the perturbed tests
in a compact interior part and with slopes in a compact subinterval
of $(0,\infty)$. Shift each perturbed test vertically for contact
from below. At a contact $q$ of slope $k$, nearby points satisfy
$$
           x'-x\le (t'-t)/k+C_0(t'-t)^2
$$
by the inverse of the test. For a small fixed open interval
$0<U_0<U<U_1$ the sample $(U,t-U/k)$ therefore has this unique
maximizing label in $W$. For distant points use the quadratic
penalty in $t'-t$ and a fixed conjugate test at positive $U$
to control $x'$ at infinity. This argument requires that at the
same height there be no point of $W$ farther right, and no other
point arbitrarily near the contact outside the patch. More
explicitly, outside a neighborhood of the patch one has a strict
gap to the rightmost point at the contact height, uniformly over
the smaller compact set of contacts. In the unbounded part
$x'\le C_1(1+(t')^2)$ by the conjugate test. Choosing $U_1$
sufficiently small proves the assertion, including strictness
at every different height.

For fixed $U$ these material points cover a set of positive
length in $V$. As the added slope $\lambda$ increases, the
contact abscissas are nondecreasing by the two minimum
inequalities. For a **convex** lower test the contact slopes
increase by at least the increment in $\lambda$. The values
$t-U/k$ therefore increase by at least a fixed positive
multiple of that increment. Take all contacts over a compact
parameter interval of positive length. This gives a compact
set with positive area by slicing, hence good samples. For a
**concave upper** test and $J_C$ containing positive heights
use $(x-kY,Y)$ and the maximum inequalities. Now abscissas
are nonincreasing as the added slope increases and $x-kY$
decreases by at least $Y$ times that increment. Here one needs
the graph to be uppermost at the contact abscissa. These are
the two uses of sliding tests. In both cases the strict local
gap can be obtained with arbitrarily small quadratic perturbations
if needed.

## Two algebraic consequences

These statements only use (4). They also hold for nondegenerate
limits after dividing all lengths by a common scale and multiplying
$\kappa$ by that scale.

### A missing positive end on the second interval

Suppose $e=0$. Then $d,b>0$. Put
$$
 h=(a+b)/2,\quad t=(b-a)/(2h),\quad p=\kappa h,\quad
 w=d/(2h),\qquad z=w/K .
$$
In this calculation $t$ is a dimensionless midpoint. Integrating
(4) gives
$$
  1-pt=w+p z^2,\qquad
  3(t-z)(1-pt)=p(1+z^3).                                       \tag{5}
$$
For example the first mean divided by $h$ is
$t-p/(3(1-pt))$. The negative second mean divided by $K h$ is
$z+p z^3/(3(1-pt))$. Positivity and the centroid bounds for
an affine density give
$$
 -1<t\le1,\quad p(1+t)\le1,\quad -p(1-t)\le1,\quad
 0<z\le2,\qquad t\ge 2z/3-1/3 .
$$
Here an affine nonnegative density has centroid in the middle
third by writing it as a nonnegative combination of the two
triangular densities. Define
$$
              S=3(z^2+tw)-1-z^3 .
$$
A useful cancellation is
$$
       3(1-pt)\big[(1-t)-(w-z)\big]=p S.                        \tag{6}
$$

We will use the following implications.

* If $p\le0$ and $K\le2$, then $w-z\ge 1-t$, strictly if $p<0$.
  In particular $K\le1$ and $p\le0$ require $K=1$, $p=0$, $a=0$.
* If $p\ge0$ and $K\le3$, then $w-z\le1-t$, strictly if $p>0$.
  If $p\ge0$ and $d\ge K a$, then $K\le3$.
* For $a=0$ the sign of $p$ is the sign of $1-K$, with zero
  precisely at $K=1$.

For the first assertion take $p<0$. If $t<0$, then
$|p|<1$ and $w\ge1+t\ge2/3$, so $z\ge1/3$ and
$t+z^2\ge0$. This gives $w\ge1$, $z\ge1/2$ and $t\ge0$
after all. Thus $t\ge0,w\ge1,z\ge1/2$ in every case.
For $3/5\le z\le2$,
$$
                 S\ge 3z^2+2z-2-z^3>0 .
$$
The polynomial is increasing on this interval. For $1/2\le z\le3/5$
use (5) and $w\le 2z$ to get
$$
 t=z-\frac{(w-1)(1+z^3)}{3(z^2+tw)}
  \ge\frac12-\frac{(1/5)(1+(3/5)^3)}{3/4}>\frac{17}{100}.
$$
This again gives $S>0$. Formula (6) proves the assertion. For
$p=0$ one just has $w=1,t=z$.

For the second take $p>0$, so $0<z<t\le1$, $w<1$ and
$w\ge(1-z^2)/(1+t)$. Suppose $S\le0$. Then
$$
        2t+3z^2\le1+(1+t)z^3,\qquad t\ge z+1-w
$$
by the bound for $w$ and (6), respectively. Hence $t<1/2$
and $w>z+1/2$. If $K\le3$ then $w\le3z$ implies $z>1/4$.
For $z\ge1/3$, use
$w(z+1-w)\ge z$ on $[z,1]$ to get
$S\ge3(z^2+z)-1-z^3>0$. For $1/4<z<1/3$ the function
$w(z+1-w)$ decreases from $w=z+1/2$ to $3z$, so
$$
                 S\ge 9z-15z^2-1-z^3>0 .
$$
The last bound follows by concavity and the endpoint values.
This proves the first implication. If instead $K\ge3$ and
$d\ge K a$, then $w\ge3z$ and $t\ge1-2z$. Thus
$t-z\ge1-w$ and $S\le0$ by (6). Again $t<1/2$, so
$1/4<z<1/3$. Now $tw\ge (1-2z)3z$, giving the same contradiction.
When $p=0$ the equations give $K\le3$ under $d\ge K a$.
Putting $t=1$ in these results gives the third assertion.

### Two intervals with both ends present

Suppose $K>1$. Then $d\ge a,\ e\ge b$ cannot both hold
unless $p=\kappa h=0$ and the intervals coincide. Here we
can assume positive lengths at both ends. For $\kappa=0$
the statement follows by mass. Reflect both intervals if
needed to take $\kappa>0$.

If the second interval contains the first, comparison of
densities on the first and total masses gives $b\le a$.
In particular $I_C<0$, so $I_D>0$. The decreasing second
density then requires $e>d$. Its mass $M$ exceeds $2d$
by integrating first on $[-d,d]$. Set
$$
       l=\kappa a,\qquad n=M/a-1>1 .
$$
The first density requires $b\le a/l$. Maximizing its integral
up to $\min(a,a/l)$ shows $l>1$ and $n\le(l+1/l)/2$.
Write $v=d/a\ge1$ and let $r$ be the mass of the positive
half of the second density divided by $a$. Then
$$
 n+1=v+\frac{l v^2}{2K^2}+r,\qquad
            0\le r\le \frac{K^2}{2l},\qquad
       I_D/a^2\le \frac23 r^2-\frac12 v^2 .                    \tag{7}
$$
For the last bound put $s=\kappa e/K^2\in[0,1]$. The positive
moment divided by the square of its mass is
$(1/2-s/3)/(1-s/2)^2\le2/3$, by squaring $1-s$.

On the first interval $|I_C|/a^2\ge l/3$ since $b\le a$.
Thus $K|I_C|/a^2\ge \sqrt{2lr}\,l/3$. For $l\ge3/2$,
$r\le n\le(1+4/9)l/2$ implies $2r^2<\sqrt{2lr}\,l$
for $r>0$. For $1<l<3/2$, $r\le n\le13/12$, so
$2r^2-3/2<1$ while $K l>1$. Either comparison contradicts
(4) and (7). This proves the assertion.

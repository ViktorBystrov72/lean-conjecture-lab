# Quadratic splitting from an entire increasing graph

This strengthens the [planar classification](QUADRATIC_LIMIT.md#a-planar-statement)
when the limit comes from a volume maximizer. **No singleton
assumption is needed at any point of the limiting graph.** The
singleton assumption at the two original physical contacts used to
justify finite changes is retained here. For curves converging
as in [the scale argument](GRAPH_SCALES.md), one can dispense
with this assumption too.

Use the magnification and hypotheses of [the bypass theorem](SLAB_BYPASS.md).
Thus the two convex limits are finite on the entire slope plane,
$W$ is the closed set of limiting used slopes, and
$$
 \begin{aligned}
    M_C=M_D=\mu,\qquad &\operatorname{supp}\mu\subset W,\qquad
    C+D\le (x^2+t^2)/2\quad\text{on }W,\\
              &\mathbb E_q(X,Y)+\mathbb E_q(U,V)=q=(x,t).
 \end{aligned}                                                    \tag{1}
$$
The two samples use area on the open domains of the conjugates,
with label the gradient there. The last equation holds almost
everywhere for $\mu$. The measure has no atoms, and $W$ has no
isolated points by boundary bumping.

**Theorem.** Suppose
$$
       C(x,t)\ge x^2/2,\qquad D(x,t)\ge t^2/2                     \tag{2}
$$
on the whole plane, and $W$ contains the entire graph of an increasing
bi-Lipschitz bijection $f$ of the line. Then $C=x^2/2$ and
$D=t^2/2$ everywhere.

The proof uses the following two finite comparisons, both obtained
by the [limiting volume argument](SLAB_STRIP_LIMIT.md#a-comparison-for-finite-changes).

* One may discard the interior of a bounded rectangle and insert
  its entire boundary with constants on each side summing to the
  quadratic and equal to the two true supports at equality points.
  We only use division of the excess by charging it entirely to
  one of the two bounds, as in [the rectangular replacement](RECTANGLE_CUT.md).
  Either rule can be used on each edge, including duplicate tests
  at corners. At finite index subtract the positive part of the
  actual excess, so no used boundary test becomes stricter.
* One may continuously transport the labels of $W$ by a small
  displacement supported on a compact set, giving them new bounds
  whose sum is the quadratic at the new label. We use continuous
  ambient displacements and changes of the first bound, with the
  second increment given by the exact difference of the width
  functions minus the first increment. Use the same prescription
  with the actual width function at finite index. The motion is
  applied to the whole affected family with its old signs and free
  angles. The new graph is connected as a continuous image of
  the old one. The argument for [finite changes on a line](SLAB_LINE.md#a-finite-variation-in-the-line-limit)
  uses only convergence to the indicated limiting set for bounded
  labels. It applies unchanged to this transport.

For either change let $F_i$ be the supremum of new label pairings
minus the new bounds, $i=C,D$. On the retained region in the
first case one may also include every true support. In the second
one need only use the transported $W$. Then
$$
        \sum_{i=C,D}\int_{\mathcal D_i}(F_i-i^*)\ \ge 0,         \tag{3}
$$
where $\mathcal D_i=\operatorname{int}\operatorname{dom} i^*$.
Indeed the old roof is $-i^*$, and the new roof is bounded below
in the limit by $-F_i$. Losses on both sides lie in bounded boxes
for each fixed change by testing at unit offsets. The argument
uses the strict fixed tests, local attachment and the singleton
physical contacts in the stated hypotheses. No growth condition
at infinity is imposed on $C,D$.

## Material strips

Equality holds in (2) on $W$. In particular
$C^*(X,0)=X^2/2$, $D^*(0,V)=V^2/2$. If $\mu=0$ both open
domains are empty by exhaustion, so the finite domains are the two
axes and the conclusion follows by conjugacy. Suppose $\mu\ne0$.
Convexity and the entire axes give
$$
                \mathcal D_C=\mathbb R\times J_C,\qquad
                \mathcal D_D=J_D\times\mathbb R,
$$
with nonempty open intervals containing zero in their closures.
For example, the convex hull of one point and the axis contains
every horizontal line strictly between them. Throughout these
open strips
$$
 \begin{aligned}
 C^*(X,Y)&=\sup_{(x,t)\in W}(xX+tY-x^2/2),\\
 D^*(U,V)&=\sup_{(x,t)\in W}(xU+tV-t^2/2).                      \tag{4}
 \end{aligned}
$$
This holds almost everywhere by (1), then everywhere by continuity
of the finite convex functions on the strips. A maximizer exists
in $W$ by taking limits from the full measure set, since labels
are locally bounded. A test satisfying the maximizing inequalities
at an interior sample gives an actual subgradient on the primal
side. For finite transverse endpoints one can first take segments
toward the axis.

We use the [interval laws](GRAPH_LAWS.md) and their notation
$a,b,d,e,k,\kappa,K$. Only the area and first moments are used
to derive them. There must be a transverse sign allowing a test
from above, meaning $J_C$ meets $(0,\infty)$ or $J_D$ meets
$(-\infty,0)$. Otherwise at graph labels the first displacement
has nonpositive $Y$ and the second has nonnegative $U$, so the
mean equation is impossible there. Off the graph, a label above
it requires both of those missing signs by testing at the same
abscissa and height. Below it the displacements are possible,
but on any nonempty opposite strip there are also graph samples.
We give the argument for this last point below. Reversing both
coordinates gives the same conclusion for tests from below.

### The order on a material line

Write $0<m_0\le M_0$ for lower and upper bounds on the secant
slopes of $f$. Suppose $J_C$ contains positive heights. Fix
almost any such $Y$ and set
$$
                H(X)=C^*(X,Y)-X^2/2\ \ge Y f(X).
$$
At almost every $X$, $H'=x-X$ for a good label $(x,t)$.
A label strictly below the graph is impossible by (1) of
[the interval calculation](GRAPH_LAWS.md). At a label strictly
above, all first displacements have $Y\ge0$ and all second ones
have $U\le0$ by the two tests at the same abscissa and height.
Both means are strict in these coordinates. Thus $X-x>0$ for
almost every first sample there by collinearity and the mean
equation. At a graph label, (2) of the interval calculation
forces $m_0\le k\le M_0$ and
$$
                   m_0Y\le x-X\le M_0Y .
$$
In particular graph samples must occur, since otherwise $H$
is nonincreasing, in conflict with $H\ge Y f$ at positive infinity.
This also proves the claim about graph samples for any sign of
either strip, by interchange of axes and reversal.

More precisely there is a cut on this horizontal material line,
possibly at $-\infty$, with almost all earlier labels off the
graph and almost all later ones on it. Indeed $x$ is nondecreasing
in $X$ on the full measure set by convexity. After a graph sample
at $X$ all good samples in $(X,X+m_0Y)$ are on the graph.
Iteration using density extends this to the entire right ray.

## Bounded transverse intervals

If both $J_C,J_D$ are bounded, take $L$ larger than their absolute
bounds. By conjugacy the primal functions have transverse Lipschitz
constant $L$, so
$$
  0\le C(x,t)-x^2/2\le L|t-f(x)|,\qquad
  0\le D(x,t)-t^2/2\le L|x-f^{-1}(t)|.
$$
Use the square $[-R,R]^2$ in (3), reducing only $C$ on vertical
sides and only $D$ on horizontal ones. Every reduction is $O(R)$.
For a positive increase of $F_C-C^*$ the offending vertical
test at $x=\pm R$ must have old gap $O(R)$. The bound
$C^*(X,Y)\ge X^2/2+Y f(X)$ gives
$$
                    (X-x)^2/2\le O(R)+O(|X-x|).
$$
Hence the total positive part costs $O(R^{3/2})$ since $|Y|\le L$
and each increase is $O(R)$. The second side has the same bound.

Reverse both coordinates if necessary to take
$0<Y_1<Y_2<Y_3$ in $J_C$. Uniformly for $Y_1\le Y\le Y_3$,
on the **positive** $X$ ray we have
$$
                  C^*(X,Y)=X^2/2+O(1+|X|).
$$
The upper bound follows by integrating
$H'\le M_0Y_3$ on a typical line at $Y_3$ chosen above $Y_2$,
then using convexity from the axis. The lower bound there
uses the graph. Only this ray is needed.

Take $\delta R\le X\le2\delta R$ and $Y_1\le Y\le Y_2$.
For any label with $t\ge R$, the true first test lies below
$C^*(X,Y)$ in the supremum by at least
$(Y_3-Y_2)R-O(1+\delta R)$ using $(X,Y_3)$. For $t\le-R$
one gets $Y_1R-O(1+\delta R)$ using $(X,0)$. When $|x|\ge R$
and $|t|\le R$ there is a gap of order $R^2$ even after the
reductions, by (2) and the estimate at $(X,Y)$. This last bound
covers the reduced vertical sides including corners. For fixed
sufficiently small $\delta>0$ the first integral in (3) thus
has a negative part of order at least $R^2$, impossible.

## Completion of the classification

There are two remaining geometric possibilities.

1. [Extra branches](GRAPH_BRANCHES.md) show that if $W$ has
   any point off the graph then it is exactly a translated pair
   of diagonals. The proof uses both transverse laws and their
   first moments. A compactly supported change of the two
   diagonals contradicts (3).
2. [Unbounded material intervals on a single graph](GRAPH_TAILS.md)
   exclude every case where $W$ is just the graph and at least
   one transverse interval is unbounded. This part needs no
   volume comparison beyond the area and first moments.

Thus the assumption $\mu\ne0$ fails. The theorem concerns finite
limits satisfying (2) with a full increasing graph. It gives
no general reason why a magnification around a singular part of
a maximizing trace should have this graph or even be finite.

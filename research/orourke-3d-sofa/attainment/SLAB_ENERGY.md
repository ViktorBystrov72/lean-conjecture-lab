# A second variation for an isolated moving slab

Here is a necessary stability inequality for a relaxed maximizer.
It allows simultaneous variations of the positions and directions
of the two supporting planes. The energy in the inequality involves
a derivative in just one variable. A comparison on a great circle
illustrates how it bounds the length of a family of thin faces.

Use the chart, the isolated moving family and the local assumptions
of [the first variation](MOVING_SLABS.md#the-local-assumptions).
Write a slope as $(x,t)$, the corresponding unnormalized normal as
$(x,t,1)$, and $w(x,t)=\sqrt{1+x^2+t^2}$. Use $H_+=\operatorname{conv} B$,
$H_-=-H_+$ and let $C_+=C,C_-=D$ be their supports in the chart.
Use the same coordinates $(X,Y,z)$ in each of the two reflected
descriptions. Thus the physical point on the second side is
$-(X,Y,z)$. Denote the used labels by $W$ and the common projected
area measure by $\mu$. We have $C_++C_-\le w$ on $W$.

## Section functions

For either sign put
$$
 A_i(X,t)=\max_{(X,Y,z)\in H_i}(z+tY),\qquad
 h_i(X,Y)=\max_{(X,Y,z)\in H_i} z .
$$
Here $X$ is in the projection of $H_i$ on the first axis and
$(X,Y)$ in its planar projection in the second formula.
The function $A_i$ is convex in $t$, concave in $X$, and continuous
for interior $X$. The concavity uses convexity of $H_i$.
The Lipschitz bound in $t$ is uniform. We have
$$
 h_i(X,Y)=\inf_t(A_i(X,t)-tY),\qquad
 A_i(X,t)\le C_i(x,t)-xX .                                      \tag{1}
$$
The first identity follows by separation in the vertical section,
or by concave conjugacy. Equality in the inequality means precisely
that some point of this section belongs to the exposed face at $(x,t)$.
Every maximizer defining $A_i$ then belongs to that face.

Call a compact set of pairs $(X,t)$ free for this comparison if the
following properties hold at all maximizers defining $A_i$ there.

* $X$ and $(X,Y)$ belong to the interiors of the corresponding
  projections. The vertical fiber at $(X,Y)$ has positive length.
* In a neighborhood of the corresponding physical point, the hull
  agrees with $B$, and every fixed clause is strict at the point.
  The graph patches from the two signs are disjoint in material
  space, and the upper graph in each description is strictly
  inside the opposite moving bounds.

The properties persist on sufficiently small compact enlargements
by upper semicontinuity on interior sections and compactness.
These are local assumptions, including at unused slopes sampled by
a section. In applications one can check them first on exposed
faces, then shrink the $(X,t)$ neighborhoods. For example if the
entire exposed face has strict fixed clauses, near that face the
old mask is an intersection of half-spaces and coincides locally
with the body by [local attachment](MOVING_SLABS.md#local-changes-preserve-the-material-component).
There it also agrees with the hull. The projection and graph
conditions must still be checked.

## A one-dimensional area inequality

Let $A(t)$ be the section function at fixed $X$ and put
$h(Y)=\inf_t(A(t)-tY)$. Let $g$ be a Lipschitz perturbation of
compact support on which all maximizing $Y$ are in the interior
of the interval of the section. Put
$h_g(Y)=\inf_t(A(t)+g(t)-tY)$. For sufficiently small
$\|g\|_\infty$ we have
$$
 \int (h_g-h)\,dY\ \ge    \int g\,dA''-\frac12\int |g'|^2\,dt .                      \tag{2}
$$
The left integral is on the section projection. The second
derivative on the right is a nonnegative measure. No convexity
of $A+g$ is needed.

To prove this, take the lower closed convex envelope $L$ of $A+g$.
It has the same conjugate as $A+g$. It coincides with $A$ on
both tails. In fact maximizing $Y$ at large $|t|$ approach
the corresponding extreme of the projection, so the supporting
lines there have uniformly positive slack on the support of $g$.
These lines remain below $A+g$. This argument is uniform on the
compact free sets above. The section extrema vary continuously
for interior $X$, and the bound on $|z|$ gives uniform convergence
of the maximizing $Y$ to the extrema on the respective tails.

Choose $a<b$ on those tails, at differentiability points.
For any convex function $F$ agreeing with $A$ on neighborhoods
of both endpoints and on the two exterior rays, the integral
of its upper graph $\inf_t(F(t)-tY)$ between the common
derivatives $d_a,d_b$ is
$$
  F(b)d_b-F(a)d_a-\frac12(bd_b^2-ad_a^2)
                         -\frac12\int_a^b (F')^2\,dt .          \tag{3}
$$
Indeed for a smooth strictly convex function change variables
$Y=F'(t)$ and integrate by parts. For a general convex
function mollify and add a vanishing strictly convex quadratic.
The endpoint derivatives converge, as do the derivatives almost
everywhere with a uniform bound on the compact interval. For
the graph integral one may take the infimum on $[a,b]$ and
use uniform convergence there, including the moving endpoints
of integration. Outside the displayed derivative range the
graphs of $A,L$ coincide. On the open set where $L<A+g$,
$L$ is affine on each component. Indeed otherwise a sufficiently
short chord strictly raises the function somewhere while
remaining below $A+g$ and preserving convexity. The squared
derivative integral on each such interval is smallest for
the affine function with the given endpoints. Off their union
the derivatives agree almost everywhere. Thus replacing $L'$
by $(A+g)'$ in the negative term of (3) gives a lower bound.
Subtract (3) for $A$ and use integration by parts on the mixed
term. This proves (2).

## The variation

Use continuous functions $v,f$ on $W$ supported in a compact
subset of the isolated open patch. Require strict fixed tests
on the entire two faces of every slope in the support of the
change. Move the slopes to $(x+\epsilon v,t)$ and the constants to
$$
  C+\epsilon f,\qquad
  D+\epsilon(w_x v-f)+\tfrac12\epsilon^2 (w_{xx}-\delta)v^2 .    \tag{4}
$$
Here $\delta>0$ is arbitrarily small and fixed first.
For either sign of sufficiently small $\epsilon$, the sum is
at most $w(x+\epsilon v,t)$ by Taylor's formula with continuous
second derivative. There is no requirement that the new labels
be distinct. Retain both inequalities in case of coincidence.

Use continuous section functions $g_i,b_i$ supported on compact
free sets, uniformly Lipschitz in $t$. They may depend on $\delta$.
The following are sufficient interpolation conditions. For every
used label $(x,t)$ and every admissible $X$ require
$$
 \begin{aligned}
 A_+(X,t)+\epsilon g_+(X,t)+\tfrac12\epsilon^2 b_+(X,t)
   &\le C(x,t)-xX+\epsilon(f-Xv),\\
 A_-(X,t)+\epsilon g_-(X,t)+\tfrac12\epsilon^2 b_-(X,t)
   &\le D(x,t)-xX+\epsilon((w_x-X)v-f)
                        +\tfrac12\epsilon^2(w_{xx}-\delta)v^2 .
 \end{aligned}                                                  \tag{5}
$$
These must hold for both signs and all sufficiently small
$\epsilon$. For example it suffices to match linear terms and
bound quadratic terms from above on a relative neighborhood
of the old equalities, with a uniform positive gap on the
remaining affected compact data. One need only consider interior
$X$ near the section changes. If a changed label has endpoints at
the extremes of the $X$ projection, the full test (5) there
still applies.

**Stability inequality.** Under these assumptions
$$
 \boxed{\displaystyle
  \sum_{i=+,-}\int dX\int b_i(X,t)\,d_t^2 A_i(X,t)
    \ \le\ \sum_{i=+,-}\iint |\partial_t g_i|^2\,dX\,dt .}        \tag{6}
$$
In particular, if $b_+=0$ and $b_-\ge0$ equals
$(w_{xx}-\delta)v^2$ on every affected lower contact, the
left side is at least $\int (w_{xx}-\delta)v^2\,d\mu$.
For the latter assertion, at fixed $X$ the second derivative
measure in $t$ is the pushforward of length in $Y$ by the
almost everywhere unique slope attaining the infimum in (1).
This follows from the intervals of subgradients of $A_i$,
whose endpoints are its two one-sided derivatives. At almost
every projected regular contact this slope is the $t$ coordinate
of its label, by Fubini and (1). Use $\delta<\min w_{xx}$
on the affected patch.

### Proof of stability

Keep a copy of each old labeled pose. On the changed label
move its normal as prescribed, preserving the choice of sign
and the angle in a local trivialization, or apply the small
rotation in the plane of the old and new normals. The latter
extends continuously by the identity at coincident normals.
The isolated family has a uniform planar gate margin over the
affected compact set, so small material changes and small changes
of these rotations preserve its planar gates. All marked tests
and label junctions are fixed. The resulting compact trace is
connected, as the change is continuous on the old copies and is
the identity at their common points.

In the two graph boxes replace $A_i$ in (1) by
$A_i+\epsilon g_i+\epsilon^2 b_i/2$ and take the infimum.
All changes to the roofs tend uniformly to zero. They are
localized to neighborhoods of the old maximizers defining
$A_i$ on the compact supports. In fact a strict change requires
an old minimizing slope there or a slope there within
$O(|\epsilon|)$ of minimizing. Passing to a limit gives the
claimed contact, since the perturbation supports are compact,
$A_i$ is continuous there and the graph is upper semicontinuous.
This includes sequences tending to a projection rim, which the
contact assumptions exclude. The heights in the interior of
the planar projections are continuous. The changed roofs there
are continuous near the affected sets, since the infima can be
restricted to a common bounded interval in $t$.

By (5) the resulting portions below the roofs satisfy every new
moving bound on their own side. Unchanged material outside the
two regions also satisfies these bounds by the same inequalities.
The other clauses at any additions are strict by compactness.
No vertical fiber with a change loses its full depth, and the
two regions are disjoint. All surviving old material lies in
one component of the new mask by
[the component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
applied to the changed planes. Every interval added at a roof
attaches by its base to this component. Equivalently, take this
compact component in a small closed neighborhood of $B$, using
the old margin below the distant length. The fixed old plane
clauses and the strict planar gates at the moved poses then
give a relaxed passage. Connectedness is required here even if
a changed section alone has several supporting slopes.

The new volume is therefore at least $V$ plus the sum of the
two integrated graph changes. Apply (2) with
$g=\epsilon g_i+\epsilon^2 b_i/2$. Add the two estimates for
$\epsilon$ and $-\epsilon$. The first-order integrals cancel,
and the terms of degree four are $O(\epsilon^4)$, with a finite
constant by the compact supports and Lipschitz bounds. Maximality
bounds the sum of the two volume changes by zero. Divide by
$\epsilon^2$ and pass to the limit to obtain (6).

## An isolated great circle

Here is one quantitative consequence. Suppose on a chart rectangle
the entire used set is $x=0$, with $t$ in an open interval $I$.
Assume unit width there and strict fixed tests at all its exposed
points. At each $t$ let $I_i(t)$ be the closed interval of first
coordinates on the exposed face of $H_i$. Assume for some interval
$K$ of length $d>0$ and center $m$ that
$$
      I_+(t)\subset K,\qquad I_-(t)\subset -K .
$$
We can take $K$ closed. Require $K\times J$ on the first side
and $(-K)\times J$ on the second to be free in the section sense
above for every compact $J\subset I$. Suppose also that no
other used slope $(x,t)$ with $x\ne0$ saturates (1) there.
These are isolation hypotheses on whole sections. The last
condition permits a uniform separation on compact subintervals
because the omitted labels are outside the chart rectangle.

Then every compactly supported Lipschitz function $v$ on $I$
satisfies
$$
 \int_{\{0\}\times I} \frac{v(t)^2}{\sqrt{1+t^2}}\,d\mu
                 \ \le\ \frac{d^3}{6}\int_I |v'|^2\,dt .        \tag{7}
$$
In particular, if both intervals $I_i(t)$ have length at least
$\kappa d$ almost everywhere, $\kappa>0$, then for every
subinterval $J$ with $|t|\le T$ there,
$$
                    |J|\le \frac{\pi(1+T^2)d}{\sqrt{3\kappa}}. \tag{8}
$$
This conclusion does not require differentiability of the ends
of the straight faces or knowledge of the rate at which they move.

Indeed choose $f=mv$ on the arc, vanishing together with $v$
on the other labels. Put
$$
 g_+=(m-X)v,\qquad g_-=(-m-X)v,\qquad
 b_+=0,\qquad b_-=((1+t^2)^{-1/2}-\delta)v^2 .
$$
Multiply these functions by cutoffs in $X$ alone equal to one
on small neighborhoods of $K,-K$ respectively and supported in
slightly larger neighborhoods. Conditions (5) hold for sufficiently
small $|\epsilon|$ since $w_x(0,t)=0$. Where the cutoffs are
one we match the change at the moved labels exactly. Outside
their plateaus such labels have a uniform support gap, using
compactness of $H_i$ and the face inclusions. Other labels have
a gap on the affected sets by isolation. Shrink the neighborhoods
to the two intervals and let $\delta\downarrow0$. Each squared
derivative costs $\int_K (X-m)^2\,dX=d^3/12$ times
$\int |v'|^2$, giving (7).

For (8) one may instead assign half the quadratic increment
in (4) to each side and use the same cutoffs for these increments.
Write $c_i(t)=C_i(0,t)$. The two convex functions have smooth sum
$\sqrt{1+t^2}$, so their second derivatives have nonnegative
densities adding to $(1+t^2)^{-3/2}$. At fixed $X$ the absolutely
continuous density of $d_t^2 A_i$ equals $c_i''$ almost everywhere
on the set $X\in I_i(t)$. To see this, the functions agree there
by (1). At a density point where both have second order expansions,
the coefficients must agree by subtraction along the equality set.
For a convex function of one variable these expansions with second
coefficient half the absolutely continuous density hold almost
everywhere by differentiation of its monotone derivative. Using
only these contributions, (6) gives
$$
             \frac{\kappa d}{2}\int_I \frac{v^2}{(1+t^2)^2}\,dt
                   \le \frac{d^3}{6}\int_I |v'|^2\,dt .
$$
Use the positive first sine on a compact subinterval of $J$,
extended by zero, and exhaust $J$. This proves (8).

The condition on section contacts is substantive. Nor does
(8) apply directly when other components of the moving set
accumulate at the arc.

## Independent section check

Run `python3 -B slab_energy_check.py` in this directory.
[The check](slab_energy_check.py) integrates the pointwise minimum
of the supporting lines by splitting at all pairwise intersections.
It separately computes a lower convex hull by a monotone chain and
checks twice the area change against the difference of the two
Dirichlet integrals. It also checks that twice the surplus over
(2) equals the energy lost in taking the convex envelope. All
500 polygonal examples use exact fractions. There are 116 strict
inequalities and 384 equalities. These examples check the section
calculation only. They impose no regularity on an arbitrary trace.

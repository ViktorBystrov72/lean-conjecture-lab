# Excluding contact area at a transverse zero of a width limit

A sequence of allowed sets can converge to a half rectangle and
still have separate connected pieces in thin layers near its edge.
For the width functions below there is an extra constraint on
alternating vertical and horizontal steps. This excludes such
crossings when the limiting edge has nonzero finite slope.

## The planar assertion

Work in an open rectangle with coordinates $(x,t)$. Let $g_j,F$
be continuous functions satisfying
$$
 g_j=F+u_j+v_j,\qquad
 \|u_j\|_\infty+\|v_j\|_\infty+
      \operatorname{Lip}_t u_j+\operatorname{Lip}_x v_j\to0        \tag{1}
$$
on compact subrectangles. The last two seminorms compare values
on vertical and horizontal lines, respectively. Write
$\Omega_j=\{g_j\ge0\}$. Suppose near $(x_0,t_0)$,
$$
  F(x_0,t_0)=0,\qquad
  F(x,t')-F(x,t)\ge c(t'-t)\quad(t'>t),\qquad c>0.
                                                                    \tag{2}
$$
Restrict so that the zero set of $F$ is a continuous graph
$t=f(x)$ strictly between the bottom and top of a closed rectangle.
For a fixed subinterval $[l,r]$ with $f(l)\ne f(r)$ there is,
for all large $j$, **no continuum in $\Omega_j$ crossing from
$l$ to $r$ within that strip and disconnected from the top in
$\Omega_j$ there**. Disconnected means that no connected compact
subset of the allowed set in the closed strip joins the continuum
to the top. The same result holds using disconnection from the
bottom when $F$ is strictly decreasing at the rate in (2).
Either coordinate may be reversed.

### Proof

Reverse $x$ to have $f(l)>f(r)$. Suppose a prohibited continuum
$A$ exists along a subsequence. It is in a uniformly vanishing
neighborhood of $t=f(x)$, by uniform convergence and (2).
Indeed points too far below are forbidden, and a point too far
above joins the top by its vertical segment. Fix $H$ strictly
between $f(r)$ and $f(l)$. All points of $A$ on the left are
above $H$, and those on the right are below $H$ by a fixed gap.
Start at one such right point $(x_1,t_1)$.

At a current point $(x_i,t_i)\in A$ with $t_i<H$, take the
highest point of $A$ on its vertical line. The segment from
that highest point to the top has some $g_j<0$ or it gives
the excluded connection. We can choose a forbidden point
$(x_i,t_{i+1})$ above it with $g_j\le-\delta_j$ for a fixed
$\delta_j>0$ during this construction. Indeed the minimum on
the segment from $(x,t)$ to the top is continuous on the
rectangle, and strictly negative on the compact set $A$.
Thus the vertical steps are bounded below in length for
this $j$ by uniform continuity of $g_j$.

Stop if $t_{i+1}\ge H$. Otherwise the horizontal segment from
$(x_i,t_{i+1})$ to the left side must meet $A$. If it did
not, the path from the top down to the chosen point, then
left to the side and down that side to the bottom, would
miss $A$. This contradicts the planar rectangle crossing
lemma for continua. Equivalently thicken the two disjoint
compact sets by a sufficiently small distance and use
polygonal crossings in the two connected neighborhoods,
shortening at the sides to obtain the usual incompatible
crossings of a rectangle. Choose any intersection as
$(x_{i+1},t_{i+1})$. We have $x_{i+1}<x_i$. No monotonicity
or local connectedness of the original continuum was used.

The procedure stops in finitely many steps. Write $D$ for
the total vertical distance, bounded below by $H-t_1>0$
uniformly for large $j$. Write $\Delta_t$ for the increment
on a vertical step and $\Delta_x$ for one on a horizontal
step. Then
$$
 \begin{split}
  0 &\ge \sum\Delta_t g_j\\
    &\ge(c-\operatorname{Lip}_t u_j)D
              -2\|v_j\|_\infty-(r-l)\operatorname{Lip}_x v_j .
 \end{split}                                                      \tag{3}
$$
The estimate on $v_j$ follows by telescoping **all** its steps
and subtracting the horizontal increments. This contradicts
(1) and proves the assertion.

## Removing all the area on an open patch

Use the [isolated slab assumptions](MOVING_SLABS.md#the-local-assumptions)
and a compact inner region in a chart of slopes at scale $r_j\to0$.
Take $g_j$ with the same sign, including equality, as the true
slack of the unit width. Suppose the free contact localization
of [the scale argument](GRAPH_SCALES.md#localizing-finite-changes)
holds. Denote the used slopes by $W_j\subset\Omega_j$. We do
not assume saturation. Under (1) and (2), suppose $f$ varies
on both sides of $x_0$ in the rectangle, meaning that on each
side there are two abscissas with different values. Then some
fixed scaled neighborhood of $(x_0,t_0)$ has **zero paired area
for all sufficiently large $j$**.

To prove this, choose two disjoint closed subintervals of
abscissas, one strictly on each side, with different endpoint
values in each interval. Inside each choose a cut $x=b$ so
that the graph value at the cut differs from its values at
both ends, by the intermediate value theorem. Use the common
bottom and top. Every used point on the vertical cut can be
joined to the top by an allowed continuum inside that closed
subrectangle for large $j$.

Indeed take its component of $\Omega_j$ there. It meets the
rim by [boundary bumping](MOVING_SLABS.md#two-geometric-facts-about-the-conditional-samples)
applied to the original trace over the rectangle. The point
on the cut could already belong to the top. The bottom is
strictly forbidden. If the component misses the top it must
reach one of the two vertical sides. Its restriction between
the cut and that side has a continuum crossing the corresponding
abscissa interval. This is the [restriction of a crossing](LIPSCHITZ_CONTACTS.md)
by compact separation of components. Such a continuum contradicts
the planar assertion on that interval, since any connection
there to the top would also connect the original component.

Consider the open rectangle between the two cuts. Use as a
replacement the union of its top and the two full allowed
components containing the respective tops in the two auxiliary
rectangles. These components are compact and connected, as is
their union with the intervening top, which is entirely allowed.
The network contains every used boundary point of the open
rectangle. It misses a fixed neighborhood of $(x_0,t_0)$
by construction.

As in [the bypass](SLAB_BYPASS.md#reconnecting-the-trace),
use the whole network above the affected trace points over
the closed rectangle with their original sign and free angle.
The small physical size gives strict bending-plane margin and
keeps both marks unchanged. Use the original true supports
on the network. No old material is lost. If the avoided open
neighborhood had positive paired area, a regular point
of the old upper hull with free fixed tests and unique normal
in that neighborhood would lose its defining supporting plane.
All remaining and inserted inequalities would be strict at
that point by uniqueness and compactness. A small attached
ball would add positive volume outside the old hull, which
contradicts maximality. This proves the assertion. In particular
at a $C^1$ zero where **both** partial derivatives of $F$ are
nonzero there can be no limiting points of area support.
Reflections achieve the orientation in (2).

## Limits giving the transverse seminorms

Here is a source of (1) with no bounds on the longitudinal
derivatives of its two errors. Assume the [small cone hypotheses](TURN_WITH_JUMPS.md#geometry-in-small-cones)
and the units of [the averaged cut](AVERAGED_CUT.md). Use scales
$r_j\to0$ with moving bases on a compact inner interval, fixed
frames at each scale, and numbers $\epsilon_j\to0$ satisfying
$$
 E(T r_j)=O_T(\epsilon_j)\quad(T\ge1),\qquad
                         r_j^2/\epsilon_j\to\lambda .
$$
Use subscripts $j$ on the rescaled coordinates. Suppose that
in parameter windows $v_j+r_j\tau$ the transverse material
coordinates $Y_j/\epsilon_j,U_j/\epsilon_j$ of the two selected
curves converge locally uniformly to continuous functions.
Here $(X_j,Y_j)$ are the first samples and $(U_j,V_j)$ the
second samples, in the same frame. The longitudinal coordinates
$X_j,V_j$ have increasing bi-Lipschitz limits after extraction
by the cone condition. Express the limiting transverse functions
in those longitudinal coordinates as $p(x)$ and $q(t)$
respectively. The slope curves converge to a graph $t=h(x)$,
with $h$ increasing bi-Lipschitz, because the sample sums are
the gradient of the scaled width function.

Put
$$
 W(x,t)=-\lambda(x^2+t^2)^2/8,\qquad
 c_j=(C_j-x^2/2)/\epsilon_j,\qquad d_j=(D_j-t^2/2)/\epsilon_j .
$$
Then locally uniformly
$$
  c_j\to c=A(x)+t p(x),\qquad d_j\to d=B(t)+x q(t).              \tag{4}
$$
The limits are determined by the following identities with
zero constants at zero. They use ordinary Stieltjes integration
along the limiting graph in the direction of increasing $x$
or with reversed orientation if needed.
$$
 \begin{split}
  d[c(x,h(x))]&=(W_x(x,h(x))-q(h(x)))\,dx+p(x)\,dh(x),\\
  d[d(x,h(x))]&=q(h(x))\,dx+(W_t(x,h(x))-p(x))\,dh(x).
 \end{split}                                                      \tag{5}
$$

Indeed in the finite slope charts the differentials along
the selected curves are those of the supports evaluated with
the selected subgradients, as in [the displacement estimate](ANISOTROPIC_LIMIT.md#a-uniform-estimate-in-terms-of-the-curves).
For the normalized errors, use the sum of the samples and
the $C^1$ expansion of $w_j$ to obtain (5) in the limit.
All integrands converge uniformly on compact parameter
intervals and the integrators are uniformly Lipschitz and
converge uniformly. Approximation of the integrands by step
functions proves convergence of the integrals, uniformly
in the moving endpoint.

To evaluate the first curve support at $(x,t)$, use a curve
point with slope $(a,b)$. Its contribution to $c_j$ equals
$$
 c_j(a,b) + (t-b)Y_j/\epsilon_j
   +(x-a)(X_j-a)/\epsilon_j-(x-a)^2/(2\epsilon_j).
$$
A maximizing parameter is in a compact scaled window by
the diagonal separation and Lipschitz bounds, as in the
[averaged cut](AVERAGED_CUT.md#consequences). The quotient
$(X_j-a)/\epsilon_j$ is bounded there. A choice with $a=x$
is available. Thus a maximizing $a$ tends to $x$, and the
last two terms have upper bound $O(\epsilon_j)$ by completing
the square. This proves (4) for the first curve, and likewise
for the second. The [curve comparison](AVERAGED_CUT.md#recovering-the-actual-curves)
extends it to the two true supports.

Now set
$$
     g_j=(w_j-C_j-D_j)/\epsilon_j,\qquad F=W-c-d .
$$
In (1) take $u_j=c-c_j$ plus the error in the $C^1$ width
expansion and $v_j=d-d_j$. Convexity of $c_j$ in $t$ and
affinity of $c$ in $t$ give $\operatorname{Lip}_t(c-c_j)\to0$
on compact subsets by the secant bounds on a larger rectangle.
The other transverse seminorm follows by interchanging
coordinates. Thus (1) holds, even though the derivatives of
$c_j$ in $x$ or $d_j$ in $t$ may have no such convergence.

## First-order angular profiles

For instance assume the projected slopes of the two tangent
fields divided by $\epsilon_j$ have locally uniform continuous
limits in the rescaled parameter, allowing essential suprema.
These slopes are the ratios $Y'_j/X'_j$ and $U'_j/V'_j$.
Then $p,q$ above are $C^1$ with those limiting derivatives in
the respective longitudinal coordinates, by integration.
Orthogonality gives, with $k=p'$,
$$
                q'(h(x))=-k(x)-\lambda xh(x).                    \tag{6}
$$
Indeed in the chosen frame the last velocity coordinates of
the two curves, in the same units as the first two, are
$-r_j(a X'_j+b Y'_j)$ and $-r_j(a U'_j+b V'_j)$ at slope
$(a,b)$. Divide the dot product identity by
$\epsilon_j X'_j V'_j$ and pass to the limit.

We have $F\in C^1$, $F=\nabla F=0$ on the limiting graph by
(5), and, with $z=h^{-1}(t)$,
$$
 \begin{aligned}
  F_{xt}(x,t)&=k(z)-k(x)+\lambda t(z-x),\\
  F_t(x,t)&=\int_z^x [k(z)-k(u)+\lambda t(z-u)]\,du,\\
  F_x(x,t)&=\int_{h(x)}^t
         [k(h^{-1}(v))-k(x)+\lambda v(h^{-1}(v)-x)]\,dv .
 \end{aligned}                                                     \tag{7}
$$
To see the regularity, subtract $h(x)p(x)$ in the first
identity of (5). This gives a continuous derivative for $A$.
Use $h^{-1}$ in the other identity to get the same for $B$.
Differentiating the separated expression for $F$ now gives
(7) by (6).

If a sequence of area support points tends to $(x,t)$, we
must have $F=0$ there by equality in the width bound. At a
point where $F_t\ne0$ the local zero graph must be horizontal
on at least one side of that point, by the area exclusion.
On any such open interval with constant height $b$ and
$h(x)\ne b$ one has
$$
                        k'(x)=-\lambda(h(x)+b)/2 .                \tag{8}
$$
In fact $F_x(x,b)=0$ gives
$$
 0=(h(x)-b)k(x)+q(h(x))-q(b)+\lambda x(h(x)^2-b^2)/2.
$$
It gives local Lipschitz regularity of $k$ by division. Differentiate
almost everywhere and cancel the $h'$ terms by (6) to obtain
(8), then use continuity of the right side. There is a reflected
conclusion for $F_x\ne0$ by interchanging the two axes. In
particular for $\lambda=0$ and $k$ nowhere constant on an
interval, all limits of area support points are **critical zeros**
of $F$. In this case $q'$ is also nowhere constant on an interval
by (6).

This is a restriction on possible limits along the specified
scales. Neither the required convergence of the scaled transverse
increments nor the absence of critical zeros away from the
limiting arc is automatic.

[Lean](Staircase.lean) checks the finite sum in (3), its
consequence, the curve contribution and the algebra in (7)
and (8). The crossing and limiting arguments are written proofs.

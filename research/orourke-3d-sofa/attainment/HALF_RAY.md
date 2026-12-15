# A one-sided limit of the selected contacts

The [quadratic limit](QUADRATIC_LIMIT.md) uses a full increasing
graph. Here a graph over the **positive** axis gives a restriction
on all contacts on the other side as well.

## A planar assertion

Use finite convex functions $C,D$ of $q=(x,t)$ on the plane and
a closed set $W$ without isolated points. Assume
$$
 C+D\le |q|^2/2\quad(q\in W),\qquad
 M_C=M_D=\mu,\quad \operatorname{supp}\mu\subset W,\qquad
 \mathbb E_q(X,Y)+\mathbb E_q(U,V)=q.                            \tag{1}
$$
The samples for $C$ are Lebesgue area on the interior of the finite
domain of $C^*$ labeled by $\nabla C^*$, and likewise for $D$.
The equality of means holds almost everywhere for $\mu$.
Let $b$ be an increasing homeomorphism of $[0,\infty)$ onto itself.
Assume for $s>0$ that
$$
 \begin{aligned}
 q_s&=(s,b(s))\in W,\\
 C(q_s)&=s^2/2,\qquad D(q_s)=b(s)^2/2,\\
 \partial C(q_s)&=\{(s,0)\},\qquad
 \partial D(q_s)=\{(0,b(s))\}.
 \end{aligned}                                                   \tag{2}
$$

**Conclusion.** The entire domains satisfy
$$
          \operatorname{dom} C^*\subset\{Y\le0\},\qquad
          \operatorname{dom} D^*\subset\{U\le0\}.                \tag{3}
$$

Indeed, by testing at the points in (2) and taking suprema,
$$
                 C(x,t)\ge x_+^2/2,\qquad D(x,t)\ge t_+^2/2 .
$$
At every $q\in W$ in the open positive quadrant there is equality
in both bounds. Thus $(x,0)$ and $(0,t)$ belong to the respective
subdifferentials. All displacements $d=(X-x,Y)$ and $e=(U,V-t)$
of points of those faces obey, for $q'=(x',t')\in W$ in this quadrant,
$$
       d\cdot(q'-q)\le (x'-x)^2/2,\qquad
       e\cdot(q'-q)\le (t'-t)^2/2.                              \tag{4}
$$
For a unit limiting secant of $W$ at $q$ both scalar products
with the secant are nonpositive. The sum of their conditional
means vanishes by (1). Consequently at almost every such label
both conditional laws of the displacements are supported on a
single line through zero.

Take a first sample with $X>0,\ Y>0$. Its label satisfies $t\ge b(X)$
by monotonicity of the subgradient of $C$ between $q_X$ and $q$.
For $x\le0$ we already have $x\le X$. For $x>0$ we are in the
open quadrant. Testing at $q_x$ in (4) gives $t\ge b(x)$,
with equality impossible by the singleton condition. Now test
at $q_{b^{-1}(t)}$ in (4) to get $U\le0$ for the entire second
face. All first displacements have $Y\ge0$, and their first
coordinate has nonnegative conditional mean. On their common
line this gives $X-x\ge0$ almost surely when $Y>0$. To see this,
a horizontal line has no such samples. Otherwise $X-x$ is a
fixed multiple of $Y$ and a zero mean of $Y$ would give $Y=0$
almost surely. We have shown
$$
                    x\le X \qquad (X>0,\ Y>0)                  \tag{5}
$$
at almost every first sample in this region.

If the domain of $C^*$ contains even one point $(a,c)$ with $c>0$,
it contains the convex hull of this point and the full positive
first axis by (2). For every $0<Y<c$ it therefore contains an
open right ray in its interior at that height. On almost every
such ray $C^*(X,Y)-X^2/2$ is nonincreasing for $X$ sufficiently
large, by local absolute continuity, Fubini and (5). But testing
at $q_X$ gives the lower bound $Yb(X)$, which tends to positive
infinity. This proves the first assertion of (3). Exchange
coordinates and functions, using $b^{-1}$, to prove the second.

## Application with a speed ratio at one point

Use the [separated slab arc](LIPSCHITZ_CONTACTS.md) and
[the isolated patch assumptions](MOVING_SLABS.md#the-local-assumptions)
with strict fixed tests at the two selected contacts, and the
[small cones and speed bounds](TURN_WITH_JUMPS.md#geometry-in-small-cones).
In an increasing bi-Lipschitz parameter,
$$
        N=P+Q,\qquad P'=aT,\quad Q'=b_0 U_0,\quad
                        0<c\le a,b_0\le C_*.
$$
Here $P,-Q$ are the physical points and $T,U_0,N$ form an
orthonormal frame almost everywhere. Use orthonormal axes at
one interior base with first two axes in the respective small
cones and third axis the base normal. Use the increment $s$ of
the first coordinate of $P$ as parameter. Write
$$
             P-P(0)=(s,f(s),Z(s)),\qquad Q-Q(0)=(-J(s),h(s),L(s)).
$$
Assume only that $\lambda=b_0/a$ has a two-sided Lebesgue value
$\rho$ at this base. As in [the horizontal calculation](VALLEY_FLUX.md#the-two-curves),
$h'=\lambda+O(s^2)$ and $J'=\lambda f'+O(s^2)$ almost everywhere.
Boundedness of $f'$ therefore gives
$$
                h(s)=\rho s+o(|s|),\qquad
                J(s)=\rho f(s)+o(|s|).                         \tag{6}
$$

Suppose along a sequence $r_j\downarrow0$ that $f(r_j s)/r_j$
converges to **a linear function on the positive half-line**,
locally uniformly there. Then the same linear limit holds
locally uniformly on the entire line. In axes aligned with
this limit and its positive quarter turn, the two true support
limits are $x^2/2,t^2/2$ on the whole plane. The same assertion
holds starting from the negative half-line.

To prove this, take any subsequence and extract a further one
with a locally uniform limit of the rescaled curves on the whole
line, by their Lipschitz bounds. In the horizontal plane write
$R(X,Y)=(-Y,X)$. The limiting increments $p(s),z(s)$ of the two
curves satisfy
$$
                   z(s)=\rho R p(s),\qquad q(s)=p(s)+z(s)        \tag{7}
$$
by (6), where $q(s)$ is the limiting rescaled slope of $N$.
Indeed the unscaled normal has last component $1+O(s^2)$.
In the aligned axes $p(s)=(k s,0)$ for $s>0$, for some $k>0$.

Take the [rescaled true supports](GRAPH_SCALES.md#statement)
in the aligned axes. The [uniform depth inequality](TURN_WITH_JUMPS.md#geometry-in-small-cones)
bounds them from above by $K|q|^2$ after subtraction of the
base affine functions and rescaling. They are nonnegative.
Pass to finite locally uniform limits $C,D$ by convexity.
At every selected slope $q(s)$ their subdifferentials are
the singletons $p(s),z(s)$, respectively. In fact at each
finite index the depth inequality centered at the corresponding
selected normal gives an upper bound by the tangent affine
function plus $K|q-q_j(s)|^2$ in the scaled chart, by maximizing
a linear term minus a positive quadratic. All these constants
are uniform for bounded $s$. Pass the bound and the supporting
inequality to the limit. The [area and moment convergence](SLAB_LINE.md#the-projected-areas)
gives (1) for the set of limiting used slopes, which contains
the selected ones and has no isolated points by the rim argument.

On the positive ray (2) follows with $b(x)=\rho x$. Indeed
the values vanish at zero and integration on the ray uses
the displayed singleton gradients. By (3) all the $p(s)$ have
second coordinate nonpositive and all the $z(s)$ have first
coordinate nonpositive. In (7) these coordinates are negative
multiples of one another. Both vanish identically. Returning
to the original axes proves the linearity assertion. Now apply
the [full graph classification](QUADRATIC_LIMIT.md#a-planar-statement),
since (2) holds on the whole line with $b(x)=\rho x$ and the
supporting planes give the two global quadratic lower bounds.
All subsequences have the same limits. Reversing the parameter
and both horizontal axes proves the negative half-line version.

In particular one one-sided derivative of the first projected
curve at this base suffices for two-sided differentiability and
the full two-dimensional support expansions. At a lower contact
in the coordinates of [the valley estimate](VALLEY_FLUX.md),
if either one-sided derivative exists, it must be zero. This
last conclusion uses $f(0)=0$ and $f\ge0$ on both sides.

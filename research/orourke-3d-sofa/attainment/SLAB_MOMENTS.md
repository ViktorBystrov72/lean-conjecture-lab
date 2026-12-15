# A section identity for contact moments

Work in a slope rectangle $R$ with coordinates $(x,t)$ and
non-unit normal $(x,t,1)$. For a finite convex support $u$ let
$M_u$ record the slope and the first material coordinate $X$ of
a sample of projected area. Locally this means taking ordinary
area in $(X,Y)$ and using the almost everywhere unique slope with
$(X,Y)\in\partial u(x,t)$, keeping only slopes inside $R$.
Write $p=u_x$ at points of differentiability.

There is another measure $L_u$ on $(x,t,X)$ obtained as follows.
Take Lebesgue measure in **$(x,Y)$**, choose the almost everywhere
unique pair $(t,X)$ with $(X,Y)\in\partial u(x,t)$ if it exists
inside $R$, and record $(x,t,X)$. The projection of $L_u$ to
$(x,t)$ is $u_{tt}$. On a jump of the vertical derivative along
a slice, use length in the full $Y$ interval. For a segment with
distinct vertical endpoints this gives uniform interpolation of
$X$ as well. No assumption of uniform conditional density for
$M_u$ is involved.

## Identity and proof

Let $b$ be twice continuously differentiable. Derivatives in the
next display are distributions on $R$. Integrals in $X$ denote
projections of weighted measures, and ordinary functions on the
right are densities with respect to $dx\,dt$. Then
$$
 \boxed{\displaystyle
     \int b''(X)\,dM_u
       =\partial_x\int b'(X)\,dL_u-\partial_{tt} b(p).}         \tag{1}
$$
In particular $b(X)=X^2/2$ gives projected area and $b(X)=X^3/6$
gives its first moment. This also determines the section flux
for continuous weights of either sign by taking two primitives.

First suppose $u$ is smooth with positive definite Hessian.
The two Jacobians are $\det D^2u$ and $u_{tt}$, and $X=p$.
The right side is
$$
 b''(p)u_{xx}u_{tt}+b'(p)u_{xtt}
       -b''(p)u_{xt}^2-b'(p)u_{xtt},
$$
as required.

Here are details of the nonsmooth passage. Take a smaller closed
rectangle inside $R$ with the test function supported in its
interior. Regularize on a neighborhood by convolution and add a
positive quadratic tending to zero. These functions converge
uniformly on the rectangle, all relevant subgradients stay
bounded, and their derivatives converge at every differentiability
point of $u$ by the supporting inequalities. For $M_u$ minimize
$u(x,t)-xX-tY$ on the closed rectangle. Almost every $(X,Y)$ has
a unique minimizer by differentiability almost everywhere of the
convex maximum of $xX+tY-u$. Regularized minimizers converge there.
Test functions vanish at boundary minimizers. This gives weak
convergence on compactly supported continuous tests by bounded
convergence.

For $L_u$ minimize $u(x,t)-tY$ on the closed vertical interval.
At each $x$ the minimizer is unique for almost every $Y$ by the
same argument. The minimum is a convex function of $x$ for fixed
$Y$, by joint convexity and projection. At every interior minimizer,
each $X$ with $(X,Y)\in\partial u(x,t)$ supports this convex
function at $x$. Such an $X$ exists by the subdifferential rule
for restriction to a line inside the domain, equivalently by
extension of a supporting linear functional. Differentiability
in $x$ gives uniqueness almost everywhere by Fubini. The minima
are continuous on these compact parameter ranges, and the
uniqueness and derivative tests can be expressed by countable
limits or closed graphs on compact subsets. Regularized minimizers
and first coordinates therefore converge for almost every
$(x,Y)$ with an interior minimizer, by the limiting supporting
inequalities. Boundary terms again vanish. This proves the
required weak convergence and also identifies the projection
of $L_u$ by passing to the limit in $u_{tt}$. These arguments
apply on an exhaustion, proving (1).

## A continuous quantity across the moving labels

Suppose both whole faces are free of fixed tests in a local
[isolated slab patch](MOVING_SLABS.md#the-local-assumptions),
with the local identifications of hull and material at all
slopes in the rectangle. In particular the two area measures
are those of the regular material on the two hull graphs.
Use $u=C,D$ for the supports on the two sides and
$w(x,t)=\sqrt{1+x^2+t^2}$. By
[the first variation](MOVING_SLABS.md#proof-of-the-first-variation),
$$
    \int dM_C=\int dM_D=\mu,\qquad
    \int X\,dM_C+\int X\,dM_D=w_x\mu.                           \tag{2}
$$
These assumptions allow several components of the used set
and several separated parts of one component in the rectangle.

Take any smooth $a_C+a_D=w_x$. In a term for side $u$ write
$a=a_u$, $r=p-a$. Define the locally bounded function, initially
almost everywhere in $x$,
$$
 B(x)=\sum_{u=C,D}\int \chi(t)(X-a(x,t))^2\,dL_{u,x}(t,X),
 \qquad L_u=dx\,L_{u,x},
$$
where $\chi$ is any smooth compactly supported function of $t$.
**This function has a locally Lipschitz representative.** More
precisely its derivative is
$$
 \begin{aligned}
 B'(x)={}&-2\sum_u\int\chi\,a_x(X-a)\,dL_{u,x}\\
 &+\sum_u\int\left[
      \tfrac13\chi''r^3-2\chi'a_t r^2+
            \chi(2a_t^2 r-a_{tt}r^2)\right]dt .                 \tag{3}
 \end{aligned}
$$
To check it, on each smooth support expand
$$
 \partial_x((p-a)^2 u_{tt})
   = 2(p-a)\det D^2 u-2a_x(p-a)u_{tt}
     +\tfrac13\partial_{tt}(r^3)+2\partial_t(a_t r^2)
     +2a_t^2 r-a_{tt} r^2 .
$$
Pass to the weak limit exactly as for (1). The determinant terms
become $2\int(X-a)\,dM_u$ and cancel **after** passing to the
limit by (2). Integration against $\chi$ gives (3). On compact
inner rectangles the subgradients are bounded, including at
unused slopes, and the section measures on the support of $\chi$
have uniformly bounded mass by their construction in $Y$.
The right side of (3) is therefore locally bounded. Integrating
in $x$ proves the assertion.

For instance neither side can create a jump of the sum in (3)
at a vertical line of labels. This statement concerns a moment
of the sections. It does not assert that $\mu$ is absolutely
continuous in $x$, or that the set of feasible slopes is locally
connected.

## Rational checks

Run `python3 -B slab_moments_check.py` here. The script tests (1)
on maxima of rational affine functions. It computes the left side
from the polygons of material subgradients at the vertices. It
computes the right side from the edges and interiors of the slope
cells, integrating the full interval of section samples across
each jump. It includes rectangular faces, oblique edges and a
vertical edge with no jump in the vertical derivative.

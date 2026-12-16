# Growth of the contact curves in a planar limit

Use a [separated accumulating arc](LIPSCHITZ_CONTACTS.md) with the
[isolated slab hypotheses](MOVING_SLABS.md#the-local-assumptions),
strict fixed tests at the selected points and the
[small cones and positive speed bounds](TURN_WITH_JUMPS.md#geometry-in-small-cones)
on an open interval. In particular the two material curves $P,-Q$
satisfy $P+Q=N$, and $P',Q'$ have positive lengths between fixed
bounds almost everywhere. The choice of frame and parameter is the
one in the [displacement estimate](ANISOTROPIC_LIMIT.md#a-uniform-estimate-in-terms-of-the-curves).
No regularity of the ratio of the two speeds is required.

Take bases $v_j$ in a compact inner interval, scales $h_j\downarrow0$
and orthonormal axes $T_j,U_j,N(v_j)$ with the first two in the
respective small cones. Magnify horizontal increments at these bases
by $1/h_j$ and vertical ones by $1/h_j^2$. Use $P$ on the first hull
and $Q$ on the reflected hull. In a subsequential limit the horizontal
curves are graphs
$$
                    (X,f(X)),\qquad (g(Y),Y)
$$
on the whole line, with $f(0)=g(0)=0$. This follows from the uniform
bi-Lipschitz bounds on the increasing longitudinal coordinates. Put
$$
 F(R)=\max_{|s|\le R}\max(|f(s)|,|g(s)|),\qquad
 \alpha=\limsup_{R\to\infty}\frac{\log(1+F(R))}{\log R}.
$$

**Theorem.** Either both graphs lie on the coordinate axes and the
two limiting supports are $x^2/2,t^2/2$, or
$$
            4\alpha^2+19\alpha\ge4.                            \tag{1}
$$
In particular a bounded transverse displacement on the whole line
forces the first case. The same is true for $F(R)=O(R^{1/5})$.
A tilted straight line in an unaligned frame has exponent one.

The [critical exponent and oscillation estimates](SLAB_ENVELOPE.md)
keep the dependence on the displacement amplitude. They give a
lower bound up to a power of the logarithm at the critical exponent
and control the mean square oscillation on expanding intervals.

The proof compares two rates at infinity in the *same* magnification.
The upper estimate uses a cut on one square with losses controlled
by projected area in a second, arbitrarily large square. For the
lower estimate a triangle in the material projection produces
a whole region of samples at bounded slopes.

## The planar supports

Use [the slope normalization](SLAB_LINE.md#statement). Take a further
subsequence with limiting bases and axes and finite locally uniform
limits $C,D$ of the supports. The uniform quadratic depth bound
gives this compactness by bounding each support between zero and
$K|q|^2$ for $q=(x,t)$. The width function tends to
$w=(x^2+t^2)/2$. In the same units the selected points over $X$ on
the first curve have heights $Z(X)$ satisfying
$$
         -K X^2\le Z(X)\le0,\qquad C^*(X,f(X))=-Z(X).            \tag{2}
$$
Indeed their slopes stay bounded on bounded windows and they
attain equality in the supporting inequalities. Pass to limits
using the [diagonal depth bound](TURN_WITH_JUMPS.md#geometry-in-small-cones)
and the bi-Lipschitz parameter. At any specified $X$ every
subsequential value of the height gives the same conjugate value.
Also $C^*\ge0$ by testing $q=0$. The analogous statements hold on
the other side with the coordinates interchanged.

If $F=0$, the displacement estimate with weight exponent one
gives zero errors in the limit on every fixed square. Indeed at
scale $R h_j$ its weighted supremum over factors $1\le T\le L$
tends to zero by local uniform convergence of the curves, and
over $T>L$ it is at most $K/L$ by the speed bounds. Now suppose
$F\ne0$, $\alpha<1$. For every $\alpha<b<1$ and $R\ge1$ we have
$$
 \sup_{[-R,R]^2}\big(|C-x^2/2|+|D-t^2/2|\big)
                         \le K_b R^{1+b}.                       \tag{3}
$$
For the same truncation, at scale $TRh_j$ the upper limit of
the dimensionless displacement is at most
$K F(KTR)/(TR)\le K_b (TR)^{b-1}$, uniformly for $1\le T\le L$.
The squared physical scale term vanishes there. First pass to
the limit in $j$, then let $L\to\infty$ and multiply by $R^2$.
The compactness and the estimates allow the base and frame to
vary with $j$. In applying the weighted bound at a fixed $j$ the
frame stays fixed throughout the supremum.

## A quantity measuring the spread of the areas

In the open domain $\mathcal D_C=\operatorname{int}\operatorname{dom} C^*$
take ordinary area in the $(X,Y)$ plane, marked at almost every
point by its unique slope $\nabla C^*$. Let $L_{C,R}(X)$ be the length
in $Y$ marked in $[-R,R]^2$. On the second side use $\mathcal D_D$
and measure the length $L_{D,R}(Y)$ in the first coordinate. Write
$$
 I(R)=\int L_{C,R}^2\,dX+\int L_{D,R}^2\,dY,\qquad
 m=\limsup_{R\to\infty}\frac{\log(1+I(R))}{\log R}.
$$
The lengths can be defined using Borel differentiability sets.
An empty open domain gives zero. The subgradient bounds on both
sides imply $I(R)=O(R^3)$.

## The cut on two scales

We prove, with $b$ fixed as in (3), $R$ sufficiently large and
$T\ge32R$,
$$
 \begin{aligned}
 I(R)&\le K_b R^{(1+5b)/2},\\
 I(R)&\le K_b\left(\frac{R^{(3+5b)/2}}{T}
                          +R^{3b/2}\sqrt{I(2T)}\right).         \tag{4}
 \end{aligned}
$$
Letters $K_b$ can increase in successive estimates.

Choose the four sides of a rectangle independently, at distances
between $8R$ and $12R$ from the origin, one on each side of each
axis. Retain all true supports outside the open rectangle. On the
vertical sides additionally use $C-(C+D-w)_+,D$ and on the
horizontal sides use $C,D-(C+D-w)_+$. Use both pairs at the corners.
Write $R_C(X,Y)$ for the infimum of the resulting first constants
minus $xX+tY$ and likewise for $R_D$. Then
$$
           \sum_{u=C,D}\int_{\mathcal D_u}(R_u+u^*)\le0 .        \tag{5}
$$
This is the [finite comparison in a planar limit](SLAB_STRIP_LIMIT.md#a-comparison-for-finite-changes)
with the edge assignments of [the rectangle cut](RECTANGLE_CUT.md#which-planes-to-put-on-the-boundary).
In detail, for this **fixed** rectangle impose the same subtractions
with the actual scaled supports and width at index $j$. The old
values on used boundary slopes are retained. The boundary joins
all of them and the free-angle replacement keeps the marked trace
connected. Losses are in a bounded set of scaled coordinates by
testing the slopes at four unit offsets. A loss at a fixed material
coordinate is the positive part of the largest violation at the
inserted planes, since retained tests cause no loss. On compact
subsets of the open domain the old top converges to $-u^*$ by
coercivity. Outside the closed domain every bounded height is
eventually excluded by some true support. The domain boundary is
null, including the case of empty interior. This gives the loss
limit by dominated convergence. Interior heights below the new
infimum pass all surviving tests for large $j$ by the same
coercivity and the [opposite plane check](SLAB_BYPASS.md#volume-comparison).
Fatou's lemma for additions on surviving fibers and local attachment
give (5). This argument does not require convergence of the marks of
individual material points on the edges.

Put $M=K_b R^{1+b}$ sufficiently large to bound the errors in (3)
on the square of radius $16R$ and the excesses charged. In particular
$M=o(R^2)$. On the first side every sample marked in the square
of radius $R$ satisfies
$$
           |X|\le 2R,\qquad |Y|\le 2M/R,\qquad Z=-C^*(X,Y)\le0.
$$
Use offsets of size $R$ in each slope coordinate in the supporting
inequality. At a vertical side the reduced bound has slack at least
$R^2$ at all these samples, by the quadratic term $x^2/2$.
At a horizontal side it has slack at least $7R$ times the distance
in $Y$ to the corresponding end of the sample set at this $X$.
Indeed compare at that side with any sample farther in that direction,
then use the latter sample's supporting slope of ordinate in $[-R,R]$.
The true support gap is convex on rays starting at the sample label,
where it vanishes. Thus it is at least as large beyond the rectangle
as on its boundary. Since $M=o(R^2)$, the available increase is at
least $7R$ times the distance to the nearer end. Integrating over the
fiber of length $L$ gives at least $7RL^2/4$, even for a disconnected
fiber, since the length within distance $d$ of either end is at
most $2d$. The same comparison on the other side bounds the total
positive part in (5) below by $7RI(R)/4$.

A first loss at an edge $x=l$ requires some $|t|\le12R$ with
$$
               0\le C(l,t)-lX-tY+C^*(X,Y)\le M.
$$
The thickness lost is at most $M$. Offsets of $\sqrt M$ in the
first coordinate and $R$ in the second give
$$
             |X-l|\le4\sqrt M,\qquad |Y|\le3M/R .              \tag{6}
$$
Thus the total loss is at most $K M^{5/2}/R$ and division by $R$
gives the first bound of (4).

For the second bound take $|X|\le14R$ and use
$$
                   A(X,t)=\min_x(C(x,t)-xX),\qquad |t|\le T .
$$
All minimizers have $|x|\le2T$. In fact comparison at $x=X$ and
$x=\pm 2T$ gives strict gaps at both endpoints by (3) at $2T$
and $|X|\le14R\le T/2$. Use convexity in $x$. This is why $T/R$
can be arbitrarily large in (4). By convex conjugacy $A$ is
the maximum of $tY-C^*(X,Y)$ at this $X$. Indeed $X$ is a partial
subgradient at an $x$ minimizer, so it is the first coordinate of
a subgradient there. Every maximizing $Y$ gives such a subgradient
with *any* minimizing $x$ by equality in the duality inequality.

The values of $Y$ maximizing for some $|t|\le T$ form an interval,
by the one-dimensional subgradient characterization. Its length
is at most $L_{C,2T}(X)$ for almost every $X$, by the bound on $x$,
Fubini and the null exceptional set of the marks. A loss as in (6)
requires $A(X,t)-tY+C^*(X,Y)\le M$. Test at $T,-T$ and bound the
two differences of $A$ by the endpoint subgradients. Since $T-|t|$
is at least $T/2$, $Y$ must lie within $2M/T$ of that interval.
This is the [section comparison](AVERAGED_CUT.md#cost-along-an-edge)
in unscaled units.

Average $l$ over its interval of length $4R$. The probability of
$|X-l|\le4\sqrt M$ is at most $2\sqrt M/R$. The mean cost at this
edge is consequently at most
$$
 K\frac{M^{3/2}}R
        \int_{|X|\le14R}(M/T+L_{C,2T}(X))\,dX
 \ \le\
 K\frac{M^{3/2}}R\left(\frac{RM}{T}+\sqrt{R I(2T)}\right).
$$
Sum the four estimates and divide by $R$ to get (4).

## Triangles at large radii

Assume $F\ne0$ and $\alpha<1$. We claim
$$
                        m\ge\frac{1+2\alpha}{2-\alpha}.          \tag{7}
$$
Take radii $r\to\infty$ with $A=F(r)=r^{\alpha+o(1)}$, using
monotonicity and $F\ne0$ also when $\alpha=0$. By passage to a
subsequence suppose $|f(s)|=A$ for some $|s|\le r$, allowing
interchange of the two sides. Fix any $\eta>0$, put $l=r^{1+\eta}$
and use the three points of the first curve over $0,s,l$. Since
$F(l)\le l^{\alpha+o(1)}$,
$$
               |s f(l)|=o(l A),\qquad
               |l f(s)-s f(l)|\ge lA/2 .
$$
The projected triangle has area at least $lA/4$ and sides of length
at most $K l$. Its inradius is therefore at least $c A$. Its image
by homothety of ratio $1/2$ about the incenter has area at least
$lA/16$, and every point of the image is at distance at least
$c A/2$ from the exterior. By (2) and convexity, $0\le C^*\le K l^2$
on the entire triangle. Thus on its smaller copy every subgradient
has length at most $K' l^2/A$, by evaluating at offsets in the
subgradient direction. Almost all of this copy is sampled in the
square of that radius. Its first coordinate runs over an interval
of length at most $2l$. Cauchy–Schwarz gives
$$
                     I(K'l^2/A)\ge c' l A^2 .
$$
Taking logarithmic upper limits and then letting $\eta$ decrease
to zero gives (7). This argument does not assume any prescribed
distribution of the slopes that mark the small triangle.

## Comparing the rates

The first bound of (4) gives $m\le (1+5\alpha)/2$ by taking
$b\downarrow\alpha$. In the second choose $T=R^\tau$ for any
fixed $\tau>1$ and take the same limit in $b$. Since $m>0$ by (7),
$$
        m\le\max\left\{\frac{3+5\alpha}2-\tau,\
                             \frac{3\alpha+\tau m}2\right\}.
$$
The number $\tau_0=(3+5\alpha)/2-m$ is at least one. For any
$\tau>\tau_0$ the first entry is strictly below $m$. Use the
second entry and let $\tau\downarrow\tau_0$ to obtain
$$
                 2m^2+(1-5\alpha)m-6\alpha\le0 .                \tag{8}
$$
If (1) fails then $0\le\alpha<1/4$, and the polynomial in (8)
is strictly increasing for $m\ge1/2$. Inserting the lower bound
(7) and multiplying by $(2-\alpha)^2$ gives
$$
       (1-\alpha)(4-19\alpha-4\alpha^2)\le0,
$$
a contradiction. This proves the theorem.

[Lean](SlabGrowth.lean) checks the scalar bounds for localization,
cost, the triangle and the comparison of exponents. The planar
limit, integral estimates and passages to logarithmic rates are
written arguments. Graphs with linear growth, as well as rates
above the cutoff in (1), are still possible under this test.

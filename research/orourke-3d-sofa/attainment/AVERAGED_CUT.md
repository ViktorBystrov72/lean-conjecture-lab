# Averaging the edges of the rectangle

This gives a second proof of the [linear bound](ANISOTROPIC_LIMIT.md)
and an improvement. At a scale where the errors from the split
quadratics are $O(\epsilon)$ with comparable control on larger
fixed scales, the errors from the supports of the **actual contact
curves** are $o(\epsilon)$. A power bound holds with quantitative
control on those scales. The estimates apply to both signs of
the error in the width. No first moment or classification of the
possible atoms of a second limit is needed in this argument.

## A two-scale estimate

Use the setting and units of the [rectangle calculation](RECTANGLE_CUT.md),
with first support $C(x,t)$ and horizontal material coordinates
$(X,Y)$. On the second side use reflected material and interchange
the two coordinates. The physical factors are $r^2$ for area
and $r^4$ for volume. We require the same localization of faces
and of the changes, either there or as in
[the scale argument](GRAPH_SCALES.md#localizing-finite-changes).

Write $E(s)$ for $s^2$ plus the maximum absolute error of either
normalized support from its split quadratic on the unit square
$[-1,1]^2$ at scale $s$, in the **same frame at the same base**.
Use
$$
             e=16 E(4r),\qquad e_R=E(16Rr),\qquad R\ge4 .
$$
Take $e,e_R$ sufficiently small with $R^2e_R$ sufficiently small
as well. Assume the rectangular comparison is available also at
scale $8Rr$, with the same free boxes. On $[-4,4]^2$ at scale
$r$ the two support errors are at most $e$, and the width error
from $(x^2+t^2)/2$ is at most $K e$ by Taylor's inequality.
Here and below $K$ denotes uniform constants, which can increase.

Let $L(X)$ be the length of the set of $Y$ sampled by the
regular upper graph with label in $[-1/4,1/4]^2$, as in the
rectangle calculation. Then on each side
$$
       \int L(X)^2\,dX\le
                    K e^{3/2}\big(e/R+R^{3/2} e_R^{5/4}\big).     \tag{1}
$$
The first term uses tests a distance of order $R$ away. The
second depends on the spread of the samples under those tests.

### Intervals on a material section

For $|X|\le3$ and $|t|\le R$ put
$$
         A(X,t)=\min_x(C(x,t)-xX).
$$
There is an interior minimizing $x$ with $|x|\le4$, and all
minimizers are in that interval. In fact the split error on the
needed box is at most $(16R)^2e_R$. Comparing at $x=X,X\pm1$
and using convexity proves the claim for small $R^2e_R$.
On $|t|\le2$ the same comparison gives $|x-X|\le K\sqrt e$
by the quadratic difference.

At fixed $X$, $A$ is the maximum of $z+tY$ over the section
of the scaled convex hull. Indeed $X$ is a subgradient of the
restriction of $C$ in $x$ at a minimizer. It is the first coordinate
of a point in the exposed face, since the left and right derivatives
are the extreme first coordinates of that convex face. This gives
equality in the upper bound $z+tY\le A(X,t)$. Conversely each
maximizer in the section belongs to that face. Thus $A(X,\cdot)$
is convex and all its subgradients in the open interval are
maximizing $Y$ coordinates. The same description of maximizers
applies at the two ends by the maximum formula on the full line.

Write $I_R(X)$ for the interval of all those $Y$ as $t$ ranges
over $[-R,R]$, and $l_R(X)$ for its length. This union is an
interval by convexity, including the whole range at ties.
These lengths are measurable by compactness of the graph of
the maximizing relation on the indicated parameter range.
Except for a null set of $(X,Y)$, the associated old top graph
points are regular and have a unique slope. To see this, the rim
of the convex projection is null and the concave height is
differentiable almost everywhere in the interior. By localization
the whole faces are free material. Their labels in the units
of $8Rr$ belong to $[-1/4,1/4]^2$. The [squared section bound](RECTANGLE_CUT.md)
therefore gives
$$
                  \int_{-3}^3 l_R(X)^2\,dX\le K R^3 e_R^{5/2}.  \tag{2}
$$
The cubic factor comes from one integration coordinate and two
powers of the length. Cauchy–Schwarz gives
$$
                   \int_{-3}^3 l_R(X)\,dX\le K R^{3/2} e_R^{5/4}. \tag{3}
$$

### Cost along an edge

Choose each vertical edge $x=b$ independently with $1\le |b|\le2$,
one on each side. Choose the two horizontal edges in the same
way. Use the rectangle replacement, charging any excess to the
first support on the vertical edges and to the second on the
horizontal edges. To estimate the first loss take the full
interval $|t|\le2$ on each vertical line. A lost material point
satisfies
$$
          0\le C(b,t)-z-bX-tY\le K e .
$$
Testing the true support at $b\pm\sqrt e$ gives
$|X-b|\le K\sqrt e$, so $|X|\le3$. The heights lost on each
fiber have total length at most $K e$ by comparison with its
old top.

We also have $A(X,t)-z-tY\le K e$. Compare $z\pm RY$ with
$A(X,\pm R)$. As every intervening derivative of $A(X,\cdot)$
lies in $I_R(X)$ and $R-|t|\ge R/2$, this yields
$$
               \operatorname{dist}(Y,I_R(X))\le K e/R .
$$
Consequently the first loss at that edge divided by $r^4$ is
bounded by
$$
        K e\int_{|X-b|\le K\sqrt e}\big(e/R+l_R(X)\big)\,dX .
$$
Averaging $b$ over its unit interval and using (3) gives the
right side of (1), up to a constant. Choose suitable edges for
both faces. The loss estimates require no compatibility between
these four choices, since they cover the entire length of each
possible edge.

For the gain, every sample of the inner square has
$|X|\le1/3$ and $|Y|\le K e$. The two vertical sides have
a fixed positive gap there by comparison of the quadratics.
The horizontal sides still have the gaps of at least $3/4$
times the respective distances to the two ends of the sampled
section, because their absolute ordinates are at least one.
The [same additions](RECTANGLE_CUT.md#what-a-section-of-surviving-samples-gains)
therefore give at least $3\int L^2/16$ in the scaled units.
This proves (1).

## Recovering the actual curves

Take the [small cones and positive speeds](TURN_WITH_JUMPS.md#geometry-in-small-cones)
and a compact inner interval of bases, with strict fixed tests
as there. Write $C_0,D_0$ for the supports of the selected curves
alone over a fixed larger interval, in the same coordinates.
Take a fixed sufficiently small $a>0$ depending on the cone and
speed bounds. Then on $[-a,a]^2$
$$
  0\le C-C_0,\ D-D_0\le
         K\big[e^2\big(e/R+R^{3/2} e_R^{5/4}\big)\big]^{1/3}.     \tag{4}
$$
Here all supports are in the original $r$ units.

Indeed every $X$ with $|X|\le 3a$ on the first side has a
selected contact over it with associated label $(x_0,t_0)$
in the inner square of (1). Use the increasing first coordinate
of $P$, with speed bounded below, and the Lipschitz slope chart
at the base. Choose $a$ small enough that $|x_0|,|t_0|<1/8$.
Write $(X,Y_0,z_0)$ for this contact. For $|t|\le a$, all
minimizers defining $A(X,t)$ and those along the interval to
$t_0$ are within $K\sqrt e$ of $X$, hence have labels in the
inner square, for sufficiently small $e$. The entire interval
of second coordinates is counted in $L(X)$ for almost every
such $X$, by the same regularity argument as for (2). Thus
$$
          0\le A(X,t)-z_0-tY_0\le K L(X)                       \tag{5}
$$
by integrating from $t_0$, where there is equality.

Fix $(x,t)$ in the small square with gap $g=C(x,t)-C_0(x,t)>0$.
A support point for $C$ has $|X_*-x|\le K\sqrt e$ by the
offset tests. On $|X-X_*|\le\sqrt e$ the function
$A(X,t)+xX$ is $K\sqrt e$-Lipschitz because its defining
minimizers lie within $K\sqrt e$ of $x$. At $X_*$ it equals
$C(x,t)$. Also $g\le K e$, by using the selected point with
$X=x$ and the split bounds on the inner square. More explicitly,
$|Y_0|\le K e$ by testing at unit offsets in $t$ and
$A(x,t_0)=-x^2/2+O(e)$ by minimizing the split bounds.
It follows that on an interval centered at $X_*$ of length
at least $c g/\sqrt e$, still inside $|X|\le3a$, we have
$$
    A(X,t)+xX\ge C_0(x,t)+g/2\ge z_0+tY_0+xX+g/2 .
$$
By (5), $\int L^2\ge c' g^3/\sqrt e$. Substitution in (1)
proves (4). The other coordinate and curve give the second
estimate.

## Consequences

* If $E(Tr)=O_T(\epsilon)$ as $\epsilon\to0$ on every larger
  fixed scale $T\ge1$, (1) gives $\int L^2=o(\epsilon^{5/2})$
  and (4) gives $C-C_0,D-D_0=o(\epsilon)$ on each compact
  set. First keep $R$ fixed and take the upper limit after
  division by the indicated power, then let $R\to\infty$.
  For a larger square enlarge $r$ by a fixed factor before
  doing this.
* If $E(Tr)\le K T^\alpha\epsilon$ on the required range
  with $\alpha>0$, take $R=\epsilon^{-1/(10+5\alpha)}$.
  Then $R^2 e_R\to0$, and on the fixed inner square
  $$
       \int L^2=O(\epsilon^{5/2+1/(10+5\alpha)}),\qquad
       C-C_0,\ D-D_0=O(\epsilon^{1+1/(30+15\alpha)}).
  $$
  This requires the bounds and free localization through
  $16Rr$. If a fixed upper scale is used, one can take
  $\alpha\ge2$ and $\epsilon\ge r^2$, so $Rr\to0$.
* In the proof of [the uniform displacement bound](ANISOTROPIC_LIMIT.md#a-uniform-estimate-in-terms-of-the-curves),
  apply the first consequence at the selected scales (8).
  The selected curves give the split quadratics up to
  $o(\epsilon)$ for their **own** supports. For the upper
  bound, a maximizing parameter in the curves lies in a fixed
  rescaled window by the quadratic diagonal separation
  [proved here](TURN_WITH_JUMPS.md#geometry-in-small-cones)
  and the Lipschitz bound on the contact. At each such selected
  point the already computed contact value and horizontal
  coordinates give a pairing at most $x^2/2+o(\epsilon)$ or
  $t^2/2+o(\epsilon)$ by completing the square. The lower
  bounds follow at matching abscissa or ordinate. This gives
  the same contradiction without the narrow magnification.

Even the improved error estimate does not decide the sign of the
width where the width of the selected curves is close to one.
In particular it does not supply the required continuous motion.

[Lean](AverageEdge.lean) checks the scalar estimates on a
section, the window of integration in the proof of (4), and
the algebra of the powers. It does not formalize the full
volume comparison.

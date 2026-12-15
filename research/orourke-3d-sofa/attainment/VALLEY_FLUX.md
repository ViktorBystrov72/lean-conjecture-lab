# Horizontal sections at a lower contact

Use the [accumulating slab arc](LIPSCHITZ_CONTACTS.md) with the
[isolated slab assumptions](MOVING_SLABS.md#the-local-assumptions),
strict fixed tests at both selected contacts, the
[small cones and positive speed bounds](TURN_WITH_JUMPS.md#geometry-in-small-cones)
and a Lipschitz speed ratio as in the
[lower parabola test](PARABOLA_CONTACTS.md). Thus
$$
 N=P+Q,\qquad P'=aT,\quad Q'=bU,\qquad
             0<c_*\le a,b\le C_*,\qquad b/a\ \text{Lipschitz}.
$$
The physical contacts are $P,-Q$. Work on a short open subinterval.

Choose an interior base with orthonormal axes $T_*,U_*,N_*$,
where $N_*$ is the normal at the base and the first two axes are in
the respective small cones. In these coordinates use the first
coordinate of $P$ relative to the base as increasing parameter $X$.
Write the increments from the base as
$$
       P-P(0)=(X,f(X),Z(X)),\qquad Q-Q(0)=(-J(X),h(X),Z_Q(X)).
$$
The following local conditions suffice, with $A$ sufficiently large
in terms of the speed and cone bounds and the Lipschitz constant
of the ratio in this parameter,
$$
          f(X)\ge A X^2,\qquad
          \limsup_{X\to0} f(X)/X^2=+\infty .                    \tag{1}
$$
Such a base exists on every open subinterval, in the order of the
[lower parabola test](PARABOLA_CONTACTS.md). Indeed, take the line
of that test, with the quadratic term added back to its slope at
the contact. Lift that direction from the fixed projection to
$N_*^\perp$ and normalize to obtain $T_*$. The lifting identity
(12) there still holds at a nondifferentiability point. Its proof
uses just the direction of the line and the quadratic depth
estimate. The slope of the line with the quadratic term added back
is bounded by the Lipschitz constant of the projected graph. Thus
the axes remain in small cones and both assertions of (1) follow
by increasing the original parabola coefficient.

**Conclusion.** Arbitrarily close to $N_*$, a set of positive
paired area must have first projected faces of **strictly positive
slope** in the $(X,Y)$ plane. Their label tangents have strictly
negative slope in the corresponding slope chart $(x,t)$. These
faces occur on the side of the arc with $t$ larger at fixed $x$.
There is a quantitative lower bound (11) below. In particular
one cannot cover the area on this side near the base by countably
many nondecreasing graphs in this chart, even allowing additional
vertical lines. We do not assume that the approaching continua
are graphs.

## The two curves

Use slopes $(x,t)$ for normals proportional to $(x,t,1)$, and let
$(x_d(X),t_d(X))$ be the slope of $N(X)$. After restricting the
interval, each of $X,h,x_d,t_d$ increases bi-Lipschitzly by the
small cones. With $\lambda=b/a$ and $\rho=\lambda(0)$ we have
$$
 \begin{aligned}
    h'&=\lambda+O(X^2), & J'&=\lambda f'+O(X^2),\\
    (x_d,t_d)&=(X-J,h+f)+O(|X|^3),&
    Z'&=-x_d-t_df'.
 \end{aligned}                                                  \tag{2}
$$
The derivative of the slope error is $O(X^2)$ almost everywhere.
For the first line, both last velocity components are $O(|X|)$ by
perpendicularity to $N(X)$. Taking the dot product gives
$J'=h'f'+O(X^2)$ and the ratio of squared lengths then gives
$h'^2=\lambda^2+O(X^2)$. For the second line the horizontal pair
is the projection of the unit vector $N$ before division by its
last component $1+O(X^2)$, whose derivative is $O(|X|)$.
In particular $J=\rho f+O(X^2)\ge k X^2$ by (1). Here and below
$k>0$ and $K<\infty$ can change between estimates.

For small $c>0$ let $I_c$ be the open component of $\{f<c\}$
containing zero, and $R(c)=|I_c|$. Then
$$
       k c\le R(c)\le K\sqrt c,\qquad
       J(X)=\rho f(X)+O(c^{3/2}) \quad (X\in I_c).             \tag{3}
$$
The length bounds follow from Lipschitz continuity and (1).
For the error integrate (2) by parts from zero to $X$, using
$0\le f\le c$ all along that interval. The error is
$O(|X|c+|X|^3)$.

## Material between the curve and its horizontal chord

For the first hull use origin $P(0)$ and denote the upper graph
by $H(X,Y)$. At $Y=f(X)$ it has value $Z(X)$ by support. Consider
$$
           D_c=\{(X,Y): X\in I_c,\quad f(X)<Y<c\}.
$$
The segment joining the two points of $P$ at the ends of $I_c$
projects onto the full chord $Y=c$ over the closed interval.
Hence $D_c$ lies in the interior of the projection. Above it
$$
                      -K R(c)^2\le H\le0                       \tag{4}
$$
by interpolation from the chord and the curve, (2), and support
at zero. At a point of the graph over $D_c$, a supporting unit
normal $n$ has $n_3>0$. Indeed the projection point is interior,
and the hull has interior and positive vertical thickness there.
The support at the curve and the reverse test using this $n$ give
$$
       t_d(X)\le (Z(X)-H(X,Y))/(Y-f(X))\le n_2/n_3.
$$
All these normals tend uniformly to $N_*$ as $c$ decreases to zero.
A limit supports at $P(0)$ and has second and third components
nonnegative. Its first component vanishes by testing on both
sides of zero with $f\ge0$ and $Z=O(X^2)$. A strictly positive
second component would imply $f=O(X^2)$, contradicting (1).

By [quadratic depth](TURN_WITH_JUMPS.md#geometry-in-small-cones)
both faces at the base are singletons. In a small slope patch
both entire faces are therefore free of fixed tests and are
actual material, by compactness and
[local attachment](GRAPH_SCALES.md#localizing-finite-changes).
Use the [paired area law](MOVING_SLABS.md#support-coordinates-and-the-paired-area-measures)
there. With origin $Q(0)$ on the reflected second hull, write
$(U,V)$ for its planar samples. Disintegrate projected areas over
the common slope measure $\mu$, with conditional expectations
$\mathbb E_C,\mathbb E_D$. Subtracting the two respective base
points does not change the sum of horizontal coordinates. Thus
$$
       \mathbb E_C X+\mathbb E_D U=x/\sqrt{1+x^2+t^2}.           \tag{5}
$$
The projected areas include every regular graph point in this
patch up to area zero.

If a face meets $D_c$ at $(X,Y)$, put $z=t_d^{-1}(t)$.
In fact $X<z$. Equality in the preceding comparison with $t_d$
would put this point in the singleton face at $N(X)$.
Monotonicity of the first support at the two slopes of height
$t$ gives $(X-z)(x-x_d(z))\ge0$. We have $x<x_d(z)$ since the
diagonal face is a singleton. Monotonicity of the second support
at the same slopes now gives for **every** second sample
$$
                        -U\ge J(z)\ge k t^2.
$$
Consequently
$$
                  \mathbb E_C(X-x)\ge\tfrac12\mathbb E_D(-U) .   \tag{6}
$$
Indeed for $x\le0$ the correction in (5) has favorable sign.
For $x>0$ one has $0<x<x_d(z)\le Kt$, so the error is $O(t^3)$.
All comparisons apply for small enough $c$.

## Horizontal flux

Set $L=H+X^2/2$. Almost everywhere on $D_c$ its first derivative
is $X-x$ with $(x,t)$ the graph slope. Define
$$
 \begin{aligned}
      I(c)&=\int_{D_c}(X-x)\,dX\,dY,\\
      F(c)&=\int_{I_c}(c-f)\,dX,\qquad
      G(c)=\tfrac12\int_{I_c}(c-f)^2\,dX.
 \end{aligned}
$$
Then
$$
              I(c)=\rho(cF(c)-3G(c))+O(c^{3/2}F(c)).           \tag{7}
$$
Indeed at almost every height take the open intervals of the
horizontal section. Each end has $Y=f(X)$ and there the value
of $L$ is $L_d=Z+X^2/2$. The endpoint limits agree by closedness
of the hull and concavity on the segment. The derivatives on the
open section are bounded by localization. Thus replacing $L$
by $L_d(X)$ does not change the integral of the first derivative,
by the fundamental theorem on each interval. This also handles
countably many intervals by absolute integrability. Using (2),
$$
 \begin{aligned}
 I(c)&=\int_{I_c}(c-f)L_d'\,dX\\
 &=\int_{I_c}\big((c-f)J-\tfrac12(c-f)^2 t_d'\big)\,dX
                                  +O(c^{3/2}F(c)).
 \end{aligned}
$$
Here $-(c-f)f'$ is the derivative of $(c-f)^2/2$.
Use (3) and $t_d'=\rho+f'+O(|X|)$, noting that the term in
$(c-f)^2 f'$ integrates to zero. This gives (7).

## The loss on segments crossing a section

At almost every measured label the first face is a nondegenerate
segment by [the structure of the measure](MOVING_SLABS.md#consequences-for-the-normal-set).
Use two independent first samples $(X,Y),(X',Y')$ at that label.
Let $p_c$ be the conditional probability of $D_c$. Put
$$
 E(c)=\int \mathbb E_{C,C}\big[
   \mathbf1_{D_c}(X,Y)\mathbf1_{\{Y'\ge c\}}(X'-X)_+\big]\,d\mu .
$$
For all small $c$ integrate in the same fixed local patch.
These are measurable integrals. For instance $X\in I_c$ is
tested by the maximum of $f$ between $0$ and $X$.

On a first segment meeting $D_c$, every point of its relative
interior is strictly above the graph $Y=f(X)$. All the segments
in question are near the base by compactness. A point of the
graph in the relative interior would be the projection of
$P(X)$ on this segment of the upper hull, impossible since
$P(X)$ is exposed by $N(X)$. Thus a second first sample outside
$D_c$ must have $Y'\ge c$, up to null sets. Indeed the part of
the segment strictly below $c$ is connected and cannot leave
$I_c$ with $Y>f(X)$. The curve $Y=f(X)$ itself has zero area.
Subtracting the conditional mean before integration, and using
antisymmetry on pairs inside $D_c$, now gives
$$
         I(c)+E(c)\ \ge\ \tfrac12\int p_c\,\mathbb E_D(-U)\,d\mu . \tag{8}
$$
In detail the difference between $p_c\mathbb E_C(X-x)$ and
$\mathbb E_C[\mathbf1_{D_c}(X-x)]$ is the expectation of
$X'-X$ on the event that just the first sample lies inside,
in this order. Use (6). A strictly positive contribution to
$E(c)$ requires both coordinates to increase strictly along the
segment. No uniform conditional density has been used.

## A lower bound from the reflected area

There is a constant $k>0$ such that, at every sufficiently small
level,
$$
             I(c)+E(c)\ge k c^3\,\frac{R(c/2)^2}{R(c)^2}.        \tag{9}
$$
To see this, take
$$
        B_c=I_{c/2}\times[2c/3,5c/6]\ \subset D_c .
$$
Every point of $B_c$ has a disk of radius $k_0 c$ about it in
$D_c$, by Lipschitz continuity of $f$ and the vertical margins.
Thus any slope there has norm at most $K R(c)^2/c$ by (4)
and the supporting inequalities. For the same labels, every
second sample has $|V|\le K'R(c)^2/c$. Indeed the quadratic
depth estimate at $Q(0)$ bounds the square of its distance from
that point by a constant times the slope norm times the distance,
by support at the new slope.

Weight the reflected projected area at each label by the
conditional first probability of $B_c$. This weight lies between
zero and $p_c$. The resulting measure has mass
$M=cR(c/2)/6$, is dominated by ordinary area in $(U,V)$ and is
confined to $-U\ge0$, $|V|\le K'R(c)^2/c$. Hence at least half
its mass has $-U\ge Mc/(4K'R(c)^2)$, by the area of a rectangle.
Inequality (8) proves (9).

## Integration over the levels

The intervals are nested. The increasing function $G$ satisfies
$G'\ge F$ almost everywhere, by keeping the old interval when
increasing $c$. No continuity of the ends of $I_c$ is needed.
Combining (7) and (9) gives, for some $K,k>0$,
$$
    c(1+K\sqrt c)G'-3G\ \ge\
       k c^3\,\frac{R(c/2)^2}{R(c)^2}-E(c)/\rho                 \tag{10}
$$
almost everywhere. Multiply by $(1+K\sqrt c)^5/c^4$. The left
side becomes the ordinary derivative almost everywhere of
$G(c)(1+K\sqrt c)^6/c^3$. Its integral from $r$ to a fixed small
$c_0$ is at most the increment of this product, which is bounded
above independently of $r$. Indeed on each such compact interval
the singular derivative of $G$ is nonnegative and the multiplier
of $G$ is positive and smooth. Equivalently one can integrate
the positive forward differences of $G$ against this multiplier
and use Fatou's lemma, choosing continuity endpoints first.

Finally, with $s=\log(c_0/r)$,
$$
 \int_r^{c_0}\log\frac{R(c)}{R(c/2)}\,\frac{dc}{c}
  =\int_{c_0/2}^{c_0}\log R(c)\,\frac{dc}{c}
   -\int_{r/2}^r\log R(c)\,\frac{dc}{c}
  \le s\log 2+O(1)
$$
by $R(c)\ge k c$. Jensen's inequality for $\exp(-2u)$ gives
a lower bound $1/4-o(1)$ for the average of the squared ratio
in (10) with respect to $dc/c$. We have proved
$$
       \boxed{\displaystyle
       \liminf_{r\downarrow0}\frac1{\log(c_0/r)}
                  \int_r^{c_0} \frac{E(c)}{c^4}\,dc>0 .}        \tag{11}
$$
In particular the loss cannot even be $o(c^3)$ throughout a
neighborhood of zero. Its contributing labels approach the
base from the asserted side, by the comparison preceding (6).
A segment with positive slope has perpendicular label tangent
of negative slope. The paired area is absolutely continuous
with respect to length on countably many Lipschitz graphs,
and the two tangent disks at almost every label force all
limiting secants there to have this perpendicular direction.
A nondecreasing graph or vertical line therefore contains only
isolated points of its intersection with these good labels
of negative tangent slope. This proves the conclusion.

The calculation does not exclude the positive-slope segments
in general. It also uses the speed, cone and freeness hypotheses.
[Lean](ValleyFlux.lean) checks auxiliary scalar steps. The
disintegration and integration arguments are written proofs.

## Independent checks

Run `python3 -B valley_flux_check.py` here. For piecewise affine
first curves, constant speed ratio and the quadratic model of
the chart, the program integrates the differences of boundary
values on horizontal sections. It compares the answer with (7),
where the model has zero error. The examples include disconnected
horizontal slices and changes of the component at a peak.
It also integrates the two-sample loss directly for increasing,
decreasing and vertical segments with affine densities. These
checks test the identities, without asserting that the example
curves arise on a maximizing body.

# Contact area up to a free endpoint

Use the hypotheses of the [endpoint estimate](ENDPOINT_CUT.md),
including its angular condition (1). We keep the chart centered at
the endpoint. The horizontal coordinate of $Q(s)$ is
$\chi(s)=s/w_0(s)$. A good label means one satisfying the
[paired area conclusions](MOVING_SLABS.md) with full faces in
strict neighborhoods of $P,-Q(0)$. The coordinates of the two
conditional means, taken on $H,-H$, will be denoted by
$(A,B,z)$ and $(A',B',z')$ here. They are points of the
respective convex hulls. In particular at a good label
$$
 \begin{aligned}
     A+A'&=s/w(s,t),& B+B'&=t/w(s,t),\\
     z+sA+tB&=C(s,t),& z'+sA'+tB'&=D(s,t),& C+D&=w .
 \end{aligned}                                                    \tag{1}
$$
By the [endpoint theorem](CONE_ENDPOINT.md) the faces at zero
are singletons. All faces in a sufficiently small neighborhood
are in the strict neighborhoods by compactness. Thus almost every
label in the common area measure $\mu$ in that patch is good.

**Theorem.** Fix $d>0$ sufficiently small. There are $c,C>0$
such that for every sufficiently small $h>0$
$$
    c h^2\le \mu\{-d\le s\le0,\ 0<t<h\}\le C h^2.               \tag{2}
$$
More precisely, for fixed $\alpha>0$ sufficiently small and
$K$ sufficiently large there is projected area at least $c_1 h^2$
of regular upper samples $(X,Y)$ with
$$
 \begin{split}
        -Kh\le s\le0,\qquad \alpha h\le t<h,\qquad
        \alpha h\le X,Y\le Kh,\qquad A\ge\alpha h/4 .
 \end{split}                                                     \tag{3}
$$
The area is necessarily concentrated near the end. Any fixed
subinterval away from it has [area of order at most
$h^3$](STRAIGHT_VERTEX.md).

## Estimates on a whole face

The following bounds hold for $-3d\le s\le0$, $0<t$ small.
All constants can be kept fixed as $d$ decreases. On a good label
the two second coordinates on both faces are nonnegative by
comparison with $(s,0)$. Thus $0\le B,B'\le t$. On the upper
face we have for some $K_0$ independent of small $d$
$$
           X+K_0tY\ge0,\qquad |s|X\le tY .                      \tag{4}
$$
Use the horizontal support at $-a/2$, then $z\le0$, as in the
[sector proof](CONE_ENDPOINT.md#a-sector-of-the-vertex-surface).
Consequently
$$
   -K_0t^2\le A,\qquad A'\le \chi(s)+O(t^2).
$$
If $A'\le\chi(s)$ then on the portion of the horizontal arc
containing $A'$ we can test against the normal of that abscissa.
Indeed by compactness $A'$ is near zero. With
$F_0(X)=\sqrt{1-X^2}$ this gives
$$
 z'+sA'\le F_0(A')+sA'\le w_0(s)-\tfrac12(A'-\chi(s))^2 .
$$
Since $D\ge w_0$, we obtain
$$
     \tfrac12(\chi(s)-A')_+^2\le tB',\qquad
                 A\le 2t,\quad |A'-\chi(s)|\le 2t               \tag{5}
$$
for small $t$. Applying the
[affine density bound](FIXED_VERTEX.md#a-pointwise-version-on-full-faces)
to $Y$ and $X+K_0tY$ gives, on the entire upper face,
$$
               Y\le 3t,\qquad -3K_0t^2\le X\le 7t .             \tag{6}
$$
Each regular projected point is counted once. This proves the
upper bound of (2), even on $[-3d,0]$. From (4) the part with
$|s|\ge u$ at $0<t\le h$ has area at most $C h^3/u$
for $0<u\le 3d$.

## Area strictly below a good label

The main claim is that at **every** good label $-d\le s\le0$
of sufficiently small positive tilt $t$, the area in
$[-3d,0]\times(0,t)$ is at least $c_2 t^2$. In particular a
possible atom in the tilt variable cannot be counted to get
this bound.

Suppose otherwise along a sequence of such labels $(s,t)$ with
$t\to0$. Omit sequence indices. We thus have
$$
             \mu([-3d,0]\times(0,t))=o(t^2).                    \tag{7}
$$
First we show that
$$
        A=o(t),\qquad D(s,t)=w_0(s)+o(t^2).                     \tag{8}
$$

### A section at negative abscissa

Use the reflected section function
$$
             F(X,u)=\max\{z+uY:(X,Y,z)\in-H\}.
$$
On $[\chi(-2d),0]$ we have $F(X,0)=F_0(X)$ and
$F(X,u)\ge F_0(X)$. The maximizing point at zero tilt is
unique, with $Y=0$. In the interior of the arc this is the
[opposite face property](STRAIGHT_VERTEX.md#a-section-of-the-reflected-hull),
and at the end it is the [endpoint theorem](CONE_ENDPOINT.md).
Consequently the maximizing points approach these selected points
uniformly for $0\le u\le t$.

For every fixed $\beta>0$, the total length of any set of
$X\in[\chi(-2d),-\beta t]$ with
$$
                 F(X,t)-F_0(X)\ge \beta t^2                    \tag{9}
$$
is $o(t)$. In fact for every such $X$ and $0<Y<\beta t/2$
the minimizer of $F(X,u)-uY$ on $[0,t]$ is interior.
Its right derivative at zero is $-Y$ and its value at $t$
is larger than its value at zero. The point with this $Y$
is on the maximizing section there, by the two one-sided
derivatives and convexity of the exposed interval. A
supergradient $-s'$ of the concave function $F(\cdot,u)$
at $X$ gives a supporting plane of slope $(s',u)$.

We check localization as $X$ tends to zero. When a subsequential
limit of $X$ is strictly negative, the secants of $F$ to either
side show that $s'$ tends to the inverse of $\chi$ at the limit.
When $X\to0$, the secants to fixed negative abscissas show
$\liminf s'\ge0$ on letting those abscissas increase to zero.
The secant to zero gives
$$
       s'\le \frac{F(X,u)-F(0,u)}{|X|}
           \le \frac{1-F_0(X)+o(t)}{|X|}=o(1).
$$
Here $F(X,u)-F_0(X)=o(t)$ uniformly by the convergence of
maximizing points, $F(0,u)\ge1$, and $|X|\ge\beta t$.
All these section points are in the strict neighborhood.
Almost every projection is therefore a regular sample.
At those samples $s'\le0$ by the angular condition, and
$s'\ge-3d$ for small $t$. Integrating in $X,Y$ and using
(7) proves the length assertion.

### The location of the mean

We have $F(A',t)=D(s,t)-sA'$ at the mean. Put
$L(X)=w_0(s)-sX$, the tangent line to $F_0$ at $\chi(s)$.
If $\chi(s)-A'\ge \beta_0 t$ on a subsequence for some
$\beta_0>0$, then
$$
             F(A',t)\ge L(A')\ge F_0(A')+\beta_0^2t^2/2.
$$
This implies (9) on an interval of length comparable to $t$,
a contradiction. Indeed interpolate with a point a small
fixed multiple of $t$ to the left, using $F\ge F_0$ there.
The interpolation error for $F_0$ is bounded by a fixed
constant times the square of this distance, and we use the
half-interval closer to $A'$. All points are away from zero
by at least $\beta_0 t$ and lie to the right of $\chi(-2d)$
by (5). Thus $A'=\chi(s)+o(t)$ and (1) gives $A=o(t)$.

If $D(s,t)-w_0(s)\ge\beta_1t^2$ for a fixed $\beta_1>0$,
we have $F(A',t)\ge L(A')+\beta_1t^2$. Interpolate this time
with $X_0=\chi(s)-\lambda t$ for a sufficiently small fixed
$\lambda>0$, using $F(X_0,t)\ge F_0(X_0)\ge L(X_0)-K_1\lambda^2 t^2$.
Throughout the middle third of this interval, $F$ exceeds $L$
by at least $\beta_1t^2/4$. The abscissas are at most
$-\lambda t/4$ for small $t$, even if $A'$ is positive.
Here the section at $A'$ exists by the mean itself, and
concavity holds across the entire interval. Again we contradict
the length assertion. This proves (8).

### The upper graph cannot have the required height

By (1) and (8), for sufficiently small fixed $d$,
$C(s,t)\ge 2t^2/5$ eventually. Fix $d$ with $dK_0<1/40$.
Since $z\le0$ and $sA\le d K_0 t^2$, necessarily
$B\ge t/3$.

Use the [upper sector](ENDPOINT_CUT.md#an-upper-bound-on-the-material-height).
We may take a fixed $\kappa>0$ so small that the upper graph
$z=-f(X,Y)$ over
$$
   \kappa t\le X\le2\kappa t,\qquad t/8\le Y\le t
$$
has almost all slopes in $[-3d,0]\times(0,\infty)$.
Indeed $X/Y$ ranges in $[\kappa,16\kappa]$ and the same
sector proof works with any fixed compact interval of strictly
positive ratios with sufficiently small upper bound. The
depth $f$ is locally convex and its partial derivative $f_Y$
is the tilt of the sample.
By (7), off projected area $o(t^2)$ in this rectangle we have
$f_Y\ge t$, and $f_Y\ge0$ almost everywhere. Fubini gives
an $X_0\in[\kappa t,2\kappa t]$ on whose vertical line the
exceptional length is $o(t)$. Integrating from $t/8$ to $B$
and using $f\ge0$ yields
$$
                      f(X_0,B)\ge t(B-t/8)-o(t^2).
$$
At this graph point there is a supporting plane with first
slope nonpositive, by taking limits of regular normals.
Since $A=o(t)$, the upper mean has $z\le-f(X_0,B)$.
Consequently $C(s,t)\le dK_0t^2+t^2/8+o(t^2)$, a contradiction.
This proves the main claim.

## Every small scale

Good labels in $[-d,0]$ have positive tilts arbitrarily close
to zero, by the same sector of regular points. Given $h>0$
small take the infimum $T$ of the tilts at least $h$ of such
labels in the patch. We have $T\to0$ as $h\to0$. If $T$ occurs,
the main claim gives area at least $c_2 T^2$ strictly below it.
Otherwise take labels converging down to $T$. In this case
there is no atom of the tilt marginal at $T$ over $[-d,0]$,
since a positive atom would include a good label. In either
case the extra area over $[-3d,-d]$ up to and including $T$
is $O_d(T^3)$ by (4) and (6). There are no good labels in
$[-d,0]$ at heights in $[h,T)$. This proves the lower bound
in (2) with a smaller constant.

Finally remove from the area in (2) the samples at $|s|>Kh$,
at $t<\alpha h$ and at $X<\alpha h$ or $Y<\alpha h$.
By (4), (6) the losses are at most
$C h^2/K+C(\alpha^2+\alpha+h)h^2$. First choose $K$ large
and then $\alpha$ small. On what remains,
$X+K_0 tY\le3(A+K_0 tB)$ gives $A\ge\alpha h/4$ for small
$h$. This proves (3).

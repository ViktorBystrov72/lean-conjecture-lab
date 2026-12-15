# A stationary material contact along a curved arc

Consider the [isolated moving slab setting](MOVING_SLABS.md#the-local-assumptions)
and the [accumulating graph](LIPSCHITZ_CONTACTS.md) in the
normal plane. The graph is in $W$, and the approaching allowed
continua are distinct from its local component and lie above
it. The two material selections of that result are denoted by
$A,B$. Assume $A$ is constant, and the fixed tests are strict
on $A$ and $B$. The same results hold with the two sides
exchanged by reflecting the material. This is a case in which
one tangential coefficient in the previous comparison is zero.

**Theorem.** If $f$ is $C^2$ on an open subinterval, it is
affine there. In other words the only smooth normal arcs
with a constant selected contact that this argument permits
are arcs of great circles. The assertion is local. We first
derive some estimates valid also on straight intervals. A
[separate comparison](VERTEX_CROSSCUTS.md) rules out strict
concavity.

Translate $A$ to the origin. Then
$$
 C(p(s))=0,\qquad D(p(s))=w(p(s)),\qquad
 B(s)=-N(p(s)),\qquad N(q)=(q,1)/w(q).
$$
In this note use $X,Y,z$ for material coordinates,
$p(s)=(s,f(s))$, $n=(0,1)$, and $(s,t)$ as **relative**
slope coordinates for $q=p(s)+tn$. In particular $C\ge0$
everywhere. The compact intervals used below lie in the
interior of the working interval. We can always pass to a
smaller one with room at the ends.

## Projected area near the vertex

For $q$ above the graph the projected upper samples satisfy
$Y\ge0$, by comparing with the supporting slope $p(s)$.
The opposite samples, in the reflected chart, have second
coordinate at least $n\cdot\nabla w(p(s))$, by monotonicity
and the selected contact there. By the
[conditional mean identity](MOVING_SLABS.md#support-coordinates-and-the-paired-area-measures)
the upper conditional mean of $Y$ therefore satisfies
$$
                        0\le \mathbb E_q Y\le t
                        \quad(\mu\text{-a.e. }q).               \tag{1}
$$
Also any upper sample satisfies
$$
                      |X|\le K Y .                             \tag{2}
$$
In fact its plane at $q$ gives $z+s X+f(s)Y\ge-tY$ since
$C(q)\ge0$. Compare with the two inequalities on the graph
at small fixed increments $\pm r_0$ about $s$, using the
Lipschitz bound on $f$. These statements on samples also
hold for the whole upper face, except for (1) which is a
mean identity.

At each such label with $0<t\le h$, at least half the
conditional area has $Y\le 2h$. The projections of these samples
lie in a rectangle of area $O(h^2)$ by (2). The same proof
below the graph uses $-Y$ and $-t$. The graph has $\mu$ measure
zero by the two independent limiting directions in
[the area estimate](SLAB_CURVES.md#setup), or directly since
the two conditional laws would have to be point masses.
Consequently over any fixed compact subinterval
$$
                        \mu\{|t|\le h\}\le K h^2 .               \tag{3}
$$
Here and subsequently such sets restrict the horizontal
parameter to the working interval, with a slightly larger
interval for estimates near the ends. No bound on the number
of sheets is used.

## A pointwise version on full faces

We will also use the following refinement of (1). Where all
the projected upper face is actual material with strict fixed
tests, for almost every positive-height label of the upper
area measure we have
$$
                          Y\le 3t                               \tag{4}
$$
throughout the projected face. It suffices to have this
hypothesis in an open patch of labels.

Here are details about disintegration for this assertion.
By [the paired face result](MOVING_SLABS.md#consequences-for-the-normal-set)
almost every such face in the area measure is a segment.
A horizontal segment gives the assertion at once. For the
others we claim that area conditioned on the label has a
nonnegative affine density in the coordinate $Y$ on the
segment, up to normalization.

The segment has a regular point, almost surely, since those
are the samples defining the measure. Its entire relative
interior is therefore regular: a different supporting normal
there would support the whole segment including the original
regular point. Distinct projected relative interiors are
disjoint. Use countably many groups of segments whose $Y$
ranges contain a common rational interval $[a,b]$ in their
interiors. Write $y_0=(a+b)/2$ and use the horizontal
coordinate $\xi$ at $y_0$ to label a segment. Its equation is
$$
                  X=\xi+m(\xi)(Y-y_0).
$$
The slopes $m$ are Lipschitz in $\xi$ on the group by order
at $a,b$. The segment endpoints and intercepts are measurable
in the normal, by the compact subgradient graph and maximizing
the vertical coordinate and its negative. If desired first
restrict to countably many compact subsets of continuity of
these data by Lusin's theorem, losing only null sets of labels.
On such subsets the intercept has continuous inverse to the
normal since it is injective. Use disjoint groups by restriction
after the covering.

The map from $(\xi,Y)$ to the projected face points is Lipschitz,
using a Lipschitz extension of $m$ on the line. It is injective
over relative interiors. At almost every $\xi$ and every
interior height there, its Jacobian is
$1+m'(\xi)(Y-y_0)\ge0$. Indeed where the derivative exists
and the intercept is a density point of the group, the order
at a given interior height persists for nearby intercepts by
the endpoint continuity. One can check rational interior
heights first and then pass to all heights. The endpoint
graphs have area zero before and after this Lipschitz map.
The area formula and Fubini now give the claimed conditional
density, because the entire regular segment is sampled in
the projected area. Alternatively use one-dimensional change
of variables at fixed $Y$ where the map is increasing on
the subset of intercepts present at that level.

The mean of a nonnegative affine density on $[l,u]$ is
at least $l+(u-l)/3$, by integration or by decomposing it
into the two endpoint tents. Here $l\ge0$. Thus (1) implies
(4). This use of the whole segment is why strictness of fixed
tests on the contacts matters.

## The other support is almost the support of the selected curve

Define on a slightly larger closed interval
$$
         D_0(q)=\max_r (q,1)\cdot N(p(r)).
$$
All these points in the reflected chart are actual material,
so $D\ge D_0$. For small $t$, uniformly on the inner interval,
$$
 \begin{aligned}
  w(p(s)+tn)-D_0(p(s)+tn)
      &= \tfrac12 \delta(s)t^2+o(t^2),\\
  \delta(s)&=n^TH n-\frac{(n^TH e)^2}{e^TH e}>0,\qquad
       H=\nabla^2w(p(s)),\quad e=p'(s).
 \end{aligned}                                                   \tag{5}
$$
Indeed a maximizing parameter differs from $s$ by $O(|t|)$.
Comparison with the choice $s$ bounds the squared distance
between the two unit normals by $O(t^2)$, and the inverse
normal chart is Lipschitz. Expand the support from parameter
$s+t\tau$ at bounded $\tau$ and optimize the quadratic in
$\tau$ as in (9) of [the curve argument](SLAB_CURVES.md#what-this-gives-in-the-missing-transverse-direction).
The strict inequality follows from positive definiteness
and independence of $e,n$.

For almost every $x$ in the interval we will prove, for every
fixed finite $L$,
$$
       D(p(s)+tn)-D_0(p(s)+tn)=o(t^2)
           \quad\text{uniformly for } |s-x|\le L\sqrt{|t|}.     \tag{6}
$$
In particular the exceptional set in the base parameter has
length zero. The square root is important here.

Use the [quadratic upper estimate](SLAB_CURVES.md#a-quadratic-upper-support-estimate)
only for $D$. Its proof works unaltered: the two selections are
Lipschitz, the area estimate holds, the selected reflected points
are free of fixed tests and $e\cdot v'=e^TH e$ is bounded below
by a positive constant for $v=\nabla w(p)$. Thus (5) in that
proof bounds squared horizontal displacement by support depth for
the reflected material. No such estimate for $C$ is used.

Fix $\eta>0$. At any
$q=p(s)+tn$, $0<|t|\le h_0$, where
$D(q)-D_0(q)\ge\eta t^2$, we claim
$$
                  \mu(B_{K_\eta |t|}(p(s)))\ge c_\eta t^2.       \tag{7}
$$
Here is the triangle argument in detail. Use reflected material
coordinates $(X_*,z_*)$ with two-vector $X_*$. For an actual
maximizer at $q$ put
$$
  \xi=e\cdot(X_*-v)/t,\quad \zeta=n\cdot(X_*-v)/t,\quad
  T=(D(p)-z_*-p\cdot X_*)/t^2,\quad
  b=e^TH e,\quad l=n^TH e .
$$
They are bounded, since $0\le t^2T\le t n\cdot(X_*-v)$ and
$|X_*-v|^2\le K t^2T$. The supports at $p(s+t\tau)$ give
$T\ge \xi^2/(2b)-o(1)$ by optimizing over bounded $\tau$.
By (5) and the excess hypothesis,
$$
                 \zeta-T\ge l^2/(2b)+\eta-o(1).
$$
Completing the square gives
$\zeta-(l/b)\xi\ge\eta/2$ for sufficiently small $h_0$.
In the $(\xi,\zeta)$ plane the projections of the two contacts
at $s\pm t$ are $\pm(b,l)+o(1)$ and have bounded scaled
depths. The triangle with these and the maximizing point
therefore has area and inradius bounded below in scaled
coordinates. Its least support depth in the reflected hull
is bounded above by $K t^2$ in original units by convexity.
Contract the triangle by one half about its incenter. As in
the proof of the growth estimate, every regular upper graph
sample over the smaller triangle has slope within $K_\eta|t|$
of $p(s)$ by the bound on subgradients. It is actual material
and is sampled in $\mu$, by strictness of the fixed tests near
the reflected selection. This proves (7).

At a dyadic range $h/2<|t|\le h$, a list of the exceptional
parameters in (7) at mutual distances greater than $3K_\eta h$
has bounded cardinality, by disjointness and (3). Indeed the
balls are contained in a band $|t|\le K'_\eta h$ with a slightly
extended horizontal interval. Thus all the parameters in (7)
in that range lie in a bounded number of intervals of length
$O_\eta(h)$. Even enlarging by $L\sqrt h$ gives a summable
sequence of lengths over dyadic $h$. By the first Borel–Cantelli
lemma, using positive rational $\eta$ and integer $L$, this
proves (6).

## Which side of the normal cone?

For every $s$ there are forbidden points arbitrarily close
above $p(s)$. Otherwise a short allowed vertical segment
joins the approaching sets. At almost every $s$,
(5)–(6) give $D<w$ for every small nonzero $t$ at that $s$.
Thus $C>0$ at arbitrarily small positive heights there.
By convexity and $C(p)=0$, no point of $\{C=0\}$ lies
vertically above such a parameter. In fact **no** point
lies above the graph at any interior parameter. If one did,
take segments from it to neighboring graph points to obtain
points above the graph on an open set of parameters, using
continuity. This contradicts the almost everywhere assertion.

The set $\{C=0\}$ is convex and contains the graph, so $f$
is concave. On any interval of strict negative second derivative
we may restrict to a compact subinterval with
$$
                         -K\le f''\le -c<0 .
$$
The [next argument](VERTEX_CROSSCUTS.md) excludes this possibility,
proving the theorem for $C^2$ graphs. The proof has not shown
that a general limiting arc is twice differentiable.

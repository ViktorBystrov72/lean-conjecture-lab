# Unique quadratic limits at a moving pair

Work with the [separated approach](LIPSCHITZ_CONTACTS.md) to a
Lipschitz graph in the actual moving family, the
[isolated slab assumptions](MOVING_SLABS.md#the-local-assumptions)
and strict fixed tests at both selected contacts on an open
interval. Write $N=P+Q$ in unit normals, with $P$ on the convex
hull $H$ and $Q$ on $-H$. Write $h_K$ for the positively homogeneous
support function of $K$ on three-vectors.

**Theorem.** At almost every parameter at which both velocities
are nonzero, use the orthonormal frame
$T=P'/|P'|,\ U=Q'/|Q'|,\ N$. For $l=xT+yU$,
$$
 \begin{aligned}
          h_H(N+l)-(N+l)\cdot P &= x^2/2+o(|l|^2),\\
         h_{-H}(N+l)-(N+l)\cdot Q &= y^2/2+o(|l|^2).
 \end{aligned}                                                    \tag{1}
$$
Both statements also hold at **every** base, uniformly on
compact subintervals, in the case
$$
           P'=aT,\qquad Q'=bU,\qquad 0<c\le a,b\le C              \tag{2}
$$
almost everywhere with continuous unit fields. In (2) the frame
at any base uses its continuous values. The speeds need not be
continuous. In particular in this case the width in directions
at distance $r$ from the normal arc is $1+o(r^2)$ locally,
on **both** sides and including unused directions. The area
measure of a disk of radius $r$ centered on the arc is $o(r^2)$.

The estimates in (1) are full two-dimensional Taylor expansions.
The proof uses a fact about convex functions on the whole plane.
In the maximizing setting a [stronger planar statement](GRAPH_LIMIT.md)
permits nonsingleton faces at graph points. In particular
[a sequence of scales](GRAPH_SCALES.md) suffices for the
corresponding convergence of the supports. The argument below
uses only the area laws once it has the singletons.

## A planar statement

Let $C,D$ be finite convex functions on $\mathbb R^2$ and let
$W$ be a closed set without isolated points. Suppose
$$
   C(x,y)\ge x^2/2,\qquad D(x,y)\ge y^2/2,\qquad
   C(x,y)+D(x,y)\le (x^2+y^2)/2 \quad ((x,y)\in W),              \tag{3}
$$
where the two lower bounds hold everywhere. Suppose $W$ contains
the graph $y=f(x)$ of an increasing bi-Lipschitz bijection of
the line. At every graph point both subdifferentials are
singletons.

For $\xi=(X,Y)$ let $C^*(\xi)=\sup_q(q\cdot\xi-C(q))$.
Take planar area on the interior of the finite domain of $C^*$,
and label its samples by the gradient $q=\nabla C^*(\xi)$
where defined. Define the second sample law the same way using
$D^*$, with sample $\zeta$. The label measures are locally
finite since the subgradients of $C,D$ are locally bounded.
Assume they coincide, are carried by $W$, and the conditional
means satisfy
$$
                      \mathbb E_q \xi+\mathbb E_q\zeta=q.        \tag{4}
$$
Then $C=x^2/2$ and $D=y^2/2$ everywhere.

### The sign of a sample

At a label $q=(x,y)\in W$ equality holds in both lower bounds
in (3). For the samples at $q$ write
$$
             d=\xi-(x,0),\qquad e=\zeta-(0,y).
$$
They are subgradient displacements by conjugacy. For any
$q'=(x',y')\in W$, the supporting inequalities give
$$
       d\cdot(q'-q)\le(x'-x)^2/2,\qquad
       e\cdot(q'-q)\le(y'-y)^2/2 .                              \tag{5}
$$
Choose a unit limiting secant $\tau$ of $W$ there. Both
$d\cdot\tau,e\cdot\tau$ are nonpositive. At almost every label
their means sum to zero by (4), so both are zero almost surely.
All the displacements thus lie on a single line through zero.
This argument can be made separately at each good label.
No measurable choice of the secant is needed, since all of
(5) holds for every member of each closed subdifferential.

At graph labels the singleton condition gives $d=e=0$ by
the global lower bounds. Such labels have measure zero since
the first samples would lie on the $X$ axis. The singleton
condition is important here. For instance the common convex
function $\max(x^2,y^2)/2$ in place of both supports has
nontrivial faces along the diagonal.

If $y<f(x)$, testing at $(x,f(x))$ and $(f^{-1}(y),y)$
gives $d_2\le0,\ e_1\ge0$. Therefore the mean of $d_1$
is nonpositive. Since all $d$ lie on one line, this gives
$d_1\le0$ for almost every sample with $d_2<0$. Indeed if
that line is horizontal there is no such sample. Otherwise
$d_1$ is a fixed multiple of $d_2$, and either the mean
of $d_2$ is negative or $d_2$ is zero almost surely. Above
the graph both signs reverse. We conclude that at almost
every sample of the first law
$$
       Y<0\ \Longrightarrow\ x\ge X,\qquad
       Y>0\ \Longrightarrow\ x\le X .                          \tag{6}
$$

### The contradiction on a horizontal line

The graph and (3) give $C^*(X,0)=X^2/2$ for all $X$.
If $C^*$ is finite at any point with negative $Y$, convexity
makes it finite on the whole open horizontal strip from that
height to zero. Indeed the convex hull of that point and the
entire $X$ axis contains this strip. On almost every horizontal
line of the strip,
$$
                 A(X)=C^*(X,Y)-X^2/2
$$
is locally absolutely continuous with $A'(X)=x-X\ge0$ almost
everywhere by (6) and Fubini. Thus it is nondecreasing.
But the test at $(X,f(X))$ in the definition of the conjugate
gives
$$
                              A(X)\ge Y f(X).
$$
The right side tends to positive infinity as $X\to-\infty$,
a contradiction. At a positive $Y$ the function must be
nonincreasing and the same argument uses $X\to+\infty$.
Therefore the finite domain is the $X$ axis and conjugacy
gives $C(x,y)=x^2/2$. Interchange the coordinates and the
functions, using $f^{-1}$ for the graph, to get $D=y^2/2$.
This proves the planar statement.

One can also prove the monotonicity without integrating a
derivative. At a good $X$ and $X'\ge X$ the supporting
inequality and (6) give $A(X)\le A(X')+(X'-X)^2/2$ for
$Y<0$. Extend to all $X$ by density and continuity, and
bisect the interval repeatedly to make the total error
tend to zero. Negating both coordinates treats positive $Y$.
[The Lean checks](QuadraticLimit.lean) use this version.

## The rescaling

For the almost everywhere assertion take a differentiability
point $v$ of the normal arc and both selections with both
speeds positive and the two velocities perpendicular.
The [contact velocity theorem](LIPSCHITZ_CONTACTS.md) gives
these properties almost everywhere where both speeds are
positive. The [localized containing ball argument](LIPSCHITZ_CONTACTS.md#localizing-the-estimates-to-a-compact-set)
uses just positivity of the tangential coefficients, not
strictness of the transverse inequality. In fact the two
tangential coefficients in unit coordinates are
$N'\cdot P'=|P'|^2$, $N'\cdot Q'=|Q'|^2$. Thus we may
add the following requirement up to a null set. Our base
is in a set $G$ of good parameters, has density one for
that set, and for some fixed $c_0>0$ at **every** $u\in G$
we have
$$
 \begin{aligned}
  N(u)\cdot(P(u)-z)&\ge c_0 |P(u)-z|^2 \quad (z\in H),\\
  N(u)\cdot(Q(u)-z)&\ge c_0 |Q(u)-z|^2 \quad (z\in-H).
 \end{aligned}                                                   \tag{7}
$$
Indeed each good point admits these estimates with some positive
constant by the triangle proof at that point. Take the countable
union of sets with constant $1/j$ and apply the density theorem.
The estimates themselves are closed conditions.

In the case (2), take any sequence of bases $v_j$ in the
compact interval. Use (7) on a slightly larger interval in
place of $G$, by [the uniform estimate](FINITE_TURN.md#a-chart-requiring-only-continuity).
For the first assertion set $v_j=v$. In both cases choose any
sequence $r_j\downarrow0$ and use the frame $T_j,U_j,N_j$
at the base. Write $P_j=P(v_j), Q_j=Q(v_j)$,
$q=(x,y)$ and $l=xT_j+yU_j$. Define
$$
 \begin{aligned}
 C_j(q)&=r_j^{-2}\big[h_H(N_j+r_j l)-(N_j+r_j l)\cdot P_j\big],\\
 D_j(q)&=r_j^{-2}\big[h_{-H}(N_j+r_j l)-(N_j+r_j l)\cdot Q_j\big],\\
 w_j(q)&=r_j^{-2}\big[\sqrt{1+r_j^2|q|^2}-1\big].
 \end{aligned}
$$
The functions $C_j,D_j$ are convex between zero and
$|q|^2/(4c_0)$ by (7). Pass to locally uniform limits $C,D$
using equicontinuity of bounded convex functions in the interior.
The functions $w_j$ converge locally in $C^1$ to $|q|^2/2$.
Take a local closed set limit $W$ of the actual used normals in
these coordinates. For example use locally uniform convergence
of the distance functions, which are 1-Lipschitz and vanish
at zero. Each bounded sequence of used slopes has all its
limit points in $W$ and every point of $W$ is approximated
by used slopes. We have $C+D\le |q|^2/2$ there.

There are no isolated points of $W$. In the original chart
about any used label in an inner patch, the used set in each
small closed disk has a component from the center to the rim
by [boundary bumping](MOVING_SLABS.md#support-coordinates-and-the-paired-area-measures).
The same argument works in each rescaled chart at every
fixed radius for all late $j$. Passing to a limit of rim
points at that radius about centers converging to a point of
$W$ proves the assertion.

### The rescaled graph

For each bounded range of parameters $\tau$ write
$u=v_j+r_j\tau$. After passage to a subsequence, uniformly
on compact $\tau$ intervals,
$$
 \begin{aligned}
       P(u)-P_j &= r_j A(\tau)T_j+o(r_j),\\
       Q(u)-Q_j &= r_j B(\tau)U_j+o(r_j)
 \end{aligned}
$$
where $A,B$ are increasing bi-Lipschitz bijections of the
line with $A(0)=B(0)=0$. In the first case use the derivatives
at $v$ so $A,B$ are linear. In the second take compact limits
of the two signed integrals of $a,b$ from $v_j$ to $u$ divided
by $r_j$, using the bounds in (2) and uniform continuity of
the frame. The normal graph thus gives the whole graph
$y=f(x)=B(A^{-1}(x))$ in $W$.

Also we have
$$
             -N_j\cdot(P(u)-P_j)=r_j^2 A(\tau)^2/2+o(r_j^2),
                                                                    \tag{8}
$$
and the corresponding equation with $Q,B$. Integrate
$(N(z)-N_j)\cdot P'(z)$ from $v_j$ to $u$. In case (2) the
factor along $T(z)$ is $\int_{v_j}^z a+o(r_j)$, giving
(8) directly. For the fixed differentiability base, replace
$N(z)-N_j$ by $(z-v)N'(v)+o(r_j)$ and integrate by parts,
using differentiability of $P$ at $v$ and $N'\cdot P'=|P'|^2$.
Testing the support at each $P(u)$ gives
$C(q)\ge x A(\tau)-A(\tau)^2/2$ for all $\tau$. Thus
$C\ge x^2/2$, and similarly $D\ge y^2/2$.

Every graph point $q_0=(A(\tau),B(\tau))$ is approached by
rescaled graph points with bases in $G$. For the fixed base
case the necessary corrections to $u$ are $o(r_j)$ by density
one. At such corrected bases use (7) to bound $C_j$ by its
supporting affine function there plus a fixed multiple of
squared distance in the rescaled chart. Indeed if the corrected
chart slope is $q_j$, then $N_j+r_j l(q_j)$ is a positive
multiple of the corrected unit normal with multiplier at
least one. A displacement $d$ in the hull from the corrected
contact can improve the affine test at $q$ by at most
$$
                  r_j |q-q_j|\,|d|-c_0 |d|^2
$$
before division by $r_j^2$. The slopes of those affine functions
tend to $(A(\tau),0)$ by the first order estimate. In the
limit the quadratic upper bound gives the singleton
subdifferential there. The same proof gives the other
singleton. Uniformity at the original base alone would not
justify this step at every graph point.


### Area and first moments in the limit

Here are details of this passage because convergence of the
total area alone would not give (4). For any finite convex
function $V$ on the plane let $\Gamma_V$ be the joint measure
of $(q,\xi)=(\nabla V^*(\xi),\xi)$ obtained from the area
measure as in the planar statement. We have
$$
                  \Gamma_{C_j}\longrightarrow\Gamma_C
$$
against continuous tests supported in a fixed compact set of
labels, also with any continuous weight in $\xi$. The same
holds for $D_j$.

Indeed for labels in a compact set all possible $\xi$ are in
a common bounded disk by the interior subgradient bound. For
almost every $\xi$ in that disk, either $C^*(\xi)=+\infty$
or $\xi$ is interior to the finite domain and $C^*$ is
differentiable there. This uses the area-null boundary of a
convex domain, including the case of empty interior. Use the
same almost everywhere restriction for all $C_j^*$.
In the first case no subsequence of labels for this sample can
stay bounded, since closedness in the subgradient inequalities
under local uniform convergence would give
$\xi\in\partial C(q)$ for a finite $q$. In the second case,
$\xi$ is the slope of an affine minorant touching $C$ at
the unique point $q=\nabla C^*(\xi)$. The function $C-\xi\cdot{}$
has a strict gap above its minimum on any fixed circle about
$q$. Local uniform convergence and convexity force the
minimizers for $C_j-\xi\cdot{}$ inside that circle eventually.
Indeed there is an interior minimum on the closed disk, and
convexity excludes any minimizer or lower value outside.
These minima give finite conjugate values and their labels
converge to $q$. Bounded convergence proves the assertion.

On compact sets of rescaled slopes the joint laws for $C_j,D_j$
are the old projected sample measures in the rotated chart,
with the horizontal contact coordinates translated by those
of $P_j,Q_j$ respectively and divided by $r_j$. The area
multiplier for the two projections is the same, $r_j^{-2}$
in this chart. In fact all contacts with these slopes are
uniformly near the selected points by (7), and so are actual
material with strict fixed tests. At regular points a moving
plane must be active there by attachment. To check the
identification directly, a subgradient of $C_j$ is a scaled
horizontal projection of its supporting face. In the interior
of the projected domain the graph has room below and the
regular projection has a unique supporting slope, which is
the gradient of the conjugate. The rim and nonregular
projections have area zero. The argument for $D_j$ is identical
after reflection. Rotation of the chart changes the original
two measures by the same positive normal-dependent factor,
as in [the paired area identity](MOVING_SLABS.md#support-coordinates-and-the-paired-area-measures).

The label marginals for the two laws thus agree on compact
patches for late $j$ and are carried by the rescaled used
sets. Their conditional means sum to $\nabla w_j$ by the
original mean equation and $P_j+Q_j=N_j$. Pass to the limit
in these identities tested against arbitrary continuous
compactly supported functions of $q$, using the joint
convergence just proved. The limiting marginals coincide and
are carried by $W$, and their disintegrations satisfy (4).
This completes the hypotheses of the planar statement.

Consequently every subsequential limit is $x^2/2,y^2/2$,
which gives (1). In the limit both projected label measures
are zero because the conjugate domains are lines. Testing
by a continuous cutoff equal to one on a disk proves the
stated $o(r^2)$ area estimate in the original variables.
In (2) the use of arbitrary base sequences gives uniformity,
and changing between bounded charts only changes areas and
distances by bounded factors. Summing the two supports and
normalizing the direction gives the width assertion.

The result does not give the sign of the higher order error.
In particular it does not exclude separated approaches for
a frame of infinite variation.

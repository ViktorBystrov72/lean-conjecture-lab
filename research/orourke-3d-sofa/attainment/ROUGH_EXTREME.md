# Oscillation near an extreme contact direction

We exclude a class of continuous tangent fields not covered by
the [finite variation result](TURN_WITH_JUMPS.md). In this
note the speeds may be measurable and need only have positive
lower and finite upper bounds on the interval.

Use a [separated Lipschitz arc](LIPSCHITZ_CONTACTS.md), the
[isolated slab assumptions](MOVING_SLABS.md#the-local-assumptions)
and strict fixed tests at the selected contacts. Write $N=P+Q$
in unit directions with $P$ on the hull and $Q$ on its reflection.
Suppose
$$
        P'=a T,\qquad Q'=b U,\qquad 0<c\le a,b\le C
$$
almost everywhere on an open interval, with continuous unit
fields $T,U$. They form an orthonormal frame with $N$.
On a small interval use fixed reference axes $T_0,U_0$ of
the [cone chart](TURN_WITH_JUMPS.md#geometry-in-small-cones)
and put
$$
                         k_0(v)=\frac{U_0\cdot T(v)}{T_0\cdot T(v)} .
$$

**Theorem.** There is no subinterval on which, for some
$0<\alpha<1$ and fixed $m,M>0$,
$$
                m |J|^\alpha\le\operatorname{osc}_J k_0
                                 \le M |J|^\alpha                \tag{1}
$$
on every closed interval $J$ of positive length. The conclusion
also holds if the two constants and the length power in (1)
are valid only for sufficiently short $J$ in the subinterval.

In fact we need only one interior local extremum $v_0$ with the
following properties, writing the parameter relative to $v_0$.
Use $T_*=T(v_0),U_*=U(v_0)$ and
$$
                   k_*(v)=\frac{U_*\cdot T(v)}{T_*\cdot T(v)}.
$$
We require a scale function $\delta(r)>0$ tending to zero such that

1. $r/\delta(r)\to0$, and on sufficiently small scales
   $r\le s$ one has
   $\sup_{|v-v_0|\le s}|k_*(v)|+s^2\le K(s/r)^\beta\delta(r)$
   for some fixed $\beta>0$.
2. The profiles $k_*(v_0+r\tau)/\delta(r)$ are precompact for
   locally uniform convergence as $r\downarrow0$. Every limit
   is nonconstant on each nonempty open subinterval of the line.

Here the extremum is of $k_0$. A one-sided variant is given below.

## Why (1) supplies the hypotheses

The sum of increments of $k_0$ in absolute value cannot stay
bounded on any interval, by partitioning it into $n$ equal
pieces and using the sum of their oscillations, which grows
at least as $n^{1-\alpha}$. Thus the function is not monotone,
and it has an interior local extremum. Use $\delta(r)=r^\alpha$.

For the coordinate change, set $N_*=N(v_0)$ and project the
vector $T(v)/(T_0\cdot T(v))$ onto the plane perpendicular
to $N(v)$ in the following coordinates. In the original
orthonormal basis with third vector $N_0$ the vector is
$$
        T_0+k_0(v)U_0-
             \frac{(T_0+k_0(v)U_0)\cdot N(v)}{N_0\cdot N(v)}N_0 .
$$
Pair with $U_*,T_*$ and take the ratio. This is a smooth
function of $(k_0,N)$ with derivative in $k_0$ bounded away
from zero, since the horizontal projection on the tangent
plane is invertible and the ratios are in the indicated small
cones. Equivalently at fixed $N$ the two vectors multiplying
$1,k_0$ are independent in the tangent plane and their
projections onto $(T_*,U_*)$ are independent too. Consequently
$$
     k_*(v)=c_0(k_0(v)-k_0(v_0))
                  +O(|v-v_0|+|k_0(v)-k_0(v_0)|^2),\qquad c_0\ne0.
                                                                    \tag{2}
$$
This proves the first condition with $\beta=\alpha$.
By (1), the rescaled differences of $k_0$ are equicontinuous
and uniformly bounded on compact intervals, and their oscillation
on each fixed interval is bounded below by $m$ times its
length to power $\alpha$. Equation (2) transfers all the
required assertions to $k_*$.

## No area along a vertical direction

We prove the result under the two profile conditions. Use the
slope chart at $N_*$ in the frame $T_*,U_*$. There exist
$\eta>0$ and $s_0>0$ such that the common projected area
measure $\mu$ has no support point in
$$
                0<|t|<s_0,\qquad |x|<\eta |t|                  \tag{3}
$$
in **physical slope** coordinates.

Suppose instead there are support points with $t_j\to0$,
$t_j\ne0$ and $x_j/t_j\to0$. Use $r_j=|t_j|$ and
$\epsilon_j=\delta(r_j)$. We check the hypotheses of the
[angular profile calculation](STAIRCASE.md#first-order-angular-profiles).
The longitudinal projections of the selected curves have common
bi-Lipschitz bounds after rescaling and can be taken to converge
locally uniformly. On the window of radius $s$ the transverse
slope ratio for $Q$ has absolute value at most
$K(\sup |k_*|+s^2)$. Indeed the two unit tangents are
perpendicular, and their components along $N_*$ are $O(s)$
since both are tangent at $N(v)$. This gives the required
bound by dividing their dot product by their positive longitudinal
components. In the units of $\epsilon_j$ the limiting ratio
for $Q$ is the negative of that for $P$ at matching parameters
since $r_j^2=o(\epsilon_j)$.

By integration, $e_{v_0}(s)$ of the [displacement estimate](ANISOTROPIC_LIMIT.md#a-uniform-estimate-in-terms-of-the-curves)
is at most $K'(s/r_j)^\beta\epsilon_j$ for $r_j\le s\le s_*$
with $s_*$ fixed sufficiently small. Use that estimate with
weight exponent $\beta$ at each fixed larger scale $T r_j$.
This gives the required split error $E(T r_j)=O_T(\epsilon_j)$,
including the scale square. Thus all the hypotheses hold with
$\lambda=0$ in the angular calculation.

Take any convergent profiles along a further subsequence.
The limiting first tangent ratio $k$ in longitudinal
coordinates has one weak sign, vanishes at zero, and is
nonconstant on every interval. Indeed the sign follows from
the extremum and (2), since $k_*=O(\delta(r_j))$ on compact
windows and the inverse coordinate map gives the corresponding
bound on $k_0-k_0(v_0)$. The longitudinal reparametrization
is an increasing homeomorphism.

The limiting support point is $(0,b)$ with $b=1$ or $-1$.
By the [staircase result](STAIRCASE.md#first-order-angular-profiles)
it must satisfy $F_x(0,b)=0$. But (7) there gives
$$
             F_x(0,b)=\int_0^b k(h^{-1}(v))\,dv\ne0 ,            \tag{4}
$$
by the sign and nonconstancy. Here $h$ is the increasing
bi-Lipschitz limiting graph with $h(0)=0$. This proves (3).

## A missing cone implies two actual supporting planes

Write $C(x,t)$ now for the unscaled support at $P(v_0)$,
so that the origin in material coordinates is that contact.
The displacement bound gives, uniformly on compact sets of
$(x,t)$,
$$
                      C(rx,rt)=r^2(x^2/2+o(1)).
$$
Thus at small nonzero $t$ all minimizers in $x$ of $C(x,t)$
exist and satisfy $x=o(|t|)$. Compare the values at zero and
$\pm\theta|t|$ for arbitrarily small fixed $\theta>0$ and use
convexity. In particular all these minimizers are strictly
inside the cone (3).

Put $A(X,t)=\min_x(C(x,t)-Xx)$ as in the
[section argument](AVERAGED_CUT.md#intervals-on-a-material-section).
For each sufficiently small $t\ne0$, there is a product
neighborhood of $(0,t)$ in the $(X,t)$ plane where all
minimizing labels remain inside (3). This follows from the
strict inequalities at the two end abscissas just used, taking
$\theta<\eta/2$ and restricting the neighborhood. There is no
upper graph area in this patch of labels. Indeed (3) excludes
the paired area and the faces near the singleton contact are
free material with only moving tests active at regular points.
Consequently $A(0,\cdot)$ is affine on a neighborhood of $t$.
To check this last step, take a smaller closed product
neighborhood. For almost every $X$ there the interval of
maximizing $Y$ for the entire closed height interval has length
zero by Fubini, precisely as in the proof of (2) in the
section argument. Thus $A(X,\cdot)$ is affine there. Continuity
in $X$ passes the assertion to zero.

It follows that $A(0,t)$ is affine on each of two open
intervals adjacent to zero. Since $0\le A(0,t)\le C(0,t)=o(t^2)$,
both affine functions vanish identically. Each minimizing
label therefore supports the first hull at the original
contact. Every such normal must annihilate $T_*$, which
forces $x=0$. Even when the speed has no value at $v_0$,
the two unit secants of $P$ tend to $T_*,-T_*$, by continuity
of the frame and the speed bounds. We obtain for some $s>0$
$$
                            C(0,s)=C(0,-s)=0 .
$$
The [diagonal quadratic bounds](TURN_WITH_JUMPS.md#geometry-in-small-cones)
now imply
$$
               |U_*\cdot(P(v)-P(v_0))|\le K |v-v_0|^2 .         \tag{5}
$$

Divide (5) on the $r_j$ windows by $r_j\epsilon_j$.
The right side tends to zero. The left side is the absolute
value of the rescaled transverse increment, whose limit in
longitudinal coordinates is the primitive of $k$ vanishing
at zero, by integration against the longitudinal coordinate.
That primitive is nonconstant. This contradiction proves
the theorem.

Only one cone is needed if the opposite half of the longitudinal
line has a suitable increment. For example, for $k\ge0$ the
positive cone suffices whenever (4) holds there along all
subsequences and the staircase exclusion applies. The supporting
plane at positive $s$ gives the upper bound in (5) without the
absolute value, contradicted by the strictly positive primitive
on the right. For $k\le0$ use the strictly positive primitive
on the left. The corresponding lower bound follows from the
negative cone.

## An estimate centered at just one extremum

Under the same slab and speed hypotheses, take an interior
point $v_0$ and $0<\alpha<1$. Assume $k_0$ is Hölder continuous
with exponent $\alpha$ on a neighborhood of $v_0$. Suppose
$v_0$ is a local minimum of $k_0$ and on one side
$$
       \sup_{0\le u\le r}\big(k_0(v_0+u)-k_0(v_0)\big)
                                       \ge m r^\alpha            \tag{6}
$$
for every sufficiently small $r>0$, with a fixed $m>0$.
We have written the right side here. Then this setting is
impossible. The same holds at a local maximum, reversing the
difference. In particular at each interior local extremum
the liminf of the oscillation divided by $r^\alpha$ is zero
on **each** of the two adjacent intervals of length $r$.

Reversing the parameter and both fields, including the
horizontal axes of the original frame, interchanges left
and right while preserving $k_0$. We may assume the
positive sign of $c_0$ in (2), which holds in the small
cones with $U_*$ near $U_0$. At a maximum interchange $P,Q$
and the first two frame vectors. The new slope ratio for
the first tangent in the centered frame equals $-k_*+O(|v-v_0|^2)$
by orthogonality. Thus it suffices to work with the positive
sign in the limiting profiles below. We need the one-sided
sign and growth only in those limits.

Again $\epsilon_j=r_j^\alpha$ gives compactness of the
angular profiles, the required larger-scale bounds and
$\lambda=0$. In longitudinal coordinates every limiting $k$
satisfies
$$
        0\le k(x)\le K x^\alpha,\qquad
          \max_{0\le x\le b} k(x)\ge c b^\alpha
                           \quad(x\ge0,\ b>0).                  \tag{7}
$$
Use the common bi-Lipschitz bounds for the change of parameter.
The conclusion extends to all fixed $b$, however large,
since (6) applies at all sufficiently small physical scales.
It follows that $F_x(0,t)>0$ at every $t>0$ by (4).

Suppose a limiting area support point occurs at $(0,1)$.
Then $F(0,1)=0$. Take the connected component of the zero
set of $F(0,t)$ in $t>0$ containing $1$. This is a closed
interval relative to the positive ray, possibly a point.
It is bounded away from both zero and infinity. Indeed if
$F(0,t)=0$ on an open interval, (7) of the
[angular calculation](STAIRCASE.md#first-order-angular-profiles)
gives
$$
        k(z)=\frac1z\int_0^z k(u)\,du,\qquad z=h^{-1}(t)>0 .
$$
The derivative of this average is then zero on the corresponding
interval. Thus $k$ is constant there. Neither an initial
interval nor an infinite final interval is possible by (7)
above.

On this whole compact interval the derivative $F_x(0,t)$
is uniformly positive. Use continuity to take a thin rectangle
about the interval, with the two $x$ ends of opposite strict
sign for $F$, and $F_x$ still positive throughout. The two
ends in $t$ can be chosen just outside the interval with
$F(0,t)\ne0$ by maximality of the component. In this rectangle
the zero graph $x=f(t)$ varies on both sides of $1$, even
if it is flat in a neighborhood of $1$. The [area exclusion](STAIRCASE.md#removing-all-the-area-on-an-open-patch)
with axes interchanged contradicts the limiting support point.

There is thus a missing positive cone (3). This one cone
gives a positive supporting tilt and the upper bound in (5).
The primitive of $k$ is strictly positive at positive
arguments by (7), which proves the contradiction. This
argument allows tangent profiles with arbitrarily many
constant subintervals. It uses the Hölder upper bound in
a neighborhood for compactness, and does not apply to
profiles whose rescaled oscillations degenerate along
some sequence.

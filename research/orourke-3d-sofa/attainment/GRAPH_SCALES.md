# Recovering both supports from a sequence of contact curves

The [entire graph theorem](GRAPH_LIMIT.md) applies to sequences
of magnifications without a prior quadratic bound for the two
support functions. A bound on the projected area at the chosen
scales and a triangle argument give the required compactness.
This also removes the requirement of singleton faces at the
**physical** limiting normal in this application.

## Statement

Take a maximizing trace with the [isolated slab assumptions](MOVING_SLABS.md#the-local-assumptions).
Let $H$ be the convex hull of its body. Use unit slab normals
in the interior of the patch, with either consistent choice
of sign in a chart. A pair consists of actual contacts $P,Q$
on $H,-H$ with
$$
                      P+Q=N
$$
at the used unit normal $N$. Thus both points are on their
respective upper support planes, and $P,-Q$ are material.

Take pairs $P_j,Q_j,N_j$ converging to such a pair, with all
fixed tests strict at the two limiting material points. Let
$r_j\downarrow0$, and take orthonormal frames $T_j,U_j,N_j$.
Suppose for every bounded range of $\tau$ there are continuous
curves of pairs $P_j(\tau),Q_j(\tau),N_j(\tau)$ through the
given pairs at $\tau=0$. Assume their normal curves carry zero
paired area at each finite index, as holds for
[separated Lipschitz arcs](LIPSCHITZ_CONTACTS.md#localizing-the-estimates-to-a-compact-set).
Require
$$
 \begin{aligned}
      P_j(\tau)-P_j&=r_j A(\tau) T_j+o(r_j),\\
      Q_j(\tau)-Q_j&=r_j B(\tau) U_j+o(r_j)
 \end{aligned}                                                     \tag{1}
$$
uniformly on that range. Here $A,B$ are increasing bi-Lipschitz
bijections of the line fixing zero. Curves on expanding intervals
suffice. No rate, derivative bounds on the curves, nesting of the
scales, or control of contacts at smaller positive scales is assumed.

**Conclusion.** With $q=(x,t)$, $l_j=xT_j+tU_j$ and $h_H$ the
homogeneous support function, put
$$
 \begin{aligned}
 C_j(q)&=r_j^{-2}\big(h_H(N_j+r_j l_j)-(N_j+r_j l_j)\cdot P_j\big),\\
 D_j(q)&=r_j^{-2}\big(h_{-H}(N_j+r_j l_j)-(N_j+r_j l_j)\cdot Q_j\big).
 \end{aligned}
$$
Then locally uniformly on the plane,
$$
                     C_j\to x^2/2,\qquad D_j\to t^2/2.           \tag{2}
$$
For every fixed bounded set of rescaled slopes the projected
areas of the two moving faces over this set are $o(r_j^2)$ in
original units. This includes moving tests outside the curves
in (1).

## The support values on the curves

Use horizontal units $r_j$ and vertical units $r_j^2$, with
origins $P_j,Q_j$ as in the [line limit](SLAB_LINE.md#statement).
The slopes $p_j(\tau)$ in these charts obey
$$
             p_j(\tau)=(A(\tau),B(\tau))+o(1),
$$
since the horizontal increment of the unit normal is the sum
in (1), and $N_j(\tau)\cdot N_j\to1$. The horizontal coordinates
$u_j(\tau),v_j(\tau)$ of the pair, in the rescaled material
units, tend to $(A(\tau),0),(0,B(\tau))$. They are subgradients
of $C_j,D_j$ at $p_j(\tau)$. All these convergences are uniform
on compact parameter intervals.

For any fixed $\tau$,
$$
       C_j(p_j(\tau))\to A(\tau)^2/2,\qquad
       D_j(p_j(\tau))\to B(\tau)^2/2 .                           \tag{3}
$$
Indeed partition the oriented interval from zero to $\tau$.
On a step from $a$ to $b$ the increment of $C_j$ is between
the pairings of $p_j(b)-p_j(a)$ with $u_j(a)$ and with $u_j(b)$.
Take $j\to\infty$ at fixed partition. The limiting lower and
upper sums are the sums of $A(a)(A(b)-A(a))$ and
$A(b)(A(b)-A(a))$. Their average is $A(\tau)^2/2$ by telescoping,
and their difference tends to zero with the mesh. The second
side works with $B$. The depth of the first selected point,
the negative of its rescaled vertical coordinate, therefore
tends to $A(\tau)^2/2$ too, since it equals
$p_j(\tau)\cdot u_j(\tau)-C_j(p_j(\tau))$.

## A scale bound for the area

Write $\mu_j$ for the common measure of the two regular moving
faces projected in the new frame and divided by $r_j^2$.
At this stage take actual material samples only. We have not
yet identified whole hull faces with material. The paired area
law gives conditional means summing to $\nabla w_j(q)$ for
$\mu_j$-almost every $q$, where
$$
                   w_j(q)=(\sqrt{1+r_j^2 |q|^2}-1)/r_j^2.
$$
In particular $|\nabla w_j(q)|\le |q|$. The law holds on any
fixed disk for all sufficiently large $j$, by the common
projection factor and the cancellation of the horizontal origins.

There is a constant $K$ independent of $R\ge1$ such that
$$
                \mu_j(\{|q|\le R\})\le K R^2                    \tag{4}
$$
for each fixed $R$ and all sufficiently late $j$ depending on
$R$. To see this, choose two parameters with $A=\pm 3R$ and
take the interval between them. The curve $p_j$ crosses each
abscissa in $[-R,R]$ and remains in a disk of radius $K_0 R$.
All $u_j,v_j$ on it have norm at most $K_0 R$, with $K_0$
depending only on the two limiting maps.

For almost every $q$ of $\mu_j$ with $|q|\le R$ choose $p$
on the curve at the same abscissa and take its pair $u,v$.
Since the curve has zero paired area, $p\ne q$. Now
monotonicity of subgradients shows that the two vertical
differences $Y-u_2,V-v_2$ of the samples have the same weak
sign. The sum of the two means of their absolute values is
at most $|q-p|$, by the 1-Lipschitz gradient of $w_j$ and
$u+v=\nabla w_j(p)$.

Here $(X,Y)$ and $(U,V)$ are the two horizontal samples.
For $X$ use monotonicity against the two end parameters.
Their horizontal separation from $q$ in the first coordinate
is at least $R$ with opposite signs, while the difference
in the second coordinate is $O(R)$. This bounds $|X|$ by
$K_1(R+|Y|)$, and similarly $|U|\le K_1(R+|V|)$. Thus at least
half of each conditional law lies in a disk of radius $K_2 R$
by Markov's inequality. The projected regular samples count
each point at most once, giving (4). All bounds are pointwise
on the full measure set, so no measurable choice of the
intermediate parameter is required.

## Compactness without a ball at the base

Both rescaled supports are nonnegative and vanish at zero.
Suppose for some fixed $M\ge1$ the first is unbounded along
a subsequence on $|q|\le M$. Take maximizers with rescaled
horizontal coordinate $\xi$ and nonnegative depth $d$.
Then $|\xi|\to\infty$ and $d\le M|\xi|$. Shorten each segment
from the origin within the rescaled hull so that
$$
                   |\xi|=L,\qquad 0\le d\le M L
$$
for a large **fixed** $L$. First choose $L$, then take the
indices large enough for this operation and all estimates
at that $L$.

Use the two parameters with $A=\pm\sqrt L$ in (3). The slopes
there have first coordinate of magnitude at least $\sqrt L/2$
with opposite signs, and second coordinate $O(\sqrt L)$.
Their first support values are at most $L$. Testing the
shortened point gives
$$
               |\xi_1|\le K_3\big(\sqrt L+|\xi_2|\big).
$$
Hence $|\xi_2|\ge c_1 L$ for all sufficiently large $L$.
The other two vertices given by these selected contacts
have horizontal coordinates $(\pm\sqrt L,0)+o_j(1)$ and
depths at most $L$. Their projected triangle with $\xi$
has area at least $c_2 L^{3/2}$ and inradius at least
$c_3\sqrt L$, by the determinant and the $O(L)$ perimeter.
The constants here and below can depend on $M,A,B$ but
are independent of $L$.

The least depth as a function of horizontal projection in
the hull is convex. On this triangle it lies between zero
and $ML$. On the half contraction about the incenter all
its subgradients have norm at most $K_4\sqrt L$, by testing
over the disk of radius $c_3\sqrt L/2$. Almost every projection
in the half triangle gives a regular graph point there with
rescaled slope in this disk of slopes. These points are
material. Indeed the whole triangle of graph points tends
in physical coordinates to the selected limiting contact,
where the fixed tests are strict. A small convex part of
the hull there attaches to the contact, and any missing
point in a smaller open box would leave positive volume
missing. At a regular graph point a moving test must be
active, since otherwise a small ball can be attached.
This is the [local hull argument](SLAB_CURVES.md#a-quadratic-upper-support-estimate).

It follows from (4), increasing $K_4$ to at least one, that
$$
                 c_2 L^{3/2}/4\le K K_4^2 L.
$$
Choose $L$ large enough to contradict this. For the second
side use the parameters with $B=\pm\sqrt L$, interchanging
the coordinates and reflecting the material. Thus both
supports are bounded on each compact set. Convexity now
gives subsequential locally uniform convergence to finite
convex functions $C,D$.

## Localizing finite changes

Let $W$ be a local closed set limit of used slopes along a
further subsequence. It contains the graph of $B\circ A^{-1}$
by (1), and $C+D\le |q|^2/2$ on $W$. Testing at each of
the selected points and using (3) gives
$$
                 C(x,t)\ge x^2/2,\qquad D(x,t)\ge t^2/2 .
$$

We explain in detail how to apply the [graph proof](GRAPH_LIMIT.md)
when singleton faces at the original limiting normal are
unknown. The following facts replace that hypothesis.

1. Every face in a fixed compact set of rescaled slopes is
   in a bounded rescaled box. Test at unit coordinate offsets
   to bound both horizontal coordinates, then use support
   equality for the height. Thus these **entire** faces tend
   physically to the corresponding selected points. They
   are local material by the same attachment argument, with
   fixed tests strict. Consequently the
   [marked area convergence](QUADRATIC_LIMIT.md#area-and-first-moments-in-the-limit)
   gives the two whole area laws and the mean identity.
   The rim argument excludes atoms and isolated points of $W$.
2. For any one of the compact changes used in the graph proof
   and [the bypass](SLAB_BYPASS.md), the same offset tests bound
   the horizontal coordinates of every lost material point.
   The reason is that every changed inequality has bounded
   rescaled slope and bounded rescaled constant. A violation
   gives the lower bound on its left side, while the original
   true support gives the upper bound. Thus even all losses
   tend physically to the selected points. The transported
   planes at bounded slopes converge to the old planes at
   the limiting normal. Elsewhere the planes are unchanged.
   The [component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
   applies under the original isolated slab assumptions,
   including the inward direction requirement for all
   affected contacts.
3. In the interior of either limiting material domain the
   [fiber comparison](SLAB_LINE.md#a-finite-variation-in-the-line-limit)
   uses only the uniform coercivity on compact inner sets
   obtained from finite convex convergence, and the local
   material identification in item 1. The neighboring old
   graph points are in bounded rescaled boxes by that
   coercivity. The opposite normal bound uses positive hull
   width and convergence to a point on the supporting plane.
   It does not require this plane to have a singleton face.
   Thus the strict heights credited in the comparison still
   join the survivors. The boundary of the convex domain
   is area null, so the bounded loss argument remains valid.

These facts give all the inputs of the graph theorem, including
its two finite changes. Hence $C=x^2/2$ and $D=t^2/2$.
Every subsequence has the same further limit, proving (2).
The limiting conjugate domains are lines, so the area statement
follows from convergence against compactly supported cutoffs.

## Uniform version on specified scales

For example take a separated Lipschitz arc with unit normals
$N(v)$ and selections $P(v),Q(v)$, with strict fixed tests
at a limiting pair. Suppose $v_j$ tends to its parameter.
Let $0<a_j\le b_j\to0$ and take fixed orthonormal frames at
the bases, allowed to depend on $j$. At every scale
$r\in[a_j,b_j]$ suppose that on each fixed bounded range
of $\tau$ the increments from $v_j$ to $v_j+r\tau$, divided
by $r$, differ uniformly by $o(1)$ from
$A_{j,r}(\tau)T_j,B_{j,r}(\tau)U_j$. The functions fix zero
and are increasing with common upper and positive lower
Lipschitz bounds. Then the errors in (2) on any fixed compact
set are uniformly $o(1)$ for **all** those scales, as are the
projected areas divided by $r^2$. A violating choice of scales
would give (1) by compactness on bounded parameter intervals.
There is no condition below $a_j$ or on $b_j/a_j$.

This result controls the order-two terms. It gives no sign
for the remaining width error and by itself does not exclude
separate components.

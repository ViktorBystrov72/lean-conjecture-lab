# Finite turning without continuous tangents

We use [the separated approach](LIPSCHITZ_CONTACTS.md) on an
open interval, [the isolated slab hypotheses](MOVING_SLABS.md#the-local-assumptions)
and strict fixed tests on both selected contacts.
In unit normals write $N=P+Q$, with $P$ on $H$ and $Q$ on
$-H$. Suppose on a subinterval with a bi-Lipschitz parameter
that
$$
       P'=aT,\qquad Q'=bU,\qquad 0<c\le a,b\le C                \tag{1}
$$
almost everywhere. We take unit fields $T,U$ defined up to
null sets. They form an orthonormal frame with $N$ almost
everywhere by [orthogonality](LIPSCHITZ_CONTACTS.md).
In particular $N'=aT+bU$.

**Theorem.** The following are impossible.

1. The fields have representatives of bounded variation on
   an open interval. This includes fields with a dense set of jumps.
2. On an open interval the fields lie almost everywhere in
   sufficiently small fixed cones around two orthogonal vectors,
   and on either open side of the arc the paired area measure
   vanishes locally along the whole interval. The necessary
   smallness of the cones depends just on $c,C$.

In the second assertion at least one of the two sides has to
be empty of area on an open patch. There is no condition on
the other side. Thus, in particular, continuous fields would
require area on both sides of every subarc, including the side
opposite to the approaching continua. There is no differentiability
assumption on the normal arc beyond Lipschitz continuity.
The proof develops [the continuous frame argument](FINITE_TURN.md).
The distinction between an actual nearby test and an arbitrary
normal of a convex hull matters in passing to a uniform estimate.

## Geometry in small cones

In case 1 restrict about a continuity point of BV representatives
to achieve the same cone condition as in case 2. In either case
we can shorten again so that with a fixed orthonormal frame
$T_0,U_0,N_0$ we have
$$
       |T-T_0|+|U-U_0|+|N-N_0|\le\delta
$$
almost everywhere, with $\delta$ as small as required in terms
of $c,C$. For case 2 start with correspondingly smaller cones
and choose the reference frame at a good point of the interval.
Use the chart
$$
   L(t,s)=P(t)+Q(s),\qquad m=\nu(t,s)=L(t,s)/|L(t,s)|.
$$
It is bi-Lipschitz on a short square about the diagonal. In
fact on projecting onto the $T_0,U_0$ plane and using the two
increasing coordinates $\int a,\int b$ it differs from the
identity, up to translation, by a map of Lipschitz constant
$O(\delta)$. This follows by integration on coordinate lines
since on the square $L$ is uniformly close to $N_0$.
Use the orientation in which the approaching continua are
on the side $t>s$, reversing the parameter and both tangents
if needed. The approach still gives allowed
$\nu(x+r,x-r)$ at arbitrarily small positive $r$ for every
interior $x$, by the same crossing restriction as in
[the two charts](MEASURABLE_SPEEDS.md#the-two-charts).

The diagonal support bounds on $P$ hold uniformly,
$$
      c_1 |v-w|^2\le N(v)\cdot(P(v)-P(w))\le C_1 |v-w|^2 ,      \tag{2}
$$
and likewise for $Q$. Indeed integrate
$a(z)(N(v)-N(z))\cdot T(z)$ from $w$ to $v$. Almost everywhere
$N'(\xi)\cdot T(z)$ is between two strict positive bounds.
The same holds with $U(z)$.

The [containing ball estimate](MEASURABLE_SPEEDS.md#containing-balls-and-distant-tests)
holds on compact inner intervals,
$$
            N(v)\cdot(P(v)-p)\ge c_2 |P(v)-p|^2
                     \qquad (p\in H),                          \tag{3}
$$
with its reflection on $-H$. We give details of the two changes
in the triangle proof. If (3) fails one gets displacements of
length $R_j\to0$ and depth $o(R_j^2)$ by shortening segments.
Their unit directions stay a fixed distance from both
$T_0,-T_0$. Otherwise, even for directions in sufficiently
small fixed neighborhoods of these two vectors, testing at
$N(v_j\pm\epsilon R_j)$ with matching sign increases the pairing
with the displacement by at least $c'\epsilon R_j^2$ by (1)
and cone smallness. The available increase is at most
$o(R_j^2)+C_1\epsilon^2 R_j^2$ by (2), impossible for fixed
small $\epsilon$. The neighborhoods here may be chosen in
terms of $c,C$ alone. Since the limiting displacements have
vanishing component along the respective $N(v_j)$ after
division by $R_j$, their $U_0$ components in absolute value
are at least $c'R_j$ after decreasing $\delta$.

The two other vertices, at parameter increments $\pm\lambda R_j$,
now have displacements
$$
           T_0\int_{v_j}^{v_j\pm\lambda R_j} a(z)\,dz
                           +O(\delta\lambda R_j)
$$
and depths $O(\lambda^2 R_j^2)$. Thus in projection perpendicular
to $N(v_j)$ the triangle has area at least $c_3\lambda R_j^2$
and inradius at least $c_4\lambda R_j$, for all small $\lambda$
with $\delta$ fixed sufficiently small independently of $\lambda$.
Indeed the base joining the two selected points is along $T_0$
up to relative error $O(\delta)$, while the altitude is bounded
below by the transverse component just obtained up to $O(\delta R_j)$.
The remaining proof using the half contraction and the area
bound $O((\lambda R_j)^2)$ is unchanged. This proves (3).

## From an empty side to uniform supporting normals

Suppose for now that $\mu$ vanishes on the $t<s$ side locally.
In the following proof one may interchange the sides by
reversing the parameter, without any need for crossings on the
other side. Use a compact inner subinterval. At almost every
$v$ the three derivatives in (1) and the derivative of $N$
exist with the stated values. At each such base **some**
unit support of $H$ at $P(v)$ has
$$
                        m\cdot U(v)\ge\eta>0                    \tag{4}
$$
with a **common** $\eta$. The reflected statement has
$-T(v)$ in place of $U(v)$.

To see this, use the closure of normals from regular points
of the hull near $P(v)$ outside a surface-null set. These
inequalities suffice locally by the Lipschitz graph argument
in [vertex rigidity](VERTEX_RIGIDITY.md#opposite-support-planes-give-a-uniform-bound-on-curvature).
All such nearby points are actual material, with strict fixed
tests. Hence each regular normal is an active moving normal
by attachment. In a fixed radius about $N(v)$ only $t\ge s$
occurs in the closure after exclusion of the null set, by
the zero area assumption. This radius can be uniform on a
shorter interval by compactness.

Put $Z=A U(v)-B T(v)$ with $(A,B)=(a,b)/\sqrt{a^2+b^2}$
at this base. For nearby $m=\nu(t,s)$ from this closure,
$d=|m-N(v)|$, we have
$$
                   m\cdot Z\le o_v(d)-c_5(t-s).
$$
Indeed $N(t)\cdot Z=o_v(|t-v|)$ by ordinary differentiability,
and $L=N(t)-\int_s^t b(u)U(u)\,du$ with $U(u)\cdot Z$ uniformly
positive almost everywhere by the cone condition. Hence for
$m\cdot Z>0$ we have $t-s=o_v(d)$, $|t-v|\asymp d$ and
$|m-N(t)|=o_v(d)$. Therefore
$$
            h_H(m)-m\cdot P(v)\ge m\cdot(P(t)-P(v))
                                 \ge c_6 d^2
$$
by (2), with $h_H$ the unit-normal support. These estimates
are only required at a radius depending on $v$.

Every support at $P(v)$ annihilates $T(v)$. If none in the
chosen closure had positive $U(v)$ component, all supporting
ones away from $N(v)$ would have negative pairing with $Z$,
since the antipode is impossible. Compactness and the preceding
estimates would give
$$
                 P(v)+\epsilon Z-\lambda\epsilon^2 N(v)\in H
$$
for sufficiently small $\epsilon>0$ and fixed $0<\lambda<c_2$.
Indeed away from the small cap there is a uniform margin for
the active directions by their strictly negative pairing with
$Z$, and a positive slack for the other directions outside
a neighborhood of these. Within the cap use
$\epsilon o_v(d)\le c_6d^2+\lambda\epsilon^2/2$ and
$m\cdot N(v)\ge1/2$. This contradicts (3).

Thus a positive second support occurs in the closure.
It cannot be in the **fixed** radius where only $t\ge s$
occurs. In fact
$$
 L(t,s)-N(v)=
      T(v)\int_v^t a+ U(v)\int_v^s b
                        +O(\delta(|t-v|+|s-v|)).
$$
If $m\cdot T(v)=0$, this gives $|t-v|\le K\delta |s-v|$.
Positive $m\cdot U(v)$ then forces $s>v$, so $t<s$.
This argument uses only the small cone bound, even when the
scale of differentiability degenerates. Since the antipode
is uniformly excluded by a fixed interior ball of the hull,
the angle bound proves (4). The reflected proof interchanges
$P,Q$ and reverses the parameter. If it is the $t>s$ side
which has zero area, we obtain (4) with a uniform **negative**
upper bound on $m\cdot U(v)$.

## A one-sided slope inequality

In the $T_0,U_0$ projection write $P$ as the graph $(x,f(x))$.
The coordinate $x(v)$ is increasing and bi-Lipschitz, and
at the good bases
$$
           f'(x(v))= k(v)=\frac{U_0\cdot T(v)}{T_0\cdot T(v)} .
$$
As in [the projection argument](FINITE_TURN.md#from-an-extra-normal-on-an-interval-to-finite-turning),
$U_0-k(v) T_0$ is perpendicular to $T(v)$ with positive
$U(v)$ component bounded away from zero. Thus (4) and (2)
give the following upper inequality at all good bases and
all nearby $x'$,
$$
        f(x')-f(x)-k(v)(x'-x)\le K |x'-x|^2 .                   \tag{5}
$$
Indeed decompose the functional as a bounded positive multiple
of $m$ plus a bounded multiple of $N(v)$ and use support for
the first term. A negative second normal as above gives instead
the lower bound $-K |x'-x|^2$.

In the first case add (5) at two good bases $v<w$ to obtain
$k(w)-k(v)\le K' (w-v)$. In the other case we have the
corresponding lower bound. In each case subtracting a linear
function makes $k$ monotone on a full measure set. Hence it has
a BV representative. The field $T$ is locally a smooth function
of $N$ and $k$ by its two orthogonality equations and the sign
of $T\cdot T_0$. The sign determining $U$ from $T,N$ is fixed
by cone smallness. Thus both fields have BV representatives.
We have reduced assertion 2 to assertion 1.

## Including jumps in the turn

Work in case 1 and return to the orientation with crossings on
$t>s$. Let $\bar T,\bar U$ be the averages of the left and
right limits, agreeing with the continuous values away from
jumps. Write $dT,dU$ for the distributional derivative measures.
There is a finite signed measure $\Omega$ with
$$
             dT=-aN\,dv+\bar U\,d\Omega,\qquad
             dU=-bN\,dv-\bar T\,d\Omega .                       \tag{6}
$$
On the nonatomic parts this follows from the BV product rule
applied to the orthonormality identities, with turn given by
$\bar U\cdot dT$ there. For clarity, the product rule uses
midpoint representatives. On a partition each product difference
is exactly the sum of the increments of each factor times the
endpoint average of the other. Passing to the limit on intervals
with continuity endpoints, using partitions with continuity
vertices and mesh tending to zero, gives the rule by bounded
convergence against the variation measures. At each jump the
endpoint averages of the interval containing it tend to the
two-sided averages. The other points use continuity.
At a jump the two ordered frames in the same plane perpendicular
to $N$ differ by a rotation of small angle $\theta$, positive
from the earlier $T$ towards the earlier $U$. Then
$$
          T^+-T^-=2\tan(\theta/2)\bar U,\qquad
          U^+-U^-=-2\tan(\theta/2)\bar T .
$$
Use $2\tan(\theta/2)$ for the atom of $\Omega$. Its absolute
value is bounded by twice the jump size for the small angles
here, proving finiteness.

For $u>v$ at continuity points,
$$
 T(u)\cdot U(v)=
     \int_{(v,u)}\bar U(z)\cdot U(v)\,d\Omega(z)
          -\int_v^u a(z)N(z)\cdot U(v)\,dz .
$$
The multiplier in the first integral is uniformly positive
and bounded. The subtracted term lies between positive
multiples of $(u-v)^2$. Thus, by inserting this in
[the mixed chord identity](PAIRED_CHORDS.md#an-intrinsic-observation)
and using Fubini, at every allowed radius $r$ about $x$
we obtain
$$
 \int (r^2-(z-x)^2)_+\,d\Omega^+(z)
   \ge c_7 r^4+c_8\int (r^2-(z-x)^2)_+\,d\Omega^-(z).
$$
This is [the kernel estimate](FINITE_TURN.md#the-turning-measure-is-nonnegative)
with $\bar U$ in the inner integral. Endpoints of the integrations
in $u,v$ that coincide with atoms form a length-null set.
The same differentiation argument applies without change.
At $\Omega^-$-almost every $x$ the mass of $\Omega^+$ in each
sufficiently small centered interval is less than $c_8/2$ times
that of $\Omega^-$, by mutual singularity. Integrate those
inequalities in the radius $u$ against $2u\,du$ from zero to
an allowed $r$. This is impossible, so $\Omega\ge0$ including
at the jumps.

Consequently $T(u)\cdot U(v)<0$ for $u<v$ at continuity points,
by integrating (6) backwards and using $N(z)\cdot U(v)<0$ for
$z<v$. The mixed chord identity forbids the entire $t<s$ side.
Its area measure is zero. We can use (4) and the upper bound
(5) at almost every parameter with the original orientation.

Finally take continuity points $v<w$ among the good bases.
Set $E=U_0-k(v)T_0$. Then
$$
 \begin{aligned}
 (k(w)-k(v))T_0\cdot T(w)
   &= E\cdot(T(w)-T(v))\\
   &= \int_{(v,w)} E\cdot\bar U\,d\Omega
                        -\int_v^w a E\cdot N\,dz
    \ge -K''(w-v).
 \end{aligned}
$$
The first integral is nonnegative since $E\cdot\bar U>0$
by cone smallness. Together with (5) this makes $k$ Lipschitz
on a full measure set. Its extension makes $T,U$ Lipschitz
by the same reconstruction as above. Equation (1) is unchanged
almost everywhere. This contradicts the
[measurable speed theorem](MEASURABLE_SPEEDS.md) and proves
both assertions.

The proof requires positive lower speed bounds on an interval.
It does not show that a measurable frame with area on both sides
has any subinterval of finite turning.

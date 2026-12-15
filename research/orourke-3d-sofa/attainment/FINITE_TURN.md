# Finite turning and extra normal directions

Use the [isolated moving slab](MOVING_SLABS.md#the-local-assumptions),
[separated crossings](LIPSCHITZ_CONTACTS.md) and fixed strictness
at the two selected points, as in
[the measurable speed theorem](MEASURABLE_SPEEDS.md).
Write $N=P+Q$ in unit normals, with $P$ on $H$ and $Q$ on
$-H$. We will use
$$
             P'=aT,\qquad Q'=bU,\qquad 0<c\le a,b\le C          \tag{1}
$$
almost everywhere in a bi-Lipschitz parameter. Here $T,U$ are
only **continuous** unit fields unless specified further.
They are orthogonal to one another and to $N$ by the support
properties and the contact velocity theorem.

**Theorem.** The following two situations are impossible.

1. On an open interval, (1) holds with a frame of bounded
   variation and the normal arc has a tangent line at every
   parameter, with the two secants tending to the two opposite
   directions on the line. In particular this excludes a pair
   of $C^1$ contacts with nonzero speeds and finite total
   turning on even one subinterval.
2. On an open interval, (1) holds and at **every** parameter
   at least one of the two selected contacts has a supporting
   normal other than the selected normal. No tangential
   regularity of the normal arc or variation bound on the
   frame is required in this assertion.

The proof first fixes the sign of a **measure** describing
the turn of the frame. In particular its part singular to
length is included. We then use the geometry of the convex
hulls to bound the turn in the other direction.

## A chart requiring only continuity

Work in a short interval around $v_0$. Use
$$
             L(t,s)=P(t)+Q(s),\qquad \nu(t,s)=L(t,s)/|L(t,s)|.
$$
As in [the two charts](MEASURABLE_SPEEDS.md#the-two-charts),
project onto the $T(v_0),U(v_0)$ plane and use the two length
coordinates separately. For $\nu$ the proof works with a
uniform $o(1)$ error in the estimates for the two first
derivatives as the interval shrinks. It does not differentiate
$T,U$. Thus this is a bi-Lipschitz chart. Take the orientation
in which $t>s$ is the approaching side. In particular, at
each $x$ in the interior, there are arbitrarily small $r>0$
with $\nu(x+r,x-r)$ allowed.

The containing ball conclusion (8) of
[the material argument](MEASURABLE_SPEEDS.md#containing-balls-and-distant-tests)
also holds here. Indeed
$$
 c_1|v-w|^2\le N(v)\cdot(P(v)-P(w))\le C_1|v-w|^2
$$
by integrating $a(z)(N(v)-N(z))\cdot T(z)$ from $w$ to $v$.
In this integral $N'(\xi)\cdot T(z)$ is between two strictly
positive bounds almost everywhere on the short interval.
The estimate for $Q$ is the same. These are the diagonal
bounds used in the triangle proof. The projection increments
there have errors $o(\alpha R_j)$ at fixed $\alpha$ by
continuity of the frame, enough for the area and inradius
bounds. Thus uniformly on an interior subinterval we have
$$
           N(v)\cdot(P(v)-z)\ge c_2|P(v)-z|^2\quad(z\in H)       \tag{2}
$$
and its reflection on $-H$. In particular the faces at the
selected normals are singletons.

## The turning measure is nonnegative

Suppose for now that $T,U$ have bounded variation.
Write $\Omega=U\cdot dT$, a finite signed measure with no
atoms since $T$ is continuous. The product rule for continuous
functions of bounded variation gives
$$
 dT=-aN\,dv+U\,d\Omega,\qquad
 dU=-bN\,dv-T\,d\Omega .                                        \tag{3}
$$
One can also obtain the product rule by summing differences
of products on partitions. The sum of products of increments
tends to zero by uniform continuity of one factor and bounded
variation of the other.

For $s<t$, the exact [mixed chord identity](PAIRED_CHORDS.md#an-intrinsic-observation)
reads
$$
 \frac{1-|L(t,s)|^2}{2}
             =\int_s^t a(u)\int_s^u b(v) T(u)\cdot U(v)\,dv\,du .
$$
For $u>v$ use
$$
 T(u)\cdot U(v)=\int_{(v,u)} U(z)\cdot U(v)\,d\Omega(z)
                         -\int_v^u a(z)N(z)\cdot U(v)\,dz .
$$
The subtracted term is between positive multiples of
$(u-v)^2$, since $N'(\xi)\cdot U(v)\ge c'>0$ on this patch
almost everywhere. The first term of the integrated expression
is $\int_{(s,t)} K_{s,t}\,d\Omega$, where by Fubini
$$
 K_{s,t}(z)=
  \left(\int_z^t a(u)\,du\right)
  \left(\int_s^z b(v) U(z)\cdot U(v)\,dv\right).
$$
This is between fixed positive multiples of $(t-z)(z-s)$.
Allowedness of $\nu(t,s)$ requires $|L(t,s)|\le1$ by the
material chord itself. For $s=x-r,t=x+r$ at any of the
available radii it follows that
$$
        \int (r^2-(z-x)^2)_+\,d\Omega^+(z)
        \ \ge\ c_3 r^4+c_4\int (r^2-(z-x)^2)_+\,d\Omega^-(z).   \tag{4}
$$

If the negative variation were nonzero, at almost every point
for it the ratio
$\Omega^+([x-u,x+u])/\Omega^-([x-u,x+u])$ tends to zero
as $u\downarrow0$, by differentiation of measures on the line
and mutual singularity. For such an interior point the same
comparison with any small fixed factor holds for **all**
$0<u\le r$ for sufficiently small $r$. Integrating against
$2u\,du$ gives the same factor for the two integrals in (4).
This is impossible along the available sequence at $x$.
The use of all smaller intervals here avoids any doubling
assumption on the negative part. Thus
$$
                             \Omega\ge0 .                       \tag{5}
$$

It follows that the entire other side $t<s$ is forbidden.
For $u<v$, integrating (3) backwards shows $T(u)\cdot U(v)<0$,
since $N(z)\cdot U(v)<0$ for $z<v$ and $U(z)\cdot U(v)>0$.
The oriented double integral in the chord identity is strictly
negative for $t<s$, giving $|L|>1$ there.

## One more normal on the positive side of the material plane

At $P$ all supporting normals annihilate $T$, by (1) and
continuity, and $-N$ cannot support there. Use the sign of
the component along $U$ to distinguish the two open sides
of $N$ in this plane. At $Q$ use the sign along $-T$.
Call a second normal positive or negative according to these
conventions. This terminology refers to the normal cone of
the **material**, not to the order of the parameters in the
chart $\nu$.

Assume (5). At any $v$ with the tangent property in part 1
of the theorem, both contacts have positive second normals.
To prove this, the oriented unit tangent to $N$ has the
form $A T+B U$ with $A,B>0$ by (1). Put
$Z=A U-B T$ in the frame at $v$. We check the statement
at $P(v)$ and use the reflected coordinates of
[the two charts](MEASURABLE_SPEEDS.md#the-two-charts) for $Q(v)$.

For any nearby used normal $m=\nu(t,s)$, we have $t\ge s$.
Write $d=|m-N(v)|$. Uniformly as $d\downarrow0$,
$$
             m\cdot Z\le o(d)-c(t-s).                            \tag{6}
$$
Indeed $N(t)\cdot Z=o(|t-v|)$ by tangency and
$L=N(t)-\int_s^t b(u)U(u)\,du$. Also
$d\asymp |t-v|+|s-v|$ by the chart property. Whenever
$m\cdot Z>0$, we therefore have $t-s=o(d)$,
$|t-v|\asymp d$ and $|m-N(t)|=o(d)$. In this case
$$
        C_1(m)-m\cdot P(v)
            \ge m\cdot(P(t)-P(v))\ge c_5 d^2                   \tag{7}
$$
by the diagonal estimate above. Here $C_1$ is the true upper
unit-normal support.

If there is no positive second normal, all moving tests
active at $P(v)$ outside a small cap have strictly negative
pairing with $Z$. This follows from their perpendicularity
to $T(v)$ and the exclusion of the antipode. By compactness,
all planes outside the cap and all fixed tests allow
$$
                 z=P(v)+\epsilon Z-\eta\epsilon^2 N(v)
$$
for small $\epsilon>0$ and any fixed $\eta>0$. The near
planes allow it too. For $m\cdot Z\le0$ this is immediate.
Otherwise use (6), (7) and $m\cdot N(v)\ge1/2$. By first
shrinking the cap, the positive part of $\epsilon m\cdot Z$
is bounded by $c_5 d^2+\eta\epsilon^2/2$ by Young's
inequality. The opposite planes near the cap are strict.
The segment from $P(v)$ to $z$ respects all tests. The fixed
tests are strict in a neighborhood and the moving tests are
linear. Taking $\eta<c_2$ violates (2), so $z$ lies outside
$H$. A step toward an interior point of $H$ followed by
a small ball gives a connected feasible gain, just as in
[the displacement argument](SECOND_PLANES.md#a-displacement-at-one-point).
This contradiction proves the assertion. In particular the
argument needs only a tangent at the point, with no quadratic
estimate on the error of the normal arc.

## From an extra normal on an interval to finite turning

There is a useful preliminary observation that does not
assume bounded variation. If every $P(v)$ on an open interval
has a positive second normal with $U$ component at least
$\eta>0$, the turn on a shorter interval has bounded variation
and its measure is bounded **above** by $C\,dv$. A negative
second normal with $U$ component at most $-\eta$ instead
gives bounded variation and a lower bound $-C\,dv$.
The same assertions hold on the reflected side with the
sign convention above.

Here are details. Project $P$ onto the plane with coordinates
along $T(v_0),U(v_0)$, writing the projection locally as
$(x,f(x))$. The increasing coordinate $x$ is bi-Lipschitz in
$v$ by (1), and $f$ is $C^1$ with slope
$$
   k(v)=\frac{T(v)\cdot U(v_0)}{T(v)\cdot T(v_0)} .
$$
For example this follows by taking ratios of increments
using the continuous tangent and positive bounded speed.
The tangent in the projection annihilates the functional
$Y-k(v)X$. On the plane perpendicular to $T(v)$ the vector
$U(v_0)-k(v)T(v_0)$ has $U(v)$ component close to one and
bounded $N(v)$ component. Write the extra supporting normal
as $n_1 N(v)+n_2 U(v)$. The support inequality and the upper
diagonal bound on $N(v)\cdot(P(v)-P(w))$ therefore give
$$
 f(x')-f(x)-f'(x)(x'-x)\le K|x'-x|^2
$$
when $n_2\ge\eta$, and the reverse lower bound with $-K$
when $n_2\le-\eta$. Here $x'=x(w)$. Thus $f(x)-Kx^2$ is
concave in the first case and $f(x)+Kx^2$ is convex in the
second, by the tangent inequalities. This gives bounded
variation of $k$, and $dk\le C\,dv$ or $dk\ge-C\,dv$
respectively.

The unit vector $T$ is a smooth function of $N,k$ locally.
Indeed it annihilates both $N$ and $U(v_0)-k T(v_0)$ and
has positive component along $T(v_0)$. Hence $T,U$ now have
bounded variation. By (3) and the continuous product rule,
$$
 dk=\frac{(U(v_0)-k T(v_0))\cdot U(v)}{T(v)\cdot T(v_0)}
                \,d\Omega
       -a\frac{(U(v_0)-k T(v_0))\cdot N(v)}{T(v)\cdot T(v_0)}
                \,dv .
$$
The multiplier of $d\Omega$ is bounded below by a positive
constant. This proves the preliminary observation.

In particular a uniform positive second normal on an interval
gives $0\le\Omega\le C\,dv$ there by (5). Equation (3) makes
the frame Lipschitz, contradicting the
[measurable speed theorem](MEASURABLE_SPEEDS.md).
Part 1 now follows. Each parameter has a positive second
normal by (6)–(7), so by Baire some interval has a uniform
positive lower bound on the $U$ component. Here the sets
with a normal of component at least $1/j$ are relatively
closed by compactness and continuity of the support relation.

## A negative second normal on an interval

For part 2, the same closed set argument, with two choices
of contact and two signs, gives an interval with a uniform
bound for one sign at one contact. It remains to handle
the negative sign, say at $P$. We already get bounded
variation by the preliminary observation, and hence (5)
and the forbidden side $t<s$.

On an interior interval all directions
$$
                   m(v,r)=\frac{N(v)-r U(v)}{|N(v)-r U(v)|},
                      \qquad 0<r<r_0
$$
support at $P(v)$ for a uniform $r_0>0$, by positive
combinations with the second normal. The image contains
a whole thin open strip on the $t>s$ side. We verify this
without differentiating the frame. Project directions onto
$T(v_0),U(v_0)$ and use coordinates $(x,y)$ there.
The diagonal is an increasing graph $y=f_0(x)$ with
both slope bounds positive and finite by (1). As $r$
increases at fixed $v$, the $y$ derivative of $m(v,r)$
in this projection is close to $-1$ and the $x$ derivative
is uniformly small on the short patch. Thus the relative
height $f_0(x)-y$ increases at a uniform positive rate.
For any sufficiently small prescribed positive height, solve
uniquely for $r$ at each $v$. The solution is continuous
by compactness and uniqueness. Its $x$ projection covers
a shorter interval by the intermediate value theorem. This
is the $t>s$ side, as seen by changing $s$ at fixed $t$
in $\nu(t,s)$.

In this strip the exposed faces are singletons on the curve.
Indeed each normal used is strictly between $N(v)$ and its
second normal, and the first has singleton face by (2).
Thus $\mu$ vanishes on the strip since $P$ has zero surface
area. The diagonal has zero measure by
[the accumulating graph estimate](LIPSCHITZ_CONTACTS.md#localizing-the-estimates-to-a-compact-set)
and the forbidden side has zero measure. Consequently a
neighborhood of an arc point has zero $\mu$ measure. As in
[the regular normal argument](SECOND_PLANES.md#every-neighborhood-receives-area)
this forces second normals on both sides, uniformly on a
shorter interval. In particular there are uniform positive
second normals, already ruled out. This proves part 2.

One consequence is that for a pair as in (1) there is a
dense countable intersection of open sets where **both**
material contacts have a unique supporting normal. With the
tangent assumption of part 1, a surviving frame would have
infinite variation on every open subinterval. This does not
exclude such a frame or force (1) in the general problem.

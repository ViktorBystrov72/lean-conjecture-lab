# A moving pair with measurable speeds

We extend the [exclusion of smooth pairs](SMOOTH_CROSSINGS.md).
Work under the [isolated slab assumptions](MOVING_SLABS.md#the-local-assumptions)
with the [separated crossings](LIPSCHITZ_CONTACTS.md) over a
Lipschitz graph of actual moving normals. All fixed tests are
strict at the two selected contacts on the open subarc in question.
Use unit normals. Write $P=A$, $Q=-B$ for the selected material
points on the hull $H$ and its reflection. Thus $N=P+Q$.

**Theorem.** There is no open subarc with a bi-Lipschitz
parameter in which, almost everywhere,
$$
            P'=a T,\qquad Q'=b U,\qquad
            0<c\le a,b\le C,                                   \tag{1}
$$
where $T,U$ are Lipschitz unit vector fields. In particular
the speeds in (1) need only be measurable. No positive lower
bound on the turning rate of this frame is assumed.

The [selection and orthogonality theorem](LIPSCHITZ_CONTACTS.md)
supplies Lipschitz contacts and almost everywhere orthogonality.
It does not supply (1). The argument here uses (1) on **an
interval**, including the lower bounds up to null sets.

We establish the local geometry below. The other parts of the
proof are [a density estimate](DENSITY_SET.md) on a set which
need not contain intervals and [the comparison with arbitrary
crossings](ROUGH_CROSSINGS.md).

## The two charts

By continuity $T,U,N$ form an orthonormal frame, using also
the support inequalities on the two material curves. With
$\omega=T'\cdot U$ we have almost everywhere
$$
 N'=aT+bU,\qquad T'=-aN+\omega U,\qquad U'=-bN-\omega T .
$$
All coefficients are bounded. Work on a short interval with
room to shorten it several times. Define $M(t,s)$ by
$$
             M\perp T(t),U(s),\qquad |M|=1,\qquad M(v,v)=N(v),
$$
taking the sign near $N$. Also put $L(t,s)=P(t)+Q(s)$,
$\nu(t,s)=L/|L|$. Both $M$ and $\nu$ are bi-Lipschitz
charts after restriction. They give the same two sides of
the diagonal with the same ordering.

Here are details. On an interval of length $\delta$ around
$v_0$, and on lines with the other parameter fixed, we have
almost everywhere
$$
 \begin{aligned}
 M_t &= a(t)T(v_0)+O(\delta),&
 M_s &= b(s)U(v_0)+O(\delta).
 \end{aligned}
$$
Indeed $M_t\cdot T(t)=-M\cdot T'(t)=a(t)+O(\delta)$,
$M_t\perp M,U(s)$, and similarly for $M_s$. Normalizing $L$
gives the same bounds. Project onto $T(v_0),U(v_0)$ and use
coordinates $\int a(t)\,dt,\int b(s)\,ds$ separately in the
domain. The projected maps differ from the identity by a
map of Lipschitz constant $O(\delta)$, by integration along
coordinate lines. This proves the assertion about the charts,
including openness in the interior, for example by contraction
on small closed balls. Their transition in these coordinates
also differs from the identity by a map of small Lipschitz
constant and fixes the diagonal curve pointwise. To check sides,
compare $(t,s)$ with $(s,s)$. The first coordinate changes
by a quantity with the sign of $t-s$ and magnitude bounded
below by $c'|t-s|$, while the second changes by at most
$C'\delta |t-s|$. Inverting the two length coordinates
gives the claimed ordering.

Write
$$
          x=(t+s)/2,\quad h=t-s,\quad m=M(t,s).
$$
On the short patch one has, uniformly,
$$
 \begin{aligned}
 c_1(t-r)^2&\le m\cdot(P(t)-P(r))\le C_1(t-r)^2,\\
 c_1(s-r)^2&\le m\cdot(Q(s)-Q(r))\le C_1(s-r)^2 .                \tag{2}
 \end{aligned}
$$
For the first inequality integrate $T'(z)\cdot m$ from
$t$ to the running parameter, then integrate against $a$.
The integrand in the first integral is bounded above by a
strictly negative constant and bounded below. The second
estimate uses $U$. At fixed $t$,
$$
       \frac{M(t,t-h)}{M(t,t-h)\cdot N(t)}=N(t)-\rho_t(h)U(t)
                                                                    \tag{3}
$$
with $\rho_t(0)=0$ and $c_2\le\rho_t'\le C_2$ almost everywhere
by the estimates for $M_s$. All these results apply to the
other side under reflection. Explicitly use
$$
 \begin{aligned}
  P^*(v)&=Q(-v),& Q^*(v)&=P(-v),\\
  T^*(v)&=-U(-v),& U^*(v)&=-T(-v),& N^*(v)&=N(-v).
 \end{aligned}
$$
The positive speeds exchange places at the reversed parameter,
$\omega^*(v)=\omega(-v)$, and $M^*(t,s)=M(-s,-t)$.
The sign of a cross product used to build $M$ must be chosen
again by the diagonal condition.

## Support excesses and the sign of turning

Denote the support functions of $H,-H$ at $m$ by $C_1(m),D_1(m)$.
Set
$$
 X=C_1(m)-m\cdot P(t),\qquad Y=D_1(m)-m\cdot Q(s),\qquad
 \Phi=1-m\cdot L .
$$
Here $X,Y\ge0$, and allowedness means $g=X+Y-\Phi\le0$.
We have
$$
 |L-m|\le C |h|^2,\qquad
 \Phi=\int_s^t\int_s^u a(u)b(v) T(u)\cdot U(v)\,dv\,du
                   +O(h^4).                                    \tag{4}
$$
Indeed the [mixed chord identity](PAIRED_CHORDS.md#an-intrinsic-observation)
uses just integration of absolutely continuous functions.
It gives $1-|L|^2=O(|h|^3)$ by the Lipschitz bound for the
frame. The components of $L$ against $T(t),U(s)$ are $O(h^2)$
by integration of $Q',P'$ respectively. These vectors are
uniformly independent in $m^\perp$. Thus $|L-m|=O(h^2)$ and
$2\Phi=1-|L|^2+|L-m|^2$, proving (4).

Use the orientation of the parameter for which the approaching
continua are on the side $h>0$. This is possible by the chart
property, reversing the parameter and the signs of both tangents
if needed. Over every shorter interval the continua still give
crossings with uniformly small positive height. In fact one may
first restrict in the original chart to a slightly larger
subinterval. The ends then project beyond the two ends of the
desired interval in $x$, and one restricts once more by connected
crossing of a closed strip, as in the selection theorem.
In particular, for every interior $x$ there are allowed points at
arbitrarily small positive heights. There are also strictly
forbidden points at arbitrarily small positive heights on that
same vertical, by local separation.

At a simultaneous Lebesgue point $y$ of $a,b,\omega$, as
$h\downarrow0$,
$$
          \Phi/h^3\longrightarrow a(y)b(y)\omega(y)/6
                   \qquad (|x-y|\le K h)                       \tag{5}
$$
for any fixed $K$. To see this, write
$$
 T(u)\cdot U(v)=
   \int_v^u \big(-a(z)N(z)\cdot U(v)+\omega(z)U(z)\cdot U(v)\big)\,dz .
$$
The $N$ term is $O(h^2)$ and the other integral equals
$\omega(y)(u-v)+o(h)$ uniformly in this range. Replacing
$a,b$ in the outer integrals by their values at $y$ costs
$o(h^3)$ by the same mean oscillation bound. The remaining
triangle integral of $u-v$ is $h^3/6$. Hence $\omega\ge0$
almost everywhere by allowed vertical approaches. For $h>0$
the integral for $T(u)\cdot U(v)$ with $u>v$ is bounded
below by $-C(u-v)^2$ and above by $C(u-v)$. Thus
$$
                       -C h^4\le\Phi\le C h^3 .                 \tag{6}
$$

For $u<v$ we have $T(u)\cdot U(v)<0$. Indeed
$N'(z)\cdot U(v)\ge c'>0$ almost everywhere on the short
interval, so $N(z)\cdot U(v)\le-c'(v-z)$ at $z<v$.
The integral from $v$ to $u$ is then strictly negative.
Consequently $|L(t,s)|>1$ for $t<s$ by the **exact** squared
chord identity. Its direction $\nu(t,s)$ is forbidden by
that chord. The transition between the charts proves that
all $h<0$ in a smaller $M$ patch are forbidden. If $\omega=0$
almost everywhere on an open interval then $T(u)\cdot U(v)<0$
also for $u>v$ there, by the same calculation with the signs
of the integral and the $N$ term reversed. This would forbid
both sides on a smaller interval, which is impossible.

It follows that in **every** interior interval we can take
a compact set $G$ of positive length and $\lambda>0$ with
$$
          \Phi(x,h)\ge \lambda h^3
          \quad (0<h<h_0,\ \operatorname{dist}(x,G)\le 2h).      \tag{7}
$$
Use the positive-measure set of Lebesgue points with
$\omega$ bounded below by a positive constant, (5) with
$K=2$, and restriction to a common $h_0$ by countable union
and inner regularity. The conditions are measurable by
continuity of $\Phi$ at positive heights.

## Containing balls and distant tests

There are uniform containing ball estimates
$$
             N(v)\cdot(P(v)-z)\ge c_3 |P(v)-z|^2
                           \quad(z\in H),                       \tag{8}
$$
and their reflections. We give the changes to the
[triangle proof](SLAB_CURVES.md#a-quadratic-upper-support-estimate).
The projected area bound $\mu(B_r)\le C r^2$ at arc points
uses only the Lipschitz bounds in the original graph, as in
[the localization proof](LIPSCHITZ_CONTACTS.md#localizing-the-estimates-to-a-compact-set).
The diagonal has zero measure there. On the tangent plane at
$N(v)$ project displacements from $P(v)$ orthogonally and use
$N(v)$ as depth axis. These projections give the same area
bound up to a uniform constant on small caps, by the bounded
ratios of normal components.

If (8) fails take points with projected distances $R_j\to0$
and depths $o(R_j^2)$, shortening segments as in the triangle
proof. The full displacements have the same limiting unit
direction as the projected displacements. In the moving frame
that direction cannot be $\pm T(v_j)$, in the sense that its
$U(v_j)$ component stays bounded away from zero along a
subsequence. In fact a limit $\pm T$ would violate the
support at $N(v_j\pm\epsilon R_j)$ with the matching sign.
The normal increment paired with the displacement is at
least $c\epsilon R_j^2+o(R_j^2)$, using $N'=aT+bU$ and
the Lipschitz frame, whereas the available depth and the
support change relative to $P(v_j)$ are bounded by
$o(R_j^2)+C\epsilon^2 R_j^2$ by (2). Fix $\epsilon$ small.

The two other vertices of the triangle, from increments
$\pm\alpha R_j$, now project to
$$
         T(v_j)\int_{v_j}^{v_j\pm\alpha R_j} a(z)\,dz
                            +O(\alpha^2 R_j^2).
$$
Their depths are $O(\alpha^2 R_j^2)$ by (2). Thus for fixed
small $\alpha>0$ the triangle has area at least
$c\alpha R_j^2$ and inradius at least $c'\alpha R_j$ for
all late $j$, with constants independent of $\alpha$.
On its half contraction about the incenter all depth
subgradients have size $O(\alpha R_j)$ by convexity. The
regular points there contribute that projected area to the
moving measure within $O(\alpha R_j)$ of $N(v_j)$, by fixed
strictness and local filling as in the triangle proof. This
contradicts the area bound for small $\alpha$. This proves
(8) and in particular gives singleton faces along the arc.

We can shorten once more so that for small $B\ge0$ and
$|D|\le c_4 B$ the points
$$
                       z=P(\tau)-B U(\tau)-D N(\tau)             \tag{9}
$$
satisfy all fixed tests and all moving tests outside a
small normal chart. The reflected assertion holds on the
same interval. Here and below (9) is a bi-Lipschitz chart
on a full small box allowing both signs of $B,D$. Use
$\int a$ as the first variable and integrate first derivatives
along coordinate lines. As in the proof for $M$, the map
differs from a fixed orthogonal map and a translation by a
map of small Lipschitz constant. The two physical charts
can be chosen disjoint.

For the claim about distant tests it suffices to find a
parameter with **no** supporting normal strictly on the
$-U$ side at $P$, and none strictly on the $+T$ side at
$Q$. At $P$ every supporting normal annihilates $T$ by
the two-sided increments in (1). At $Q$ it annihilates $U$.
The antipodes of $N$ cannot support at these contacts.
Thus, away from the chart, every active outward normal
at the chosen $P$ has strictly positive $U$ component.
Compactness gives this sign with a uniform margin or
strict slack, on a shorter interval. This proves the wedge
claim for some $c_4>0$, using support at $P(\tau)$. The
reflected proof is the same.

To find the parameter, first observe that every neighborhood
of every arc point receives positive $\mu$ measure. Otherwise
apply [generation by regular normals](SECOND_PLANES.md#every-neighborhood-receives-area)
on a smaller disk of zero measure. The proof there needs only
strict fixed tests, local filling and the two perpendicularity
statements just proved. In each of the two normal planes the
generating directions stay uniformly away from $N$, and
their positive cone contains $N$. Thus on a short subarc
there are supporting normals a uniform angle on both sides
of $N$ in each plane. By (3) and reflection this gives
$X=Y=0$ throughout a small strip $h>0$ there. At a point
of (7) the whole small positive vertical would be allowed,
contrary to separation.

Now the parameters with a supporting normal on the $-U$
side at $P$ are a countable union of closed sets, using
$m\cdot U\le-1/j$ on the unit supporting normals.
If one contained an interval, then $X=0$ throughout
a small strip $h>0$ there. In this open strip the support
equals that of the curve by (2), with a unique maximizer
on the curve. Consequently all faces there are singletons
on this curve, by equality of the support functions on
an open set of directions. Its area is zero, so the strip
has zero $\mu$ measure. The diagonal and the forbidden
side also have zero measure. This contradicts the preceding
observation. The same applies at $Q$. The Baire theorem
gives a parameter outside both exceptional sets.
This proves the asserted uniform localization.

## Material estimates

If $h>0$ and $z\in H$ has $m\cdot(z-P(t))\ge0$, put
$B_1=-U(t)\cdot(z-P(t))$. By (3), (8),
$$
 B_1\ge0,\qquad |z-P(t)|^2\le C h B_1,\qquad |z-P(t)|\le Ch.
$$
In (9) this gives $|\tau-t|^2+B^2+D^2\le C h B_1$.
Moreover
$$
                  |B-B_1|\le C h B_1
$$
by the Lipschitz frame, orthogonality at $t$, and
$U(t)\cdot(P(\tau)-P(t))=O((\tau-t)^2)$. In particular
$B\ge0$ without requiring an extra supporting plane.
Since $D\ge0$ at old material by diagonal support, (2)
gives
$$
        D\le C h B,\qquad |\tau-t|\le C\sqrt{hB}.
$$
If $m\cdot(z-P(t))\ge\zeta h^3$ with fixed $\zeta>0$,
then $B\ge c_\zeta h^2$ also, by (3).

For a proposed addition in (9) with $D=-d<0$, a sufficient
inequality for a true test at $m'=M(t',s')$, $h'\ge0$, is
$$
         C B(h'+|t'-\tau|)+d\le X(t',s')+c_5(t'-\tau)^2.        \tag{10}
$$
This follows from (2) and the Lipschitz estimate for
$m'\cdot U(\tau)$. Use the assigned excess in place of
$X$ for new planes. We use (10) on the shortened interval
and its reflected version throughout the two comparisons
below. All added points tend to the chosen contacts, where
the fixed tests have uniform slack. The
[local component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
ensures that the net volume test applies to these points.

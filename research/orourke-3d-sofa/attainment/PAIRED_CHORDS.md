# Two contact curves and the case of vanishing transverse coefficient

We give an intrinsic test for the coefficient $\Delta$ in the
[contact curve estimate](SLAB_CURVES.md). It uses actual material
chords between **different** pairs of contacts. The first part
is independent of optimality and of the slab variation. The
application explains when the strict sign in
[the strip comparison](CURVE_STRIPS.md) follows from regularity.

## An intrinsic observation

Let $A,B$ be two $C^2$ material curves in a compact set $P$,
on an open interval of parameters, and suppose
$$
 N=A-B\in\mathbb S^2,\qquad
 A'\cdot N=B'\cdot N=0,\qquad A'\ne0,\quad B'\ne0.
$$
Assume $N$ supports $P$ at $A$ and $-N$ supports $P$ at $B$.
In particular $P$ has width one at $N$. Call a unit direction
allowed if its width on $P$ is at most one.

Suppose on an open subinterval
$$
                           A'\cdot B'=0.                         \tag{1}
$$
There is a smaller open subinterval and an open one-sided
neighborhood of its normal arc **entirely forbidden** to the
width test. More precisely write
$$
 A'=a T,\qquad -B'=b U,\qquad a,b>0,\qquad
                  \omega=T'\cdot U .
$$
If $\omega$ is nonzero at a point, one side is forbidden locally
there, with side specified below. If $\omega$ vanishes on an
open subinterval, *both* sides are forbidden locally throughout
that subinterval.

Indeed $T,U,N$ form an orthonormal frame and
$$
 N'=a T+b U,\qquad T'=-a N+\omega U,\qquad U'=-b N-\omega T.
$$
Define
$$
       L(t,s)=A(t)-B(s),\qquad \nu(t,s)=L(t,s)/|L(t,s)|.
$$
At a diagonal pair $(s,s)$ the two derivatives of $\nu$ are
$aT,bU$, linearly independent. Thus $\nu$ is a local change
of coordinates by the inverse function theorem. The diagonal
maps to the normal arc. A neighboring half with $t>s$ maps
to one side, and $t<s$ to the other. All that is needed to
exclude a side is $|L|>1$ there, since this chord gives that
much width in its own direction.

Differentiating the squared chord length with respect to $t$,
using $A'(t)\cdot N(t)=0$, and integrating gives
$$
 |L(t,s)|^2-1
 =-2\int_s^t\!\int_s^u a(u)b(v)\,T(u)\cdot U(v)\,dv\,du.           \tag{2}
$$
For $\omega(s)\ne0$ the inner product is
$\omega(s)(u-v)+o(|u-v|)$ locally at $s$. This follows by
integrating $T'$ with $U(v)$ fixed. Thus
$$
 |L(t,s)|^2-1
       =-a(s)b(s)\omega(s)(t-s)^3/3+o(|t-s|^3).
$$
On a smaller neighborhood with $\omega$ of fixed strict sign,
one can use the uniform sign of $T'(r)\cdot U(v)$ instead of
the expansion. The side $\omega(s)(t-s)<0$ is forbidden.

If $\omega=0$ throughout a neighborhood, then
$$
       T(u)\cdot U(v)=
         -\int_v^u a(r)\int_v^r N'(z)\cdot U(v)\,dz\,dr < 0
               \qquad (u\ne v)
$$
for nearby parameters. This follows since $N'(v)\cdot U(v)=b(v)>0$;
the two oriented integrals have the same net sign on either side.
Substitution in (2) proves the two-sided exclusion. In particular
a family of normals approached from both sides at every point of
an arc cannot satisfy (1) on any open subarc.

## Relation to the slope chart

In the notation of [the growth estimate](SLAB_CURVES.md) take
$$
 A=(u,C(p)-p\cdot u),\qquad B=(-v,-D(p)+p\cdot v),\qquad
 N=(p,1)/w(p).
$$
The equations there give $A-B=N$, and
$A'=(u',-p\cdot u')$, $-B'=(v',-p\cdot v')$ are perpendicular
to $N$. Suppose the contact curves are $C^2$ and the positive
tangential derivatives in (2) of that note hold. Write
$H=\nabla^2 w(p)$ and $e=p'$. We have
$$
 H^{-1}=w(p)(I+pp^T),\qquad
 M=\frac{u'(u')^T}{e\cdot u'}+\frac{v'(v')^T}{e\cdot v'},
 \qquad (H-M)e=0 .
$$
Thus $\Delta=0$ if and only if $H=M$: the remaining entry
of the symmetric form in the basis $e,n$ is $\Delta$.
If $H=M$, the vectors $u',v'$ are independent and the
factorization of $M$ gives $(u')^TH^{-1}v'=0$. Conversely
this orthogonality together with $He=u'+v'$ gives
$(u')^T H^{-1}u'=e\cdot u'$ and the corresponding equation
for $v'$, proving $H=M$. Since
$$
                  (u')^TH^{-1}v'=-w(p) A'\cdot B',
$$
the vanishing condition is exactly (1).

## When one-sided exclusion is incompatible with a regular contact

Assume now the hypotheses of the growth estimate on an open
interval. In particular (5) there implies the two supporting
faces of the hull at each of the given normals are singletons.
Suppose $f$ has locally Lipschitz derivative. If one side of
the normal graph is forbidden in a neighborhood of a parameter,
**both selected contacts must have other supporting normals**
at that parameter.

For example suppose the side below the graph is forbidden.
Write $p=p(s_0)$ and let
$\chi=(-f'(s_0),1)$ so that $\chi\cdot e=0$. Suppose
the upper selected point $A$ is regular for the hull. In the
plane with normal $(p,1)$ change its projection from $u$ to
$u-\epsilon\chi$, for small $\epsilon>0$, adjusting its last
coordinate to keep $z+p\cdot X=C(p)$. For a nearby allowed
slope $q=(s,t)$ we have $t\ge f(s)$. The increment of the
tested form at this displaced point is
$$
       -\epsilon\,\chi\cdot(q-p)
       \le K\epsilon |s-s_0|^2 .
$$
Whenever this is positive the vertical displacement of $q$
from the graph is at most $K|s-s_0|^2$, by the Taylor estimate
for $f$. In that case the old upper margin of $A$ at $q$
is at least $c|s-s_0|^2$. Indeed use the support at $A(s)$,
subtract the tested value at $A(s_0)$ and use (7) of the
growth estimate at $p(s)$. Changing $p(s)$ to $q$ adds
$(q-p(s))\cdot(u(s)-u(s_0))=O(|s-s_0|^3)$.
This proves the upper tests on the displaced point.

The nearby lower planes are strict, and all other planes away
from the normal have uniform slack at $A$ by regularity and
compactness. The fixed tests are strict by assumption. Thus
the displacement segment is feasible for the original trace.
At its new endpoint a small inward displacement and a small
ball attach, staying feasible. To see this, use the strict
inward direction for the nearby upper planes, and the uniform
slack in the remaining tests. The new endpoint is outside the
original body because the upper face was a singleton. By
closedness the attached ball can add positive volume, which
contradicts maximality. Reflection gives the same result at
the lower contact, and changing the sign of $\chi$ handles
exclusion above the graph.

Consequently, if allowed vertical approaches exist throughout
the parameter interval and at least one of each pair of contacts
is regular, $\Delta>0$ on an open dense set there. Indeed it
is continuous and nonnegative, and any open interval where
it vanished would have a one-sided exclusion by (2). Here we
assume the indicated $C^2$ contact regularity and the local
Lipschitz derivative bound for $f$. For applications to the
strip comparison one can restrict to a smaller closed interval
of strict positivity. The [crosscut argument](SLAB_CROSSCUTS.md)
then excludes accumulating components without a Lipschitz bound
on the gaps. The [extra plane test](SECOND_PLANES.md) treats
the remaining smooth case with two nonzero velocities and
singular contacts.

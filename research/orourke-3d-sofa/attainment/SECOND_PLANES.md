# Additional supporting planes on a smooth limiting arc

Consider the [accumulating graph](LIPSCHITZ_CONTACTS.md) in the
[isolated slab setting](MOVING_SLABS.md#the-local-assumptions).
Assume on an open subarc that the selected material points $A,B$
are $C^2$, their speeds are positive, and the fixed tests are
strict there. All conclusions below are necessary conditions on
this subarc. The first variation and the comparison with other
motions are both important.

Use actual **unit** normals and write $P=A$, $Q=-B$. Thus $P$
is on the convex hull $H$ of the body and $Q$ on its reflection
$-H$. The normal
$$
                N=P+Q
$$
supports both hulls at the indicated points. Each supporting
face there is a singleton by the [quadratic estimate](SLAB_CURVES.md#a-quadratic-upper-support-estimate).
That estimate applies since the velocities are orthogonal almost
everywhere by the [contact velocity theorem](LIPSCHITZ_CONTACTS.md),
hence everywhere by continuity. In fact $N'\cdot P'=|P'|^2$
and $N'\cdot Q'=|Q'|^2$, giving the two strict tangential
inequalities in the estimate. One may take the original graph
parameter or its negative.

Write
$$
  P'=aT,\qquad Q'=bU,\qquad \omega=T'\cdot U,\qquad a,b>0 .
$$
The frame $T,U,N$ is orthonormal. The [mixed chords](PAIRED_CHORDS.md#an-intrinsic-observation)
show that $\omega$ cannot vanish throughout any open interval,
since then both sides would be forbidden. On a smaller interval
assume $\omega>0$, reversing the parameter and both unit tangents
if necessary.

**Theorem.** At each parameter $v$ there are actual moving support
planes, distinct from the planes at $N(v)$, with outward normals
on the indicated hulls
$$
 \begin{aligned}
   m_P&=\cos\theta\,N+\sin\theta\,U,&
            0<\theta&\le\arctan(a/\omega),\\
   m_Q&=\cos\psi\,N-\sin\psi\,T,&
            0<\psi&\le\arctan(b/\omega).                         \tag{1}
 \end{aligned}
$$
Both angles are bounded away from zero on compact subintervals.
For the physical contact $B$ the outward normal is $-m_Q$.
The extra planes in (1) point to the locally **forbidden** side of
the normal arc. The rays in (1) describe initial directions,
and the extra normals themselves have width at most one.

Every point of the arc belongs to the support of the common
projected-area measure $\mu$, although the arc itself has zero
$\mu$ measure. On a dense countable intersection of relatively open
sets, $N(v)$ is an extreme ray of **each** of the two normal cones.
Here a normal cone includes the zero vector and all nonnegative
multiples of supporting normals at the point in question.

## Directions adapted to the two contacts

Use the unit vector $M(t,s)$ perpendicular to $T(t)$ and $U(s)$,
with sign chosen near the diagonal so $M(v,v)=N(v)$. The frame
equations give
$$
    M_t(v,v)=a(v)T(v),\qquad M_s(v,v)=b(v)U(v).
$$
It is a $C^1$ chart locally by the inverse function theorem.
On the short interval under consideration the maximum of
$M(t,s)\cdot P(r)$ is at $r=t$, and that of $M(t,s)\cdot Q(r)$
at $r=s$. Indeed the first derivatives there vanish, and the
second derivatives are strictly negative throughout the small
patch, since $N\cdot P''=-a^2$ and $N\cdot Q''=-b^2$ on the
diagonal. Use a slightly extended interval for these maxima.

Denote the two maxima by $C_0(M),D_0(M)$ and the actual unit-normal
support functions by $C_1(M),D_1(M)$. Then
$$
 \begin{aligned}
   X &= C_1-C_0\ge0,\qquad Y=D_1-D_0\ge0,\\
   \Phi &= 1-C_0-D_0
         =\frac{a(s)b(s)\omega(s)}6(t-s)^3+o(|t-s|^3).             \tag{2}
 \end{aligned}
$$
To see the last expansion, set $L=P(t)+Q(s)$.
The chord computation gives
$1-|L|^2=a(s)b(s)\omega(s)(t-s)^3/3+o(|t-s|^3)$.
Also $L\cdot T(t)=O((t-s)^2)$ by integrating $Q'$ from $t$
to $s$ and using $T(t)\cdot U(t)=0$. The same bound for
$L\cdot U(s)$ follows by integrating $P'$. Since the two tangent
vectors remain uniformly independent and perpendicular to $M$,
$$
                    0\le |L|-M\cdot L=O(|t-s|^4).
$$
This proves (2) with uniform errors on compact subintervals.
In particular every used or allowed nearby direction has $t\ge s$
and satisfies
$$
                        X+Y\le\Phi\le K(t-s)^3 .                 \tag{3}
$$
The normal graph separating the two sides is the diagonal.
In the original slope chart the approaching side must be $t>s$ in
these new coordinates. For example, the positive transverse direction
there is detected by pairing a displacement of $M$ with $bT-aU$.

## A displacement at one point

Fix $v$ and put $Z=a(v)U(v)-b(v)T(v)$. It is perpendicular to
both $N(v)$ and $N'(v)$. We show that some actual moving test
active at $P(v)$ has outward normal $m$ with $m\cdot Z>0$.
The same argument at $Q(v)$ uses the **same** $Z$ on the reflected
hull.

Every unit supporting normal at $P(v)$ annihilates $T(v)$, by
testing the material curve on both sides of $v$. Consequently
a supporting normal with $m\cdot Z=0$ must be $N(v)$, since
its antipode cannot support at the same point of a full-dimensional
hull. Suppose all actual moving normals there satisfy $m\cdot Z\le0$.
Away from a neighborhood of $N(v)$ the small displacement
$P(v)+\epsilon Z$ respects every moving test. Indeed any sequence
of violations at $\epsilon\downarrow0$ would converge along a
subsequence to an active normal with nonnegative pairing outside
that neighborhood. All fixed tests have slack.

For a moving normal near $N(v)$ write $m=M(t,s)$, $t\ge s$.
For some $c,K>0$,
$$
 \begin{aligned}
   m\cdot Z &\le K(t-v)^2-c(t-s),\\
   C_1(m)-m\cdot P(v) &\ge c(t-v)^2 .
 \end{aligned}                                                   \tag{4}
$$
Indeed $N(t)\cdot Z=O((t-v)^2)$ and $M_s\cdot Z$ stays positive
near $(v,v)$. The second inequality follows by comparison with
$P(t)$ and the strict second derivative of $m\cdot P(r)$.
Thus the displacement respects the near planes too. At $Q$ use
$N(s)$ and $M_t\cdot Z<0$, obtaining the inequalities with
$s-v$ and the second support. This proves feasibility along
the small segment in either argument.

The segment remains in the original support plane and leaves
the singleton face immediately. A small ball can attach after
an inward displacement at its new endpoint. In detail, in a
neighborhood of the original contact all fixed tests are strict.
Every moving plane is a supporting inequality of the hull.
Moving a little towards an interior point of the hull gives
uniform strict inequalities on these planes, while staying in
this neighborhood and outside the hull for a sufficiently short
move. The segment, the inward step and a small ball would increase
the volume of a connected feasible body, contradicting maximality.
This proves the positive pairing for an actual plane on each side.

For $P$ write this normal as $\cos\theta N+\sin\theta U$ with
$0<\theta<\pi$. The necessary second derivative inequality
$m\cdot P''\le0$ gives
$$
                  -a\cos\theta+\omega\sin\theta\le0 .
$$
In particular $\theta<\pi/2$ and the upper bound in (1) follows.
For $Q$ the same proof uses $U'=-bN-\omega T$ and gives (1).

For the uniform lower bound, if a sequence had $\theta\to0$
on a compact subinterval, the corresponding $m_P$ would be
$M(v,s)$ with $s>v$ for late terms. In fact $m_P\cdot T(v)=0$,
so the unique maximizing curve parameter for $P$ is $v$,
and $M_s(v,v)=bU$ gives the sign. This contradicts (3).
For $m_Q$ the parameters have $s=v,\ t<v$. All chart statements
can be made on a fixed patch after taking a converging subsequence.

In particular for $t<s$ sufficiently close on compact subintervals,
$$
                      X(M(t,s))=Y(M(t,s))=0.                    \tag{5}
$$
For $P(t)$ the vector $M(t,s)$ lies between $N(t)$ and its
extra normal in (1), in their two-dimensional positive cone.
For $Q(s)$ it lies between $N(s)$ and its extra normal.
Such combinations remain supporting normals at the same point.

## Every neighborhood receives area

We use the following elementary observation about a convex body
$K$. At any boundary point $x$, the normal cone is generated by
limits of unit normals at regular surface points tending to $x$.
The regular points can be taken outside a specified surface-null
set. To justify this, use the direction from $x$ to an interior
ball as a local vertical axis. The boundary is the graph of a
convex Lipschitz function on an open base, with all outward normals
having strictly negative vertical component bounded away from zero.
Its subdifferential at the base of $x$ is the convex hull of limits
of gradients at nearby differentiability points outside any given
null set. Indeed these limits are subgradients. Strict separation
of another subgradient would bound all good directional derivatives
nearby by a constant strictly less than its pairing with that
direction. Integrate on almost every parallel segment by Fubini
and continuity on lines, then pass to the segment from the base
point. This contradicts the subgradient inequality. The graph
parametrization and projection preserve null sets here. Passing
from gradients to normals proves the observation.

If $\mu$ vanished on an open disk about $N(v)$ in the chart, take
a smaller closed disk inside it. On a short subarc around $v$,
the two contacts are free of fixed tests. Near either one the hull
coincides with material, by the [attachment argument](SLAB_CURVES.md#a-quadratic-upper-support-estimate).
At regular surface points there an actual moving plane must be
active, since otherwise a ball could be attached. Thus the surface
points with regular normals in the disk have area zero on both
hulls, using the two equal projected-area measures and the bounded
chart area factor. Apply the preceding observation excluding those
points.

At each of the selected $P$ on this short arc the generating
normal limits lie in the plane perpendicular to $T$ and stay
uniformly away from $N$. Their positive cone contains $N$.
There must therefore be supporting normals on **both** sides of
$N$ in this plane. The angular gaps thus obtained are uniform
after shortening the arc, since the arc stays in the interior of
the disk and all supporting directions have positive pairing
with the vector from a fixed interior point to the contact,
bounded below by the radius of an interior ball.
The same conclusion holds at $Q$, using $U$ in place of $T$.

For all $t>s$ sufficiently near this diagonal we now have
$C_1=C_0$ and $D_1=D_0$, just as in (5) but using the opposite
rays. By (2) a whole open side is strictly allowed. This contradicts
separation from the approaching continua. Thus every neighborhood
of $N(v)$ receives positive $\mu$ measure. The diagonal itself
receives zero by the [two-direction argument](SLAB_CURVES.md#setup),
and the forbidden side receives none.

Finally if $N(v)$ is a nonextreme ray of the normal cone on $P$,
there is a second normal on the side $-U$ there. Such parameters
are a countable union of closed sets, by imposing a lower bound
$1/j$ on the angle and using compactness. No such closed set
contains a nonempty interval. Otherwise $C_1=C_0$ throughout a
small open strip on the approaching side, and **also** on the
forbidden side by (5). The support function there would be that
of the selected curve alone. Its projected faces in the chart
are singletons on the projected curve, an area-null set. Thus
$\mu$ would vanish on a neighborhood, a contradiction. Repeat
for $Q$ and apply the Baire theorem. This proves the last claim.

The conclusion requires neither a smooth parametrization of any
approaching set nor a positive surface density on the arc. It
does require the smooth nonstationary pair and the local moving
slab hypotheses. In particular the two extra planes alone do
not contradict the corridor tests.

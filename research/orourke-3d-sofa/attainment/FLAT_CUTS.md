# Two cuts and a contraction on the second graph

Use hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement),
with $\kappa_1=k\ne0$, $\kappa_2=0$. Use the signed extreme height
difference $D$ of [the second row](FLAT_CHARGE.md). Suppose
$$
                        0<b=kD\le1,\qquad a_*=1-b.
$$
Fix a sign $\sigma$, put $u=\sigma v>0$, $Q=\sigma q_2$, and use
$W_i(u)$ on this sign from [the two profiles](SMALL_MARGIN.md#the-two-profiles).
No inward directions at the thresholds are assumed.

**Theorem.** For each fixed $\eta>0$, at differentiability points
of the second free outer graph with positive slope $u\to0$ and
$W_1(u),W_2(u)\ge\eta u^2$,
$$
                          Q/u=a_*+o(1).                         \tag{1}
$$
Here $Q$ is the horizontal coordinate on the graph. The estimate
is uniform and also holds on the closure of the data at such
points. Thus the [mean constraint](FLAT_CHARGE.md#a-gap-in-the-possible-margins)
becomes a constraint on individual graph points, including points
in small parts of a face. There may be additional rotations on the
trace with no exposed plane. For $b>1$ the mean constraint already
excludes these differentiability points.

When $0<b<1$, a first margin on both signs forces **both** inverse
height functions of the second row to be constant on a shorter
interval, as detailed below. At $b=1$ the right hand side of (1)
tends to zero and this consequence does not follow.

## A cut selected by a derivative

Take scales $T\downarrow0$ and a closed interval $I\subset(0,\infty)$
of positive length. Suppose uniformly on $I$ that
$$
 W_1(Ts),W_2(Ts)\ge c_0 T^2,\qquad
             \Phi_2(\sigma T s)/T^2\longrightarrow\phi(s).
$$
We can also use a slightly larger interval when taking derivatives
at the ends. A cut at $u=h=Ts$ is available at every fixed interior
point $s$ where $\phi$ is differentiable and
$$
                        p=\phi'(s)/s\ne a_* .                   \tag{2}
$$
More precisely, if two such cuts are chosen, the open band between
them can be replaced as in [the positive margin construction](FLAT_BAND.md).
No differentiability point of the second free graph can then have
slope in the open band at any sufficiently late index.

We prove this assertion. The central arc, its extensions of order
$h^2$ at the cuts, the joins starting with the upper label, and
the final connectivity and gain arguments of that construction use
only positive quadratic lower bounds for both margins. We give the
new join starting with the lower label. The second row is full.
Use $e=a_{\rm row}$, $v=\sigma u$, $t=v-ec$ and $d=c+kt$. The
direct first interpolation at fixed $(v,e)$ works unchanged for
$d\le c_1h^2$ with small fixed $c_1>0$. Otherwise, at weight
$\theta$, set
$$
    \ell=\theta d/(1-ke),\qquad c_\theta=c-\ell,\qquad
    R=J h\ell\chi(\theta).
$$
Here $J$ is a large fixed constant. The cutoff is one through a
fixed $\theta_0<1$ after which the direct join already has full
first margin $\ge c_2 h^2$. It then decreases linearly to zero at
one. Change the second row by
$$
              u'=h+\xi R,\qquad e'=e+\lambda h R.             \tag{3}
$$
For $ke\ge0$ choose $\xi=\operatorname{sign}(1-p-b)$ and
$D\lambda=\xi(1-p+b)/2$. Then
$$
       \xi(1-p)-D\lambda>0,\qquad k(\lambda-\xi k)>0.          \tag{4}
$$
For $ke\le0$ use $\xi=0,\lambda=k$ instead, keeping both joins
at equality. The second inequality in (4) holds in both choices.

### Slack of the full second row

In these coordinates its available width margin is
$$
 \sqrt{1+u^2+e^2}-1-
 \max_B(X_2-1+uQ+e l)-\max_B(-X_2-uQ-e l),\quad l=Y_2-Y_{02}.
$$
We show it is strictly positive after (3) for $R>0$. At every
outer maximizer for the changed row, $l=o(1)$ and $Q/h=p+o(1)$.
Indeed $u'/h\to1$, $e'=O(h^2)$ and the centered expression there
is within $o(h^2)$ of its maximum by uniqueness at the singleton.
Compare at $T(s\pm\epsilon)$, pass to the limit and then let
$\epsilon\downarrow0$. Inner maximizers have $Q=o(h)$ by probing
$\Psi_2$ at arbitrarily large fixed multiples of $\pm h$, since
$-X_2-u'Q\ge-Ch^2$. Thus the cost of (3) is at most $C hR=o(h^2)$,
using final maximizers in the comparison with the old maxima.

In a contrary sequence the initial margin would be $o(h^2)$.
Since $W_2(h)\ge c_0T^2$ this forces $|e|\ge c_3h^2$. Every final
inner maximizer then has $l=-D_e+o(1)$ where $D_e$ is $Y_{02}$ minus
the minimum inner height at $z=1$ for $e>0$, or minus the maximum
for $e<0$. In fact testing that extreme and using $\Psi_2(\sigma u')=
o(h^2)$ gives the bound in one direction, and compactness gives the
other. The change in available margin divided by $hR$ is at least
$$
                          \xi(1-p)-\lambda D_e+o(1).
$$
The normalization contributes $\xi+o(1)$. This is strictly favorable
by (4) if $ke>0$, since $D_e=D$. For $ke<0$ it is favorable since
$-kD_e>0$. This rules out the contrary sequence. For continuous
wall positions use the new support moved toward the midpoint of
the available interval by fraction $R$ (which is less than one).
When $R=0$ retain the original support.

### Height of the lower gate

Keep the first position of the direct join and recompute
$t'=\sigma u'-e'c_\theta$. Its change from the direct join is
$O(R)=o(\ell)$ when $\ell>0$. Thus all previously satisfied first
transverse inequalities stay strict at positive weight. After
$\theta_0$ they hold in full. Suppose there is a height failure
before that weight, at a gate point $b'$ and a bottom witness $m$.
The [direct comparison](CURVATURE_CUTS.md#the-lower-join-at-fixed-second-tilt)
gives height increase at most $C h^2\ell$ before (3), with $C$
independent of $J$. Indeed the old first projection of $b'-m$
is at most $C h^2$ by the old transverse failure, and this upper
bound persists during the direct join. At fixed $(v,e)$ one has
$\partial_c n_y=-j n_x/w_x^2$ in the notation of that comparison.

Pass to a subsequence with limiting witnesses. We have $x_{b'}\to0$,
$y_{b'}\to1$, $y_m\to0$. A positive limit of $x_m$ already gives
strict improvement of order $\ell$ in the direct join. Otherwise
$b'-m\to(0,1,k)$. Along (3) at fixed $c_\theta=-k\sigma h+O(h^2)$,
with path parameter $r$ running from zero to $R$, the middle row
$$
     n_y=\frac{(et-c,1+vt,-vc-e)}{\sqrt{1+e^2+v^2}\sqrt{1+c^2+t^2}}
$$
has derivative $(O(h^2),O(h^2),h(\xi k-\lambda)+O(h^2))$.
Here the variables in the formula are the current ones. For the
first component use $\dot e=\lambda h$, $\dot v=\sigma\xi$,
$\dot t=\dot v-c_\theta\dot e$, and for the middle component use
unit length. Hence the height derivative is
$-h k(\lambda-\xi k)+o(h)$. By (4) choose $J$ large enough to
cover the direct cost, since $R=Jh\ell$ before $\theta_0$. This
excludes every failure, including ones at arbitrarily small weight.

At weight one use the original second slope and tilt, then take
$e$ to zero with $d=0$ as in the earlier construction. The only
supporting outer planes on these joins are original cut planes.
Using the two closed choices in the joins and the central arc now
proves the cut assertion.

## From an exceptional point to a face of positive area

Suppose (1) fails and take $T\downarrow0$ equal to the offending
slopes. On a fixed small interval about $s=1$ both margins at $Ts$
are at least $c_0T^2$ by the quadratic bounds and convexity of the
supports. The first margin at $|t|$ has the same lower bound with
a smaller constant, since $t=v+O(T^3)$. Pass to a subsequence with
uniform convergence of the second scaled support there, using the
same local Lipschitz estimate after rescaling. The limit $\phi$ is
convex.

Take the second graph in a fixed small open rectangular base about
the origin, using the [local graph representation](NO_ISOLATED_PAIR.md#the-local-graph)
in row two. Thus $X_2=1-f(Q,l)$ with
$$
                f(Q,l)=\max(uQ+e l-A_2).
$$
At the offending points $l\to0$, and all second outer endpoints of
local packets in this band are in this box with $l=o(1)$. These
facts use the unique outer point at the switch. At almost every
base point in the band the gradient data come from a packet with
positive second transverse weight. This follows by projecting the
[common measure](HEIGHT_CHARGE.md#how-much-area-the-other-row-can-supply).
All positive second contacts in that packet have the same supporting
plane. It follows that the corresponding plane touches the graph
also at a point with
$$
                        Q=(a_*+o(1))u.                          \tag{5}
$$
Indeed the second case of [the margin alternative](FLAT_CHARGE.md#a-gap-in-the-possible-margins)
is forced. Its weighted mean gives (5) by taking a convex combination
of the outer endpoints in the base. The contact set of a fixed
supporting plane is convex there. In particular the width is saturated
in a full second row and $ke>0$.

For each $T$ choose a set of **positive** base area of these points
with $u/T=1+o(1)$ and, on a subsequence, either
$$
          Q/T\le a_*-\epsilon\quad\text{or}\quad Q/T\ge a_*+\epsilon
                                                                    \tag{6}
$$
for some fixed $\epsilon>0$, using the same alternative throughout.
To justify this choice, the original point is a differentiability
point. At all nearby differentiability points the gradients converge
to its gradient by convexity and local Lipschitz continuity. Equivalently
one can take limits of realizing planes in the compact local patch.
Choose a sufficiently small open neighborhood at each index and
discard the exceptional null set. No uniform area lower bound on
these neighborhoods is used.

Two planes from this set satisfy
$$
                        |e_1-e_2|\le CT|u_1-u_2|.                \tag{7}
$$
For each plane take an outer and an inner point giving equality in
the full width. Their differences in $(Q,l)$ are $O(T)$ and $D+o(1)$,
respectively, by the support probes and the inner extreme comparison
in the margin alternative. Test each pair in the other full width.
The normalization $\sqrt{1+u^2+e^2}$ changes by at most
$CT|u_1-u_2|+CT^2|e_1-e_2|$. Taking the test in which the tilt
increment times the height difference is nonnegative proves (7),
since $D\ne0$ and the two height differences have the same sign.

In fact **all** planes from the set are identical for late indices.
Otherwise suppose $u_1<u_2$. At contacts $(Q_i,l_i)$ of the two
planes the supporting inequalities imply
$$
            0\le (u_2-u_1)(Q_2-Q_1)+(e_2-e_1)(l_2-l_1).
$$
In the first alternative in (6) use (5) for plane one and (6) for
plane two. In the other alternative use (6) for plane one and (5)
for plane two. Either way $Q_2-Q_1\le-\epsilon T/2$ and
$|l_2-l_1|=o(1)$, contradicting (7). Equal slopes imply equal
tilts by (7) and identical intercepts by the support prescription.
This proves the assertion.

## The mean on a face and the two cuts

Let $C_T$ be the entire contact set of this plane in the free box.
It has positive base area. Its mean horizontal coordinate satisfies
$$
          \frac{1}{|C_T|}\int_{C_T} Q/T\,dQ\,dl=a_*+o(1).       \tag{8}
$$
Indeed a differentiability point of the contact set determines the
same $(u,e)$ and all second transverse contacts at those data lie
in this box on the same face. The projection factor $1/j$ is constant
there. Thus restricting the projected identity to this face selects
whole groups of second contacts in packets with these data, up to a
null set. The exceptional nondifferentiability set has zero endpoint
mass by that identity. Apply the uniform packet mean in (5) before
dividing by the total projected weight. This works even if the weight
tends to zero arbitrarily fast.

Fix a point $z$ in (6) on the face. The image $(z+C_T)/2$ lies in
$C_T$ by convexity and has one quarter its area. Its mean of $Q/T$
is the midpoint of the value at $z$ and (8). The complementary
three quarters therefore have mean equal to (8) plus one sixth of
the difference between (8) and the value at $z$. Hence the face
contains points with $Q/T\le a_*-\epsilon/12$ and points with
$Q/T\ge a_*+\epsilon/12$ for late indices. This contraction uses
both base coordinates and stays on one plane.

At either point the centered affine expression at $u$ differs from
$\Phi_2(\sigma u)$ by $o(T^2)$, since $|e|=O(T^2)$ and all the
heights tend to the singleton. Test these two material points at
$Ts$, using $u/T\to1$. For $s<1$ use the smaller coordinate and
for $s>1$ the larger one. This gives
$$
      \phi(s)\ge\phi(1)+a_*(s-1)+(\epsilon/12)|s-1| .           \tag{9}
$$
Thus $\phi'_-(1)<a_*<\phi'_+(1)$. Choose differentiability points
just left and right of one. By monotonicity of the derivative, for
both points $\phi'(s)/s\ne a_*$. The two cuts of (2) now remove an
open interval containing the original offending slope $T$. This is
impossible at that differentiability point and proves (1).

## Both height signs when the product is below one

Assume $0<b<1$ and $\Phi_1(s)\le\beta\gamma_1s^2$ on
$r\le |s|\le P$, with fixed $0<\beta<1$, $P\to0$, $r=o(P)$.
There are fixed $K,\delta>0$ such that
$$
 L_{2,\epsilon}(w)=L_{2,\epsilon}(\delta P)
            \quad(Kr\le w\le\delta P,\ \epsilon=\pm1).         \tag{10}
$$
In fact, at a differentiability height $l>0$ on either side of
the axis $Q=0$ take a plane in the support of the contact law,
using [approximation by weighted endpoints](OSCILLATING_SUPPORT.md#why-extremal-packets-can-be-used-here).
One may take the approximating endpoints at graph differentiability
points by the projected identity. At the limit the tilt has absolute
value $p_{2,\epsilon}(l)^2$. Its intercept satisfies
$0\le A_2\le l |e|$, so $\Delta_2\sim v^2/2$ as $l\to0$. The
[inner equality](FLAT_CHARGE.md#skipped-slopes-on-the-height-axis)
gives $|v|\asymp p_{2,\epsilon}(l)$. If this last derivative scale
belongs to $[Kr,\delta P]$, take $K$ large and $\delta$ small so
$r<|v|<P$. On any contrary sequence $l\to0$ and both margins have
fixed positive quadratic lower bounds. Applying (1) on the closure,
with a slightly reduced margin, gives $0=a_*$ in the limit. Thus
the derivative scale skips this interval almost everywhere, proving
(10) by monotonicity. The argument makes no assertion of continuity
for the inverse heights.

[FlatCuts.lean](FlatCuts.lean) checks the finite cut, tilt, ordering,
area and derivative comparisons. The joins, the projection of the
contact law and the passage to limit graphs are written arguments.

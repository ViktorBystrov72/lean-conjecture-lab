# A fixed contact forces a great circle

Under the hypotheses of [the fixed vertex problem](FIXED_VERTEX.md)
the conclusion holds for **every Lipschitz graph**. In particular
there is no need to assume any smooth subarc. The proof also treats
a graph with dense corners or a singular continuous curvature measure.
It leaves [the great circle case](STRAIGHT_VERTEX.md).

Use the [isolated moving slab assumptions](MOVING_SLABS.md#the-local-assumptions)
and [one-sided separated approach](LIPSCHITZ_CONTACTS.md) on an
open parameter interval. The lower normal graph belongs to $W$.
One selected contact is constant throughout the interval, and the
fixed tests are strict on both selections. Reflect the body if
needed, and put the constant contact at zero. Use the notation
$$
 p_s=(s,f(s)),\quad n=(0,1),\quad
 Q_s=N(p_s)=\frac{(p_s,1)}{w(p_s)},\quad w(q)=\sqrt{1+|q|^2}.
$$
Then $0\in H$, $Q_s\in-H$ for $H$ the convex hull of the body,
and $C(p_s)=0$, $D(p_s)=w(p_s)$. The upward approach is in the
direction $n$ in the slope chart. Write $q=p_s+tn$, using the
relative height $t$ even when $f$ is nonsmooth.

**Theorem.** The function $f$ is affine.

## An area estimate at a single base

At any differentiability point $s$ of $f$,
$$
                         \mu(B_h(p_s))=o(h^2).                    \tag{1}
$$
Indeed let $q=p_r+tn$ belong to this ball. Then $|t|\le K h$.
At almost every such label at least half of the upper projected
samples have $|Y|\le 2K h$, by
[the vertical mean estimate](FIXED_VERTEX.md#projected-area-near-the-vertex)
on both sides. For all of these, $|X|\le K_1h$ by the comparison
there, using only the Lipschitz constant of $f$. In particular
$$
              0\le -z-sX-f(s)Y\le K_2 h^2,
$$
by comparison with the upper support at $q$, which is nonnegative.
Testing at $s\pm R h$ for arbitrary fixed $R>1$ gives
$$
               |X+f'(s)Y|\le K_2 h/R+o_R(h).
$$
Each regular projection is counted once. The area of the resulting
rectangle divided by $h^2$ has upper limit at most $K_3/R$.
Let $R$ increase to infinity. This proves (1). The estimate is
uniform for bases in compact inner intervals if $f$ is $C^1$.

At the same differentiability point,
$$
 w(p_s+tn)-D(p_s+tn)
   =\tfrac12\left(n^T L n-\frac{(n^TL e)^2}{e^TL e}\right)t^2
       +o(t^2),\qquad e=(1,f'(s)),\quad L=\nabla^2 w(p_s).        \tag{2}
$$
Here too there is uniformity on compact inner intervals in the
$C^1$ case. We detail the dependence on regularity. Use the
[containing ball proof](SLAB_CURVES.md#a-quadratic-upper-support-estimate)
on the reflected hull at the single base $s$. The selected projection
$v_s=\nabla w(p_s)$ has derivative $L e$ and $e^TL e>0$. The
expansions (7) there follow from Taylor's formula for $w$ at
$p_s$ and $p_{s+u}-p_s=ue+o(|u|)$. The triangle uses only these
expansions, the first order expansion of $v$ at this base and
the area bound there. Thus
$$
  w(p_s)-z-p_s\cdot x\ge c_s |x-v_s|^2 \qquad ((x,z)\in-H)
$$
with $c_s>0$. In particular the face at $Q_s$ is a singleton.
All these estimates are uniform under the stated $C^1$ condition.
With $D_0(q)=\max_r (q,1)\cdot Q_r$ on a closed interval containing
the base in its interior, the expansion for $w-D_0$ in
[the fixed vertex argument](FIXED_VERTEX.md#the-other-support-is-almost-the-support-of-the-selected-curve)
also uses just this differentiability. A maximizing parameter
is $s+O(|t|)$. An excess $D-D_0\ge\eta t^2$ for fixed $\eta>0$
at arbitrarily small nonzero $t$ would give the triangles in (7)
of that argument. The comparison uses the expansions at $s+t\tau$
for bounded $\tau$ about $s$ only. Their projected area lower
bound $c_\eta t^2$ in a ball of radius $K_\eta|t|$ contradicts
(1). This proves (2) including the uniform version.

The coefficient in (2) is positive. On each vertical line there
are forbidden points at arbitrarily small positive heights, by
the separated approach. Hence at every differentiability point
$C$ is positive at arbitrarily small positive heights. Since
$\{C=0\}$ is convex and contains the graph, it contains no point
above the graph. Indeed a single such point, joined to neighboring
graph points by segments, would put points above an open set of
parameters in $\{C=0\}$, contrary to almost everywhere
differentiability. In particular $f$ is concave.

## Opposite support planes give a uniform bound on curvature

Suppose now that $f$ is not affine. On each inner compact interval
a strip of uniform positive depth immediately **below** the graph
lies in the interior of $\{C=0\}$. To see this take a longer
closed interval on which $f$ is nonaffine. The chord of its
endpoints lies strictly below $f$ everywhere in its interior
by concavity, and the region between the chord and graph belongs
to $\{C=0\}$. Thus $\mu$ vanishes in that lower strip. The upper
support is constant there and its only projected sample could
be the origin.

Work about a compact interval with a slightly larger such strip.
Near the selected $Q_s$ the reflected hull agrees with reflected
material, and the fixed tests are strict. Almost every regular
surface normal there that is close to $Q_s$ has slope $p_r+tn$
with $t\ge0$. Indeed a regular point must have an active moving
test by local attachment, and the projected area of the normals
in the lower strip is zero on this side as well. We can take a
**uniform** angular radius $\rho>0$ of this close neighborhood
at all our bases, by compactness.

Fix a base $s$ at which $f$ is differentiable and
$$
  0\le L_s(r)=f(s)+f'(s)(r-s)-f(r)\le K_s |r-s|^2
$$
locally. Such bases have full measure by almost everywhere second
order differentiability of convex functions in one dimension.
Put
$$
                        Z=(-f'(s),1,s f'(s)-f(s)).
$$
Then $Z$ is perpendicular to $Q_s$ and $Q'_s$. We claim that
some unit supporting normal $m$ of $-H$ at $Q_s$ satisfies
$$
             \angle(m,Q_s)\ge \rho,\qquad m\cdot Z<0.           \tag{3}
$$

For the proof consider $Q_s-\epsilon Z$. It suffices locally
to test support inequalities from regular points in a small
neighborhood of $Q_s$, after discarding a surface-null set.
In fact in coordinates using a line to an interior ball the
boundary is the graph of a Lipschitz convex function. The
support inequalities at a dense set of differentiability points
give the graph itself by continuity and the bound on their
slopes. Take the closure of the corresponding unit normals.
Within angle strictly less than $\rho$ they have $t\ge0$ by
the preceding area argument. For such a normal $m=N(p_r+tn)$,
$$
       -m\cdot Z=\frac{L_s(r)-t}{w(p_r+tn)} .
$$
If the expression is positive, $t\le K_s|r-s|^2$. For normals
sufficiently close to $Q_s$, with this closeness allowed to
depend on $s$, we therefore have
$$
 \begin{aligned}
 h_{-H}(m)-m\cdot Q_s
  &\ge m\cdot(Q_r-Q_s)\\
  &\ge \tfrac12 |Q_r-Q_s|^2-K t |Q_r-Q_s|
   \ge c |r-s|^2 ,
 \end{aligned}
$$
where $h_{-H}$ denotes unit-normal support. The last step uses
the bi-Lipschitz chart and $t\le K_s |r-s|^2$. Thus all sufficiently
near inequalities hold along a short segment in direction $-Z$.

Any supporting normal at $Q_s$ is perpendicular to $Q'_s$, by
comparison with the selected curve. One perpendicular to $Z$ as
well must be $Q_s$ itself, since the antipode cannot support the
full-dimensional hull at the same point. A supporting normal with
negative pairing with $Z$ has the form
$$
                      m=\alpha Q_s-\beta Z/|Z|,\qquad \beta>0 .
$$
If its angle is less than $\rho$, its slope $p_r+tn$ must
lie strictly below the graph. This holds throughout the fixed
angular neighborhood.

The short great circle segment from $Q_s$ to $m$ starts
strictly below the graph in the slope chart. Its chart image
is a line segment, and the derivative of the signed relative
height at its start is negative since its initial tangent is
$-Z/|Z|$. Choose $\rho$ small enough for this whole segment
to stay in the extended chart interval. If $t\ge0$ at the
endpoint, the segment meets the graph again at some $Q_v$,
possibly at the endpoint. Then $m\cdot Q_v>m\cdot Q_s$,
contradicting support. This proves that no such normal occurs
in the closure within angle $\rho$.

If (3) fails, the remaining inequalities beyond the small
base-dependent neighborhood have a uniform positive margin
among normals with $m\cdot Z\le0$, by compactness. Hence
$Q_s-\epsilon Z\in-H$ for small positive $\epsilon$. This
contradicts the singleton face proved above, since
$Q_s\cdot Z=0$. This proves (3).

The same decomposition of $m$ and comparison with $Q_r$ now give
$$
          \frac{\beta L_s(r)}{|Z|\,w(p_r)}
              \le \alpha(1-Q_s\cdot Q_r).
$$
In particular $\alpha\ge0$ and $\beta\ge\sin\rho$ for $\rho$
chosen less than $\pi/2$. Thus $L_s(r)\le K |r-s|^2$ for **one**
constant independent of the good base $s$. Add this inequality
at two good bases with their roles reversed. It follows that
$f'$ restricted to those bases is $2K$-Lipschitz. Its continuous
extension is the derivative of $f$ everywhere by absolute
continuity. We have proved $f\in C^{1,1}_{\rm loc}$, including
across any formerly possible corners.

## Using the tangent slope as parameter

We continue under the assumption of nonaffinity. Shorten to
a closed interval $I$ on which $-f'$ increases by a positive
amount and which is short enough for the strict gate
trivialization. Such intervals exist by continuity, since
otherwise $f'$ would be locally constant everywhere. Keep
room at both ends. On a slightly extended interval, (2)
now gives
$$
                 w(p_s+tn)-D(p_s+tn)\ge c_0 t^2                 \tag{4}
$$
uniformly for small $|t|$, with $c_0>0$. Every upper face
on this graph is the singleton zero. Indeed the lower strip
of $\{C=0\}$ forces $Y\ge0$, and the allowed vertical
approach forces $Y\le0$ by comparison with $Q_s$.
The inequalities at neighboring parameters then force $X=0$
and $z=0$. Nearby upper faces shrink uniformly to zero.

Write $P(s)=-f'(s)$, a nondecreasing Lipschitz function.
Choose a closed interval $\Lambda$ of positive length strictly
inside $P(I)$, and a slightly larger closed interval
$\Lambda_1$ still in its interior. For $p\in\Lambda_1$ set
$$
 \begin{aligned}
       g(p)&=\max_{s\in I}(f(s)+ps),\\
       E(p,s)&=g(p)-f(s)-ps,\qquad \chi_p=(p,1,-g(p)).
 \end{aligned}
$$
The set of maximizers is the interval $P^{-1}(p)$ in the
interior of $I$, possibly a nontrivial segment. In particular
all of them stay uniformly away from the endpoints. For all
$s\in I$ and $p\in\Lambda_1$,
$$
                     E(p,s)\ge c_1|P(s)-p|^2 .                  \tag{5}
$$
In fact integrate $P-p$ between a maximizer and $s$ and use
the triangle under its graph in absolute value, with slope
equal to a positive Lipschitz bound for $P$.

Every supporting unit normal $m$ at the origin of $H$ satisfies
$m\cdot\chi_p\le0$, with equality only for $m=Q_s$ at a
maximizer. To see this, add a small positive multiple of $m$
to $(p_s,1)$ at such a maximizer and normalize the last
component to one. The resulting chart segment belongs to
$\{C=0\}$, and the derivative of height relative to the tangent
line is $m\cdot\chi_p$. Equality forces the segment to stay on
the graph by concavity. In fact the whole ray of combinations
stays over maximizers as long as its chart coordinates are
defined. Otherwise it would first leave the compact maximizing
interval along the tangent, just above the graph. More explicitly,
a nonconstant chart segment on the ray extends to infinity
if the last component of $m$ is nonpositive, and tends to
the chart point of $m$ otherwise. A constant segment can only
give $Q_s$ since the antipode is excluded. This proves the claim.

For material projection $(X,Y)=(pY,Y)$ let $F(p,Y)$ be the
least depth $-z-g(p)Y$ in $H$. For all sufficiently small
$Y>0$ this is an interior projection, $0\le F(p,Y)=o(Y)$
uniformly, and every upper supporting normal tends to the
set of $Q_s$ with $P(s)=p$ in the following sequential sense.
For $p_j\to p$ and $Y_j\to0$ every limiting normal is such a
$Q_s$. Indeed for small fixed $\delta>0$ the direction
$\chi_p-\delta e_z$ pairs strictly negatively with every
support at zero, uniformly by compactness and the equality
case just proved. Separation gives the interior projections
and the $o(Y)$ bound as in
[the tangent cone argument](VERTEX_CROSSCUTS.md#rays-on-the-tangent-cone).
Comparison with zero gives the asserted limit for normals.
It applies also to regular upper samples approximating these
points within $o(Y^2)$.

We have uniform bounds
$$
                      c_2Y^2\le F(p,Y)\le K_2Y^2                 \tag{6}
$$
on $\Lambda_1$. Here are the details allowing flat portions
of $f$. Take regular upper samples $(X',Y',z')$ within $o(Y^2)$
of the upper graph point, satisfying the almost everywhere
conclusions for the projected area measure. They exist by
interiority of the projections, continuity, strictness of the
fixed tests and maximality, as in
[the depth proof](VERTEX_CROSSCUTS.md#a-two-sided-bound-on-depth).
Their normals have slopes $p_v+tn$ with $v$ interior to $I$
and $t\to0$. Since $Y'>0$, comparison with zero and $p_v$
gives $t>0$ using the singleton face. The whole nearby upper
face is actual material with strict fixed tests, by shrinking
and convex attachment at zero. Thus the
[full-face estimate](FIXED_VERTEX.md#a-pointwise-version-on-full-faces)
and (4) at this loaded label give
$$
              Y'/3\le t,\qquad c_0t^2\le C(p_v+tn)\le tY'.
$$
The exact support value is
$$
             C(p_v+tn)=-F(p,Y)+(t-E(p,v))Y+o(Y^2).
$$
This gives the upper bound of (6). Use the same sample argument
at half the projection. Testing the full graph point against
this latter plane gives
$$
                 F(p,Y)\ge 2F(p,Y/2)+C(p_v+tn)-o(Y^2)
$$
where $t\ge Y/7$ for small $Y$. This gives the lower bound.
In particular by testing a point at $Y=\lambda t$ with small
fixed $\lambda>0$, we obtain
$$
              C(p_v+tn)\ge c_3 t^2
        \quad (P(v)\in\Lambda_1,\ v\in I,\ 0<t\ll1).            \tag{7}
$$


## The comparison in the dual parameter

Use a simple forbidden arc $J$ crossing $I$ at relative heights
$0<y<\epsilon$, for arbitrarily small $\epsilon$ as in
[the planar separation argument](SLAB_CROSSCUTS.md#from-components-to-crosscuts).
Define
$$
               d(p)=\min_{(s,y)\in J}\big(y+E(p,s)\big)
                   \quad (p\in\Lambda).
$$
It is continuous and $0<d(p)\le\epsilon$, by taking $s$ at a
maximizer defining $g$. A minimizing point $(s,y)$ is the
lowest point of $J$ on its vertical and satisfies
$$
                    y\le d(p),\qquad |P(s)-p|\le\sqrt{d(p)/c_1}.
                                                                    \tag{8}
$$

Consider the compact set $A_R=\{p\in\Lambda:R/2\le d(p)\le R\}$
at any $0<R\le\epsilon$. For a nonempty set choose minimizing
points on $J$ for the extreme parameters $p_-,p_+$ of $A_R$.
Write $a,b$ for their base coordinates. If
$p_+-p_->2K_3\sqrt R$ with $K_3$ sufficiently large, (8)
and monotonicity give $a<b$. Otherwise $|A_R|\le 2K_3\sqrt R$
already. In the former case take the
[Jordan region](SLAB_CROSSCUTS.md#a-lower-graph-taken-from-a-forbidden-arc)
with these vertical sides, the subarc of $J$, and the lower
graph from $a$ to $b$. Between $a$ and $b$ this region contains
the portion from relative height zero up to the first point of
$J$ on each vertical, excluding the endpoints in height. Erase
the moving tests in the open region.

For every $p\in A_R\cap[p_-+K_3\sqrt R,p_+-K_3\sqrt R]$,
abbreviate $d=d(p)$ and use all the new material
$$
 \beta d\le Y\le 2\beta d,\qquad X=pY,\qquad
             c_2Y^2/4\le -z-g(p)Y\le c_2Y^2/2                  \tag{9}
$$
for a sufficiently small fixed $\beta>0$. These sets are outside
the old body by (6). The fixed tests have slack. Any old moving
plane excluding a point of (9) must, for small $\epsilon$, be
an upper plane in the chart with slope $p_v+tn$, $v$ interior
to $I$, $P(v)\in\Lambda_1$ and $|t|$ uniformly small. Indeed
divide the points by $Y$ and use the equality case for
$\chi_p$ at every subsequential limit, as the planes hold at
zero. The violation therefore requires
$$
           t>E(p,v),\qquad C(p_v+tn)<tY,\qquad 0<t<Y/c_3
$$
by (7). In particular $|P(v)-p|\le\sqrt{2\beta R/(c_1c_3)}$
by (5). Choose $\beta$ with $4\beta/c_3<1$ and then $K_3$
larger than $1/\sqrt{c_1}+\sqrt{2\beta/(c_1c_3)}$. We obtain
$a<v<b$ by (8), and $t+E(p,v)<d$. Thus the slope lies strictly
below all the points of $J$ on its vertical. The test was erased.

The compact trial set consisting of the old body and (9) meets
every retained test. For fixed $Y>0$, $dX=Y\,dp$ and the
vertical length is $c_2Y^2/4$. Fubini gives a gain at least
$$
                    c_4 R^4 (|A_R|-2K_3\sqrt R)
$$
before reconnecting. Reconnect along the bottom and the two
vertical sides up to the highest used points on them. The
Jordan boundary and compact connected replacement are exactly
as in the cited crosscut argument. Use the trial lower supports
and impose the opposite upper plane one unit away along the
connections. Each costs at most $K_4 R^{9/2}$ by
[the single connection estimate](VERTEX_CROSSCUTS.md#cost-of-a-connection-at-one-parameter).
Its proof uses only the $O(|u|^2)$ upper bound on the absolute
tangent error for $f(s+u)$, now available from $C^{1,1}$.
The upper endpoint and bottom tests are retained. The networks
and the trial additions tend uniformly to the old families
and the vertex as required by
[the material component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component).
In particular no added sets away from those contact neighborhoods
are needed.

Maximality implies $|A_R|\le K_5\sqrt R$ in both cases with a
constant independent of $J,R$. The sets for $R=2^{-j}\epsilon$,
$j\ge0$, cover $\Lambda$. Summing gives
$|\Lambda|\le K_5\sqrt\epsilon/(1-2^{-1/2})$, impossible as
$\epsilon\to0$. This proves the theorem. No lower bound on
curvature was used.

# The exact cost of clearance and a pair of simultaneous contacts

Let $V$ be the [integer series](REMOTE_GRID.md) for the original corridor
with clear length $M\ge6$. Use the world axes of that corridor. An
$r$-protected passage tolerates **every** additional translation in
$[-r,r]^3$ at each instant. The same tolerance is required for the
entrance arm at the start and the strong exit arm at the end.
A strong exit lies in the outlet with $z\ge1$.

For $0\le r<1/2$, the set of protected volumes is exactly
$$
\mathcal V_M(r)=(1-2r)^3\mathcal V_M,\qquad
\sup\mathcal V_M(r)=(1-2r)^3 V . \tag{1}
$$
Here $\mathcal V_M$ is the original set of volumes with free end
orientations and a weak exit. Attainment on either side of (1) is
equivalent. The union over **positive** $r$ is $[0,V)$. This is also
exactly the set of volumes with a passage lying wholly in the interior
of the corridor, even with the original weak endpoint conditions.

There is a stronger necessary condition than contact with the boundary.
On **every** strong passage attaining $V$, two distinct material points
touch opposite walls **at the same time**, one unit apart in the
corresponding coordinate. Below we prove a quantitative inequality that
also applies below $V$, and describe the extra endpoint case for a weak
passage. None of these results asserts that $V$ is attained.

For every $M>0$ the [effective-length formula](REMOTE_MARGINS.md) gives
the protected set in terms of unprotected passages at $(M+2r)/(1-2r)$.
At four the protected supremum is already $(1-2r)^3V$ whenever
$2/19\le r<1/2$. The same note gives a right limit and the two
contact tests for shorter corridors.

## Eroding the corridor

The [physical model](../../../ConjectureLab/Orourke/RemotePhysical.lean) has four outer walls and two
reentrant clauses. A point $(x,y,z)$ is $r$-protected precisely when
$$
\begin{gathered}
 x\le1-r,\qquad r\le y\le M+2-r,\qquad z\ge r,\\
 (x\ge r\ \text{or}\ y\le1-r),\qquad
 (y\ge M+1+r\ \text{or}\ z\le1-r).
\end{gathered} \tag{2}
$$
Indeed, for the first clause choose the simultaneous errors $(-r,r,0)$,
and for the second choose $(0,-r,r)$. This is a maximum-coordinate
clearance. Euclidean erosion rounds the inner corners and does not have
the same formula.

Set $w=1-2r$, $L=(M+2r)/w$. Then $L\ge M$. Substitution into (2) gives
the set equality
$$
K_M\ominus[-r,r]^3=(r,r,r)+w K_L.
$$
A passage of $B$ at length $L$ maps to a passage of $wB$ with each pose
$(R,b)$ sent to $(R,wb+(r,r,r))$. Move the transformed entrance one
unit back in $x$ and the transformed exit one unit forward in $z$,
joining them to the trace by straight slides. During the first slide
every perturbed point has $x\le1$ and $y,z\in[0,1]$. At its new endpoint
$x\le 2r-1\le0$. During the last slide every perturbed point is in the
outlet, and at the end $z\ge1$. The inverse pose map takes any protected
passage of $wB$ to a passage of $B$ in $K_L$. A change of variables
scales volume by $w^3$. Since the ordinary volume set is the same at
both lengths, (1) follows.

Every volume $v<V$ with $v\ge0$ satisfies $v<w^3 V$ for some $r>0$.
Use [the interval of smaller volumes](REMOTE_LIMIT.md) at $v/w^3$.
Conversely $w^3 V<V$ when $r>0$, since $V>0$.
[RemoteClearance.lean](../../../ConjectureLab/Orourke/RemoteClearance.lean) checks the geometry,
equivalence of passages, exact image of volume sets and these conclusions.

## Contacts at physical walls

Suppose a passage with the usual endpoint conditions stays in the open
corridor. Its swept set is compact as a continuous image of time times
the body. Thus there is some $0<r<1/2$ such that the entire trace has
coordinate clearance $3r$. Translate the starting pose back by $2r$ in
$x$ and the terminal pose forward by $2r$ in $y$. The new short segments
still have clearance $r$. At the first new end every perturbed point
has $x<0$, hence lies in the entrance. At the other end every perturbed
point has $y>M+1$, hence lies in the outlet. One final unit slide in $z$
gives a protected strong exit. This proves the assertion about open
passages, and in particular an attaining passage must meet the actual
boundary. [RemoteWallContact.lean](../../../ConjectureLab/Orourke/RemoteWallContact.lean) proves this
with the topological interior and frontier of the union of all three arms.

## The sum of two opposite distances

For a point $p=(x,y,z)\in K_M$ define six nonnegative quantities.
They are the maximum-norm distances to the faces with the indicated
inward and outward coordinate directions. There can be two faces on
the same side of an axis. In that case take the nearer one.

| Axis $i$ | Lower score $\ell_i(p)$ | Upper score $u_i(p)$ |
| --- | --- | --- |
| $x$ | $\max(\lvert x\rvert,1-y)$ | $1-x$ |
| $y$ | $\min(y,\max(\lvert y-M-1\rvert,1-z))$ | $\min(M+2-y,\max(\lvert1-y\rvert,x))$ |
| $z$ | $z$ | $\max(\lvert1-z\rvert,y-M-1)$ |

For instance, the inner $x$ face starts at $y=1$. The score must include
the cost of reaching this edge when $y<1$. The formulas also follow by
clamping each point to the relevant face. In the inlet where $x<0$ the
nearer $y$ faces are at $0,1$, and in the outlet where $z>1$ they are at
$M+1,M+2$. In the middle, $x,z$ already belong to $[0,1]$ and reaching
an inner $y$ face can require crossing to $x=0$ or $z=1$.

For an ordinary **strong** passage $g_t$ define
$$
\Delta=\min_{\substack{t\in[0,1],\ i\in\{x,y,z\}\\p,q\in B}}
 \big(\ell_i(g_t p)+u_i(g_t q)\big), \tag{3}
$$
where the time ranges over $[0,1]$, $i$ over the three axes, and $p,q$
independently over $B$. All functions are continuous and the minimum
exists. At the entrance the two $z$ scores of any one point sum to one,
so $0\le\Delta\le1$.

**Sharp inequality.**
$$
\boxed{|B|\le(1-\Delta)^3 V.} \tag{4}
$$
More precisely, for $0\le d<1$ the class of compact connected bodies with
**some** strong passage having $\Delta\ge d$ is the class admitting a
$d/2$-protected passage. Its supremum is therefore exactly $(1-d)^3V$.

### Redistributing the available space

Fix $r=d/2$. If the trace has $\Delta\ge 2r$, define for each axis
$$
 a_i(t)=\min_{p\in B}\ell_i(g_t p),\qquad
 v_i(t)=\max(-r,r-a_i(t)).
$$
Compactness gives continuity. One has $|v_i|\le r$ and, at each posed
point $P$,
$$
 \ell_i(P)+v_i\ge r,\qquad u_i(P)-v_i\ge r. \tag{5}
$$
For the second inequality use $u_i(P)\ge0$ and
$a_i(t)+u_i(P)\ge2r$. Add $v(t)$ to the original translation, keeping
the entire rotation path.

For an outer wall (5) directly gives the desired margin. At the lower
corner put $a=x$, $b=1-y$. At least one is nonnegative. If $a\ge b$,
then $\max(|a|,b)=a$ and (5) gives $x+v_x\ge r$. If $b\ge a$, then
$\max(|b|,a)=b$ and (5) gives $1-y-v_y\ge r$. At the upper corner use
$a=y-M-1$, $b=1-z$ instead. This proves (2) at every point including
the ties in both gates. At the entrance, $x\le0$ and $y,z\le1$ force
the adjusted transverse margins by (5). At the exit, $z\ge1$ and
$y\ge M+1$ give the transverse margins there. Add the same two unit
slides as before.

Conversely (2) implies each individual score is at least $r$. Hence
any protected passage already satisfies the opposite-distance condition.
This proves the class equivalence and (4) for $\Delta<1$ by (1).
For $\Delta=1$ apply the estimate at each $d<1$ and let $d$ increase to
one. [RemoteOpposition.lean](../../../ConjectureLab/Orourke/RemoteOpposition.lean) proves the continuous
correction and both directions of the equivalence. [RemoteWallPair.lean](../../../ConjectureLab/Orourke/RemoteWallPair.lean)
checks minimization on the compact trace and (4), including the endpoint.

## The four possibilities at equality

If $|B|=V$, then $\Delta=0$. Both scores vanish at the same time.
Write $P=g_t p$, $Q=g_t q$. At least one of the following rows holds.

| Axis | First point $P$ | Second point $Q$ |
| --- | --- | --- |
| $x$ | $P_x=0$, $P_y\ge1$ | $Q_x=1$ |
| $y$ | $P_y=0$ | $Q_y=1$, $Q_x\le0$ |
| $y$ | $P_y=M+1$, $P_z\ge1$ | $Q_y=M+2$ |
| $z$ | $P_z=0$ | $Q_z=1$, $Q_y\le M+1$ |

The two cross-elbow combinations along $y$ have separations $M$ or
$M+2$. The [diameter bound](../../../ConjectureLab/Orourke/RemoteResult.lean) $\sqrt{33}<6$ excludes
both. The two points are distinct since the row's coordinate difference
is exactly one. No equality of their other coordinates is claimed.

For an original **weak** exit, append the unit slide in $z$. An $x$
pair on the slide was already present at the stop. A $z$ pair during
the slide requires one point at $z=0$, forcing the start of the slide.
A lower $y$ pair cannot occur in the outlet. An upper $y$ pair requires
the full terminal span from $M+1$ to $M+2$, which is unchanged throughout
the slide. Thus either the original trace contains one of the four
pairs or its terminal $y$ span equals one. These conclusions are
`opposed_contacts` and `weak_alternative` in the same proof.

## A sharp threshold for every limiting shape

Take any [infinite branch of the integer tree](REMOTE_LIMIT.md#which-bodies-does-the-tree-describe)
and let $B$ be its intersection. Let $0<w<1$. The supremum of the
protected radii for $wB$ is exactly
$$
                       r_*(w)=\frac{1-w}{2}.
$$
Equivalently, the supremum of $\Delta$ over strong passages of $wB$
is $1-w$. Indeed a radius $r<r_*(w)$ leaves the body
$(w/(1-2r))B$ at a strict contraction in the normalized corridor.
This body has an ordinary passage there. A larger protected radius
would contradict (1), since $|wB|=w^3 V$. The same reasoning using
the opposite-distance equivalence handles the second assertion.

If even one branch at one scale and one distant length permits the
critical radius, its volume realizes the right endpoint in (1).
Hence the ordinary supremum is attained. Conversely, given ordinary
attainment, the [path criterion for a branch](../../../ConjectureLab/Orourke/RemoteMaxima.lean)
provides a single branch with a full-scale path at every distant
length. Applying the exact change of corridor to this path produces
the critical radius for that branch at **every** strict positive scale
and every distant length. [Distant.lean](../../../ConjectureLab/Orourke/Distant.lean)
proves these statements. Deciding whether any branch realizes its
threshold remains open.

## Ordinary solids with connected interiors

The following corollary gives a version of the converging constructions
without point or edge connections as their only joins. Take the
[accepted maximizing selection](REMOTE_GRID.md) of $A_n$ cubes and put
$h=1/(n+5)$, $r=h/2$, $w=1-2r$. The ordinary grid witness has side
$1/(n+4)$ and works at every distant length. By (1) and the explicit
pose transformation its scaled version has side $h$ and clearance $h/2$.

Enlarge each scaled cube by $h/8$ in every material coordinate, at both
ends of each interval. Two originally touching cubes now overlap in
their interiors. The enlarged union is the closure of a connected open
set and can be retiled on the rational grid of step $h/8$. Every added
point is within Euclidean distance $\sqrt3 h/8<h/4$ of the original
scaled union. This bounds the maximum-coordinate displacement in every
orientation. The **same motion** thus retains clearance $h/4$ throughout,
including both protected endpoints. The new volume lies between
$A_n/(n+5)^3$ and $V$. Its shortfall is at most $90/n$, by $A_n\le6n^3$
and $(1+5/n)^{-3}\ge1-15/n$.

The same supremum holds for closures of bounded connected open sets
with smooth boundary. Choose a smooth compactly supported cutoff equal
to one on the enlarged union, supported in its open Euclidean $h/8$
neighborhood. By Sard's theorem choose a regular value strictly between
zero and one. The superlevel open set has a single component containing
the whole union, by connectedness. The closure of that component has
smooth boundary by the regular value theorem and retains clearance
$h/8$. For any $0<v<V$ choose such a body with volume $v_0>v$, then
apply the similarity with $w=(v/v_0)^{1/3}$. This gives exactly volume
$v$ with one smooth body valid for all $M\ge6$. The cube enlargement
and smoothing corollary here is a written argument. It is separate
from the formal proofs of (1)–(5).

## Reproduction

With the [pinned dependencies](REMOTE_LEAN.md#reproduce-the-proof)
run from the repository root.

```sh
python3 results/orourke-3d-sofa/verify.py
```

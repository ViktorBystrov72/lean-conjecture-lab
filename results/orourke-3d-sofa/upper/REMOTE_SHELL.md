# A connected boundary determines the maximizing body

Fix the material coordinates. For a compact connected body $C$, let
$U(C)$ consist of the points $p$ for which every $R\in SO(3)$ admits
$a,b\in C$ with
$$
 Ra\prec Rp\prec Rb,\qquad
 x\prec y\ \Longleftrightarrow\ x_1<y_1,\ x_2>y_2,\ x_3<y_3 .
$$
Call $C$ **saturated** if no compact connected $T$ with
$C\subseteq T\subseteq C\cup U(C)$ has greater volume.
[The volume theorem](REMOTE_VOLUME_SETS.md) shows that every
ordinary or relaxed maximizer is saturated. Every compact connected
body has a saturated extension with exactly the same legal poses
and arm tests at **all** positive gaps.

**Boundary theorem.** For a saturated $C$, the boundary $Z=\partial C$
is itself a nonempty compact connected body of volume zero with exactly
the same poses. It determines $C$ uniquely. There is even a reconstruction
using only lines in the 26 directions
$$
                     \mathcal D=\{-1,0,1\}^3\setminus\{0\}.
$$
These are entire lines of sight with their depth data. No finite
sampling resolution is assumed.

Every point outside $C$ can escape to infinity by a polygonal path
with at most one bend. The first direction can be prescribed in
advance in $\mathcal D$. The last direction is also in $\mathcal D$.
Consequently $C$ consists of $Z$ and all bounded components of
$\mathbb R^3\setminus Z$. These statements require no smoothness of
the material and give no path connectedness assertion about $Z$.

The [smaller families of views](REMOTE_FACES.md) exploit the wedge
condition at a volume maximizer. The [boundary and area estimates](REMOTE_STABILITY.md)
control changes under Hausdorff perturbations and show that the
boundary is covered by finitely many compact Lipschitz graphs.

## Why the boundary is connected

Saturation implies the following inclusion is an equality.
$$
             C\subseteq T\subseteq C\cup U(C),\qquad
             T\ \text{compact and connected}\quad\Longrightarrow\quad T=C.
                                                                    \tag{1}
$$
Indeed, at an extra point of $T$ one can attach a closed ball of
positive radius inside the open set $U(C)\setminus C$. The same ball
argument puts $C\cap U(C)$ in the interior of $C$. Almost every point
of $C$ belongs to $U(C)$ by the [difference-set argument](REMOTE_VOLUME_SETS.md#an-open-set-of-safe-material-points).
Thus $|\partial C|=0$. Interior points are enclosed between boundary
points in every rotated order, by following the two opposite diagonal
rays. Hence $\partial C$ has all the same poses.

At every $p\in\partial C$ one of the two open octants for some
rotation misses $C$ completely. Follow its diagonal from $p$ to a
large sphere enclosing $C$. Any two boundary points therefore lie in
a connected set $S$ disjoint from $\operatorname{int}C$, using two
such segments and the sphere. Only the endpoints need lie in $C$.

Suppose $\partial C$ had a separation into nonempty closed pieces
$A,B$. Take a continuous real function $f$ on space equal to zero
on $A$ and one on $B$. Define $g$ with values in $\mathbb R/\mathbb Z$
by taking zero on $C$ and $f\bmod 1$ off $\operatorname{int} C$.
The prescriptions agree on the boundary. Since space is simply
connected, $g$ has a continuous real lift $F$ with $F(x)=0$ at a
chosen $x\in A$. On $C$ the lift is integer valued, hence zero by
connectedness. On the exterior connection $S$ from $x$ to $y\in B$
the function $F-f$ is integer valued and zero at $x$. Thus $F(y)=1$,
a contradiction. This uses no local connectedness of either set.

## Reconstruction in an arbitrary direction

For any nonzero vector $d$ and compact connected $Z$ take
$$
 S_d(Z)=\{p:\exists r\ge0,\ p+rd\in Z,\
              p+td\in U(Z)\text{ for }0\le t<r\},\qquad
 F_d(Z)=\overline{S_d(Z)} .
$$
The sweep contains $Z$ and lies in $Z\cup U(Z)$. Every segment
in the definition stays in the sweep and touches $Z$, so the
sweep and its closure are connected. The coordinate bounds on
$U(Z)$ give compactness of $F_d(Z)$. All legal and endpoint poses
of $Z$ pass to $F_d(Z)$ by the two strict comparisons and closedness
of the wall tests. The converse follows from containment.

For $Z=\partial C$ every interior point reaches a first boundary
point along $d$, staying in the interior until it does. Thus
$C\subseteq S_d(Z)$. Conversely each sweep segment joined to $C$
satisfies (1), since $Z\subseteq C$ implies $U(Z)\subseteq U(C)$.
It follows that
$$
                S_d(\partial C)=F_d(\partial C)=C.                 \tag{2}
$$
This construction uses **all** rotations in defining $U$. Next we
remove that requirement.

## One step for three axes

For every $R\in SO(3)$ there exists $k\in\mathcal D$ with
$$
          (Rk)_1>1/6,\qquad -(Rk)_2>1/6,\qquad (Rk)_3>1/6.        \tag{3}
$$
In contrast to the [pairwise direction lemma](REMOTE_HEIGHTS.md#directions-inside-right-angle-wedges),
the same step works for both inner clauses of the corridor.
It gives [one interval of sites per sampled pose on each lattice line](REMOTE_TIMED.md#intersecting-line-sections).

Sort the absolute coordinates of $R^t(1,-1,1)$ as $x\ge y\ge z$.
One of the three prefix sums $x,x+y,x+y+z$ strictly exceeds the
corresponding threshold $c_1,c_2,c_3=1.562,2.154,2.606$, respectively.
All decimals here are exact. Otherwise
$$
 \begin{aligned}
 3&=(x-y)x+(y-z)(x+y)+z(x+y+z)\\
  &\le 1.562x+0.592y+0.452z\\
  &=0.970x+0.140(x+y)+0.452(x+y+z)\\
  &\le 1.562^2+0.592^2+0.452^2<3.
 \end{aligned}
$$
Put the corresponding signs in the chosen $j$ coordinates of $k$
and zero elsewhere. The three signed components in (3), in any
order $u,v,w$, satisfy $u+v+w>c_j$ and $u^2+v^2+w^2=j$.
If $u\le1/6$, then
$$
 2j\ge 2u^2+(v+w)^2>2u^2+(c_j-u)^2
       \ge 2(1/6)^2+(c_j-1/6)^2\ge2j .
$$
This proves (3), including all ties in sorting.

Use Euclidean distances. For a point $p$ set
$$
 \Gamma_k(p)=\bigcup_{t>0}\overline B(p+tk,t/6).
$$
If every $\Gamma_k(p)$ meets $C$, apply (3) and take witnesses
in $\Gamma_k(p)$ and $\Gamma_{-k}(p)$. The errors in all rotated
coordinates are at most $t/6$ at the corresponding distance parameter.
This proves $p\in U(C)$. At a boundary point of a saturated body
**at least one of these 26 cones misses the entire body**.

## What the 26 views determine

For a compact set $Z$ put
$$
 H_k(Z)=\{p:\exists t\ge0,\ p+tk\in Z\},\qquad
 H(Z)=\bigcap_{k\in\mathcal D}H_k(Z).
$$
Each $H_k$ is closed by compactness. Since $H(Z)$ is bounded by
the axial views it is compact. A point of $H(Z)\setminus Z$ sees
$Z$ at a strictly positive distance in all 26 directions, so
$$
                 Z\subseteq H(Z)\subseteq Z\cup U(Z).             \tag{4}
$$
Thus all pose tests are identical. Appending two ray steps in the
same direction gives $H(H(Z))=H(Z)$. Each $H_k(C)$ already equals
$H_k(\partial C)$ since a ray through the interior reaches the boundary.

By (1) and (4), if $C$ is saturated it equals the component of
$H(C)$ through **any** point of $C$. There is no need to be told a
point. Maximize the first coordinate over $H(C)$. From any maximizing
point its forward axial ray must meet $C$, necessarily at distance
zero. This also shows that two saturated bodies with equal intersections
$H(C)$ coincide. We do not assume $H(C)$ itself connected.

## Escape with one bend

Fix any $d\in\mathcal D$ once and for all. Define
$$
 B_d(Z)=\{p:\exists r\ge0,\ p+rd\in Z,\
                   [p,p+rd]\subseteq H(Z)\}.
$$
This has the equivalent test
$$
 p\in B_d(Z)\iff
 \forall t\ge0,\quad [p,p+td]\cap Z\ne\varnothing
                      \quad\text{or}\quad p+td\in H(Z).           \tag{5}
$$
The forward implication follows by splitting at $r$. In the reverse
direction take $t=0$ to get a hit along $d$, then use the first such
hit as $r$. Earlier points are in $H(Z)$ by (5). Equivalently every
path formed by the segment and a ray from its end in any one of the
26 directions meets $Z$.

For compact $Z$ the test for each fixed $t$ is closed by compactness of
$[0,t]$ and closedness of $H(Z)$. The intersection is compact since
$B_d(Z)\subseteq H(Z)$. For connected $Z$ all defining segments
touch $Z$ and stay in $B_d(Z)$, giving connectedness. The operation is
monotone and preserves poses by (4). Also $H(B_d(Z))=H(Z)$ by
monotonicity and the identity for $H$ above. Appending two defining
segments now gives $B_d(B_d(Z))=B_d(Z)$.

For saturated $C$, (1) gives $B_d(C)=C$. All interior points of $C$
can use their first boundary hits and $H(\partial C)=H(C)$. Hence
$$
                     B_d(\partial C)=B_d(C)=C.                   \tag{6}
$$
For $p\notin C$ the negation of (5) for $C$ supplies precisely the
promised escape with at most one bend. Every exterior point is
therefore in an unbounded component of the complement of $\partial C$.
Every interior component is bounded and separated from the exterior
in that complement. This proves the topological description as well.

## The volume carried by a boundary

Write $Q$ for either $F_d$ with $d\ne0$ or $B_d$ with $d\in\mathcal D$.
For $M>0$ and $v\ge0$ an ordinary passage of **exactly** volume $v$
exists if and only if there is a compact connected $Z$ with
$$
          |Z|=0,\qquad Z\text{ passes},\qquad |Q(Z)|\ge v .
$$
The same equivalence holds with compact connected traces throughout.
Indeed, extend a witness to a saturated body with the same poses
and take its boundary. Conversely $Q(Z)$ passes with the same poses,
and the [exact volume theorem](REMOTE_VOLUME_SETS.md) realizes the
requested volume. One may impose $Z=\partial Q(Z)$ in the search.
The same argument starting from a largest member of an admissible
[pose class](REMOTE_VOLUME_SETS.md#fixed-traces-and-exact-pose-classes)
realizes its whole interval $[0,|Q(Z)|]$ with a single boundary
representative for the top value.

In particular, at six a full-size ordinary maximizer exists exactly
when some such $Z$ passes continuously and $|B_d(Z)|=V$. Only the
surface moves in this formulation. An ordinary passage of that
surface is still required. Connectedness of the surface gives no
path in the space of poses.

## Verification

The [combined check](verify_exposure.py) includes the following files.

| Claim | Lean source |
| --- | --- |
| Exterior rays and connection outside the interior | [RemoteExterior](RemoteExterior.lean) |
| Connectedness, zero volume and preservation of poses | [RemoteShell](RemoteShell.lean) |
| Maximality (1), sweep and reconstruction (2) | [RemoteReconstruct](RemoteReconstruct.lean) |
| Ordinary and relaxed volumes, attainment and capacity with $F_d$ | [RemoteShellVolume](RemoteShellVolume.lean) |
| Strict margin (3), cones and missing directions | [RemoteOctants](RemoteOctants.lean) |
| The intersection (4), recovery and uniqueness | [RemoteVisibility](RemoteVisibility.lean) |
| The escape test (5), reconstruction (6) and volume criteria | [RemoteOneBend](RemoteOneBend.lean) |

The bounded-component description follows here from the escape theorem.

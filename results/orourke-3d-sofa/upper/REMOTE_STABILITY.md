# Stability, boundary area and Euclidean neighborhoods

Write $d_H$ for Euclidean Hausdorff distance, $D_\delta$ for the
closed ball of radius $\delta$ about zero, and $B_\delta=B+D_\delta$.
Use an axis-parallel box $Q$ of side lengths $b_1,b_2,b_3$ and put
$$
                \Sigma=b_1b_2+b_1b_3+b_2b_3.
$$
For compact connected bodies consider two hypotheses.

* **Saturation**, as in the [boundary theorem](REMOTE_SHELL.md), gives
  a missing open octant at every boundary point. Set $d=3$.
* **Volume maximality at fixed pose data**, as in the
  [wedge theorem](REMOTE_FACES.md#the-two-wedge-tests), gives a missing
  open right-angle wedge at every boundary point. Set $d=2$. This
  applies to every ordinary or relaxed maximizer.

Thus for each $q\in\partial B$ there are $d$ orthonormal vectors
$a_i$ such that
$$
             \{x:a_i\cdot(x-q)>0\text{ for all }i\}\cap B=\varnothing. \tag{1}
$$
Throughout, $|S|$ denotes volume. We use the normalization of
$\mathcal H^2$ giving ordinary area on planes.

## Results

Suppose $B,C\subset Q$ satisfy the indicated hypothesis and
$d_H(B,C)\le\delta$. Then
$$
 \begin{aligned}
 d_H(\partial B,\partial C)&\le \sqrt d\,\delta,\\
 \big||B|-|C|\big|\le |B\mathbin{\triangle} C|
      &\le 2^{d+1}(d+\sqrt d)\,\delta\Sigma,\\
 \mathcal H^2(\partial B)&\le 2^d\Sigma.                           \tag{2}
 \end{aligned}
$$
The middle coefficient is less than $28$ for maximal bodies and less
than $76$ for saturated bodies. A proof using a finite set of directions
gives the respective coefficients $80$ and $216$ and is checked in Lean.
The boundary is a finite union of compact pieces of Lipschitz graphs.
Its two-sided tube satisfies
$$
             \lim_{\delta\downarrow0}
               \frac{|(\partial B)_\delta|}{2\delta}
                        =\mathcal H^2(\partial B).                 \tag{3}
$$
Neither convexity nor a smooth boundary is assumed.

An additional estimate uses actual passage through the corridor.
For **every** body admitting a relaxed passage at some $M\ge\sqrt{33}$,
and for all $\delta\ge0$,
$$
 \boxed{\quad |B_\delta|\le(1+2\delta)^3 V.\quad}                   \tag{4}
$$
The same holds at $M\ge16/3$ for bodies of volume at least $481/250$.
In particular **every relaxed or ordinary maximizer at those gaps**
satisfies
$$
       6(\pi/6)^{1/3} V^{2/3}
       \le \mathcal H^2(\partial B)\le 6V\le 657/50 .                \tag{5}
$$
The lower estimate is the isoperimetric inequality. For the upper
estimate we need a one-sided consequence of the graph description.

## Crossing a nearby boundary

Take $p\in\partial B$. Choose $z\in C$ within $\delta$ of $p$.
For $t>\delta$, the point $y=p+t\sum_i a_i$ lies at distance at
least $t$ from $B$ by (1), so $y\notin C$. The segment $[z,y]$
meets $\partial C$ and stays in the closed ball about $p$ of radius
$\sqrt d\,t$. Let $t$ decrease to $\delta$ and use compactness.
This proves the one-sided estimate even for arbitrary compact $C$
near $B$. Reverse the roles to get the first line of (2).

## A bound from a single view

For any compact $S\subset Q$, nonzero $k$ and $h>0$ write
$$
 E_k=\{p\in S:p+tk\notin S\text{ for every }t\ge h\},\qquad
 A=Q\cap\{x:x+tk\in S\text{ for some }t\ge0\}.
$$
The second factor in $A$ is closed and is preserved by shifts
backwards along $k$. We have $E_k\subset A\setminus(A-hk)$.
The latter difference has the same volume as $(A-hk)\setminus A$,
which lies in $(Q-hk)\setminus Q$. Taking the three coordinate
strips of that box gives
$$
                  |E_k|\le h\sum_i |k_i|\prod_{j\ne i} b_j.        \tag{6}
$$

This applies in either of the following situations, with $\delta>0$.

1. Take $S=B\cup C$ and count all $p\in B\mathbin{\triangle} C$.
   For $p\in C\setminus B$ choose $q\in\partial B$ within $\delta$
   by following a segment to a nearest point of $B$. Every point of
   $S$ lies within $\delta$ of $B$. For $p\in B\setminus C$ exchange
   $B,C$. Both cases use the **same** sets $E_k$.
2. Take any compact $S\subset B_\delta$ and count the points of
   $S$ within $\delta$ of $\partial B$. In particular $S=B_\delta$
   gives the whole two-sided tube, using a box containing $B_\delta$.

For a finite estimate, in the octant case choose one of the
[26 steps](REMOTE_SHELL.md#one-step-for-three-axes) $k$ for which
$a_i\cdot k>1/6$ for every $i$. In the wedge case one of the
[twelve face diagonals](REMOTE_FACES.md) has $a_i\cdot k>1/5$.
These vectors have entries in $\{-1,0,1\}$ and are used at their
given lengths. For $t\ge12\delta$ or $t\ge10\delta$, respectively,
$p+tk$ cannot lie in $S$. Otherwise a point of $B$ within $\delta$
of it would satisfy all the strict inequalities in (1). Thus the
counted points lie in the union of $E_k$. Each coordinate is nonzero
for 18 of the 26 vectors, or for 8 of the 12. Summing (6) gives
$216\delta\Sigma$ or $80\delta\Sigma$, respectively.

For example, an approximation by the union of all closed grid cubes
of side $s$ meeting $B$ adds material only within $\sqrt3\,s$ of the
boundary. The tube estimate applies with $\delta=\sqrt3\,s$ and a
box containing the enlarged body. It does not require saturation of
the discrete approximation.

## Averaging the views

Now let $k$ be uniformly distributed on the unit sphere. For each
counted point $p$ and its chosen $q$, put $s_i=a_i\cdot(p-q)$.
The inequalities
$$
                  a_i\cdot k>(\delta-s_i)/h\quad(1\le i\le d)
$$
suffice for $p\in E_k$. Indeed the right sides are nonnegative and
$p+tk$ has scalar displacements greater than $\delta$ for every
$t\ge h$. In an orthonormal frame the signs of the coordinates are
independent fair signs, independent of the absolute coordinates.
Each absolute coordinate is uniform on $[0,1]$. Conditional on the
required signs, a union bound therefore gives
$$
 \Pr(p\in E_k)\ge
 2^{-d}\left(1-\frac{\sum_i(\delta-s_i)}h\right)
 \ge 2^{-d}\left(1-\frac{(d+\sqrt d)\delta}h\right).
$$
The last step uses $\sum_i s_i^2\le\delta^2$. Take
$h=2(d+\sqrt d)\delta$, giving probability at least $2^{-d-1}$.

The set of pairs $(p,k)$ with $p\in S$ and $p+tk\in S$ for some
$t\ge h$ is closed, since $t$ is bounded by the diameter of $S$.
No measurable choice of $q$ or of the frame is needed. Integrate
(6) using Fubini and $\mathbb E|k_i|=1/2$. The volume of the counted
set is at most $2^{d+1}(d+\sqrt d)\delta\Sigma$. The case $\delta=0$
of the symmetric difference follows from equality of compact sets.

## Area from the visible part of the boundary

For each finite direction above, take the piece of $\partial B$ at
which the open balls of radius $t/c$ centered at $p+tk$ miss $B$
for **every** $t>0$, with $c=6$ or $5$. This piece is closed, and
these pieces cover $\partial B$. Write $e=k/|k|$. If two points
on a piece differ by $ue+v$, $u>0$, $v\perp e$, then the ball at
$t=u/|k|$ forces $u\le c|k||v|$. Thus each piece is a compact
Lipschitz graph over a compact subset of $e^\perp$. This proves
rectifiability and finiteness of $\mathcal H^2$.

At almost every point of a piece, the base has density one and
a Lipschitz extension of its height function is differentiable.
Every direction in the tangent plane is then approximated by
directions to other boundary points. The plane cannot meet the
open cone in (1) translated to the origin. Equivalently, a unit
normal $n$ to the plane has, up to sign, the form
$\sum_i c_i a_i$ with $c_i\ge0$. Indeed a nonzero normal component
in the orthogonal complement would allow any prescribed positive
coordinates in the plane. Mixed signs among the coefficients would
also allow a strictly positive solution of the plane equation.
One may use the normal of the first covering piece at a point of
overlap, discarding its exceptional null set.

For any unit $k$, let $V_k$ be the set of $p\in\partial B$ with
$p+tk\notin B$ for all $t>0$. Projection onto $k^\perp$ is injective
on $V_k$. By the area formula applied to disjoint portions of the
graphs,
$$
  \int_{V_k}|n\cdot k|\,d\mathcal H^2
    \le |\operatorname{proj}_{k^\perp} Q|_2
    =\sum_i |k_i|\prod_{j\ne i} b_j.
$$
The box formula follows by projecting the three forward faces.
Visibility is Borel by taking the countable conditions $t\ge1/m$.
Average over $k$. At each regular $p$, the positive signs in (1)
already suffice for visibility. On those signs
$|n\cdot k|=\sum_i c_i|a_i\cdot k|$, contributing
$2^{-d-1}\sum_i c_i\ge2^{-d-1}$ to the average. The right side
averages to $\Sigma/2$, giving the last estimate of (2).

## From a graph to its tube

Let $G$ be one of the compact graphs, with height $f$ over $F$
and upward direction $e$. Fix $y\in F$ of density one where an
extension of $f$ is differentiable. For $p=y+f(y)e$ and any fixed
real $s$,
$$
 \lim_{\delta\downarrow0}
   \frac{\operatorname{dist}(p+\delta s e,G)}{\delta}
     = |s|\,|n(p)\cdot e|.                                       \tag{7}
$$
For the lower bound a nearest point is within $2\delta|s|$ of $p$,
so differentiability puts it within $o(\delta)$ of the tangent
plane. For the upper bound take the orthogonal projection of
$p+\delta s e$ on that plane. Its base point is within $o(\delta)$
of $F$ by density one. Otherwise a fixed positive fraction of a
shrinking disk would be outside $F$. Differentiability gives a graph
point within $o(\delta)$ of the projected point.

For vertical sections above $F$ the heights in $G_\delta$ satisfy
$|s|\le1+\operatorname{Lip} f$. Above any base point outside $F$
the section is eventually empty. Using the same extension as center
gives the same uniform height bound everywhere, over a fixed bounded
base for $\delta\le1$. Dominated convergence with (7) gives
$$
 \lim_{\delta\downarrow0}|G_\delta|/(2\delta)
   =\int_F |n\cdot e|^{-1}\,dy=\mathcal H^2(G).
$$
For a finite union, the upper bound follows by induction, subtracting
at least the tube of the intersection with the last graph. That
intersection is a compact subset of the last graph. For the lower
bound choose disjoint compact subpieces of the graphs with total
area arbitrarily close to the area of the union, using inner
regularity after disjointizing the cover. Their small tubes are
disjoint. This proves (3).

On each graph all points strictly above it on the same vertical
ray are outside $B$, by the empty-ball property of that piece.
Using only $s>0$ on the separated compact subpieces gives
$$
 \liminf_{\delta\downarrow0}
       \frac{|B_\delta|-|B|}{\delta}\ge\mathcal H^2(\partial B).    \tag{8}
$$
This step allows parts of the body of zero thickness. For the lower
bound in (5), the classical isoperimetric inequality in space gives
$6(\pi/6)^{1/3}|B|^{2/3}\le P(B)$, and $P(B)\le\mathcal H^2(\partial B)$
by the finite-boundary-measure criterion for finite perimeter.

## Transferring a neighborhood through the turns

Put $w=(1+2\delta)^{-1}$ and choose $L,M>0$ with
$L+1=(1+2\delta)(M+1)$. If $B$ passes at $L$, then for **every**
$C\subset B_\delta$ the scaled set $wC$ fits the same transformed
poses at $M$. This holds for both ordinary and relaxed passages.
The [margin construction](REMOTE_MARGINS.md) protects $wB$ with
radius $w\delta=(1-w)/2$. Every point of $wC$ is within that
Euclidean distance of $wB$. Rotations preserve the distance, so
the protected poses suffice. For a compact connected trace, map
the trace by the same affine rule on poses and join the shifted
entrance by the same axial slide. The union is compact and connected.
For $C=B_\delta$ we obtain
$$
            |B_\delta|\le(1+2\delta)^3 W(M)                       \tag{9}
$$
in the relaxed case, with $V(M)$ on the right in the ordinary case.
The [ball comparison](REMOTE_BALL.md) supplies the complementary
lower bound $(|B|^{1/3}+2\delta(\pi/6)^{1/3})^3$.

For a distant passage choose **any** $\delta\ge0$, set $M=6$ and
transfer the original body to $L=7(1+2\delta)-1$ by the
[separation theorem](REMOTE_SEPARATION.md). This proves (4).
At a maximizer, subtract $|B|=V$ and use (8) to obtain (5).
At other lengths, if the left derivative $W'_-(L)$ exists and is
finite, (8) and (9) at a relaxed maximizer give
$$
       \mathcal H^2(\partial B)\le 6W(L)-2(L+1)W'_-(L).
$$
The corresponding statement holds with $V(L)$ at an ordinary
maximizer under the same derivative assumption.

There is also a stability bound for nearly optimal bodies. If $B,C$
admit distant relaxed passages and $d_H(B,C)\le\delta$, then
$$
 |B\mathbin{\triangle} C|\le
 2\big((1+2\delta)^3-1\big)V+(V-|B|)+(V-|C|).
$$
Indeed $C\setminus B\subset B_\delta\setminus B$ and vice versa.
This bound needs no saturation and no containing box.

## Verification

The [combined Lean check](verify_exposure.py) covers the following parts.

* [RemoteShellMetric](RemoteShellMetric.lean) and [RemoteFaceMetric](RemoteFaceMetric.lean)
  prove the boundary distance estimates.
* [RemoteRayCut](RemoteRayCut.lean) and [RemoteRaySum](RemoteRaySum.lean)
  give the strip inequality and the sum over the grid directions.
  [RemoteShellError](RemoteShellError.lean) and [RemoteFaceError](RemoteFaceError.lean)
  give the finite tube, symmetric difference and volume estimates.
* [RemoteParallel](RemoteParallel.lean) proves the passage comparison
  for arbitrary nearby sets, the resulting volume bounds, (4) and
  the estimate for two nearly optimal bodies. The version below
  $\sqrt{33}$ uses the large-volume diameter exclusion as an input.

The spherical averaging, the area and tube limits and the consequences
for surface area are written proofs. The last numerical step in (5)
uses the [section calculation](REMOTE_EXPOSURE.md).

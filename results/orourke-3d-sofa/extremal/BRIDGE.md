# A necessary four-point contact for a relaxation gap

Write $W(M)$ for the relaxed supremum allowing a continuum of poses, and $V(M)$ for ordinary continuous traversal. The [limit theorem](RELAXATION.md) supplies a maximizing relaxed body at $M=4$. Here is a condition on its rotations which suffices to recover the ordinary **supremum at that same length**.

Let $B$ be a compact connected body with a relaxed passage at $M>0$. Write $F$ for the compact connected set of rotations of that passage. At a given rotation, use the extrema of $P=RB$ and put
$$
d_x(p)=x_+-p_x,\quad d_z(q)=q_z-z_-,\quad g(p,q)=q_y-p_y .
$$
A pair with $d_x(p)>1$ and $d_z(q)>1$ is called here a pair of opposite protrusions. Feasibility implies $g(p,q)\ge M$, by the [translation criterion](ORIENTATIONS.md). Suppose that for some $\eta>0$ every such pair at every rotation in $F$ satisfies $g(p,q)\ge M+\eta$. The condition is vacuous when no such pairs occur.

**Clearance conclusion.** There are connected rational polycubes with ordinary passages through $K_M$ and volumes arbitrarily close to $|B|$. In particular, if a relaxed optimizer has this uniform slack, then $V(M)=W(M)$. This applies whenever a relaxed optimizer has diameter at most $M$, including equality.

**Proof.** Anchor $B$ at zero. For $s<1$ let $Q$ be the union of closed cubes of a sufficiently fine rational grid meeting $sB$. It is connected, contains $sB$ and lies within Euclidean distance $e$ of $sB$. Take $s$ close enough to one for $s(M+\eta)>M$ and choose the grid so that $2e<\min(1-s,s(M+\eta)-M)$. The diameter-only case with no opposite pair needs just $2e<1-s$.

For every $R\in F$, a point $p'$ of $RQ$ has a corresponding $p\in RB$ with $|p'-sp|\le e$. The extrema of $RQ$ differ from the scaled extrema by at most $e$. Thus $d_x(p')>1$ for the enlarged body implies $s d_x(p)>1-2e\ge s$ for the old body. The same implication holds for $d_z$. The new total height is at most $s(M+2)+2e\le M+2$. A new lower protrusion is at most $s+2e\le1$ above the new minimum height, and a new upper protrusion is at most that far below the top. Finally every new opposite pair has height gap at least $s(M+\eta)-2e\ge M$; if no old opposite pair exists, neither does a new one. These are precisely the four orientation tests for $Q$. The marked endpoint rotations retain both required unit widths since $s+2e\le1$.

The compact connected set $F$ therefore lies in the admissible rotation space of $Q$ and meets both endpoint sets. The polycube is semialgebraic, so the [component criterion](ORIENTATIONS.md#connecting-orientations) gives an ordinary continuous passage. Its volume is at least $s^3|B|$ and converges to $|B|$ as $s\uparrow1$ and $e\downarrow0$ (compact-set neighborhood continuity). At a feasible orientation the lower and upper protrusion sets are disjoint by $M>0$. For an opposite pair, $q_x>p_x$, $q_z>p_z$ and $q_y-p_y\ge M$. Their distance is strictly greater than $M$. Hence diameter at most $M$ precludes all opposite pairs.

**Necessary near-contacts.** Suppose $|B|>V(M)$ for a relaxed body, in particular for a relaxed optimizer if $W(M)>V(M)$. For every sufficiently small $h>0$ and every sufficiently fine rational cover of $(1-h)B$ of radius $e\le h^2/4$, there exist a rotation in $F$ and an old opposite pair with
$$
d_x(p),\ d_z(q)>\frac{1-2e}{1-h},\qquad
M\le g(p,q)<\frac{M+2e}{1-h}.
$$
Indeed the covering polycube has volume at least $(1-h)^3|B|>V(M)$ and cannot have an ordinary passage. Its endpoint widths still fit, and its first three tests hold at every rotation in $F$, as above. It must therefore fail the fourth test at some rotation. Passing back to the old pair gives the displayed inequalities. The extrema in $d_x,d_z$ supply the other two points of the obstruction. The conclusion forces opposite protrusions with a gap approaching $M$ with an upper error of order $h$; it also gives $\operatorname{diam} B>M$.

These statements distinguish a precise possible failure of the relaxation from arbitrary failure of path connectedness. They do not rule out that contact mechanism for an unrestricted optimizer of $K_4$.

## A clearance test using depth and height together

In the same notation, for $a>1$ define
$$
G(a)=\inf\{g(p,q):R\in F,\ p,q\in RB,\ d_x(p)\ge a,\ d_z(q)\ge a\}.
$$
The value is $+\infty$ when the set is empty. Otherwise the infimum is attained, since the extrema in the two depths depend continuously on $R$ and the test uses a closed subset of the compact rotation and material product. The function depends on the chosen body and rotation trace.

For every $M'\ge M$, there is a depth-dependent transfer inequality
$$
G(a)>aM'\quad\Longrightarrow\quad V(M')\ge |B|/a^3.
$$
In particular it suffices for recovery at the original length that $G(a)>aM$ for a sequence $a\downarrow1$. This permits opposite protrusions with height gaps arbitrarily close to $M$. A sufficient pointwise condition is $g(p,q)>M\min(d_x(p),d_z(q))$ at all strict opposite pairs, by the attainment of the finite infima above.

To prove the transfer, choose $s<1/a$ sufficiently close to $1/a$ that $sG(a)>M'$. Take a rational cubical outer cover of $sB$ within Euclidean distance $e$ of it, with
$$
2e<\min\{1-sa,\ 1-s,\ sG(a)-M'\},
$$
omitting the last entry when $G(a)=+\infty$. As in the same-length argument, a cover point that protrudes on a given side comes from a material point whose original depth on that side exceeds $(1-2e)/s>a$. Thus any new opposite pair comes from an old pair in the definition of $G(a)$, and its new height gap is at least $sG(a)-2e>M'$. With $G(a)=+\infty$ there is no new opposite pair. The total height is at most $s(M+2)+2e<M'+2$ and the two upper bounds on individual protrusion heights are at most $s+2e<1$. The marked terminal rotations have their two entrance or exit widths at most $s+2e<1$. The finite cubical cover is connected and the [semialgebraic passage criterion](ORIENTATIONS.md#connecting-orientations) supplies a continuous passage at $M'$. Its volume is at least $s^3|B|$. Let $s\uparrow1/a$ to obtain the inequality. [Scalar depth and height margins checked in Lean](SlabCover.lean)

Conversely, if $|B|>V(M)$, then for **every** $1<a<(|B|/V(M))^{1/3}$ there is a pose with an opposite pair of normalized depths at least $a$ and a height gap at most $aM$. The transfer inequality excludes $G(a)>aM$ throughout this range, and compactness supplies the pair. Thus a gap in the volume comparison forces a depth and height obstruction at each scale in a whole interval, even if the witnessing rotation varies with the scale.

### The obstructing rotations must separate the endpoints

Fix $M'\ge M$ and $a>1$. In the entire feasible orientation set $\Omega_M(B)$ let $D_a$ consist of the rotations at which at least one pair satisfies
$$
d_x(p)\ge a,\qquad d_z(q)\ge a,\qquad g(p,q)\le aM'.
$$
The set $D_a$ is closed by compactness of the body and continuity of the extrema. If **any connected subset** of $\Omega_M(B)\setminus D_a$ meets both entrance and exit orientation sets, then $V(M')\ge |B|/a^3$. This applies to a connected subset of the original trace even if that subset is not closed.

To see this, put $s=1/a$. At a rotation outside $D_a$ the body $sB$ passes the four translation tests at $M'$ with strict disjunctions. Its total height is less than $M'+2$. For an individual unit-height test, if the new depth is at least one then the old depth is at least $a>1$, so the old height restriction applies and the scaled height is at most $s<1$. For the opposite-pair test, if both new depths are at least one then both old depths are at least $a$. Exclusion from $D_a$ makes the new height gap strictly greater than $M'$. Hence in each pointwise test at least one of its finitely many affine branches is strict, even at an equality of depths.

The strict tests define an open subset of $SO(3)$. For each test take the minimum of the signed violations in its finite disjunction and the maximum over the compact indexed material points. Each resulting function is continuous in the rotation and is strictly negative at the rotations in question. The connected subset therefore lies in one component of that open set. The component is path connected, so there is a continuous orientation path between the marked endpoints inside the open set. Along its compact image all strict tests have uniform slack. The marked entrance and exit widths of $sB$ are at most $s$. A fine connected rational polycube cover of $sB$ preserves all these inequalities and has volume at least $s^3|B|$. The [semialgebraic orientation criterion](ORIENTATIONS.md#connecting-orientations) converts the orientation path for the cover into an ordinary rigid passage.

In particular, if $|B|>V(M')$ and $1<a<(|B|/V(M'))^{1/3}$, the closed set $D_a$ separates all feasible entrance orientations from all feasible exit orientations inside $\Omega_M(B)$. Every connected relaxed trace joining those ends at length $M$ crosses this set. For a same-length relaxation gap this is a separator in rotation space at each of the specified depths. It complements the [necessary separator in material coordinates](CONNECTORS.md#a-geometric-separator-required-by-a-gap).

For the same-length problem one can also work with a single closed set,
$$
D_0=\bigcap_{\epsilon>0}\overline{\bigcup_{1<a<1+\epsilon}D_a},
$$
where the closures are taken in $\Omega_M(B)$. Any compact connected set of orientations joining the ends and avoiding $D_0$ also avoids every $D_a$ for all sufficiently small $a-1$. Otherwise choose a sequence of offending rotations and take a limit in the compact connected set. This yields an orientation in $D_0$. Consequently a trace avoiding $D_0$ recovers its full volume, and a same-length gap forces every compact connected joining trace to meet $D_0$. End orientations for $M>1$ have neighborhoods disjoint from $D_0$: their total height is at most one and every opposite pair requires height gap at least $M$. Each point of $D_0$ is a limit as $a\downarrow1$ of the configurations below.

### The order of support points at a separating rotation

Take $M'=M$, $a>1$ and $R\in D_a$ with a witnessing pair $(p,q)$. Put $\theta_a=\arccos(1/a)$. Suppose both arcs obtained by rotating $RB$ about the world $x$ axis through $[0,\theta_a)$ and about the world $z$ axis through $(-\theta_a,0]$ consist of feasible orientations in $K_M$. Then every point attaining $x_+$ has height strictly below $p_y$, and every point attaining $z_-$ has height strictly above $q_y$. The arc hypothesis holds uniformly for sufficiently small $a-1$ on a compact subset of the interior of $\Omega_M(B)$.

For the first arc, suppose $s$ attains $z_-$ with $s_y\le q_y$. A rotation by $0\le\theta<\theta_a$ about $x$ leaves the lower depth unchanged. The new upper depth is at least the new $z$ difference between $q$ and $s$, namely
$$
d_z(q)\cos\theta+(q_y-s_y)\sin\theta\ \ge\ a\cos\theta>1.
$$
The new height gap is $g(p,q)\cos\theta-(q_z-p_z)\sin\theta$. The original pair is strictly opposite, so $q_z-p_z>0$ by disjointness of the two protrusion sets at a feasible rotation. Taking $\theta\uparrow\theta_a$ makes the limiting gap strictly below $g(p,q)/a\le M$. A nearby angle below $\theta_a$ has both strict protrusions and height gap below $M$, contradicting feasibility.

For the second arc, suppose $r$ attains $x_+$ with $r_y\ge p_y$. Rotating by $-\theta$ about $z$ leaves the upper depth unchanged and makes the lower depth at least $d_x(p)\cos\theta+(r_y-p_y)\sin\theta>1$. The height gap becomes $g(p,q)\cos\theta-(q_x-p_x)\sin\theta$. Again $q_x-p_x>0$ and the same limit contradicts feasibility. In normal coordinates $p_y\le1$ and $q_y\ge M+1$, so the respective supporting points are in the lower and upper height layers.

Consequently a relaxed passage with a rotation trace lying in the interior of $\Omega_M(B)$ recovers its full volume whenever each pair of strict opposite protrusions along the trace has either an $x_+$ support at height at least $p_y$ or a $z_-$ support at height at most $q_y$. The compact trace has the above arc neighborhoods for all small $a-1$, so it avoids $D_a$ and the separator criterion applies. This is a sufficient condition on the trace of a given body.

### Transverse separation in the interior

Suppose every rotation within angle $\rho\in(0,\pi/2)$ of $R$ lies in the interior of $\Omega_M(B)$. For a pair witnessing $R\in D_a$ with $M'=M$, we have
$$
q_x-p_x\ ,\ q_z-p_z\ \ge\ M\frac{1-a\cos\rho}{\sin\rho}.
$$
The bound applies to both coordinates. In particular, on any compact subset of the interior, these two separations are bounded below by a positive constant for all $a>1$ sufficiently close to one. Hence a sequence of obstructing pairs with one vanishing transverse separation can accumulate only at the boundary of $\Omega_M(B)$.

For the $z$ bound choose a point $s$ attaining $z_-$ and put
$$
H=g(p,q)/M,\qquad \eta=(q_z-p_z)/M,\qquad b=d_z(q),\qquad \beta=s_y-q_y.
$$
We have $1\le H\le a\le b$, $\eta>0$. Under a rotation about $x$ by angle $\theta$, the height gap divided by $M$ becomes $H\cos\theta-\eta\sin\theta$. The oriented $z$ difference of $q$ and $s$ becomes $b\cos\theta-\beta\sin\theta$ and is a lower bound on the new upper depth. The lower depth is unchanged and greater than one. If $H=1$, a small positive rotation decreases the height gap below $M$ while retaining both strict depths, contradicting feasibility. Thus $H>1$.

Assume for contradiction that $a\cos\rho+\eta\sin\rho<1$. There are angles $\theta_+,\theta_-\in(0,\rho)$ at which the height gap divided by $M$ equals one, for the positive rotation by $\theta_+$ and negative rotation by $-\theta_-$ respectively. Choose roots at which the height gap becomes strictly smaller just farther along the corresponding arc. Such roots exist since $H>1$ and the value is below one at both endpoints by the assumed inequality. At either root the $z$ difference must be at most one. Otherwise a slightly farther rotation gives height gap below $M$ with both depths greater than one. Subtract the two equalities for the height gap to get
$$
(b-H)\cos\theta_+\le(\beta-\eta)\sin\theta_+,
\qquad
(b-H)\cos\theta_-\le(\eta-\beta)\sin\theta_-.
$$
All sines and cosines here are positive. Since $b\ge H$ these inequalities give $b=H$ and $\beta=\eta$. [Scalar comparison checked in Lean](SlabCover.lean)

At the positive root let $B'=q'-s'$ and $C'=q'-p'$ in the rotated world coordinates. Now $B'_z=1$ and $C'_y=M$. The first derivatives of these coordinates under a further infinitesimal rotation $Y$ are $Y\cdot(B'\times e_z)$ and $Y\cdot(C'\times e_y)$. The first gradient is nonzero since $|B'|\ge b\ge a>1$, and its $z$ component is zero. The second has $z$ component $C'_x=q_x-p_x>0$. The two gradients are linearly independent. Hence there is a direction increasing $B'_z$ while decreasing $C'_y$. A small rotation in this direction also keeps the lower depth greater than one by continuity. The positive root is an interior feasible orientation, so this produces the forbidden pair in a feasible orientation. This contradiction proves $a\cos\rho+\eta\sin\rho\ge1$. For the $x$ separation, use rotations about the $z$ axis with the opposite angle signs and the supporting point for $x_+$. The same first-derivative argument uses $q_z-p_z>0$.

It follows that a compact trace in the interior recovers the full volume if every limiting opposite pair along that trace with height gap $M$ has a vanishing transverse separation in at least one of $x,z$. Otherwise a sequence of $D_a$ witnesses on the trace as $a\downarrow1$ would give a limiting pair contradicting the uniform transverse lower bounds.

### Three directions at a limiting interior obstruction

Let $a_i\downarrow1$ and $R_i\in D_{a_i}$ converge to an interior rotation. Choose witnessing pairs $p_i,q_i$ and corresponding support points $r_i$ at $x_+$ and $s_i$ at $z_-$. On a subsequence all four world points converge. Denote their limits by $p,q,r,s$ and write $A=r-p$, $B_0=q-s$, $C=q-p$. Then
$$
A_x=B_{0,z}=1,\quad C_y=M,\quad C_x,C_z>0,\quad
-A_y\ge C_x/M,\quad -B_{0,y}\ge C_z/M.
$$
Indeed the transverse lower bounds apply uniformly near the limiting rotation, and the height gap tends to $M$. The first of the two root inequalities above, which requires only the positive arc, gives $s_{i,y}-q_{i,y}\ge(q_{i,z}-p_{i,z})/M$. The opposite signed arc about $z$ gives $p_{i,y}-r_{i,y}\ge(q_{i,x}-p_{i,x})/M$. Thus $A_y$ and $B_{0,y}$ are strictly negative in the limit. Both depths are at least one. If both were greater than one, a small rotation decreasing $C_y$ would preserve both depths, contradicting the interior hypothesis. If just the lower depth were greater than one, the two derivatives $B_0\times e_z$ and $C\times e_y$ would be independent, because the first has nonzero $x$ component and zero $z$ component while the second has nonzero $z$ component. One could increase the upper depth and decrease $C_y$, again a contradiction. If just the upper depth were greater than one, the independent derivatives $A\times e_x$ and $C\times e_y$ give the same contradiction. This proves both depth equalities. At the normalized limiting placement the two points therefore meet the reentrant edges at heights one and $M+1$.

At this rotation there must be a pointwise balance
$$
C\times e_y=\lambda(A\times e_x)+\mu(B_0\times e_z),
\qquad \lambda=\frac{C_x}{-A_y},\quad \mu=\frac{C_z}{-B_{0,y}},
\quad \lambda,\mu>0,\quad \lambda+\mu\le M.
$$
The first two depth gradients are independent by the signs of $A_y$ and $B_{0,y}$. If the height gradient were outside their span, one could make its derivative negative in the common null direction, then add a small perturbation increasing both depths. If it were in their span with a negative coefficient, choose both depth derivatives positive and the one with negative coefficient large enough to decrease the height gap. Neither direction can exist at an interior feasible orientation. The coefficients then follow from the $x$ and $z$ components, and the $y$ component gives $\lambda A_z=\mu B_{0,x}$.

To prove the sum bound, choose an angular velocity with both depth derivatives equal to $-1$ at the limiting rotation. The height derivative is then $-(\lambda+\mu)$. If $\lambda+\mu>M$, fix $0<c<1$ with $c(\lambda+\mu)>M$ and apply this rotation for time $c(a_i-1)$ at $R_i$. The derivatives of the same marked support differences converge to their limiting values. The Taylor remainder is $O((a_i-1)^2)$ uniformly since the material points stay bounded. Both actual depths are thus at least $1+(1-c+o(1))(a_i-1)>1$, and the height gap is at most $M+(M-c(\lambda+\mu)+o(1))(a_i-1)<M$. These rotations are still in the interior neighborhood for large $i$, contradicting feasibility. The argument applies to every accumulation of the chosen supporting points.

### A second-order restriction

Write $c=C_x$, $d=C_z$, $\alpha=-A_y$, $\beta=-B_{0,y}$ and introduce $k$ by $A_z=\alpha k d$, $B_{0,x}=\beta k c$. The latter two equations are equivalent by the first-order balance. Every limiting interior obstruction satisfies
$$
0\le\lambda+\mu-2k(c^2+d^2)-2k^3c^2d^2
      +k^2\bigl(\lambda d^2+\mu c^2-M(c^2+d^2)\bigr).
$$
In particular when $k\ge0$ this implies $2k(c^2+d^2)\le\lambda+\mu\le M$.

Choose an angular velocity $Y$ perpendicular to both depth gradients. The height derivative also vanishes. Denote by $A_x''$, $B_{0,z}''$, and $C_y''$ their second derivatives under the constant angular velocity $Y$ at time zero. We must have $C_y''-\lambda A_x''-\mu B_{0,z}''\ge0$. In fact an additional angular acceleration $Z$ adds the corresponding first-derivative functionals of $Z$ to these second derivatives. Since the depth gradients are independent, choose $Z$ so the two corrected depth second derivatives equal a small common positive $\varepsilon$. If the displayed difference were negative, the corrected height second derivative would be $C_y''-\lambda A_x''-\mu B_{0,z}''+(\lambda+\mu)\varepsilon<0$. For example, use the motion $\exp(t[Y]_\times)\exp(t^2[Z]_\times/2)$ to realize the derivatives. For sufficiently small positive $t$ it would give both depths greater than one and height gap below $M$ in an interior feasible neighborhood, which is impossible.

Use the tangent $Y=(-kc,1,-kd)$ and the identity $Y\times(Y\times P)=Y(Y\cdot P)-|Y|^2P$ for each displacement vector $P$. Substitution into $C_y''-\lambda A_x''-\mu B_{0,z}''$ gives the asserted polynomial. If $k\ge0$, the cubic term is nonpositive and the coefficient of $k^2$ is at most $-\lambda c^2-\mu d^2$, by $\lambda+\mu\le M$. [Polynomial identity checked in Lean](SlabCover.lean)

### An interior example for the local orientation test

The limiting configuration above occurs in a connected positive-volume set when only local orientation feasibility is imposed. At $M=4$ take
$$
p=(0,1,1/2),\quad r=(1,1/2,1/2),\quad
q=(1/2,5,1),\quad s=(1/2,11/2,0).
$$
Join $[p,r]$, $[r,s]$, and $[s,q]$ and add the closed cube of side $1/8$ about the midpoint of $[r,s]$. In orientations sufficiently close to the identity, $r$ uniquely supports $x_+$ and $s$ uniquely supports $z_-$. After outer-wall normalization, lower protrusions can only occur on $[p,r]$ with highest height at $p$, and upper protrusions can only occur on $[s,q]$ with lowest height at $q$. These facts follow from the strict coordinate gaps on the other segments and from the strict ordering of heights on the two end segments. The total height and each individual unit-height test have slack at the identity and keep slack in a neighborhood. Thus the only remaining test is the pair of depths and height for $p,q$.

Let $U$ be a rotation sufficiently close to the identity. The two depths for that pair are $(U(r-p))_x$ and $(U(q-s))_z$. If both exceed one, then $U_{xy},U_{zy}<0$ since the diagonal entries are at most one. In the $x,z$ coordinates let $P$ be the transverse $2\times2$ block of $U$, $w=(U_{xy},U_{zy})$, $v=(U_{yx},U_{yz})$ and $e=(1/2,1/2)$. Orthogonality gives $P^T w+U_{yy}v=0$. The two coordinates of $Pe$ exceed $1/4$ near the identity. Hence $e\cdot v\ge |w|/4$. The height gap is consequently at least
$$
4 U_{yy}+|w|/4\ \ge\ 4(1-|w|^2)+|w|/4\ \ge\ 4
$$
for $|w|\le1/16$. This proves that the identity is interior to the feasible orientation set of this body.

At the identity the two depths are exactly one and the height gap is four. Rotating with angular velocity $(-2,0,2)$ gives first derivatives $1,1,2$ respectively. For every sufficiently small $t>0$, take $a=1+3t/4$. The new orientation has both depths greater than $a$ and gap smaller than $4a$, so it belongs to $D_a$ even though it remains in the interior. This example is a limitation of a pose-by-pose argument. The connector includes a long segment, so the [collinear triple obstruction](../upper/LONG_CHORD.md) rules out a full traversal of this example.

### A four-point configuration excluded by the complete passage

In fact the four marked points of the example already preclude a connected passing body, with any connecting material. More generally, suppose a normalized pose in $K_4$ contains the four points
$$
p=(0,1,1-d),\quad q=(c,5,1),\quad
r=(1,1-\alpha,1-d+f),\quad s=(c-e,5+\beta,0),
$$
with $c,d\in[23/50,27/50]$, $\alpha,\beta\in[9/20,11/20]$ and $|e|,|f|\le1/25$. This pose is impossible for any compact connected body with an ordinary or relaxed passage through $K_4$.

At height three, each chord joining a point of $\{p,r\}$ to a point of $\{q,s\}$ supplies an excluded disk by the [weighted long-chord lemma](../upper/LONG_CHORD.md#the-empty-ball). Choose the weight so the center of the disk lies at height three. For all four chords this weight and its complement lie in $[43/100,57/100]$, so the estimate works with either entrance ordering. The disk from $p,q$ has radius greater than $77/200$: its weight is $1/2$ and its squared chord length is at least $16+2(23/50)^2$. Its center has horizontal coordinates $(c/2,1-d/2)$, so it covers the upper-left quadrant of the unit $x,z$ square, whose points are at distance at most $27\sqrt2/100$ from that center.

The weights for $r,s$ lie between $.49$ and $.51$. Their center has $x\in[.70,.80]$ and $z\in[.20,.30]$, so every point of the lower-right quadrant is within $3\sqrt2/10$ of it. The $p,s$ center has $x\in[.18,.27]$, $z\in[.25,.31]$ and the $r,q$ center has $x\in[.69,.76]$, $z\in[.73,.82]$. Their distances to the farthest corners of the lower-left and upper-right quadrants are at most $\sqrt{.32^2+.31^2}<.45$ and $\sqrt{.31^2+.32^2}<.45$, respectively. Throughout the weight interval the factor $\ell(1-\ell)/\sqrt{\ell^2+(1-\ell)^2}$ exceeds $17/50$. The $r,s$ chord has height difference at least $4.9$, giving radius greater than $.6$. The $p,s$ and $r,q$ chords have height differences at least $4.45$, giving radii greater than $.46$. Here the other entry $4\ell$ in the radius minimum is at least $1.72$. The four disks therefore cover the entire central square at height three. [Rational comparisons checked in Lean](../upper/SectionSpan.lean)

Connectedness requires a point of the body at that height, with $x,z\in[0,1]$. The disk exclusions rule it out. This argument uses the complete earlier movement of each marked chord, which the local orientation conditions alone do not capture.

### A wider excluded contact range

The [larger empty chord balls](../upper/CHORD_YAW.md) exclude the same four-point pattern whenever its parameters satisfy the following bounds.
$$
3/10\le c,d\le7/10,\quad 1/8\le\alpha,\beta\le1,\quad
1/4\le c-e,\ 1-d+f\le3/4.
$$
Here the last chained notation requires both $c-e$ and $1-d+f$ to lie in $[1/4,3/4]$. The exclusion uses only the four material positions, connectedness and passage, so it applies to ordinary and relaxed bodies.

At height three, the ball of the chord $p,q$ gives a disk of radius at least $1/2$ centered in the upper-left quadrant. Its center is in $[3/20,7/20]\times[13/20,17/20]$, in the $(x,z)$ plane. Every point of that quadrant is within squared distance $2(7/20)^2<1/4$.

The lower-left quadrant has the disk of $p,s$. Its center has $x\in[1/8,3/8]$ and $z\in[3/20,7/20]$, so the maximum squared distance to a quadrant corner is $(3/8)^2+(7/20)^2$. The chord has length at least $4+\beta$, and its midpoint height is $3+\beta/2$. The planar disk at height three thus has squared radius at least
$$
\left(\frac12+\frac{3\beta}{8}\right)^2-\frac{\beta^2}{4}
\ge\frac{1209}{4096}>(3/8)^2+(7/20)^2.
$$
The quadratic increases on $[1/8,1]$. The upper-right quadrant is covered by the corresponding disk of $r,q$, replacing $\beta$ by $\alpha$.

For the lower-right quadrant, use the chord $r,s$. Its center has $x\in[5/8,7/8]$ and $z\in[1/8,3/8]$. Put $U=\alpha+\beta$. The chord length is at least $4+U$, and its midpoint height differs from three by at most $(U-1/4)/2$, since both heights have offsets at least $1/8$. Its disk has squared radius at least
$$
\left(\frac12+\frac{3U}{8}\right)^2-\frac{(U-1/4)^2}{4}
\ge (19/32)^2>2(3/8)^2 .
$$
The second inequality follows from concavity on $[1/4,2]$ and the two endpoint values. All four quadrants of the middle square are therefore forbidden at height three, contradicting connectedness. [Rational disk comparisons in Lean](../upper/ChordHole.lean)

### Excluding a central low-shear limit obstruction

The first-order balance at an interior limiting obstruction gives
$$
c=\lambda\alpha,\qquad d=\mu\beta,\qquad
\lambda,\mu>0,\qquad \lambda+\mu\le4,
$$
and the second-order parametrization gives $e=\beta k c$ and $f=\alpha k d$. Assume the two transverse separations satisfy $c,d\in[3/10,7/10]$. Since $0<\alpha,\beta\le1$, the balance implies
$$
\alpha,\beta\ge\frac3{37},\qquad
U:=\alpha+\beta\ge\frac3{10}.
$$
For example, $\mu=d/\beta\ge3/10$, hence $\lambda\le37/10$ and $\alpha=c/\lambda\ge3/37$; the other individual bound is symmetric. Also
$$
4\ge\frac c\alpha+\frac d\beta
\ge\frac3{10}\left(\frac1\alpha+\frac1\beta\right)
\ge\frac6{5(\alpha+\beta)},
$$
which gives $U\ge3/10$.

If $-1/14\le k\le1/6$, the remaining two point coordinates obey
$$
c-e=c(1-\beta k)\in[1/4,3/4],\qquad
1-d+f=1-d(1-\alpha k)\in[1/4,3/4].
$$
For $k\ge0$, use $\alpha k,\beta k\le1/6$ and $c,d\in[3/10,7/10]$. For $k<0$, use $-\alpha k,-\beta k\le1/14$. More generally, these coordinate margins follow directly whenever both products $\alpha k,\beta k$ lie in $[-1/14,1/6]$, with no separate bound on $k$. These margins are checked in [ChordHole.lean](../upper/ChordHole.lean).

There is also a coarse compact bound for the entire central contact branch. The second-order inequality gives $k\le11/4$: for $k\ge0$, its coefficient of $k^2$ is at most $-9/25$, while $c^2+d^2\ge9/50$ and $c^2d^2\ge81/10000$, so its left side is at most
$$
4-\frac9{25}k-\frac9{25}k^2-\frac{81}{5000}k^3,
$$
which is negative at $11/4$ and decreases thereafter. For $k<0$, put $t=-k$. The edge constraints $c(1+\beta t)\le1$ and $1-d-\alpha td\ge0$ give $\beta t,\alpha t\le7/3$. Hence $\lambda,\mu\ge(9/70)t$, and $\lambda+\mu\le4$ yields $t\le140/9$. Thus every central interior contact candidate has
$$
-\frac{140}{9}\le k\le\frac{11}{4}.
$$
The exact inequalities are checked by `bridge_contact_shear_bounds` in [ChordHole.lean](../upper/ChordHole.lean). This makes an exhaustive interval audit of the remaining four-disk union finite; the endpoint-escape cases are still unresolved.

The four points therefore have the same quadrant layout as in the wider four-point exclusion above. The $p,q$ chord disk has radius at least $1/2$ and covers the upper-left quadrant. For $p,s$ and $r,q$, the squared radius in the $y=3$ slice is at least
$$
\phi(t)=\left(\frac12+\frac{3t}{8}\right)^2-\frac{t^2}{4},\qquad
t=\beta\ \text{or}\ \alpha.
$$
Since $t\ge3/37>2/25$ and $\phi$ is increasing on $[2/25,1]$,
$$
\phi(t)\ge\phi(2/25)=\frac{2793}{10000}
>\frac{421}{1600}=\left(\frac38\right)^2+\left(\frac7{20}\right)^2.
$$
Those disks cover the lower-left and upper-right quadrants. For $r,s$, the midpoint lies in $[5/8,7/8]\times[1/8,3/8]$ in the $x,z$ plane, so every point of the lower-right quadrant is at distance at most $3\sqrt2/8$. Its midpoint height differs from three by at most $U/2$, and its sliced radius squared is at least
$$
\left(\frac12+\frac{3U}{8}\right)^2-\left(\frac U2\right)^2
=\frac14+\frac{3U}{8}-\frac{7U^2}{64}
>2\left(\frac38\right)^2
$$
for $3/10\le U\le2$. The scalar margins are checked in [ChordHole.lean](../upper/ChordHole.lean). Thus the four empty disks cover the entire central square at height three, contradicting connectedness.

The disk argument only needs the endpoint coordinates $c-e$ and $1-d+f$ to lie in $[1/4,3/4]$; a sufficient condition is that both products $\alpha k,\beta k$ lie in $[-1/14,1/6]$. More generally, if $c,d$ are central but an endpoint coordinate leaves this interval, then
$$
\alpha k\notin[-1/14,1/6]\quad\text{or}\quad
\beta k\notin[-1/14,1/6].
$$
Indeed $c-e<1/4$ or $1-d+f>3/4$ forces the corresponding product above $1/6$, while $c-e>3/4$ or $1-d+f<1/4$ forces it below $-1/14$. Thus any remaining interior contact candidate has either a transverse separation outside $[3/10,7/10]$ or an endpoint coordinate outside its central interval; the latter necessarily has an extreme signed product. These branches remain open; the result does not imply $W(4)=V^*(K_4)$.

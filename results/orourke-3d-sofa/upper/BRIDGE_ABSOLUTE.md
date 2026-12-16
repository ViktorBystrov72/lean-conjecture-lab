# Absolute windows at a diagonal and a bridge

The common mask retains the absolute positions of the two marked diagonal windows and of the three regions at a simultaneous-wing pose. The longitudinal section bound uses this same mask for every split of the occupied span. The particular orientation box that survived the earlier $59/25$ core and wing test has a cap of $1887061/10^6$ with these restrictions. A second partition gives $1886801/10^6$. Both bounds use the wing volume condition from that test.

## The two poses in the same material coordinates

Let $(s,u,v)$ be the entrance coordinates with $(u,v)\in Q=[-1/2,1/2]^2$. Place the origin of $s$ at the midpoint of the marked diagonal's outer interval on the central material line. If $h$ is the unit transverse direction of the diagonal span and $q$ its signed pitch correction, set

$$
g=\sqrt{1+q^2}\,h,\qquad m=q(-h_2,h_1),\qquad c=\sqrt{2(1+q^2)}.
$$

Writing $w=(u,v)$, use the affine endpoints

$$
L(w)=m\cdot w-D_0/2-g\cdot w,\qquad R(w)=m\cdot w+D_0/2+g\cdot w.
$$

The two diagonal windows together give $L\le s\le R$ and either $s\le L+c$ or $s\ge R-c$. The two common outer walls apply even when the inner windows overlap. At the bridge use $d=(d_x,d_z)$, $k=\sqrt{1-|d|^2}>0$ and the polar bisector convention $Ow=(u+v,-u+v)/\sqrt2$. Write $(x,y,z)$ for the bridge coordinates. They satisfy

$$
\begin{split}
(x,z)&=ds+\left(I-\frac{dd^\mathsf{T}}{1+k}\right)Ow+(b_x,b_z),\\
y&=ks-d\cdot Ow+b_y.
\end{split}
$$

For lengths $3999/1000\le M\le4$, enclose the lower wing by $x\le0$, $0\le y,z\le1$, the core by $0\le x,z\le1$, $0\le y\le6$, and the upper wing by $0\le x\le1$, $4999/1000\le y\le6$, $z\ge1$. The six intersections of the three bridge regions with the two diagonal windows cover the body. The strict wings are contained in the corresponding separate masks. [Signed polar frame](BRIDGE_ROLL.md#a-signed-constraint-at-the-first-polar-bisector) · [Marked diagonal windows](BRIDGE_INTERCEPT.md)

Both wing conditions are used to enclose the three translations. The diagonal guarantees $|s|\le (D_0+\|g\|_1+\|m\|_1)/2$. If $X,Y,Z$ bound the absolute values of the linear parts of $x,y,z$ on this material block, the lower wing gives $b_x\le X$, $b_y\le1+Y$, $b_z\le1+Z$. The upper wing gives $b_x\ge-X$, $b_y\ge4999/1000-Y$, $b_z\ge1-Z$. Absorbing the height drift on the diagonal's two outer endpoints gives lower bounds $H_-,H_+$ for the available headrooms from the positive-part moments of the two required wing masses. This contracts the same $b_y$ further to the interval

$$
4999/1000+k(H_+-D_0/2)\ \,\le\ \,b_y\ \le\ \,1+k(D_0/2-H_-).
$$

### A compulsory material point in the overlap of the diagonal windows

Let $M\ge3999/1000$ and $V\ge15/8$. At any pose with both exterior protrusions, every point in the lower exterior wing is exclusively in the left window of the marked lower diagonal, and every point in the upper exterior wing is exclusively in its right window. An actual material point in the overlap of the two diagonal windows is therefore compulsory in the world middle square tube at the bridge. Its material station is strictly between the stations of every pair of opposite-wing points. This conclusion allows arbitrary compatible slab directions and arbitrary bridge translations.

The marked unit slab has pitch at most $1/V\le8/15$. Thus its projected longitudinal factor is at least $\sqrt{161}/15$ and $|q|\le8/\sqrt{161}$. With $g\perp m$ this gives

$$
c\le\sqrt{450/161}<17/10,\qquad
\|m\pm g\|_1\le\sqrt{578/161}<19/10.
$$

Also $D_0\ge V$. Indeed the material length of each longitudinal section is bounded by $(D_0+2g\cdot w)_+$. Replacing any $D_0<V$ by $V$ strictly enlarges the integral, since $V>c\ge\|g\|_1$. That replacement has integral $V$.

The span in $s$ of each individual diagonal window over the whole entrance square is at most $c+\|m\pm g\|_1<18/5$. Two opposite-wing points have world height separation at least $M$ and material transverse separation at most $\sqrt2$. Their material longitudinal separation is at least $\sqrt{M^2-2}>18/5$, in the lower-to-upper order by the signed-axis argument. They therefore cannot share a marked window. Each point of either wing belongs exclusively to one window, since it has a partner in the other wing. Fixing one such partner gives the same assigned window for the entire opposite wing.

The assignment cannot be reversed. If a lower point used the right window and an upper point the left window, their ordered station difference would be at most

$$
2c-D_0+\tfrac12\big(\|m-g\|_1+\|m+g\|_1\big)
<17/5-15/8+19/10=137/40<18/5.
$$

The two closed diagonal windows cover the connected material body, and each contains a point outside the other. Thus some material point $r$ satisfies both window constraints. At the bridge it belongs to neither exterior wing, hence lies in $0\le x,z\le1$. Its station differs from a lower-wing station by less than $18/5$ since both belong to the left window. It differs from an upper-wing station by less than $18/5$ for the same reason in the right window. Because any corresponding wing separation is greater than $18/5$, these two comparisons put $s(r)$ strictly between them. [Signed axis and ordering](TWO_ELBOWS.md#the-sign-of-the-longitudinal-axis-through-both-turns)

#### The corner witness and the height anchors constrain the same mask

At the bridge let $C$ be the intersection of the material entrance tube, the world middle square tube and the overall height interval. The left diagonal window must meet $C$ at world height one and the right window must meet it at world height $M+1$. Both height anchors are actual material points. Approaching either height from inside the clear middle section gives the anchors by connectedness and compactness. Their height difference is $M$, their material transverse difference is at most $\sqrt2$, and their ordered material longitudinal separation is at least $\sqrt{M^2-2}$. The order follows from the positive bridge height component of the carried longitudinal axis. A reversed material order would give height difference at most $\sqrt2$. The same two single-window span comparisons used for the wing points therefore assign the anchors exclusively to the left and right windows, respectively.

For a fixed placement the two tests are linear feasibility in $w=(u,v)$. Substitute $s=(h-Y\cdot w-b_y)/k$ at $h=1$ or $M+1$, keep the four world transverse walls and impose the appropriate diagonal window along with the material square. Both feasible polygons must be nonempty. These polygons are also enclosures for the same two anchors used in the forbidden chord estimate. [Chord ellipsoid](AXIAL_CHORD.md#a-larger-forbidden-ellipsoid)

Here is a static example where the height test adds a restriction beyond the three corner planes. Use the orthonormal material coordinates $(s,a,b)$ with $|a|+|b|\le1/\sqrt2$. Take the bridge axes and translations

$$
(x,y,z)=(a+1/2,s+7/2,b+1/2).
$$

At the marked diagonal use $L=-19/10+a$, $R=19/10-a$ and window length $\sqrt2$, with the perpendicular slab $-4999/10000\le b\le5001/10000$. The normalized planar marked coordinates are $x_{\mathrm{mark}}=1+(s+a-19/10)/\sqrt2$ and $y_{\mathrm{mark}}=(s-a+19/10)/\sqrt2$. The two poses have the same determinant sign in the given coordinate order and so are related by a proper rigid motion.

The lower strict wing contains the interior point $(s,a,b)=(-101/40,-13/20,0)$ in the left window. The upper strict wing contains $(8/5,0,10001/20000)$ in the right window. The planes for the three corner witnesses all meet the core, with $a=1/2$, $b=0$ and $s=0$ or $s=\pm(\sqrt2-7/5)$. However, every point of the core mask has $s\ge-12/5$, and consequently $y\ge11/10$. The compulsory height-one anchor is absent.

The raw core alone has volume greater than $117/50$. Before the marked perpendicular slab and the overlap subtraction its transverse area is $2\sqrt2-2$ and each of the two windows has length $\sqrt2$. The slab removes a strip of width $1/10000$ and transverse length at most one, with section length at most $2\sqrt2$. The overlapping windows occur only for $a\ge19/10-\sqrt2$, over width $\sqrt2-7/5$, and their overlap length is at most $2(\sqrt2-7/5)$. Thus the raw core volume is bounded below by

$$
8-4\sqrt2-\frac{2\sqrt2}{10000}-2(\sqrt2-7/5)^2
>\frac{117}{50},
$$

using $7/5<\sqrt2<14143/10000$. Both positive wing volumes and all three corner-plane witnesses coexist with this large static volume. The height test excludes the placement for a connected passing body with both strict wings. [Lean checks the final volume inequality](ChordHole.lean)

The integer test intersects each outward core window with its appropriate height slice, keeping possible points even when the slice interval has zero length. Its upper anchor height ranges over $[4999/1000,5]$ for the near-four corridor family. The example is still excluded when the marked perpendicular slab is enlarged to all of the entrance diamond.

~~~sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/bridge_absolute.cpp -o /tmp/sofa-bridge-absolute
/tmp/sofa-bridge-absolute --missing-height-example
/tmp/sofa-bridge-absolute --missing-height-example --mesh 89
~~~

#### Coupling the middle height to both anchors

In the same absolute mask let $P,Q$ enclose the possible points at heights one and $M+1$ in their assigned marked windows, and let $R$ enclose the core points at height $1+M/2$. The body contains actual points in all three sets by connectedness. If $D_0\ge3999/1000$ is any certified lower bound on the distance between the two actual anchors, put $b=D_0/8+(1000D_0/3999-1)$. The two-wing geometry supplies $D_0=M$ throughout the covered length interval. For the three actual points $p,q,r$ we must have

$$
\left|r-\frac{p+q}{2}\right|>b .
$$

Indeed a closed ball of radius $b$ about that midpoint is forbidden by the enlarged chord ellipsoid. Thus a placement is impossible if the maximum squared distance on $P\times Q\times R$ is at most $b^2$. With convex polygon enclosures this maximum is attained on vertex triples, since the squared norm of the affine difference is convex. The same test can use a finite union of polygons for $R$ by testing each piece. It uses the compulsory middle height separately from the marked corner planes.

More generally $\bigcap_{p\in P,q\in Q}\overline B((p+q)/2,b)$ is absent from the passing body. It is enough to intersect the balls at the polygon vertex pairs, again by convexity of the squared distance for a fixed target point. Restrict this common forbidden region to the same absolute mask when estimating missing volume. [Chord ellipsoid and full profile](AXIAL_CHORD.md#a-larger-forbidden-ellipsoid)

#### The same connected core component meets a whole arc of corner cubes

The exclusive window assignment extends to every observed yaw with $25/26\le\tan\alpha\le26/25$. If all compatible slab pitches are at most $27/125$, it extends to every observed yaw with $4/5\le\tan\alpha\le5/4$. Here observed yaws are those attained in their perpendicular unit slab, with reverse marks reflected to the common material order. The same connected component of the material in the bridge core meets the corner cube at each of these poses.

For the two windows at a general yaw the left and right lengths are $\csc\alpha/\kappa$ and $\sec\alpha/\kappa$. The norms of their outer endpoint gradients are $\sqrt{\cot^2\alpha+p^2}/\kappa$ and $\sqrt{\tan^2\alpha+p^2}/\kappa$, where $p$ is the absolute pitch and $\kappa=\sqrt{1-p^2}$. These formulas use the orthogonality of the unit span direction and its perpendicular center correction. On the first arc the window lengths are less than $171/100$ and the $\ell^1$ norms of the gradients are less than $196/100$, by $p\le8/15$ and $\cot\alpha,\tan\alpha\le26/25$. On the larger arc with $p\le27/125$ use $165/100$ and $184/100$ instead. In both cases half the $\ell^1$ norm of the span gradient is less than $15/8$. This last bound follows from $\nabla(R-L)=(\cot\alpha+\tan\alpha)h/\kappa$ and the same bounds on the angles and pitch. The intercept of the span is therefore again at least $V$ by integrating the positive part of the span.

Each single window has material longitudinal span at most its window length plus its endpoint gradient's $\ell^1$ norm. On both arcs this is below $37/10$. The reversed assignment would permit station difference at most the sum of the two window lengths minus $V$, plus half the sum of the gradient norms. On both arcs this is also below $37/10$. The opposite-wing station separation is at least $\sqrt{M^2-2}>37/10$. This proves the exclusive assignment and order on the two arcs, including for the two material wing closures. For a limit point of a wing, compare its retained height separation with any actual point in the opposite wing to keep the strict exclusion from that wing's assigned window.

Fix the bridge pose and write $A_-,A_+$ for the material closures of its strict exterior wings. They are disjoint compact sets. Let $C$ be the material in the closed middle square tube at that pose, so $B=A_-\cup C\cup A_+$. Some component $C_0$ of $C$ meets both wing closures. To see this, suppose no component does. In a compact metric space a component is the intersection of its clopen neighborhoods. This follows by taking the nested sets of points reachable from a fixed point by chains with jumps $<1/n$. Each chain set is clopen, and compactness implies that their intersection is connected, since a separation of the intersection would also separate every sufficiently small chain set into two parts at positive distance. The component characterization and finite subcovers now give a clopen subset $C'$ of $C$ containing $C\cap A_-$ and disjoint from $C\cap A_+$. The two sets $A_-\cup C'$ and $A_+\cup(C\setminus C')$ would separate $B$.

Thus $C_0$ has world height range containing $[1,M+1]$ at the bridge. At every observed yaw in the specified arc, $C_0$ meets the left and right windows at its intersections with the respective wing closures. Its own connectedness gives a point of $C_0$ in their intersection, which is the actual corner cube at that pose. The forward and reflected reverse yaw ranges proved earlier supply the full specified arc as equivalent forward yaws. For the first arc the starting reverse sine is at most $8/\sqrt{161}$, below the cosine at $\tan\alpha=26/25$. The sharper starting sine bound for the larger arc is $27/\sqrt{14896}$, below the cosine at $\tan\alpha=5/4$. The conclusion concerns a single component at the fixed bridge and allows the witness point to depend on the yaw. [General angle windows](JOINT_TURNS.md#four-comparisons-in-one-transverse-square) · [Complementary yaw range](JOINT_TURNS.md#an-earlier-paired-envelope-using-the-reverse-entrance-angle)

#### A connected family of corner witnesses through a time interval

Take a closed time interval $I$ of either elbow on which its whole body lies in the perpendicular slab and its yaw stays in one of the preceding arcs. Within each corner cube take the plane where the two reentrant signed wall functions are equal. In the lower elbow this is $x+y=1$. The set

$$
\{(t,p)\in I\times C_0:g_t(p)\text{ lies in that plane inside the corner cube}\}
$$

contains a compact connected subset whose time projection is all of $I$. This strengthens the assertion about each time individually. A nontrivial such interval exists, for example by taking the last hit of the lower yaw endpoint before the first hit of the diagonal in the forward passage. The same choice is available in the reversed passage.

Let $f,g$ be the signed wall functions for the two reentrant alternatives, with the order chosen so that fixed points $p_-,p_+\in C_0$ in the two wing closures satisfy only the $f$ and only the $g$ alternative, respectively. The excluded alternatives at these points have a uniform strict margin on the compact time interval by the exclusive window assignment. For any $\epsilon>0$ choose an $\epsilon$-chain in $C_0$ from $p_-$ to $p_+$. Such chains exist by connectedness and the clopen chain argument. Join the chain points by straight segments, parametrizing the polygonal path by $\gamma_\epsilon:[0,1]\to\mathbb R^3$. Every point on it is within $\epsilon$ of $C_0$. The signed wall rows are uniformly 1-Lipschitz in the material point, so on $I\times[0,1]$ the two closed tests

$$
f(t,\gamma_\epsilon(v))\ge-\epsilon,qquad
g(t,\gamma_\epsilon(v))\ge-\epsilon
$$

cover the parameter rectangle. For sufficiently small $\epsilon$ the two opposite sides $v=0,1$ satisfy exclusively their assigned tests. Thus the continuous function $F(t,v)=f(t,\gamma_\epsilon(v))-g(t,\gamma_\epsilon(v))$ has strict opposite signs along these sides. Its zero set is contained in the intersection of the two tests.

To obtain a connected crossing in the zero set, approximate $F$ uniformly by functions affine on the triangles of finer triangulations of the rectangle. Perturb the vertex values by quantities tending to zero to keep them all nonzero. The two material sides keep their strict signs. A triangle's zero set is empty or a segment between interior points of two of its edges. The segments join into disjoint polygonal arcs and loops because every interior zero on a common edge has degree two. On each time side the number of zeros is odd, since the vertex signs start positive and end negative and all vertices are nonzero. There must be an arc joining the two time sides, since arcs with endpoints on the same side pair those endpoints. A Hausdorff limit of such arcs is compact, connected, meets both time sides, and lies in the true zero set by uniform convergence.

Map this crossing continuum into $I\times\mathbb R^3$ by $(t,v)\mapsto(t,\gamma_\epsilon(v))$. The resulting continua all project onto $I$, stay within $\epsilon$ of $I\times C_0$, and satisfy $f=g$ with both signed tests bounded below by $-\epsilon$. Compactness gives a Hausdorff limit along a sequence $\epsilon\downarrow0$. Connectedness, the time projection, the equality and the two wall inequalities persist in the limit. All other corner-cube inequalities hold on $C_0$ at every pose, since $C_0\subset B$ and the perpendicular slab contains the body on $I$. The limit is the claimed family of witnesses.

At a yaw $\alpha$ the equality in the lower-elbow coordinates gives the material affine station

$$
s=\frac{R(w)\cos\alpha+L(w)\sin\alpha}{\cos\alpha+\sin\alpha}.
$$

This follows from $x=1+\kappa\cos\alpha(s-R)$ and $y=\kappa\sin\alpha(s-L)$. At the diagonal it supplies an actual core material point at $s=(R+L)/2$. Replacing $f-g$ by $f-\lambda g$ gives a continuum on the corresponding plane for each fixed $\lambda>0$. The two approximate tests are then bounded below by $-\max(1,\lambda,1/\lambda)\epsilon$ on the zero set, with the same zero-margin conclusion.

Hausdorff limits as $\lambda\downarrow0$ or $\lambda\to\infty$ give continua with $f=0,g\ge0$ and $g=0,f\ge0$. In the lower corner these are the two planes $x=0$ and $y=1$ inside the cube. At the diagonal their material stations are $s=R-c$ and $s=L+c$. Thus the same bridge core must admit the midpoint and both ends of the overlap as stations, with its material transverse coordinate allowed to differ at each witness. Along the yaw arc each of the three conditions has its own connected family covering the entire time interval.

At the marked diagonal, center its station at $J_0=0$ as above. Put $A=P+dm^\mathsf T$, where $P$ is the transverse matrix of the bridge. At the compulsory midpoint the coordinates $(x,z)$ are $Aw+b_\perp$. If $A$ is invertible, let $z_*=A^{-\mathsf T}g$. The condition $D_0+2g\cdot w\le2c$ and $(x,z)\in[0,1]^2$ imply

$$
D_0\le 2c+\|z_*\|_1+2z_*\cdot\bigl(b_\perp-(1/2,1/2)\bigr).
$$

Indeed $g\cdot w=z_*\cdot((x,z)-b_\perp)$, whose minimum over the unit square is explicit. Keeping the additional constraint $w\in Q$ yields a two-dimensional polygon test in the same equations. The intercept inequality is affine in the bridge translations for fixed rotation. The invertibility condition holds, for example, when $k>|d|\,|q|$, by the least singular value $k$ of $P$.

The additional corner planes need the material-square constraints to improve this particular intercept test. At the diagonal their stations can be written as

$$
s=m\cdot w+\eta\bigl(c-D_0/2-g\cdot w\bigr),\qquad -1\le\eta\le1.
$$

For $x=\lambda(1-y)$ in the lower corner take $\eta=(\lambda-1)/(\lambda+1)$. Write $A_\eta=A-\eta d g^\mathsf T$ and $b_\eta=b_\perp+\eta d(c-D_0/2)$. If all $A_\eta$ are invertible, the covector $z_\eta=A_\eta^{-\mathsf T}g$ equals $z_* /(1-\eta d\cdot z_*)$, as follows by multiplying by $A^\mathsf T$. The denominator is positive by continuity and invertibility. If one minimizes $g\cdot w$ using only the world unit square, the resulting inequality is

$$
(1+\eta d\cdot z_\eta)(D_0-2c)
\le \|z_\eta\|_1+2z_\eta\cdot\bigl(b_\perp-(1/2,1/2)\bigr).
$$

Both sides have the common positive factor $1/(1-\eta d\cdot z_*)$. Thus these projected intercept inequalities coincide. To use all three compulsory stations for a stronger comparison, keep the material square or the other absolute walls in the witness polygons.

The same compulsory point gives an excursion in material transverse coordinates. Take opposite-wing points $p_-,p_+$, or their limits in $C_0$, and write $w_-,w_+$ for their transverse coordinates. The two outer walls give

$$
2g\cdot\left(\tfrac{w_-+w_+}{2}-w_r\right)
\ge s(p_+)-s(p_-)-2c-m\cdot(w_+-w_-).
$$

Here $r$ is the actual corner-plane witness from $C_0$. To obtain the inequality, subtract $D_0+2g\cdot w_r\le2c$ from the span estimate $s(p_+)-s(p_-)\le D_0+g\cdot(w_-+w_+)+m\cdot(w_+-w_-)$. If $p\le27/125$ at the marked diagonal, then $c<29/20$, $|q|<111/500$ and $\|g\|<41/40$. Together with $s(p_+)-s(p_-)>187/50$ and $|w_+-w_-|\le\sqrt2<283/200$, this gives $h\cdot((w_-+w_+)/2-w_r)>1/4$. In particular this transverse displacement can be witnessed using two end points and one interior corner-plane point of the single connected core component.

#### An exclusion test in yaw and material coordinates

The witness continuum may be projected from time to yaw. The continuous map $(t,p)\mapsto(\alpha(t),p)$ sends it to a compact connected subset whose yaw range contains the interval between the two marked endpoint angles. The map can retain other pose parameters, including the rotation entries and translations. This produces a necessary condition in a compact parameter and material domain with only the yaw interval specified. It also covers angular backtracking.

For any closed outward witness domain, an exact finite grid test can exclude this condition. Retain every closed box that can satisfy all the weak corner, core and wall-equality tests, using outward bounds for the pose parameters in that box. Join retained boxes when they intersect. If no graph component meets both required yaw endpoints, the true witness domain contains no connected family with the required projections. In the other direction, if arbitrarily fine valid covers with vanishing enclosure errors still yield a connected box union meeting both endpoints, a Hausdorff limit of such unions gives a connected subset of the closed domain with both projections. This identifies the remaining obstruction for that witness relaxation. It uses angular interval constraints instead of selecting isolated corner poses. The argument requires only a compact domain and continuous test functions.

#### A large static mask without the compulsory point

In the polar frame let $a=(u+v)/\sqrt2$, $b=(-u+v)/\sqrt2$. Take a vertical bridge with $x=a+1/2$, $y=s+3$, $z=b+1/2$, and a marked diagonal with $q=0$, $g\cdot(u,v)=-a$ and $D_0=39/10$. Thus the entrance square has rotated coordinates $|a|+|b|\le1/\sqrt2$, and the marked diagonal endpoints are $L=-39/20+a$, $R=39/20-a$. The two windows have length $\sqrt2$.

The overlap of the marked windows requires $a\ge39/20-\sqrt2>1/2$, whereas the bridge core requires $|a|\le1/2$. The lower bridge wing has $a<-1/2$ and $-3\le s\le-2$, so it uses only the left marked window. The upper bridge wing has $s\ge2$ and also $|a|\le1/2$. It uses only the right window. Accordingly the common mask has two disjoint closed window parts and admits no connected body meeting both strict wings.

Despite this exclusion, the raw common mask has volume greater than $59/25$ and positive volume in each wing. In the core all material stations allowed by the diagonal fit in $[-3,3]$. At each transverse point the two windows are disjoint and have combined length $2\sqrt2$, since $R-L\ge29/10$. The core transverse area is $2\sqrt2-2$ by clipping the unit square in $(a,b)$ against the entrance diamond. Its volume is $8-4\sqrt2$. Write $h=1/\sqrt2-1/2$. The lower wing contributes exactly $(9/20)h^2+h^3/3$, by integrating $2(h-t)(9/20+t)$ over $t=-a-1/2\in[0,h]$. Already the core and this wing sum to more than $59/25$, using $\sqrt2<14143/10000$ and $h>207/1000$. The point $(s,a,b)=(201/100,-1/10,11/20)$ lies in the interior of the upper wing mask. This example isolates a constraint supplied by connectedness in the joined mask.

```sh
/tmp/sofa-bridge-absolute --disconnected-example
/tmp/sofa-bridge-absolute --disconnected-example --mesh 89
```

### Two marked diagonals constrain the same wing masses

Write $L_i,R_i$ for the absolute intervals of the two marked diagonals after reflection of the reverse mark into the common material order. Their center intercepts are $J_i$ and their span intercepts are $D_i$. Let $m_i$ denote the center gradient and $2g_i$ the span gradient. For any $\lambda\in[0,1]$, put a bar over each affine row or parameter to denote its convex combination with weights $\lambda,1-\lambda$. Since every material point lies in both outer intervals, it satisfies $\bar L\le s\le\bar R$ on its line.

In the bridge pose write $y=ks+Y\cdot w+b_y$, with $k>0$. The same lower and upper wing volumes are bounded by the positive-part integrals for the new interval. Their linear coefficients are $\bar g-\bar m-Y/k$ and $\bar g+\bar m+Y/k$. Their headroom intercepts are

$$
H_-=(1-b_y)/k-\bar J+\bar D/2,
\qquad H_+=(b_y-M-1)/k+\bar J+\bar D/2.
$$

In particular $H_-+H_+=\bar D-M/k$ regardless of the two center translations. These bounds follow by clipping the same outer interval with the respective height restrictions. They can retain every choice of $\lambda$ at once, so cancellation between the two span gradients can increase the necessary span intercepts. [Positive-part moments](BRIDGE_INTERCEPT.md#the-square-moment-near-its-center)

For example, take $M=4$, $k=1$, $m_1=m_2=Y=0$ and $g_1=(1,0),g_2=(0,1)$. With $\lambda=1/2$ the slope in each integral is $(1/2,1/2)$. For $-1/2\le H\le0$ its integral is $\frac23(H+1/2)^3$. If both wings have volume at least $16/375$, both headrooms are at least $-1/10$. Hence $(D_1+D_2)/2\ge19/5$. Applying either single-mark comparison with its full coordinate gradient would only give $D_i\ge3+2\sqrt{32/375}$ in this example. The two-mark inequality still permits independent center translations at the actual two poses.

With the two absolute masks fixed, there are at most six closed convex pieces to test after applying the ordered-wing theorem. The lower wing uses both left windows and the upper uses both right windows. The core has four possible window pairs. Join two nonempty polytopes when their intersection is nonempty. A connected component of this finite graph gives a connected union of polytopes, by adding them successively along a spanning tree. Distinct such unions are disjoint and compact. Therefore a connected body meeting both strict wings must lie in a single graph component meeting both. The argument works for outward polytopes on a parameter box as well. The exact static relaxation for fixed poses is obtained by comparing the volumes of components with the required material in both strict wings, since each entire component satisfies those same pose constraints. Additional dynamic bounds can be integrated on each eligible union separately.

## Sliding one span through the joined mask

Let $W$ be a finite union of closed intervals on one material line. For $a>0$ put

$$
C_a(W)=\max_t |W\cap[t,t+a]|.
$$

The objective is continuous in $t$, vanishes outside a bounded interval, and is affine between successive values of $t$ at which one of the two endpoints crosses an endpoint of $W$. Thus the maximum is attained at one of those finitely many values. If a material section has span at most $a$, then its length is at most $C_a(W)$.

Assume the compatible slab pitch is at most $13/100$, so $\kappa_*=991/1000$ is a lower bound on the projected length of the material axis at the compulsory yaws. Since $(13/100)^2<1/37$, the paired yaw argument applies. If the material section has span at least $a>2\sqrt2/\kappa_*$, its length is at most $2m_*(\kappa_*a)/\kappa_*$, where

$$
m_*(d)=\frac{d-\sqrt{d^2+4-4\sqrt{1+d^2}}}{2}.
$$

The expression is decreasing on $d>2\sqrt2$. Taking the two span cases together gives

$$
\ell\le \min\Big\{|W|,\ \min_{a\in A}\max\{C_a(W),\,2m_*(\kappa_*a)/\kappa_*\}\Big\},
\qquad A=\{2.88,2.95,3.05,3.20\}.
$$

The same material section is contained in the enlarged mask used for every $a$. This estimate includes disconnected sections. The conclusion for the long-span case uses the mandatory yaws of the entire path at both elbows. [Paired yaw envelope](JOINT_TURNS.md#completing-the-yaw-range-with-the-other-bend) · [Sliding interval observation](BRIDGE_ROLL.md#restricting-the-occupied-span-inside-the-polar-windows)

## Exact maximum for the one-line relaxation

The previous comparison can be made exact for a finite union $W$ of closed intervals. Rescale the material coordinate by $\kappa_*$ and write $W$ for the rescaled mask. Give the one-line problem any closed span bound $D_*$. For spans at most $2\sqrt2$, the exact maximum is $C_{\min(D_*,2\sqrt2)}(W)$, with value zero for a zero cutoff. For a span $d>2\sqrt2$ and endpoints $t,t+d\in W$, the optimal section for those endpoints is

$$
W\cap\big([t,t+m_*(d)]\cup[t+d-m_*(d),t+d]\big).
$$

Write $E$ for the interval endpoints of $W$, including any isolated points. For fixed $d$, the objective is continuous and piecewise affine in $t$. Feasibility of the two endpoints confines $t$ to $W\cap(W-d)$. The objective and feasibility together only require checking the values of $t$ at which one of $t,t+m_*,t+d-m_*,t+d$ meets $E$.

Even the continuous comparison in $d$ reduces to finitely many values. Include $2\sqrt2$ and $D_*$ if $D_*\ge2\sqrt2$. For each positive difference between two members of $E$, include every $d$ in the allowed range for which that difference equals one of

$$
m_*(d),\quad d-m_*(d),\quad d,\quad d-2m_*(d).
$$

Each of the four functions is strictly monotone for $d>2\sqrt2$. This follows from the inverse $P(m)=m+m/\sqrt{m^2-1}$ of the decreasing branch and from $P'(m)=1-(m^2-1)^{-3/2}<0$ for $1<m<\sqrt2$. Also $P''(m)>0$, so the inverse branch $m_*(d)$ is convex.

For a positive endpoint difference $a$, the three radical expressions are

$$
a,\qquad a+\frac{a}{\sqrt{a^2-1}}\ (a>1),\qquad
\sqrt{(2+\sqrt{1+a^2})^2-1}
$$

in the allowed span range. The middle expression covers both end lengths by $m_*^{-2}+(d-m_*)^{-2}=1$. For the last expression use $m_*(d-m_*)=\sqrt{1+d^2}-1$ and set $a=d-2m_*$. This gives $(\sqrt{1+d^2}-2)^2=1+a^2$ with the positive square root.

To justify the finite comparison, fix the chosen endpoint $e\in E$ and the chosen one of the four window boundaries that equals $e$. Between successive critical values of $d$, each moving boundary stays in the interior of a fixed interval or a fixed gap of $W$. An identically fixed boundary makes zero contribution to changes of length. The selected pair of span endpoints is feasible either on the entire open interval of $d$ or on none of it. Where it is feasible, the objective has the form $A+B d+C m_*(d)$. The sign $C\ge0$ follows from the four choices of the fixed boundary.

- When a span endpoint is fixed, the left inner boundary moves with coefficient $+1$ in $m_*$ and the right inner boundary with coefficient $-1$. Their two contributions to $C$ are the indicators of membership in $W$.
- When the left inner boundary is fixed, the derivatives of the three moving boundaries with respect to $m_*$ are $-1,-2,-1$ in their order along the line. The two span endpoints are inside $W$ and their contributions cancel. The right inner boundary contributes twice its membership indicator.
- When the right inner boundary is fixed, the moving boundaries have coefficients $1,2,1$. The span endpoints again cancel, leaving twice the left inner boundary's membership indicator.

A nonfixed boundary can stay at an element of $E$ only at a critical value, since its difference from the fixed boundary is one of the four strictly monotone functions up to sign. Thus the selected objective is convex between critical values. The limiting placements are feasible by closedness of $W$, and length is continuous in the four endpoints. This proves that the finite comparison attains the exact one-line optimum. It still allows the optimizing endpoints to depend freely on the material line.

### Two intervals reduce to one scalar comparison

Suppose $W$ consists of two intervals of lengths $a,b$ separated by a gap $g>0$, still in the rescaled coordinate. For any admitted section with occupied lengths $l,r$ in the two intervals, pack each length against the nearer side of the gap. The packed span is $d'=g+l+r$, which cannot exceed the original span $d$. This packing preserves the one-line envelope.

Indeed, there is nothing further to check if $d'\le2\sqrt2$. Otherwise $d>2\sqrt2$. If an envelope end interval of length $m_*(d)$ meets both components of $W$, it spends at least $g$ of its length on the gap. The occupied total is then at most $2m_*(d)-g$, and $d'\le2m_*(d)<2\sqrt2$, contradicting the present case. Thus each envelope end interval meets at most one component of $W$. If the original section meets both, its two occupied lengths satisfy $l,r\le m_*(d)\le m_*(d')$. Both packed pieces therefore fit in the corresponding end intervals at span $d'$.

Consequently the best section using both intervals is determined by the largest $\ell$ in $[0,\min(a+b,(D_*-g)_+)]$ satisfying either $g+\ell\le2\sqrt2$ or

$$
\ell\le\min(a,m_*(g+\ell))+\min(b,m_*(g+\ell)),\qquad g+\ell>2\sqrt2.
$$

For the converse, split $\ell$ between the two lengths allowed at that value and place the pieces against the gap. A zero-length piece can be taken to be the adjacent endpoint. A placement using both intervals requires $g\le D_*$. Compare this capacity with the two single-interval capacities $\min(a,D_*,2\sqrt2)$ and $\min(b,D_*,2\sqrt2)$. On the long branch the right side of the scalar test is nonincreasing. At $a=1/2$, $b=3/2$, $g=7/6$ and $D_*\ge35/12$, the answer is $7/4$. The packed span is $35/12$, with $m_*=5/4$ by $1/(5/4)^2+1/(5/3)^2=1$. The raw length $a+b$ is two.

### A universal chord version of the one-line comparison

The exact one-line comparisons also apply to the [chord exclusion from the full passage](AXIAL_CHORD.md#the-exact-axial-interval-from-1), on its clear length range $M\ge3999/1000$. The material span is in its original length units. Use the threshold $3$ and replace the end-interval length by

$$
e(D)=\frac D2\left(1-\sqrt{\frac{D-3}{D+1}}\right),\qquad D>3.
$$

Each actual section of such span lies in its two end intervals of length $e(D)$. The packing proof uses only the decrease of $e(D)$ and $2e(D)<3$ for $D>3$. It therefore gives the two-component scalar formula with these replacements for arbitrary compatible slab pitches.

The finite critical-value proof for more components also applies, since $e(D)$ is convex on $D>3$. In fact the inverse of $u=2e(D)$ on $2<u<3$ is $K(u)=\frac{u}{4}(1+\sqrt{1+8/(u-2)})$. Put $b=u-2$. Then $K''(u)=24/[b^{5/2}(b+8)^{3/2}]>0$ and $K'(3)=0$, so its inverse is convex and decreasing. For a positive mask endpoint difference $a$, candidate spans satisfy $D=a$, $a(D-a)(D+1)=D^2$, or $(D^2-a^2)(D+1)=4D^2$. These equations follow from $e(D)(D-e(D))=D^2/(D+1)$ by fixing an end-window length or the gap. Keep the roots that satisfy the indicated span comparison. The short-span option uses a single interval of length at most three. This supplies a second exact one-line cap whenever full trajectories enforce the chord lemma.

### When finer enclosures can settle a parameter range

Consider a compact parameter range of joined masks whose wall coefficients are continuous. Bound every mask inside one fixed material block. Let $C(W)$ denote the exact one-line capacity above with a common span bound $D_*$. Suppose every parameter value has either a wing mask of volume strictly below the required wing mass or an integrated capacity $\int_Q C(W(w))\,dw$ strictly below the target. Then some finite outward pose and transverse partition certifies that failure, using arbitrarily accurate arithmetic for the one-line comparisons.

First, $C(W)$ is upper semicontinuous for a sequence of compact masks $W_i$ in a fixed line interval with all limits of points $s_i\in W_i$ belonging to $W$. Pass to a subsequence attaining the upper limit of the capacities and take a convergent subsequence of optimizing span endpoints. For the short branch the optimizing interval length is fixed at $\min(D_*,2\sqrt2)$. For the long branch the endpoints remain feasible in the limit, and the two end interval boundaries converge by continuity of $m_*$. At the transition span $2\sqrt2$ those intervals join. In each case the indicators of the intersections have pointwise upper limit bounded by the corresponding limit intersection indicator. Reverse Fatou's lemma gives the capacity inequality. The same argument for interval length alone covers both wing masks.

If arbitrarily fine partition checks failed, choose one surviving pose box at each resolution and pass to a limit parameter by compactness. At every true $w\in Q$, any limit of points in its enclosed longitudinal cells obeys the walls of the limit parameter. This follows by passing to the limit in the affine walls as the pose and transverse diameters and rounding errors tend to zero. The preceding upper semicontinuity applies on each line. It also applies when $w$ varies, so the limit capacity is measurable. Reverse Fatou again passes the upper limits through the two wing integrals and the integral of $C$. The limit parameter would meet all three lower thresholds, a contradiction. Thus a genuine remaining parameter at arbitrarily fine resolution identifies an obstruction for this relaxation itself. The finite mesh computations below use the four selected span cuts instead of the full one-line optimum.

## One common occupied interval at several active yaws

Suppose the paired yaw envelope applies, and fix one material line with occupied span $\sigma>2\sqrt2/\kappa_*$. Put $\mu=m_*(\kappa_*\sigma)/\kappa_*$. Take any nonempty finite list of observed yaw poses for which the ideal left and right window lengths satisfy $\csc\alpha+\sec\alpha<\kappa_*\sigma$. The equivalent forward yaw for an upper-elbow pose is obtained by reflecting its two windows in the material coordinate. For pose $i$ use the actual or outward left and right inner bounds $L_i+a_i$ and $R_i-b_i$. Use actual outer endpoints or outward enclosures $L_i,R_i$. Define

$$
P=\min_i(L_i+a_i),\quad Q=\max_i(R_i-b_i),\qquad
L_*=\max_i L_i,\quad R_*=\min_i R_i.
$$

The intersections giving $L_*,R_*$ can include the outer bounds of other observed poses. For each active pose the true window lengths are at most $\sigma-\mu$. Indeed the active yaw is between the two roots of $\csc\alpha+\sec\alpha=\kappa_*\sigma$, where both scaled lengths are at most the larger root length $\kappa_*(\sigma-\mu)$. If the occupied ends are $t,t+\sigma$, the actual right window therefore starts at or above $t+\mu$. The actual left window ends at or below $t+\sigma-\mu$. Thus the material in the interiors of the two envelope end intervals is in its corresponding window at every active pose. The two occupied endpoints themselves obey the same assignments.

The common left endpoint must lie in

$$
[a,b]=[\max(L_*,Q-\sigma),\ \min(P,R_*-\sigma)].
$$

An empty interval excludes the span. Otherwise the exact capacity of these combined one-line constraints at fixed $\sigma$ is

$$
\min\{2\mu,\ P-Q+\sigma,\ \mu+P-a,\ \mu+b+\sigma-Q\}.
$$

For fixed $t$ the two allowed end lengths are $\min(\mu,P-t)$ and $\min(\mu,t+\sigma-Q)$. The arguments $P-t$ and $t+\sigma-Q$ are nonnegative and have fixed sum $P-Q+\sigma$. The sum of their capped lengths increases to a flat maximum and then decreases as the first varies from zero to that sum. Restricting $t$ to $[a,b]$ gives the four-term formula. Taking the two full allowed end intervals attains it for the stated one-line constraints.

For a rational illustration take $\kappa_*=1$, $\sigma=35/12$, and the two complementary yaws whose sines and cosines are $20/29,21/29$. Both are active and $\mu=5/4$. Use $[L_1,R_1]=[0,\sigma+3/10]$ and $[L_2,R_2]=[-3/10,\sigma]$, with $a_1=b_2=29/21$ and $b_1=a_2=29/20$. The shared span endpoint is $t=0$. The first pose alone caps its right envelope end at $23/20$ and allows $5/4$ on the left. The second gives the reflected constraint. Their combined cap is $23/10$, whereas either single-pose cap at the same endpoints is $12/5$. This comparison retains the actual inner-wall positions across the active poses.

## Integer enclosure of an orientation box

The [checker](poses/bridge_absolute.hpp) constructs an outward affine wall for each signed inequality on a closed box of the pose parameters. Coefficients are replaced by interval midpoints. The bias is increased by the worst coefficient error times the material coordinate bounds, rounded up. For each equal-area transverse cell, maximizing each remaining transverse affine form over the cell gives one outward longitudinal interval per convex part of the mask. The checker merges the six intervals before computing either the ordinary or the sliding capacity. It keeps the two wing volumes separately for the mass test. Every accepted placement box satisfies an upper comparison, and each bisection covers the parent by closed children. Possible zero-length points lost in interval merging contribute no volume to any translated interval.

The full signed-sector check also uses the packing inequality when an outward cell mask has exactly two components. For each test span cutoff $a$, either the packed section has span at most $a$, and its total length is at most $(a-g)_+$, or both of its end intervals are bounded by $m_*(\kappa_*a)/\kappa_*$. Cap each by the length of its available component. Take the larger of the two case caps, then minimize over the cutoffs and compare with the single-component capacity.

The absolute section caps can be combined with the earlier two-turn tail bounds in the same integral. If $L_j$ bounds the section length throughout equal-area cell $j$, the layer-cake integral on a height interval $[u,u+h]$ is at most

$$
\frac{1}{N^2}\sum_j \bigl((L_j-u)_+-(L_j-u-h)_+\bigr).
$$

Use the smaller of this number and the previously certified tail integral on that height interval. Summing the minima is valid on disjoint height intervals. The grouped input includes every interval with positive prior integral, and the other intervals contribute zero. This keeps the same absolute pose throughout the integral while using also the yaw bounds for the full body.

The first orientation box below was the unresolved cell at trial volume $59/25$ in the core and wing test that used only centered transverse tails. The larger box contains it. In both boxes $h=-(t,1)/\sqrt{1+t^2}$ and each strict wing is required to have volume at least $28500/10^6$. The pitch bound $13/100$ applies to all compatible full-body slabs for the two-yaw step. The box endpoints in the table are exact integers at scale $10^6$.

| Parameter | Original box | Larger box |
| --- | --- | --- |
| $d_x$ | $[128250,128255]$ | $[120000,140000]$ |
| $d_z$ | $[96202,96207]$ | $[90000,106000]$ |
| $t$ | $[461783,461791]$ | $[440000,480000]$ |
| $q$ | $[127992,128000]$ | $[110000,130000]$ |
| $D_0$ | $[3508839,3782370]$ | $[3480000,3810000]$ |

| Test | Placement boxes | Rejected by wing mass | Rejected by total capacity | Maximum total cap on those leaves |
| --- | ---: | ---: | ---: | ---: |
| Original, mesh 36 | 195 | 60 | 38 | $1887061/10^6$ |
| Original, mesh 43 | 131 | 42 | 24 | $1886801/10^6$ |
| Larger, mesh 36 | 27 | 5 | 9 | $2349471/10^6$ |
| Larger, mesh 43 | 17 | 3 | 6 | $2342669/10^6$ |

The remaining terminal boxes have an empty permitted height interval. The comparisons hold for all allowable translations in each listed orientation and span range.

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/bridge_absolute.cpp -o /tmp/sofa-bridge-absolute
/tmp/sofa-bridge-absolute --yaw --target 1888000
/tmp/sofa-bridge-absolute --yaw --target 1888000 --alternate
/tmp/sofa-bridge-absolute --wide --yaw
/tmp/sofa-bridge-absolute --wide --yaw --alternate
```

The original box can also be excluded using the static masks alone at transverse mesh sizes 144 and 179. The wing mass requirement and orientation box are the same, while the paired yaw pitch hypothesis is unnecessary. The two covers visit 771 and 355 placement boxes and give upper caps $1887986/10^6$ and $1887612/10^6$, both below the achieved lower construction.

```sh
/tmp/sofa-bridge-absolute --mesh 144 --target 1888000
/tmp/sofa-bridge-absolute --mesh 179 --target 1888000 --alternate
```

An independent [rational polygon integration](poses/bridge_absolute_audit.py) covers the original box using the row functions at its orientation midpoint. On $|s|\le3$, $\|(u,v)\|\le1/\sqrt2$, the error of this approximation is less than $1/10000$ in each signed wall function. To check the margin, the tilt has norm below $.161$ and varies by at most $5\cdot10^{-6}$. The vertical factor varies by less than $10^{-6}$ by rationalizing the square roots. The matrix $I-dd^\mathsf{T}/(1+k)$ changes in operator norm by less than $10^{-6}$ by the product rule for differences and $k>.98$. Both signed roll and pitch correction vary by at most $4\cdot10^{-6}$. The map $t\mapsto -(t,1)/\sqrt{1+t^2}$ has derivative of norm at most one. This gives errors at most $8.1\cdot10^{-6}$ in $g$, $4.6\cdot10^{-6}$ in $m$ and $5.7\cdot10^{-6}$ in $c$. The rational surrogates for the roots differ by less than $10^{-12}$, and their combined contribution to each wall is below $10^{-9}$. The $1/10000$ margin covers the sum of these errors on the material block.

The same span bound gives $|s|<2.7$ before enlargement. The three translation intervals $[-1.2,1.2]$, $[2,4]$, $[0,2]$ then follow from the two wing points and the linear-coordinate bounds $X<1.2$, $Y<2.815$, $Z<1$. The rational check integrates each convex intersection by splitting its transverse polygon along the maximizing lower and minimizing upper longitudinal walls. It subtracts window overlap inside each region by inclusion-exclusion. Summing over all three enlarged regions can overcount their mutual overlaps, which only enlarges the cap. Its 573 boxes include 185 rejected by wing mass and 102 by total volume, with an upper cap of $1887916/10^6$.

```sh
python3 results/orourke-3d-sofa/upper/poses/bridge_absolute_audit.py
```

## Conditional upper bound $59/25$ on the full passage

Let $3999/1000\le M\le4$. Suppose every compatible full-body unit slab has absolute longitudinal normal component at most $3149/25000$ and ratio of its smaller to larger absolute transverse component at most $5001/10000$. Then $V^*(K_M)$ restricted to bodies with these properties is at most $59/25$. This uses an actual compulsory bridge in the aligned sector and the two turn comparisons in the other sectors.

Assume a passage above $59/25$. The first crossings supply both yaw ranges through $\pi/3$. The signed sector comparison excludes opposite sectors with cap zero and crossed sectors with cap $11794189859/5000000000$ on the first partition. The roll-dependent diagonal check gives $D_0\le47733/12500$ on that partition. In the surviving aligned sector, the label argument gives the polar bisector. The inclination there is greater than $43/50$. At $k\ge47/50$ the transverse ratio of each relevant world slab exceeds $93/100$. For smaller $k$, each exceeds $171/200$. Deleting the corresponding wing puts the remaining material into that slab. On the first partition its volume is at most $2330480197/10^9$ or $2331548267/10^9$, respectively. Hence both wing volumes exceed $28500/10^6$ or $27500/10^6$, according to the inclination range. [Forcing the yaw and inclination](END_BANDS.md#exact-replay) · [Signed sector and subset slab proof](BRIDGE_MIDLINE.md#using-the-inclination-from-the-end-bands)

The core and wing tail comparison is applied as before. An unresolved orientation box is then tested by the joint mask, the two-interval or sliding cut and the grouped tail integral. On the first partition the high-inclination range visits 1,111,892 orientation boxes. The absolute comparisons exclude 274,154 of them, visiting 3,411,918 placement boxes, with accepted total volume caps at most $2359999/10^6$. The low-inclination range needs 15,776 orientation boxes and is excluded by the core, wing and headroom comparisons.

The second yaw partition gives crossed cap $589515273/250000000$ and intercept limit $95459/25000$. Its two subset slab bounds are $1165133523/500000000$ and $1165670513/500000000$, giving the same respective wing floors. In the high-inclination range it visits 1,678,600 orientation boxes and excludes 431,852 by the absolute comparison, visiting 4,715,154 placement boxes. Its absolute volume leaves also cap volume at $2359999/10^6$. The low-inclination cover visits 15,728 orientation boxes.

```sh
python3 -u results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 59/25
python3 -u results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 59/25 --alternate
```

## Conditional upper bound $117/50$ near clear length four

For $3999/1000\le M\le4$, assume every compatible full-body unit slab has pitch at most $1001/10000$ and projected transverse ratio at most $4001/10000$. Then every continuously passing compact connected body has volume at most $117/50$.

The first-crossing theorem at this threshold supplies the compulsory yaw sine $69/80$. Use the complementary yaw range and the universal chord bound in the signed section comparisons. The opposite signed sector has cap zero. For crossed directions, add the two marked slabs and the absolute diagonal span constraints. The previous near-axis residual is covered by the $233/100$ bound with marked corrections up to $16/125$. This excludes one pair of direction boxes in each angular partition. The total crossed caps are $2918497469/1250000000$ and $729656233/312500000$. [First-crossing range](END_BANDS.md#exact-replay) · [Near-axis proof](CROSSED_MASKS.md#marked-corrections-up-to-16125-close-to-the-axes)

The aligned sector forces a polar bridge. At the trial volume the near-record bridge inclination gives $k>83/100$, including the closure of simultaneous-wing poses. The projected ratio of a transverse slab normal there is greater than $41/50$. Indeed the lower bound $(2\sqrt{k}-(1-k))/(2\sqrt{k}+(1-k))$ exceeds $165/199>41/50$ when $\sqrt{k}>91/100$. In the range $k\ge47/50$ use the earlier ratio $93/100$. Deleting one wing puts the remaining body in the corresponding slab. The exact subset comparisons give the following upper caps.

| Minimum slab ratio | Primary cap | Independent angle partition cap |
| --- | ---: | ---: |
| $41/50$ | $2889088701/1250000000$ | $9028873/3906250$ |
| $93/100$ | $5773512477/2500000000$ | $1154761749/500000000$ |

Consequently the wing volumes are greater than $28500/10^6$ in the lower inclination range and $30000/10^6$ in the higher range. The upper intercept profiles have maxima $3840860/10^6$ and $3840410/10^6$. Compare the core and wings first using the common intercept estimates, then use the absolute mask on the residual angle boxes. The absolute comparison uses the ordered wing windows and the three compulsory corner-plane stations in the core. It integrates the packed section bounds against the same prior signed tail.

| Quantity | Primary partition | Independent angle partition |
| --- | ---: | ---: |
| Higher-inclination orientation boxes | 1,306,944 | 745,372 |
| Excluded by the absolute mask | 376,804 | 226,900 |
| Placement boxes in the absolute comparison | 4,525,054 | 2,485,360 |
| Lower-inclination orientation boxes | 12,936 | 9,928 |
| Maximum accepted absolute volume cap | $2339999/10^6$ | $2339999/10^6$ |

The lower inclination range closes by the shared intercept, core and wing comparison. Both higher ranges contradict the trial. [Compulsory corner witnesses](#a-connected-family-of-corner-witnesses-through-a-time-interval)

```sh
python3 -u results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 117/50
python3 -u results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 117/50 --alternate
```

## Conditional upper bound $233/100$ near clear length four

Let $3999/1000\le M\le4$. If every compatible full-body unit slab has pitch at most $1001/10000$ and transverse ratio at most $4001/10000$, then the volume of a continuously passing body is at most $233/100$.

At trial volume $233/100$, the opposite sector has cap zero. In the crossed case, the absolute window check uses the strict near-axis cap $2327965/10^6$ where applicable. It gives total caps $5824994263/2500000000$ and $5824898339/2500000000$ on the two angular partitions. Both exclude the crossed sector under the stated hypotheses. [Near-axis comparisons](CROSSED_MASKS.md#marked-corrections-up-to-16125-close-to-the-axes)

In the aligned case, the larger chord ellipsoid gives $k>171/200$ throughout the closed simultaneous-wing set. At the compulsory polar bisector, the same polar estimate gives the two relevant projected slab ratios above $427/500$. For $k\ge47/50$ both ratios exceed $939/1000$. To check these numbers, use respectively $\sqrt{k}>924/1000$ and $\sqrt{k}>969/1000$ in $(2\sqrt{k}-(1-k))/(2\sqrt{k}+(1-k))$. Removing a wing puts the rest of the body in the relevant slab.

| Minimum slab ratio | Primary cap on that subset | Independent angle partition cap |
| --- | --- | --- |
| $427/500$ | $2888109151/1250000000$ | $1155303499/500000000$ |
| $939/1000$ | $5773329127/2500000000$ | $1154725039/500000000$ |

Accordingly the lower-inclination case uses a guaranteed mass $19400/10^6$ or $19390/10^6$ in **each** exterior wing on the two partitions. The higher-inclination case uses the common mass floor $20500/10^6$. The absolute comparison retains both actual height anchors. The maximum span intercepts after the signed yaw refinement are $9679/2500$ and $193573/50000$. [Inclination proof at this trial](FIRST_CROSSING.md#the-larger-ellipsoid-lowers-the-volume-hypothesis-to-233100)

| Quantity | Primary partition | Independent angle partition |
| --- | --- | --- |
| Higher-inclination orientation boxes | 2,734,796 | 1,432,284 |
| Excluded there by the absolute masks | 1,123,290 | 599,620 |
| Placement boxes in those comparisons | 17,201,232 | 7,968,710 |
| Lower-inclination orientation boxes | 85,052 | 85,802 |
| Excluded there by the absolute masks | 2,430 | 2,914 |
| Placement boxes in those comparisons | 22,316 | 23,794 |
| Maximum volume cap from the higher absolute masks | $2329999/10^6$ | $2329999/10^6$ |
| Maximum volume cap from the lower absolute masks | $2329974/10^6$ | $2329940/10^6$ |

The other cases are excluded by the inclination, headroom and common core estimates.

~~~sh
python3 -u results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 233/100
python3 -u results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 233/100 --alternate
~~~

## Absolute comparison at the exact $K_4$ trial $2329/1000$

Suppose the clear length is exactly four and the passing volume is greater than $2329/1000$. In this comparison assume the compatible full-body slab bounds $p\le1001/10000$ and $r\le4001/10000$. The primary signed-direction test gives zero for opposite signed sectors and $2911225769/1250000000<2329/1000$ for distinct material-axis sectors. The surviving same-sector branch must contain a simultaneous-wing polar bisector. The earlier $23/10$ bridge theorem gives $k>43/50$ there. [Crossing and bridge inclination](FIRST_CROSSING.md#the-first-crossing-sine-at-volume-2310)

From the shape with either wing removed, the subset slab comparison gives volume at most $2888006501/1250000000$ for slab ratios at least $429/500$, and $5773329127/2500000000$ for ratios at least $939/1000$. The polar ratio formula exceeds the first threshold throughout $k\ge43/50$ and the second throughout $k\ge47/50$. The corresponding lower mass floors for each wing are $17500/10^6$ and $19000/10^6$. The signed yaw bounds give $D_0\le387461/100000$ over 92 roll bands.

The absolute cover keeps the two height anchors and uses the lower intercept $D_0>317/100$ from the enlarged chord balls. At each orientation it takes the smaller of the general clear cap and the certified inclination-table cap. For each placement it also applies the actual lateral-position integral over $[2,4]$ and the end moments with the same $b_y,D_0$. It counts the actual end bands on the common mask using the left marked window below height one and the right marked window above height five. Every point in the lower band differs in height by at least four from the upper clear anchor, and the reflected comparison applies to the upper band. The [height-anchor assignment](#the-corner-witness-and-the-height-anchors-constrain-the-same-mask) therefore applies to these end bands, including their parts inside the square tube. [Enlarged chord balls and placement-dependent estimate](HEIGHT_DENSITIES.md#using-the-actual-lateral-position-of-the-two-tubes)

The two inclination bands $[43/50,47/50]$ and $[47/50,1]$ are both excluded. The primary cover uses the following counts.

| Inclination band | Orientation boxes | Excluded by absolute masks | Placement boxes | Largest accepted absolute volume cap |
| --- | ---: | ---: | ---: | ---: |
| $[43/50,47/50]$ | 75,986 | 5,668 | 38,240 | $2328998/10^6$ |
| $[47/50,1]$ | 2,740,384 | 1,178,392 | 17,366,832 | $2328999/10^6$ |

All eight initial orientation boxes in the higher band were checked separately. The recorded primary counts use the uniform section cap within the lateral-position integral and the original tilt exclusion at $7/1000$. The current verifier also accepts the [perpendicular-offset deduction](HEIGHT_DENSITIES.md#a-uniform-section-deficit-from-the-offset-perpendicular-to-the-drift) and the [tilt exclusion at $29/1000$](POLAR_FOOTPRINT.md#allowing-a-remaining-exceptional-volume-at-the-23291000-trial). These deductions narrow the same outward covers. With the [checked angular hypotheses](JOINT_TURNS.md#the-upper-bound-23291000-at-exact-clear-length-four), the contradiction gives $V^*(K_4)\le2329/1000$ for arbitrary continuous passages.

~~~sh
python3 -u results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 2329/1000
~~~

The optional `--bridge-band low` or `--bridge-band high` runs one band, and `--bridge-seed` selects one initial orientation box. The primary cover has eight seeds `0` through `7` in each inclination band. The alternate partition has 32 seeds in each band. A full check must cover both bands and all initial boxes of its chosen partition.

### Wing volumes from the two actual slab pitches

Deleting the lower wing leaves a subset in the unit $x$ slab. Its normal has longitudinal component of magnitude $|d_x|$ in entrance material coordinates. Deleting the upper wing gives the unit $z$ slab with longitudinal component $|d_z|$. The [subset slab integration](JOINT_TURNS.md#retaining-both-endpoints-in-a-slab) already returns a separate volume cap for each pitch interval. Intersect those intervals with the two known pitches at the same bridge. The projected ratio is at least $429/500$ for $k\ge43/50$ and at least $939/1000$ for $k\ge47/50$.

For the primary signed-window data at trial $2329/1000$, these are the outward subset caps in millionths. The maximum is taken over every closed pitch bin meeting the displayed interval.

| Absolute component $|d_i|$ | Ratio at least $429/500$ | Ratio at least $939/1000$ |
| --- | ---: | ---: |
| $[0,0.03]$ | 2,263,809 | 2,261,581 |
| $[0.03,0.08]$ | 2,304,136 | 2,302,643 |
| $[0.08,0.12]$ | 2,310,406 | 2,309,332 |
| $[0.12,0.18]$ | 2,310,323 | 2,309,279 |
| $[0.18,0.342]$ | 2,298,377 | 2,297,681 |

Thus if both tilt components have absolute value at most $0.03$, each wing has volume greater than $67419/10^6$ at this trial. By the section area bound $1/k$ in the carried tube, the height span exceeds $4+2k(67419/10^6)>4.1347$, using $k>999/1000$. The cap computation uses the actual observation in each slab independently, even when the two components have different magnitudes.

~~~sh
python3 -u results/orourke-3d-sofa/upper/poses/bridge_intercept.py \
  --intercept-range 2329/1000 --wing-profile
~~~

The native verifier's optional `--wing-pitches` flag uses these separate mass bounds in the two end moments. Its absolute placement stage can use the smaller of the two bounds as a shared floor. The check combines each observed slab pitch with its projected ratio bound at the same bridge.

### A lower conditional trial with the pitch-dependent wing bounds

At trial $58/25=2.32$ in exact $K_4$, assume the narrower compatible slab bounds $p\le9672/100000$ and $r\le2/5$. Use both full yaw ranges through $\pi/3$ in the common window calculation. The primary signed-sector caps are zero and $23199996379/10^{10}$ for the opposite and crossed sectors. The aligned data give $D_0\le194889/50000$. The uniform subset caps at polar slab ratios $429/500$ and $939/1000$ are $23088617419/10^{10}$ and $23077864719/10^{10}$, yielding common wing floors $11000/10^6$ and $12200/10^6$. The actual two slab pitches strengthen these floors in the placement check.

The tilt exclusion at $23/1000$ applies at this trial. The high band therefore starts at squared tilt $529/10^6$, and reaches $116400/10^6$ at $k=47/50$. Its eight initial orientation boxes were all covered. The check for box 3 used the four closed squared-tilt intervals with endpoints $529,6000,16000,36000,116400$ at scale $10^6$. The other seven boxes each used the full high interval. [Small-tilt exclusion](POLAR_FOOTPRINT.md)

| Inclination band | Orientation boxes | Excluded by absolute masks | Placement boxes | Largest accepted absolute volume cap |
| --- | ---: | ---: | ---: | ---: |
| $[43/50,47/50]$ | 251,220 | 69,259 | 567,799 | $2319999/10^6$ |
| $[47/50,1]$ after the tilt exclusion | 2,930,795 | 1,293,153 | 26,369,433 | $2319999/10^6$ |

This proves $V\le58/25$ for every continuous passage in exact $K_4$ satisfying the two compatible-slab hypotheses above. Extending the bound to all passages still requires excluding the remaining compatible slab orientations or replacing those hypotheses in the passage argument.

~~~sh
python3 -u results/orourke-3d-sofa/upper/poses/bridge_intercept.py \
  --intercept-range 58/25 --wing-pitches
~~~

For a separate native replay, pass `--save-payload` when generating the pitch-dependent inputs. The primary input has SHA-256 `cedd467c5dfea3a6c36a6f44c5dab9e033e7cdb9f09cd520a9965305e3758c7f`. The native options `--high-only --seed 3 --tilt-band 529 6000` select the first indicated subinterval, in addition to the usual exact-length bridge options and `--wing-pitches`.

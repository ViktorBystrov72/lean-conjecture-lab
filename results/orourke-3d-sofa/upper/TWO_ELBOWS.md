# A coupling between the two elbows

Use the material coordinates of the original entrance tube, with longitudinal parameter along $e_1$ and a transverse unit square $Q$ with sides along $e_2,e_3$. A **unit-slab normal** is a unit vector $n$ such that the whole body lies between two planes perpendicular to $n$ at distance one. The projected direction of $n$ means the unoriented direction of its component in the plane of $Q$.

For $M>2+\sqrt2$ and any passage with volume $V>21/8$, the following hold.

1. Every unit-slab normal has a nonzero transverse component. Its projected direction is within $\arctan(1/2)$ of exactly one of $e_2,e_3$.
2. At mandatory poses of each elbow, the gradient of the signed interval-center difference on $Q$ lies perpendicular to the projected direction of that elbow's slab normal. If the whole body is always confined to at least one of the two slabs $0\le z\le1$, $0\le x\le1$, the gradients at the lower and upper elbows belong to **different** material-axis sectors. Their pairwise angles satisfy $|\sin\theta|>3/5$.
3. For $K_4$, any traversal escaping this coupling has an intermediate pose with a point at $x<0$ and another at $z>1$. The distance between them exceeds four and their material longitudinal coordinates differ by more than $\sqrt{14}$. In particular the coupling holds for all passing bodies of diameter at most four. For $M\ge6$ it holds for all passing bodies of volume greater than $21/8$.

The product estimate below consequently gives an upper bound of **2.65 for all $M\ge6$**, and for slab-covered passages in $K_4$.

The first part is an exact computational inequality for **all** unit-slab normals of the same body. The second part uses continuity of the passage, including rotations between the discrete orientations used in the volume calculation. [Mandatory orientations and section inequalities](POSES.md) · [Uniform diameter bound](SEPARATION.md) · [Exact normal-exclusion check](poses/calipers.py)

## Centering the sections

Write $S_v$ for the material section on the line through $v\in Q$ parallel to $e_1$ and $\ell(v)=|S_v|$. For a nonempty section let $m=\min S_v$, $N=\max S_v$, $j=(m+N)/2$. If $n=(p,k h)$ is a unit-slab normal, orient it so $p\ge0$, and let $k=(1-p^2)^{1/2}$. We have $p\le1/V$, since a slab cuts a material line in length at most $1/p$. In particular $k>0$ and $h$ is a unit direction in $Q$. There is an offset $b$ such that
$$
|p j+k h\cdot v-b|\le\tfrac12(1-p(N-m))
                         \le\tfrac12(1-p\ell(v)).
$$

Two choices of a reference point for $j$ give bounds on the tail of $\ell$. First, the entire body's material longitudinal coordinate lies in some interval $[a_0,b_0]$ of length at most six, by the diameter bound. Therefore
$$
|j-(a_0+b_0)/2|\le (6-\ell(v))/2.
$$
For any $u\ge0$, $\{v:\ell(v)>u\}$ thus belongs to a transverse band of width $1+p(6-2u)$ in the linear coordinate with gradient $kh$.

Second, use the mandatory positive 45-degree lower-elbow pose of the [longitudinal-section proof](POSES.md). Its two covering intervals have common actual length $c$. The outer walls confine $S_v$ between $A=t_y-c/2$ and $B=t_x+c/2$. If $\ell(v)>c$, both covering intervals must contribute. The part $[A,m)$ is missing from the $y$ interval and the part $(N,B]$ from the $x$ interval. Those two lengths cannot sum to more than the total missing interval measure $2c-\ell(v)$, even if the covering intervals overlap. Hence
$$
|j-J(v)|\le(2c-\ell(v))/2,\qquad J(v)=(A+B)/2=(t_y+t_x)/2 .
$$
This produces a band of width $1+p(2c-2u)$ for $u\ge c$, now in an affine coordinate with gradient $kh+p\nabla J$. At positive projected yaw 45 degrees,
$$
|\nabla J|=\frac{|w_z|}{\sqrt{1-w_z^2}}=\sqrt{c^2/2-1}.
$$
Indeed $\nabla J$ is the transverse projection, up to sign, of $(e_x/w_x+e_y/w_y)/2$. Its squared norm is $c^2/2-1$ since its dot product with $w$ is one. All offsets in these two band estimates may be arbitrary.

## Excluding the angular sector around the bisectors

Assume $V>21/8$. Suppose that the two absolute components of $h$ have smaller-to-larger ratio at least $1/2$. Then their smaller value is at least $1/\sqrt5$, their larger value at least $1/\sqrt2$, and their sum at least $3/\sqrt5$. For an affine coordinate with gradient $g=kh+e$, $|e|\le E$, let $a\ge b'$ be the absolute components of $g$. We have
$$
b'\ge k/\sqrt5-E,\quad a\ge(k-E)/\sqrt2,\quad
a+b'\ge 3k/\sqrt5-\sqrt2 E,\quad ab'\le(k+E)^2/2.
$$
A band of width $W$ has probability at most $W/a$ in the uniform square. Its centrally placed copy maximizes that probability. The two triangular corners outside the centered band have combined area at least $q^2/(ab')$, where $q=\max(0,\min(b',(a+b'-W)/2))$. These give an upper bound for each of the two bands just derived, with $E=0$ or $p\sqrt{c^2/2-1}$.

[calipers.py](poses/calipers.py) combines these two bounds with the independent single-elbow tail from [section 6](POSES.md#6-sharp-tube-intersections-and-joint-orientation-boxes), always taking their minimum. It evaluates that single-elbow tail at threshold $21/8$, with roll denominator 256, pitch denominator 512 and an additional exact projected diagonal. The tube orientation boxes show $c\le144806/100000$. Independently the decreasing chord bound from section 2 gives $|w_z/w_x|<43/100$, whence $c<37/25$ and $|\nabla J|<61/200$. The smaller outward estimate is used.

For the possible normal to the additional unit slab, the verifier also covers subsets of volume at least $2.61$, so $p\in[0,1/2.61]$ is independently covered by intervals of width at most $1/512$. In each interval the verifier bounds $k$ by outward square roots, maximizes each affine expression $1+p(D-2u)$ at one of the two endpoints, and rounds downward for excluded areas. It integrates at left endpoints, retaining the same normal-parameter interval for the entire integral. The final maximum gives
$$
V\le 50900799/19531250=2.6061209088<21/8,
$$
a contradiction. This proves the sector exclusion. The certificate runs with Python's standard library.

```sh
python3 results/orourke-3d-sofa/upper/poses/calipers.py
```

## Transporting the material-axis label

The directions within $\arctan(1/2)$ of $e_2$ or $e_3$ form two disjoint sectors in the projective circle. Label a unit-slab normal by the sector of its transverse projection. A continuous family of unit-slab normals has constant label. If $n,n'$ are orthogonal unit-slab normals and $h,h'$ their unit transverse projections, then
$$
|h\cdot h'|\le \frac{1}{V^2-1}<\frac35 .
$$
This follows on writing both vectors as longitudinal and transverse components and using $|p|,|p'|\le1/V$. Two unoriented directions in the same sector have absolute dot product greater than $\cos(2\arctan(1/2))=3/5$. Hence the labels of $n$ and $n'$ differ.

At a lower-elbow pose the material normal is $R^{-1}e_z$ and at an upper-elbow pose it is $R^{-1}e_x$. The gradient of the interval-center difference, pulled back into $Q$, is perpendicular to that projected normal: in world coordinates the gradient is the in-plane vector perpendicular to the moving axis and the world slab normal. Consider the two closed sets of times when the body is entirely confined to the lower slab or the upper slab. On the first assign the label of $R^{-1}e_z$, on the second the opposite of the label of $R^{-1}e_x$. On their overlap the two rules agree by orthogonality. If the closed sets cover the motion, pasting gives a continuous map from the time interval to a two-point space, so it is constant even for passages that return to an elbow. This proves that the gradient sectors at the two elbows differ. Their angles are at least $\pi/2-2\arctan(1/2)$ modulo unoriented symmetry, giving the claimed sine bound. The same pasting applies on any closed time subinterval covered by the two sets.

Failure of the slab cover requires a point $P$ with $P_x<0$ and a point $Q'$ with $Q'_z>1$ at the same pose, since the two outer coordinate walls are always satisfied. Their heights obey $P_y\le1$, $Q'_y\ge M+1$; additionally $Q'_x>P_x$ and $Q'_z>P_z$. Their Euclidean distance is strictly larger than $M$. Their material transverse separation is at most $\sqrt2$, hence the material longitudinal separation exceeds $\sqrt{M^2-2}$. This yields the stated dichotomy for $K_4$. For $M\ge6$ the uniform diameter bound rules out simultaneous failure.

## A small counterexample to unconditional angle locking

An ellipsoid with distinct semiaxes $1/2,2/5,1/3$ lies in the radius-$1/2$ ball. Translate its center along the corridor center lines, meeting at the centers of the two corner cubes. Along the entry and lower corner its enclosing ball lies in the horizontal arm extended through the corner; along the middle it lies in the vertical straight arm extended through its two corners; along the exit it lies in that arm extended through the upper corner. Any continuous prescribed orientations are feasible during these translations. In particular one can choose a positive diagonal pose at each elbow mapping the same marked transverse material axis to the in-plane gradient direction, and join those frames continuously while the center lies in the middle. The marked ellipsoid has diameter one and its two material axes are distinguished. This example shows why a hypothesis on feasible slab directions, or a result deriving it from high volume, is needed to couple the two sets of gradients.

## A product bound that uses both elbows

For a passage satisfying the slab-cover hypothesis we obtain
$$
V\le 53/20=2.65 .
$$
This is unconditional for the distant-turn supremum at $M\ge6$. For $K_4$, a body with larger volume can pass only through a pose that simultaneously occupies both outer wings as described above.

Use the material sections $S_v$ of the *same original entrance tube* at both elbows, as justified in [the reverse first-crossing argument](POSES.md#7-the-same-material-sections-at-the-second-elbow). With threshold $T=53/20$, all lower projected yaw angles $0<\alpha\le\pi/4$ are available. For the reverse upper elbow, all $\alpha$ with $1/T\le\sin\alpha\le1/\sqrt2$ are available under $V>T$. Positive signed yaw can be used at that end in the reverse corridor coordinates: the initial absolute projected angle is at most $\arcsin(1/V)$, and the first diagonal cannot have the wrong sign by the section bound $\sqrt3$ from [section 5](POSES.md#5-a-sharper-finite-certificate). If the terminal directed tube axis points the other way, the material longitudinal coordinate may be reversed for that calculation. The lengths $\ell(v)$ and the unoriented transverse gradient directions remain the same.

At a given threshold $u$, suppose $\{\ell>u\}$ lies in a lower-pose band and in an upper-pose band. Divide the two affine widths by the corresponding gradient norms to obtain ordinary geometric widths $h_i,h_j$ in $Q$. The area of their intersection in the plane is at most $h_i h_j/|\sin\theta|$, by the Jacobian of the two linear coordinates. This also bounds the probability in $Q$, a square of area one. If $\varphi_i,\varphi_j$ are the signed angular deviations from the respective material axes, sector separation gives
$$
|\sin\theta|\ \ge\ \cos(|\varphi_i|+|\varphi_j|)
  \ \ge\ \sqrt{\cos(2\varphi_i)\cos(2\varphi_j)} .
$$
For the second inequality set $x=|\tan\varphi_i|$, $y=|\tan\varphi_j|$ and use $(1-xy)^2-(1-x^2)(1-y^2)=(x-y)^2$. All quantities before squaring are positive. Thus a valid upper bound for the tail probability is the product of the two numbers $h/\sqrt{\cos(2\varphi)}$, one from each elbow.

[crossed.py](poses/crossed.py) constructs outward band widths as in [section 6](POSES.md#6-sharp-tube-intersections-and-joint-orientation-boxes). Within either elbow an orientation with $2|\sin\varphi|\ge\cos\varphi$ was ruled out above. The program retains every box meeting the complementary range and uses $\cos(2\varphi)\ge3/5$ there. It can sharpen this lower bound in an individual box by subtracting an upper bound for $\sin^2\varphi$ from a lower bound for $\cos^2\varphi$. For each mandatory pose, the largest resulting normalized width across its remaining roll boxes works regardless of the actual roll. Minimize over the appropriate mandatory poses at each elbow before multiplying. The comparison poses supplying the longitudinal interval lengths in the band calculation can be taken from the full lower-elbow list for either end, because all cover the same $S_v$. At any uninformative threshold the one-elbow probability upper bound is still available. Taking the minimum and integrating at left endpoints of a $10^{-3}$ mesh proves
$$
V\le1655140373/625000000=2.6482245968<53/20
$$
under the contrary assumption and the slab-cover hypothesis. Pitch and roll boxes use denominators 512 and 256 respectively, and the exact diagonal supplements the 67 rational lower angles.

```sh
python3 results/orourke-3d-sofa/upper/poses/crossed.py
```

## Common marked points in the remaining $K_4$ case

Suppose a passage in $K_4$ has $V>53/20$. Its simultaneous contact with the outer wings gives fixed material points $P,Q'$ as above. Order these points by their material longitudinal coordinate, initially along the entrance tube. Write them as $(u_-,v_-),(u_+,v_+)$ with
$$
u_+-u_->\sqrt{14},\qquad |v_+-v_-|\le\sqrt2.
$$
The two points remain attached to the body. They constrain translations at *both* elbows over an interval of mandatory angles.

In particular take $2/3\le\sin\alpha\le1/\sqrt2$ at positive signed projected yaw, using the local incoming and middle axes of each elbow. Such poses are mandatory at both ends since $1/V<2/3$. Orient the material line to increase along the local incoming direction; the reverse elbow may need a single common reversal $u\mapsto-u$ and corresponding exchange of the two labels. The two positive horizontal components of $w$ are at least $(2/3)\sqrt{1-1/V^2}>3/5$. For a world coordinate along either horizontal axis, its coefficient on the material transverse plane has norm at most $4/5$. Going from the smaller to the larger longitudinal parameter therefore increases *each* horizontal coordinate by more than
$$
(3/5)\sqrt{14}-(4/5)\sqrt2 > 1 .
$$

In local lower-elbow coordinates every point has $x\le1$ and $y\ge0$. The point with smaller parameter thus has $x<0$ and lies in the incoming arm, and the larger one has $y>1$ and lies in the middle arm. These conclusions hold simultaneously throughout the indicated range of mandatory angles, independently of the rolls and translations. With actual covering lengths $a=1/w_y$, $b=1/w_x$, this forces
$$
|t_y(v_-)-u_-|\le a/2,\qquad
|t_x(v_+)-u_+|\le b/2.
$$
Here the labels use the local orientation described above. Hence the affine offsets for the two families are constrained by the same two material points throughout the remaining case. This does not yet bound the maximizing volume in that case.

## Positive mass in both exterior wings

The remaining case at $K_4$ requires macroscopic portions of the body in both wings. Put
$$
U=\frac{635712367}{250000000}=2.542849468.
$$
For any passage with $V>53/20$, at a common time the lower exterior $A_- = B_t\cap\{x<0\}$ and upper exterior $A_+=B_t\cap\{z>1\}$ both have volume at least $m=V-U>0.107150532$.

**Subsets in slabs.** At any fixed additional slab, let $B'$ be the subset of the material body lying in it, pulled back to material coordinates. Its sections satisfy $S'_v\subset S_v$. All the previously certified mandatory poses, section covers and diameter-six estimates thus apply to these sections, including the two centering inequalities above with $\ell'=|S'_v|$. Connectedness is needed for the passage of the original body, and $B'$ can be disconnected. Measurable subsets can equivalently be handled by inner approximation; intersection with a closed slab already gives a compact subset.

For a unit normal $n=(p,n_2,n_3)$ with $|n_2|,|n_3|\le1/\sqrt2$, the volume in any translate of that slab is at most $U$. Orient it so $p\ge0$. At $p>1/2$ each longitudinal line contributes at most $1/p<2$. For $0\le p\le1/2$, put $a=\max(|n_2|,|n_3|)$, $b=\min(|n_2|,|n_3|)$. The bounds $a^2+b^2=1-p^2$ and $a\le1/\sqrt2$ give
$$
b\ge\sqrt{1/2-p^2},\qquad a+b\ge1/\sqrt2+\sqrt{1/2-p^2}.
$$
Indeed the sum at a fixed norm decreases as the larger coordinate increases over the allowed range. Apply these component bounds to the two bands for the subset's section midpoint. A perturbation of length $E$ decreases the smaller coefficient by at most $E$ and the sum of absolute coefficients by at most $\sqrt2E$. Combine the triangular-corner bound with the full body's single-elbow tail, as in the normal-exclusion computation. The additional normal uses pitch intervals of width $1/512$, covering all of $[0,1/2]$. For the mandatory poses of $B$ the parameters use roll denominator 512 and pitch denominator 1024, with the exact projected diagonal included. [wing_mass.py](poses/wing_mass.py) obtains the rational bound $U$ above without sampling a slab offset.

```sh
python3 results/orourke-3d-sofa/upper/poses/wing_mass.py
```

**Labels for large portions.** For any $U<\tau<V$, take the times when the fixed world lower slab contains at least $\tau$ of the body's volume, and likewise for the upper slab. These are closed sets: indicators converge at every material point away from the two limiting boundary planes, which have volume zero. A normal at any such time has a unique transverse material coordinate of absolute value greater than $1/\sqrt2$. Assign that index as its label. Orthogonal unit normals cannot have the same label by Bessel's inequality for the corresponding material basis vector, even when their slabs contain different subsets of the body. These continuous discrete labels can therefore be pasted exactly as in the closed slab-cover argument. At the mandatory poses of the two elbows the whole body still fits the respective slab, so the sharper full-body angular sector $|\tan\varphi|<1/2$ and the two-elbow product bound still apply. If the two closed sets covered the time interval this would give $V\le53/20$. Thus at some time neither slab contains $\tau$ volume, and both exterior volumes exceed $V-\tau$. Maximizing the smaller of the two continuous exterior-volume functions on the compact time interval and taking $\tau\downarrow U$ gives the common-time bound $m$.

### Size and location of the set of midpoints

Take the two exterior sets at that common pose. Every pair from opposite sets has strictly positive $x,z$ differences and a $y$ difference at least four, hence distance strictly greater than four. Put
$$
r_4=\sqrt{15/8}-1.
$$
By the [long-chord lemma](LONG_CHORD.md), the union of open balls of radius $r_4$ about all their pairwise midpoints contains no material, in the common rigid frame. Let $K=(A_-+A_+)/2$. The Brunn–Minkowski inequality applied twice gives
$$
|K|^{1/3}\ge (|A_-|^{1/3}+|A_+|^{1/3})/2\ge m^{1/3},\qquad
|K+\mathbb B_{r_4}|\ge\big[m^{1/3}+(4\pi/3)^{1/3}r_4\big]^3>1.226 .
$$
The exterior sets are Borel subsets of a compact body; one may apply the inequality to compact inner approximations and take limits. The centers belong to the original material entrance tube by convexity. At least one quarter of the neighborhood's volume is missing **inside that tube**, giving more than $0.3065$ there. To see this write the tube as $\mathbb R\times[0,1]^2$ and reflect each transverse coordinate of the neighborhood back into $[0,1]$. This decreases or preserves its distance to each corresponding coordinate of every center. The image is still in the missing neighborhood, now inside the tube. There are at most two preimages per transverse coordinate up to null sets since $r_4<1/2$, and every reflection preserves volume.

There is also a planar estimate at a specified type of level. The exterior sets have world $y$ thickness at most one. For any $m'<m$ take sections of areas $a_-,a_+>m'$ at levels $y_-\in[0,1]$, $y_+\in[5,6]$, respectively. At $y_0=(y_-+y_+)/2\in[5/2,7/2]$, the planar set of midpoints has area at least $[(\sqrt{a_-}+\sqrt{a_+})/2]^2$. Its missing open $r_4$-neighborhood in that plane has area at least
$$
\big[(\sqrt{a_-}+\sqrt{a_+})/2 + \sqrt\pi\,r_4\big]^2
 >\big[\sqrt{m'}+\sqrt\pi\,r_4\big]^2.
$$
In particular a level exists with missing area greater than $0.96416$ at the stated volume threshold. (Choose $m'$ close enough to $m$.) This estimate is in the full horizontal plane; the area it contributes inside the unit central corridor square also depends on the location of the two sections.

The [weighted long-chord lemma](LONG_CHORD.md#the-empty-ball) propagates this estimate to an interval of levels. All opposite pairs have the same sign of material longitudinal separation. In fact, with $w$ the transported entrance axis, the $y$ difference is $w_y(u_+-u_-)$ plus a transverse contribution of magnitude at most $\sqrt2$, while $y_+-y_-\ge4$. Order the two sections by this common entrance order. For $3/8\le l\le5/8$ their weighted sums occupy distinct horizontal planes and each is the center set of a missing planar neighborhood of radius at least
$$
r_* = \frac{15\sqrt{15}}{8\sqrt{34}}-1.
$$
Indeed $4l\ge3/2$ and $l(1-l)/\sqrt{l^2+(1-l)^2}\ge15/(8\sqrt{34})$ on this interval by symmetry and monotonicity on its two halves. The planar Brunn–Minkowski bound at each such level gives missing area greater than $(\sqrt{m'}+\sqrt\pi\,r_*)^2$. The range of levels has length $(y_+-y_-)/4\ge1$ and is contained in $1<y<5$. Taking $m'$ sufficiently close to $m$ yields over $0.58108$ of missing area in every one of these planes. The missing regions in these estimates can overlap regions already removed by a pose certificate.

## Anchored offsets and the midpoint ball in the diagonal mask

An incoming-arm anchor is available throughout the angular list. In fact at any positive projected yaw up to 45 degrees, $w_x\ge\sqrt{1-1/V^2}/\sqrt2>3/5$. The $x$ difference of the marked pair is greater than one by the estimate in the common-marked-points section. Since its larger $x$ coordinate is at most one, the earlier material point is in $x<0$. Thus $|t_y(v_-)-u_-|\le1/(2w_y)$ for the entire positive range. The outgoing-arm anchor uses the additional lower bound on $w_y$ proved above. If the transverse separation is small, it already applies as soon as $w_y(u_+-u_-)-\sqrt{1-w_y^2}|v_+-v_-|>1$.

At positive projected diagonal yaw write $t=v_+-v_-$, $L=u_+-u_-$, $v_0=(v_-+v_+)/2$ and $m_u=(u_-+u_+)/2$. Keep the signed gap coordinate $d=t_x-t_y$ and midpoint coordinate $J=(t_x+t_y)/2$. The two anchor constraints are together equivalent to
$$
\left|d(v_0)-L+\nabla J\cdot t\right|
  +2\left|J(v_0)-m_u+\tfrac14\nabla d\cdot t\right|\le c .
$$
Indeed the anchor errors $e_+=t_x(v_+)-u_+$ and $e_-=t_y(v_-)-u_-$ each lie in $[-c/2,c/2]$. The two quantities inside the absolute values, with the factor two in the second term, are $e_+-e_-$ and $e_++e_-$. In particular the midpoint gap must satisfy $d(v_0)\ge L-c-|\nabla J|\,|t|$. The displayed diamond retains the coupling between the gap's width and its center relative to the missing material ball.

There is a geometric limit on what the ball can remove beyond the diagonal pose. Let $D$ be this pair's distance, $h$ the horizontal transverse unit direction of the pose pulled back to the square, and $a=|h\cdot t|$. The two positive horizontal components $\delta_x,\delta_y$ of the chord satisfy $|\delta_x-\delta_y|=\sqrt2 a$. Its vertical component has magnitude at most one, because the complete body is in the first elbow. Consequently
$$
\min(\delta_x,\delta_y)\ge
  \frac{\sqrt{D^2-1-a^2}-a}{\sqrt2}.
$$
The midpoint is at world $x\le1-\delta_x/2$ and $y\ge\delta_y/2$. The open ball about it of radius $r'=\max(0,\min(\delta_x,\delta_y)/2-1)$ already falls entirely in $x<0,y>1$ at this pose. In particular if $t=0$, or just $h\cdot t=0$, the full radius $r(D)$ from the long-chord lemma is already excluded for every permitted translation at this pose. More generally at most the spherical layer of volume $4\pi[r(D)^3-\min(r(D),r')^3]/3$ can supply an additional cut beyond the diagonal mask. This explains why the total collective missing volume cannot be directly subtracted from a multi-pose volume bound.

## A sharp square absolute-moment inequality for all angular offsets

Here is a way to use both positive exterior volumes in every mandatory-pose offset. Write $p$ for the absolute material-axis component along the bridge $y$ direction and $q=\sqrt{1-p^2}/p$. At a simultaneous-wing pose $p\ge7/9$: connectedness gives points at heights 1 and 5 in the closure of the interior straight arm, with both transverse world coordinates in $[0,1]$. Apply the same axial projection inequality used in the critical-pose proof, with height difference 4, to the containing tube. In centered material coordinates $v$, the lower-longitudinal wing lies below a plane $u\le\beta-s\cdot v$ and the other lies above $u\ge\beta+4/p-s\cdot v$, with $|s|=q$. If necessary exchange the two exterior sets and reverse the bridge height sign to obtain this ordering.

For independent $W_1,W_2$ uniform on $[-1/2,1/2]$, $X=aW_1+bW_2$ obeys the sharp inequality
$$
(\mathbb E|h+X|)^2-h^2\le(a^2+b^2)/16 .
$$
By symmetry take $a\ge b\ge0$ and $h\ge0$. For $0\le h\le(a-b)/2$ the trapezoidal density gives $F(h)=\mathbb E|h+X|=F(0)+h^2/a$ with $F(0)=a/4+b^2/(12a)$. Since $F(0)\le a/3$ and $h\le a/2$, we have $F(h)^2-h^2\le F(0)^2$. Also $F(0)\le\sqrt{a^2+b^2}/4$, by squaring and using $b^2\le a^2$. For $(a-b)/2\le h\le(a+b)/2$ put $x=(a+b)/2-h$; now $F(h)=h+x^3/(3ab)$. The derivative of $F(h)^2-h^2$ with respect to $x$ has the sign of $3(a+b)/2-4x+x^3/(ab)$. This is decreasing on $0\le x\le b$ and at $b$ equals $(a-b)(3/2-b/a)\ge0$. This range is bounded by the preceding central maximum. For $h\ge(a+b)/2$, $F(h)=h$. The case $b=0$ follows by continuity and attains the constant at $h=0$.

At a lower pose with positive signed yaw, let $a=1/w_y$, $b=1/w_x$ and $g_y=\nabla t_y$, $g_x=\nabla t_x$. The global outer walls give $u\ge t_y(v)-a/2$, $u\le t_x(v)+b/2$ for **both** wings at this pose. Intersecting the first bound with the low wing's bridge halfspace gives $m\le\mathbb E[(h_1+X_1)_+]$ with $h_1=\beta-t_y(0)+a/2$ and linear gradient of norm $|s+g_y|$. Similarly the high wing gives $h_2=t_x(0)+b/2-\beta-4/p$ and gradient norm $|s+g_x|$. Here zero denotes the center of the material square. Since $\mathbb E[(h+X)_+]=(h+\mathbb E|h+X|)/2$, the moment inequality implies $h_i\ge m-G_i^2/(64m)$ for gradient norm $G_i$.

Put $G^2=a^2+b^2$ and $\gamma^2=G^2/4-1$. The sum of the two squared norms is bounded by $G^2-2+2q^2+4q\gamma$, since $|g_x+g_y|=2\gamma$. Thus the mean signed offset $\bar d=t_x(0)-t_y(0)$ satisfies
$$
\bar d\ \ge\ 4/p-(a+b)/2+2m-
              \frac{G^2-2+2q^2+4q\gamma}{64m}.
$$
For a bound independent of the bridge tilt use $p\ge7/9$, so $1/p=\sqrt{1+q^2}\ge1+7q^2/16$. With $A=7/4-1/(32m)>0$, completing the square gives
$$
\bar d\ \ge\ 4-(a+b)/2+2m-\frac{G^2-2}{64m}
                  -\frac{\gamma^2}{1024m^2 A}.
$$
The same signed-wing lower and upper intercept inequalities can be applied to $t_x$ and $t_y$ from different poses, because they use the same material-frame bridge halfspaces. In that case the cross term is controlled by $2q|g_{x,i}+g_{y,j}|$.

For a band from a comparison orientation of interval-length sum $S_j$ at tail threshold $u$, the permitted range of $d$ has midpoint $S_j/2$. If the forced mean is above this midpoint, its probability is maximized at the *smallest* permitted mean by the symmetric decreasing density of the affine coordinate in the square. [wing_offsets.py](poses/wing_offsets.py) evaluates this additional restriction with exact arithmetic. It encloses the two actual density coefficients in the roll/pitch box, uses their midpoints as reference coefficients, and expands the interval by half the sum of their errors. The reference CDF is the integral of the two-uniform convolution. This produces a necessary offset condition throughout the remaining case rather than assigning independent optimal shifts to all thresholds.

## The sign of the longitudinal axis through both turns

For $V>\sqrt3$ a directed entrance axis $w$ initially equal to $e_x$ has $w_y>0$ at every simultaneous-wing pose of $K_4$, and has $w_z>0$ at the terminal placement. This conclusion also holds for $M>2+\sqrt2$. It uses connectedness and the entire path, including times when neither unit slab contains the whole body.

Let $A$ be the closed set of times when $0\le z\le1$ throughout the body, $C$ the corresponding closed set for $0\le x\le1$, and $H$ the closure of their common complement. On $A$, $w_x+w_y$ cannot vanish. At a wrong-slope diagonal $w_x=-w_y\ne0$, the projection into the first planar elbow limits the length of every longitudinal section to $1/|w_x|$ as in [the signed-angle argument](POSES.md#5-a-sharper-finite-certificate). The vertical slab simultaneously bounds it by $1/|w_z|$, and the smaller bound is at most $\sqrt3$. At $w_x=w_y=0$ the vertical slab alone gives volume at most one. Similarly $w_y+w_z\ne0$ on $C$, using the reversed elbow and its $x$ slab. On $A\cap C$ both $|w_x|,|w_z|\le1/V$, so $|w_y|$ exceeds either one. Both sums have the sign of $w_y$ there.

At any time outside $A\cup C$ the body has points at heights at most 1 and at least $M+1$. By connectedness and compactness it has points in the closure of the clear straight arm at heights 1 and $M+1$ (approach those heights from within the straight section). Their $x,z$ differences have norm at most $\sqrt2$. The [tilt calculation](README.md#deriving-the-two-inputs) gives $|w_y|\ge(M^2-2)/(M^2+2)>1/\sqrt2$, hence the two sums again have the sign of $w_y$. This remains true on $H$ by continuity. The functions $\operatorname{sgn}(w_x+w_y)$ on $A$, $\operatorname{sgn}(w_y+w_z)$ on $C$, and $\operatorname{sgn}(w_y)$ on $H$ agree on all pairwise overlaps and are continuous there. Pasting these functions on the closed cover gives a constant sign on the whole time interval. Its entrance value is positive. At the exit the two-tube bound gives $|w_z|\ge\sqrt{1-V^{-2}}>|w_y|$, so the positive sign on $C$ yields $w_z>0$.

Consequently the lower exterior family $A_-$ always precedes $A_+$ in the original material coordinate: the difference of their world heights is at least $M>\sqrt2$, whereas the transverse contribution to that difference is at most $\sqrt2$. The same original axis points toward increasing height at every bridge; the reversed upper-elbow coordinate uses the opposite longitudinal orientation. At all stationary lower and upper overlap poses the assignment of the two material endpoint sets is thereby fixed.

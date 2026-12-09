# Long chords force a missing neighborhood; diameter 9/2 is possible

For any passing set in $K_4$, a chord of length $D>3$ excludes an open ball around its midpoint, even if the only known material points on the chord are its endpoints. The radius is
$$
 r(D)=\min\left(1,\frac{\sqrt{D^2-1}}{2\sqrt2}-1\right).
$$
In particular, every chord longer than four misses a material ball of radius greater than 0.369 about its midpoint. Three equally spaced collinear material points cannot have total span greater than three. Tang's structural bound on **contained line segments** gives the same numerical threshold for an entire rod; the argument here needs three points. [Tang, upper-bound preprint, §7](https://arxiv.org/abs/2610.14050)

For connected bodies and $D\ge4$, the [compulsory yaw interval for the chord](CHORD_YAW.md) gives the larger radius $3D/8-1$. The estimates below also apply to disconnected sets where indicated.

## The empty ball

For two fixed material points let $X,Y,Z$ be the absolute Cartesian components of their separation at a pose. Initially $Y,Z\le1$ and $X>Y$ when $D>3$. Let $t_0$ be the first time the larger of the **two endpoint heights** $y$ reaches 5, measured before the upper elbow in $K_4$. Both endpoints then have $0\le z\le1$ up to and including $t_0$, by closedness from earlier times. Other material points may already have entered the upper elbow. The entire corridor always projects in $xy$ into the lower L-shaped elbow.

If $X=Y$ before or at $t_0$, then at this pose each equals at least $\sqrt{(D^2-1)/2}$. Otherwise $X>Y$ at $t_0$. If the endpoints both belong to the vertical $y$ tube there, $X\le1$ would give $D\le\sqrt3$. Therefore the other endpoint is in the horizontal part at $y\le1$, so $X>Y\ge4$. In either case a pose exists with $X,Y\ge m=\min(4,\sqrt{(D^2-1)/2})>2$. The endpoints cannot belong to the same arm, because the horizontal arm has $y$ width one and the vertical arm has $x$ width one. Order them so the former endpoint is in the horizontal arm. Both $x$ and $y$ then increase along the chord. Since its upper endpoint has $x\le1$ and its lower endpoint has $y\ge0$, the midpoint satisfies $x\le1-m/2$, $y\ge m/2$. Its open ball of radius $m/2-1$ falls in $x<0,y>1$, outside the corridor for every $z$. Undo the rigid pose to obtain the claim in material coordinates. The argument uses no connectedness hypothesis on the moving set.

There is also a weighted form. Write the chord as $[p,q]$ with $p$ preceding $q$ in the entrance $x$ coordinate. For $0<l<1$, put
$$
 k_l=\frac{l(1-l)}{\sqrt{l^2+(1-l)^2}},\qquad
 m_l=\min(4l,k_l\sqrt{D^2-1}).
$$
When $m_l>1$, the open ball about $(1-l)p+lq$ of radius $m_l-1$ contains no material. To see this compare $(1-l)X$ and $lY$ up to $t_0$. At equality the common value is $k_l\sqrt{X^2+Y^2}\ge k_l\sqrt{D^2-1}$. At the start the first expression is greater: otherwise the initial $Y\le1$ would give $k_l\sqrt{X^2+Y^2}\le l$. If equality has not occurred by $t_0$, both endpoints cannot be in the vertical tube there since $X\le1$ would yield $k_l\sqrt{X^2+Y^2}\le1-l$. Thus $Y\ge4$ there and both expressions are at least $4l$. Before this event the signed $x$ difference has kept its positive initial sign. Both absolute coordinate differences at the event exceed one, so the order of the endpoints in the elbow gives a positive $y$ difference as well. The weighted point has $x\le1-m_l$ and $y\ge m_l$, proving the assertion.

## A constraint on three transverse sections

In the entrance material frame let $E_s\subset Q=[0,1]^2$ be the transverse section at longitudinal coordinate $s$, and $A_s$ its area. Choose $s<t$ with both sections nonempty. For $0<l<1$, put $j=(1-l)s+lt$, and assume
$$
 r=\min(4l,k_l\sqrt{(t-s)^2-1})-1>0.
$$
The weighted ball lemma, applied to every pair of points from the two sections, clears an open radius-$r$ neighborhood of $K=(1-l)E_s+lE_t$ from $E_j$ in its own transverse plane. Each pair's Euclidean distance is at least its longitudinal separation. For $0\le b<r/\sqrt2$, the set $(1-b)K+bQ$ lies in that neighborhood and in $Q$, since the diameter of $Q$ is $\sqrt2$. The formula for $r$ gives $r<\sqrt2$ whenever $t-s$ is within the established global diameter bound of six: for $l\le1/2$ use $4l-1\le1$; for $1/2<l<1$ use $k_l\le1/(2\sqrt2)$ and $\sqrt{35}/(2\sqrt2)-1<\sqrt2$. The planar Brunn–Minkowski inequality, first for $K$ and then for $(1-b)K+bQ$, gives after taking $b\uparrow r/\sqrt2$,
$$
 A_j+\left[ (1-r/\sqrt2)\big((1-l)\sqrt{A_s}+l\sqrt{A_t}\big)
                   +r/\sqrt2 \right]^2\le1.
$$
This bounds transverse area at an intermediate station using two sections of the *same* material solid. At $l=1/2$, $r=r(t-s)$ from the headline formula. The sectional restriction and the missing ball do not yet exclude large diameter for a near-maximizer.

## A symmetry and volume obstruction

Every compact connected **centrally symmetric** body passing $K_M$ with $M>2$ has diameter at most three. Consider a forbidden wedge formed by two open halfspaces. The symmetry center of a connected set avoiding the wedge must also avoid it. Indeed, if the center is strictly on the forbidden side of both walls, any point on the safe side of one wall reflects strictly to its forbidden side. Its reflection must lie on the safe side of the other wall. Thus the point lies strictly on the forbidden side of the other wall. The two safe-side subsets of the body are disjoint closed sets, nonempty by symmetry, contradicting connectedness. Outer halfspaces already contain the center by convexity. Therefore adding the center preserves every feasible placement. A diametral antipodal pair and the center would now be a collinear three-point configuration of length greater than three, which the empty-ball argument rules out. For $M>2$ that argument uses the first upper height $M+1$ in place of 5 and the corresponding positive term $M/2-1$ in the radius.

These results also apply to relaxed passages. Each finite subset can be carried by an ordinary path through the same endpoint placements, since its semialgebraic pose space contains the connected pose continuum in a single path-connected component. Apply this observation to the relevant pair and any proposed point inside its forbidden neighborhood. With central symmetry, first add the center posewise as above, then test the three-point subset. [Finite-obstruction criterion](../extremal/RELAXATION.md#compactness-and-attainment-for-the-relaxed-problem)

An independent finite slab estimate gives **$V\le46/25=1.84$** for centrally symmetric connected bodies, uniformly for $M>2$. Extend the endpoints if necessary. The center coordinate $x+y$ changes from below one to above one, so at one pose its projection is $(t,1-t)$ for $t\in[0,1]$, as the center is in the projected lower elbow. Connectedness of a continuum of poses also suffices here. The radius of the body about its symmetry center is at most $3/2$, so the whole body has $y\le1+3/2<M+1$ at that pose and lies in the unit $z$ slab.

Translate to the symmetry center. The intersection of the projected elbow and its reflection is contained in $[-(1-t),1-t]^2$. For $t\ge1/2$ this gives area at most one. For $0\le t\le1/2$ the intersection is exactly the union of the two unit squares $[-(1-t),t]^2$ and $[-t,1-t]^2$. The missing two corner squares correspond to the original reflex wedge and its reflection. The union has area $2-4t^2$. Central symmetry in the unit $z$ slab allows restriction to $|z|\le1/2$ in centered coordinates. Thus for $t\ge1/5$ volume is at most $46/25$. For $t<1/5$ the two enclosing cubes have centers $\pm(d,d,0)$ with $d=1/2-t\ge3/10$.

The rigidly transported entrance tube confines the body to two perpendicular unit slabs. By symmetry their center planes can be shifted through the symmetry center. Pick a slab normal with absolute vertical component at most $1/\sqrt2$, and write the absolute horizontal components in decreasing order $a\ge b$. The displaced cube has normal projection distributed as $aU+bV+cW$ plus an offset of magnitude at least $(3/10)(a-b)$, where $c=|n_z|$, and $U,V,W$ are independent uniform variables on $[-1/2,1/2]$. A convolution of centered uniform intervals is symmetric unimodal (by the interval-overlap expression, or layer cake). The probability in the centered unit slab decreases with the absolute offset, hence the smaller displayed shift gives an upper bound.

The following exact finite check bounds the mass of each cube by $23/25$ for all the stated unit normals; taking the sum proves the claim. Its grid covers **only** the three normal components. With grid step $1/N$ for $N=512$, discard boxes whose squared endpoint norms exclude one. Writing their integer midpoints as $(A,B,C)/(2N)$ gives an error at most $(3/2+2(3/10))/(2N)$ in the shifted scalar evaluation throughout the cube. Enlarge the slab half-width to $(N+3)/(2N)$. In units $1/(40N)$ the uniform summands have widths $20A,20B,20C$. Their exact tail at a threshold is a clipped simplex integral: for widths $w_i$ and a deficit $s$ from the maximal sum the numerator is $\sum_J(-1)^{|J|}(s-\sum_{j\in J}w_j)_+^3$ and the denominator is $6w_1w_2w_3$. Add the two disjoint tails. The program tests the entire angular domain with integer arithmetic. Its explicit enclosure is $6896919700000/7501143120000$ per cube.

```sh
python3 results/orourke-3d-sofa/upper/central_slab_check.py
```

### A bound on the central overlap of an arbitrary passing body

For $K_4$, the sharper cubical estimate of [the symmetry theorem](CENTRAL.md#a-comparison-of-horizontal-projections) bounds the centrally symmetric material common to a body and its reflection about **any** material point $o$:
$$
 |B\cap(2o-B)|\le 11/6.
$$
Here $B$ is compact and connected. Its intersection $S=B\cap(2o-B)$ can be disconnected and omit $o$. Assume $S$ is nonempty. Translate the endpoint placements far along their arms. The transported $o$, as the midpoint of antipodal points of $S$, now travels from $x+y<1$ to $x+y>1$. In a relaxed passage its connected trace still intersects $x+y=1$. At such a pose write its projection as $(t,1-t)$. We have $t\le1$ from the outer wall, while $t$ can now be negative.

For $t\ge0$ the two-cube proof in [the symmetry theorem](CENTRAL.md) applies using the following height check: the global diameter of $B$ is below six, giving every point of $S$ distance below three from the transported center. Thus $y<4<5$ at this event, ensuring the height-one $z$ slab. The six-unit bound holds also for relaxed bodies by the [diameter and limiting arguments](../extremal/RELAXATION.md#compactness-and-attainment-for-the-relaxed-problem). For $t<0$ the projected symmetric mask is contained in the same union of two unit squares, now disjoint with centers at $\pm(d,d)$ relative to $(t,1-t)$. This follows by intersecting the two elbow alternatives: the two horizontal alternatives together are impossible since $1-t>1$, and the two vertical alternatives are impossible since $t<0$. For the mixed alternatives the negative square has $y\in[0,1]$ and the positive reflected square has $y\in[1-2t,2-2t]$.

If $-3/2<t<0$ this union is strictly below height five, so the full material is in the same $z$ slab. The center separation of the two cubes has horizontal components $2d>1$. The centered-slab proof in [the symmetry theorem](CENTRAL.md#a-comparison-of-horizontal-projections) applies unchanged: it requires only a separation of at least $1/2$, and larger shifts decrease the captured mass. If $t\le-3/2$, then $d\ge2$. Consider the negative square and write its horizontal coordinates relative to the center as $(-d+X,-d+Y)$, $|X|,|Y|\le1/2$. For each material point here, its antipode also belongs to $B$, so the diameter bound gives distance below three to the center and hence
$$
 X+Y>2d-3\sqrt2\ge4-3\sqrt2 .
$$
The fraction of a unit square satisfying the last weak inequality is $1-(5-3\sqrt2)^2/2<11/12$. The negative square belongs to the horizontal arm and has only one unit of $z$ height. The positive piece is its central reflection and has the same volume, regardless of its $z$ coordinates. This proves the overlap estimate for all $o$.

Consequently every record-size body has a quantitative volume asymmetry about *each* point:
$$
 |B\mathbin{\triangle}(2o-B)|=2\bigl(|B|-|S|\bigr)
 \ge 2(|B|-11/6).
$$
For the [certified body of volume 1.8866171909…](../README.md) this lower bound exceeds 0.10656. The estimates only require nonempty $S$ in the proof; if $S$ is empty the conclusion is immediate.

This gives a robust exclusion for **nearly** symmetric material. Suppose some center $o$ has $d_H(B,2o-B)\le\varepsilon$. Form $S=B\cup(2o-B)$ and add one segment between a pair of points within $\varepsilon$ in the two pieces, together with the segment’s reflection. The resulting compact connected centrally symmetric superset lies in $B+\overline B(0,\varepsilon)$: points of the reflected set are within $\varepsilon$ of $B$, and each segment has an endpoint in $B$ and length at most $\varepsilon$. It therefore moves through $K_4+[-\varepsilon,\varepsilon]^3$. After a translation and uniform scaling by $1/(1+2\varepsilon)$, this corridor equals $K_{(4-2\varepsilon)/(1+2\varepsilon)}$ by separately enlarging the three arm rectangles. The endpoint placements fit the enlarged end tubes and can be extended axially. For $\varepsilon<1/3$ the new clear length exceeds two. Consequently
$$
 V\le (46/25)(1+2\varepsilon)^3 .
$$
In particular $(46/25)(1+2/240)^3=1.8863843981\ldots$, below the [certified volume 1.8866171909…](../README.md). Any body attaining that volume has Hausdorff distance greater than $1/240$ from its reflection through every point. This assertion concerns central symmetry; it leaves other symmetries open.

## A positive-volume counterexample to an unconditional diameter-four bound

A compact path-connected body of positive volume traverses $K_4$, has a chord of length $9/2$, and visits an orientation at which opposite protrusions have height gaps with infimum **exactly four**. Thus connectedness, positive volume and ordinary continuous traversal permit the limiting contact described in [the bridge analysis](../extremal/BRIDGE.md). A bound on diameter or a uniform height gap for a maximizing body would need an additional argument, for example a volume threshold.

## The material body

Set $a=9/4$, $b=1/32$, and $f(s)=|s|/a$ for $|s|\le a$. Use orthonormal material coordinates $(s,u,v)$. Start with the curve $(s,f(s),f(s))$ on the whole interval, and for $|s|\le b$ include the full squares
$$
 f(s)\le u,v\le f(s)+b .
$$
These fibers are connected and meet the curve. The volume is exactly $2b^3=1/16384$. The endpoints differ by $(2a,0,0)$. In fact the diameter is $2a$: among pairs of points of the polygonal curve it is attained at a pair of vertices by convexity of distance on each segment, and the other vertex distances are $\sqrt{a^2+2}<2a$. Pairs involving a central thickened fiber have distance at most $\sqrt{(a+b)^2+2}<2a$.

## Swinging the planar chevron

Consider its planar profile in $(s,u-1)$. The three vertices of the curve project to $p=(-a,0)$, $m=(0,-1)$, $q=(a,0)$. At angle $\theta$ rotate counterclockwise and translate to make the largest vertex $x$ equal one and the smallest vertex $y$ equal zero. The translation is continuous, as it uses finite extrema. First suppose $0\le\theta\le\pi/4$, with $c=\cos\theta$, $w=\sin\theta$. Then $q_x=1$ and the upward translation is $k=\max(aw,c)$. We have
$$
 p_y=k-aw\le1,\qquad m_y=k-c\le(a-1)/\sqrt2<1 .
$$
The left segment stays in the horizontal rectangle. For the right segment let $A=ac-w>0$, $D=aw+c>0$ be its horizontal and vertical increments; its endpoint $q$ has height $q_y=aw+k$. A sufficient condition for the entire segment to avoid the open reflex quadrant is
$$
  (q_y-1)A\le D. \tag{1}
$$
If $q_y>1$, its point at height one then has $x=1-(q_y-1)A/D\ge0$ and the rest above that height is further to the right. If $q_y\le1$, the segment is already horizontal-arm safe.

For $aw\le c$, inequality (1) is $AD\le A+D$. Indeed $A^2+D^2=a^2+1<8$. Hence $A+D<4$ and $AD\le(A+D)^2/4\le A+D$. For $aw\ge c$, put $t=\tan\theta\in[4/9,1]$. Both sides are positive in
$$
 2at(a-t)\le[(a+1)+(a-1)t]\sqrt{1+t^2},
$$
which is (1). The right-hand square minus the left-hand square is the polynomial with ascending coefficients
$$
 (169/16,65/8,-5785/64,397/4,-299/16).
$$
Its degree-four Bernstein coefficients on the two specified intervals are all positive:

| Interval | Five Bernstein coefficients, in increasing index order |
| --- | --- |
| $[4/9,2/3]$ | $451693/104976,111743/34992,52415/23328,12787/7776,493/324$ |
| $[2/3,1]$ | $493/324,2311/1728,7715/3456,597/128,567/64$ |

For example they can be reproduced on $[l,l+d]$ by expanding $P(l+dT)=\sum_{j=0}^4 c_j T^j$ and computing $\sum_{j=0}^i c_j\binom{i}{j}/\binom{4}{j}$ for each $i$. Positivity of the Bernstein basis on the interval certifies the continuum of angles.

The added fibers only increase $u$ above the chevron. This moves the planar points to the left and up, preserving the outer walls $x\le1,y\ge0$. At $|s|\le b$ their height differs upward from that of $m$ by at most $b+b/a+b$, so their new height is at most $(a-1)/\sqrt2+2b+b/a<1$. This proves their safety in the same angle range. For $\pi/4\le\theta\le\pi/2$, apply the symmetry $s\mapsto-s$, $\theta\mapsto\pi/2-\theta$ and the elbow symmetry $(x,y)\mapsto(1-y,1-x)$. This maps the snug vertex placements to one another. The sweep therefore passes the whole planar profile at every angle. Its extruded coordinate $v$ remains between zero and one.

At zero angle the profile can arrive by sliding in from the left; at the last angle the spatial pose is $(1-u,s+a,v)$. During the sweep the planar diameter is below five, using the same vertex argument and central-fiber bound as for the body. If necessary clip the minimum $x$ to $-5$ and the maximum $y$ to 6 as in [the finite-length transfer proof](../contact/NO_ROLL.md#why-clear-length-four-suffices-for-the-converse). This leaves a continuous first bend in $K_4$. At the end translate to $(1-u,3+s,v)$, where every point has $x,z\in[0,1]$ and $0\le y\le6$.

## An excursion between the two turns

Fix the point $(1/2,3,1/2)$ and rotate the plane spanned by $e_y$ and $(e_x+e_z)/\sqrt2$, fixing its orthogonal complement. Write the image of $e_y$ as $(\beta,C,\beta)$, where $C=\sqrt{1-2\beta^2}$. On the curve the new world coordinates are
$$
 x=1-f(s)+\beta s,\qquad y=3+Cs,\qquad z=f(s)+\beta s.
$$
Choose $0\le\beta\le\beta_*$, where $\beta_*$ is the unique positive solution of
$$
  \frac{\sqrt{1-2\beta_*^2}}{1/a+\beta_*}=2.
$$
The left side decreases continuously from $9/4$ and is below two at $\beta=1/16$, proving existence and $\beta_*<1/16$. All curve points satisfy $x\le1$ and $z\ge0$. The lower protrusions $x<0$ occur precisely for $s<-s_0$ and the upper ones $z>1$ for $s>s_0$, with $s_0=1/(1/a+\beta)$. As $Cs_0\ge2$, their respective heights are at most one and at least five. All heights are in $[0,6]$.

For a thickened fiber write $u=f(s)+U$, $v=f(s)+V$ with $0\le U,V\le b$. Relative to its curve point the rotated displacement is
$$
 (-(1+C)U/2-(1-C)V/2,\quad\beta(U-V),\quad
     (1-C)U/2+(1+C)V/2).
$$
It reduces $x$ by at most $b$ and increases $z$ by at most $b$. Since $|s|\le b$, $\beta<1/16$ and $f(s)\le b/a$, these points remain in $0<x\le1$, $0\le z<1$ and $1<y<5$. They create no extra protrusions. Thus the whole excursion out to $\beta_*$ and back to zero is a continuous feasible rigid motion for the positive-volume body.

After returning, translate along the middle tube to $(1-u,6-a+s,v)$. Let $(X_t(s,v),Y_t(s,v))$ be the clipped first planar sweep using the other transverse coordinate $v$. Replay it as $(1-u,5+X_t(s,v),Y_t(s,v))$. Its initial pose matches exactly since $X_0=s+1-a$ and $Y_0=v$. Its endpoint is in the exit arm and admits an arbitrary outward slide, by the clipping bounds and the planar elbow inequalities. This completes strong traversal.

## The limiting contact

At $\beta=\beta_*$, the attained extrema $x_+=1,z_-=0$ give, on the two protruding tails,
$$
 d_x(p)=(1/a+\beta_*)|s_p|,\qquad
 d_z(q)=(1/a+\beta_*)s_q,\qquad
 g(p,q)=2\big(d_x(p)+d_z(q)\big).
$$
Distinguish the strict protrusions from their limit: every pair has $g>4$, while their infimum is four as the two stations approach $\mp s_0$ from the tails. Consequently there is no uniform positive excess in the gap of opposite protrusions along this ordinary passage. The example leaves open the corresponding question for volumes near the supremum. The stronger slope information in the displayed identity is specific to these tails.

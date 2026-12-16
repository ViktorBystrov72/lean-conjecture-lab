# Joint constraints on the two clear-height anchors

The two end heights of the clear tube supply points of the same body at a simultaneous-wing pose. Their material displacement must fit every whole-body unit slab observed during the traversal. Two slabs can exclude this common displacement even when each alone allows such a pair. The example below has inclination $56/65$, with the two slab directions in the same material-axis sector and transverse ratio $48/55$.

## A connected subset between the two anchor heights

At a simultaneous-wing pose of a passing compact connected body, there is a compact connected subset $C$ in the middle square tube with heights in $[1,5]$ that meets both limiting heights. To prove this, choose material points in the strict lower and upper wings at that pose. For any $\varepsilon>0$ small enough and $0<\delta<\varepsilon/2$, join the two points by a finite $\delta$-chain in the posed body, with successive points at distance less than $\delta$. Such chains exist because the set reachable by chains with this jump bound is relatively open and closed. Stop at the first chain point of height at least $5-\varepsilon$, and retain the subchain beginning at the last previous point of height at most $1+\varepsilon$. The retained heights lie strictly between one and five. The endpoint heights lie within $\varepsilon+\delta$ of one and five, respectively, by the bound on the jumps.

The polygonal curve through the retained points stays in the middle tube, since that portion of the corridor is convex. Every point of the curve is within $\delta$ of the body. As $\varepsilon,\delta\downarrow0$, the curves have a subsequence converging in Hausdorff distance by compactness of the nonempty closed sets in a fixed bounded block. The limit is connected, belongs to the body, and reaches both limiting heights. Choose two points $P_-,P_+$ of this one connected subset with heights one and five. This gives the same pair of material anchors for all observed yaws.

For a trial volume at least $15/8$, consider an observed yaw with $4/5\le\tan\alpha\le5/4$ and compatible slab pitch at most $27/125$. The lower anchor is exclusively in the left window and the upper anchor in the right one, in the material order. Their ordered longitudinal separation is at least $\sqrt{4^2-2}=\sqrt{14}$. It exceeds the separate-window span and reversed-assignment bound $37/10$ for these yaw ranges. The sign of the ordering follows from $k>0$ since the material transverse displacement alone contributes at most $\sqrt2$ to the height difference. [Window span and ordering bounds](BRIDGE_ABSOLUTE.md#the-same-connected-core-component-meets-a-whole-arc-of-corner-cubes)

In particular, every such yaw admits a balanced point within this same clear subset $C$. On its left and right windows place the signed longitudinal clearances $L_i(w)+a_i-s$ and $s-R_i(w)+b_i$, respectively, where $a_i,b_i$ are their lengths. The difference of these two clearances takes opposite signs at $P_-,P_+$. It vanishes at a point of $C$, where both clearances are nonnegative because the two windows cover the body. The balanced point therefore obeys $2s=L_i(w)+R_i(w)+a_i-b_i$ and lies in both windows. Its bridge height lies in $[1,5]$.

## An exact polygon for the common displacement

Write the bridge height as $y=ks+Y\cdot w+b_y$, and use $W=Y/k$. In horizontal world coordinates write the bridge as $(x,z)=d s+P w+b_\perp$. Eliminate $s$ at a given height to obtain horizontal transverse matrix $A=P-dW^{\mathsf T}$. If $\delta=w_+-w_-$ denotes the material transverse difference of the two anchors, their material longitudinal difference is $4/k-W\cdot\delta$. Thus

$$
\delta\in[-1,1]^2,\qquad 4d/k+A\delta\in[-1,1]^2.
$$

Every observed unit slab pulled back to a material unit normal $(p_i,n_i)$ gives another pair of inequalities

$$
\left|4p_i/k+(n_i-p_i W)\cdot\delta\right|\le1 . \tag{1}
$$

Here $n_i$ is the full transverse component, of length $\sqrt{1-p_i^2}$. Crossing the two clear heights requires that the intersection of these polygons be nonempty. The test eliminates all bridge and elbow translations. Conversely, a point of the polygon represents two abstract points that can be put in their respective core slices with some common horizontal bridge translation and within each of the individual unit slabs by translating that slab. The two material transverse positions can be chosen as $-\delta/2$ and $\delta/2$, their longitudinal difference is the one forced by height, and the difference of their horizontal positions lies in the unit-square difference set. This converse concerns the indicated two-point constraints.

There is a closed dual test that can be checked on a box of orientations. Write $b_i=n_i-p_i W$, and choose any signed weights $\lambda_i$ and any horizontal covector $c\in\mathbb R^2$. The slab widths and the horizontal displacement square give the necessary inequality

$$
\frac4k\left(\sum_i\lambda_i p_i+c\cdot d\right)
-\left\|\sum_i\lambda_i b_i+A^{\mathsf T}c\right\|_1
\le \sum_i|\lambda_i|+\|c\|_1 . \tag{2}
$$

Indeed, add the weighted upper half-space bounds, using the lower bound of a slab when the corresponding weight is negative. The remaining transverse dot product is bounded below by the negative $\ell^1$ norm because $\delta\in[-1,1]^2$. For fixed exact coefficients this family of inequalities is also sufficient for the displacement test. In linear inequality form its nonnegative infeasibility certificate combines bounds on the slabs, the two horizontal coordinates and the two coordinates of $\delta$. Removing weight simultaneously placed on both bounds of a coordinate only decreases the right side. The bounds on $\delta$ then give exactly the norm term in (2).

### Continuous slab choices for the anchor pair alone

If the slab pitches may vary in either sign, the anchor pair admits a continuous unit-slab choice through every transverse direction. Write $D=s(P_+)-s(P_-)\ge\sqrt{14}$ and $z=n\cdot\delta$ for a transverse unit direction $n$. Then $|z|\le\sqrt2$. Choose

$$
p(n)=\max(-1/9,\min(1/9,-z/D)).
$$

The signed slab displacement is $Dp+\sqrt{1-p^2}z$. If the clamp is inactive, its magnitude is $(1-\sqrt{1-p^2})|z|<1$. If the clamp is active, put $m=|z|\ge D/9$. After taking the sign of $z$, the displacement is $\sqrt{1-p^2}m-D/9$. This is at most $\sqrt2-\sqrt{14}/9<1$ and at least $-(1-\sqrt{1-p^2})m>-1$. The slab center can be chosen continuously as the mean of the two projections.

For a fixed $n$, the signed displacement is strictly increasing in $p$ on $[-1/6,1/6]$. Factoring the difference of two square roots shows $|\sqrt{1-p_1^2}-\sqrt{1-p_0^2}|\le|p_1-p_0|/5$ there, while $D>\sqrt2/5$. Thus within any symmetric pitch bound between $1/9$ and $1/6$, each feasible fiber over $n$ is an interval containing the continuous choice above. Over any closed arc of transverse directions the two-anchor slab choices are path connected. An obstruction to a continuous choice in this range needs more material constraints, such as the corner and window conditions below.

## Two oblique normals with incompatible anchor displacements

Use the polar frame $O(u,v)=((u+v)/\sqrt2,(-u+v)/\sqrt2)$ and take a bridge tilted along the horizontal diagonal with $k=56/65$, $r=33/65$ and $d=(r,r)/\sqrt2$. Then $W=(0,-r/k)$, and the horizontal anchor differences are

$$
\Delta x=\big((4r+\delta_v)/k+\delta_u\big)/\sqrt2,\qquad
\Delta z=\big((4r+\delta_v)/k-\delta_u\big)/\sqrt2.
$$

In particular $\delta_v\le-u_0$ with $u_0=4r-\sqrt2 k$. Test two material slab normals with common pitch $p=1500/15661$, transverse factor $\kappa=15589/15661$ and transverse unit directions $(a,-b)$ and $(-a,-b)$, where $a=48/73$ and $b=55/73$. Their mean displacement is

$$
\frac{4p}{k}-(\kappa b-p r/k)\delta_v\ge\frac{4p}{k}+(\kappa b-pr/k)u_0>1.008.
$$

If both slabs were feasible, this mean would be at most one. For either individual slab the choice $\delta_v=-1$ and $\delta_u=\mp(1-u_0)/k$ achieves an admissible pair, taking the sign opposite the coefficient of $\delta_u$ in that slab. The larger horizontal coordinate difference is exactly one and the other is between minus one and one. The chosen slab coordinate difference lies between $0.995$ and $0.996$. Both relevant transverse span directions belong to the same material-axis sector since their common dominant component is $-b$ and $a/b=48/55<1$.

The joint contradiction allows error at most $1/1000$ in each of the two nominal world horizontal displacement functions and each nominal slab displacement function, on the entire square $\delta\in[-1,1]^2$. The horizontal errors give $\delta_v\le-u_0+\sqrt2 k/1000$, and the average slab error loses at most $1/1000$. The resulting lower bound still exceeds $1.006$. These errors refer to the affine functions after eliminating the longitudinal difference using the actual bridge heights. [Exact arithmetic checker](poses/bridge_end_envelopes.py)

## Pitch bounds near the direction opposite the tilt

Let $43/50\le k\le173/200$ at a simultaneous-wing bridge. Put $r=|d|=\sqrt{1-k^2}$ and let $O$ be its transverse polar factor, so $A=S^{-1}O$ with $S=I-dd^{\mathsf T}/(1+k)$. In material transverse coordinates define $v=O^{\mathsf T}d/r$. Projection of the horizontal anchor displacement onto $d/r$ gives

$$
v\cdot\delta\le-u_0,
\quad u_0=4r-\sqrt2 k,
\quad W=-r v/k .
$$

Indeed $d/r$ is the eigenvector of $S$ with eigenvalue $k$. The horizontal displacement is in $[-1,1]^2$ so its projection is at most $\|d/r\|_1\le\sqrt2$. In this inclination range $u_0>783/1000$, $u_0<1$, $r/k<3/5$, and $\beta:=(4-r u_0)/k=4k+\sqrt2 r>4149/1000$.

Suppose two whole-body unit slabs have signed normal pitches in $[53/500,4/25]$. Assume their material transverse unit normals are on opposite sides of the direction $-v$, or on that direction, and both have dot product at least $73/100$ with $-v$. Their full transverse components have a convex combination $-N v$ with $N\ge(987/1000)(73/100)$. Choose weights cancelling the component perpendicular to $v$. The corresponding mean pitch $p$ lies in the same stated range. Applied to the actual common anchor displacement, the mean of the two signed slab displacements is at least

$$
4p/k+(N-pr/k)u_0=p\beta+Nu_0>1,
$$

since $N-pr/k>0$ and $(53/500)(4149/1000)+(987/1000)(73/100)(783/1000)>1$. Thus no such pair of slabs is compatible with a bridge in this inclination range. The condition allows arbitrary horizontal direction of tilt and arbitrary slab translations.

For a single observed slab whose transverse unit normal points exactly along $-v$, the same comparison gives $p\beta+\sqrt{1-p^2}\,u_0\le1$ throughout the pitch range $0\le p\le4/25$. This expression increases with $p$ there. For $p_1<p_2$, factor the difference of the two square roots to see that the loss in its second term is at most $(p_2-p_1)(4/25)/(987/1000)$, using $u_0<1$. At $p=53/1000$ the expression already exceeds one, since $(53/1000)(4149/1000)+(998/1000)(783/1000)>1$. Hence the signed pitch at that direction is less than $53/1000$. If the projected slab normal of a continuous portion of an elbow crosses this direction, the pitch restriction applies at the crossing. The opposite-end readout uses the same material anchors. [Scalar margins](JointEnds.lean)

## The common horizontal translation at both heights

For a box of bridge placements, the two core anchors can restrict the same horizontal translation before any volume integration. Put $B_\perp=b_\perp-d b_y/k$ and use the horizontal formula $A w+d y/k+B_\perp$. At either core height $y_i$, the exact two-point feasibility condition on this translation is

$$
B_\perp+d y_i/k\in Z,\qquad Z=[0,1]^2-A[-1/2,1/2]^2.
$$

Indeed, membership is equivalent to the existence of a material transverse point at height $y_i$ with its horizontal world position in the square. The zonotope $Z$ has four generator directions from the two world axes and the two columns of $A$. Checking the facet normals of these generators gives an exact polygon description in $B_\perp$. For any real horizontal covector $c$ put

$$
h_-(c)=\sum_{j:c_j<0}c_j-\|A^{\mathsf T}c\|_1/2,\qquad
h_+(c)=\sum_{j:c_j>0}c_j+\|A^{\mathsf T}c\|_1/2.
$$

The two heights then require

$$
h_-(c)-\min_{i=1,2}(c\cdot d\,y_i/k)
\le c\cdot B_\perp\le
h_+(c)-\max_{i=1,2}(c\cdot d\,y_i/k).
$$

In particular the width in direction $c$ is at most $h_+(c)-h_-(c)-4|c\cdot d|/k$. Expressed in the original placement variables, these are linear strips coupling $b_x,b_y,b_z$ for fixed orientation. The bridge mask verifier uses their outward bounds for $c=(1,0),(0,1),(1,1),(1,-1)$ in the exact $K_4$ layer case. Axis bounds contract each horizontal interval, and the sum and difference bounds can reject an entire placement box whose axes pass independently.

At a polar bridge with $k=56/65$, $d=(33,33)/(65\sqrt2)$ and $b_y=3$, the individual axis tests accept $b_x=b_z=17/20$. The test with $c=(1,1)$ requires the sum of these two translations to be at most $2+\sqrt2/(2k)-2\sqrt2(33/65)/k<1.16$, so it rejects that placement. The centered horizontal placement passes all four tests. [Exact interval replay](poses/check_bridge_displacement.cpp)

## Retaining the corner points and actual outer supports

The same linear coordinates keep the two anchors and the balanced points of several marks together. Use coordinates $(y,w)$ and let $s_0=y/k-W\cdot w$. The actual longitudinal coordinate is $s=s_0-b_y/k$. Add $b_y/k$ to all window intercepts and absorb $-d b_y/k$ into the common horizontal translation. The resulting horizontal rows are $d y/k+A w+B_\perp$. The marked-window inequalities use $s_0$ and the shifted intercepts, with the original span intercept differences unchanged.

For a fixed finite set of orientations, keep two clear anchors at heights one and five. Use one further unknown clear point for each marked yaw, with the balanced equality at that yaw. Require each such point to satisfy an assigned window at every other yaw. A finite union of linear systems covers the assigned choices. Every point also satisfies both outer support inequalities at every mark. All pairs must have perpendicular coordinate difference at most one at each marked slab. The unknown horizontal translation is common to the points, and the windows have common intercepts within each mark. One can also include one point from each strict exterior wing using the relaxed closed inequalities for its horizontal position. This system is a necessary condition on the observed orientations and spans. In a fixed branch, linear optimization can bound an individual span, a weighted sum of spans, or a gap between intercepts. Interval errors in coefficients can be moved outward to the right-hand sides using $0\le y\le6$ and $w\in Q$. A nonnegative linear combination certifies any infeasible branch. The resulting span bounds can enter the joint end envelopes without independent translations at the two marks. [Joint end envelopes](BRIDGE_END_ENVELOPES.md#eliminating-the-bridge-translation)

### The corner at one yaw and the slab at the other

A smaller system suffices to reject one genuinely oblique pair of yaw frames. Let $C_1$ be a point of the connected clear subset in both windows at the first marked yaw. Put $H=y(C_1)-1$, $u=w(C_1)-w(P_-)$ and $v=w(P_+)-w(C_1)$. These variables have $0\le H\le4$ and $u,v,u+v\in[-1,1]^2$. Write $\ell,r_1$ for the first mark's endpoint gradients and $a,b$ for its respective lengths. The lower anchor satisfies the outer lower bound and the upper anchor the outer upper bound. The two window inequalities for $C_1$ therefore give

$$
H/k-(\ell+W)\cdot u\le a,
\qquad -H/k-(r_1+W)\cdot v\le b-4/k . \tag{3}
$$

For instance $s(C_1)\le L_0+\ell\cdot w(C_1)+a$ and $L_0\le s(P_-)-\ell\cdot w(P_-)$ give the first row. The other follows from the upper cap at $P_+$. Both use the same corner point. Slab displacements at the second mark apply to this point as well as the two anchors, independently of the identity of the walls it uses at the second mark.

For the certified example use $k=4588/5213$, $|d|=2475/5213$, and horizontal tilt direction $(4891,420)/4909$. Use the polar frame $O(u,v)=((u+v)/\sqrt2,(-u+v)/\sqrt2)$ and $A=S^{-1}O$ as above. Write $U(t)=((1-t^2)/(1+t^2),2t/(1+t^2))$. The first mark has tangent $37/40$, direction $h_1=-U(5/14)$, and $(\kappa_1,p_1)=U(7/200)$. The second has tangent $40/37$, $h_2=-U(-3/25)$, and $(\kappa_2,p_2)=U(41/1000)$. Put $n_i=(-h_{i,2},h_{i,1})$, $b_2=\kappa_2 n_2-p_2 W$, and let $A_x$ be the first row of $A$. These are directions and pitches of the observed material frames, not bounds on the intervening rotations.

The following six rows suffice. The first is a material-square bound, the second a horizontal bridge bound, the next two are second-mark slab bounds, and the last two are (3).

| Inequality | Multiplier |
| --- | ---: |
| $-v_1\le1$ | $956/1000$ |
| $A_x\cdot(u+v)\le1-4d_x/k$ | $635/1000$ |
| $-p_2 H/k+b_2\cdot v\le1-4p_2/k$ | $1$ |
| $b_2\cdot(u+v)\le1-4p_2/k$ | $362/1000$ |
| $H/k-(\ell+W)\cdot u\le a$ | $801/1000$ |
| $-H/k-(r_1+W)\cdot v\le b-4/k$ | $719/1000$ |

Allow an error at most $1/200$ in each of the last five signed row functions on $[0,4]\times[-1,1]^4$. Adding this error to the right side preserves the necessary implication. The exact weighted sum using rational root enclosures has right side below $-0.00478$. Over that variable block its left side is greater than $-0.00152$, by taking the smaller endpoint of each affine term. The checker includes another $10^{-9}$ in the right sides for the root substitutions, which each approximate their exact root within $10^{-12}$. The contradiction margin exceeds $0.003$.

At the nominal parameters the simpler two-anchor polygon for both slabs does admit $\delta=(-79/80,-4517/10000)$. Its horizontal displacements and both slab displacements have absolute values below $9991/10000$. The third point supplied by the continuous passage is needed for this rejection. [Six-row certificate](poses/clear_anchor_certificate.py)

### A continuous range of oblique yaw frames

The multipliers of the six rows can be solved as functions of the geometric parameters. Set $L=\ell+W$, $R=r_1+W$ and $B=b_2$, and write $X=A_x$. The third multiplier is fixed at one. Write $\gamma$ for the fifth. Cancellation of $H/k$ gives the sixth as $\gamma-p_2$. Let

$$
m=\frac{\det(L,B)}{\det(X,B)},\qquad n=\frac{\det(X,L)}{\det(X,B)}.
$$

The second and fourth multipliers are $\gamma m$ and $\gamma n$, so their coefficients on $u$ cancel the fifth row since $mX+nB=L$. Put $G=L-R$ and $N=B+p_2R$. The second component of the remaining coefficient on $v$ vanishes when $\gamma=-N_2/G_2$. Its first component vanishes when the first multiplier is $\gamma G_1+N_1$. If the denominators are nonzero and all weights are nonnegative, a negative right side proves infeasibility. The right side simplifies to

$$
1+N_1-p_2 b+\gamma\big[G_1+m(1-4d_x/k)+n(1-4p_2/k)+a+b-4/k\big].
$$

Here $G=-((\tan\alpha+\cot\alpha)/\kappa_1)h_1$ uses the cancellation of the common pitch and height corrections. Also $N=\kappa_2 n_2+p_2 r_1$, where $r_1$ is the upper outer gradient before adding $W$.

The interval checker excludes the complete parameter product below. Its angles are the bridge horizontal tilt half-angle tangent, the ordinary first yaw tangent, the two signed-direction parameters in $h_i=-U(t_i)$, and the pitch parameters in $(\kappa_i,p_i)=U(t_i^{\,p})$. The second yaw itself can be any observed full-body slab. The first yaw must be observed in the interval so that the corner point exists as above.

| Parameter | Closed interval |
| --- | --- |
| Bridge inclination $k$ | $[0.86,0.875]$ |
| First yaw tangent | $[0.8,0.925]$ |
| Horizontal tilt half-angle tangent | $[0.030,0.055]$ |
| First signed-direction parameter | $[0.348,0.366]$ |
| Second signed-direction parameter | $[-0.130,-0.110]$ |
| First pitch parameter | $[0.031,0.039]$ |
| Second pitch parameter | $[0.037,0.045]$ |

The verifier encloses the functions of the seven parameters and their first derivatives by outward fixed-point interval arithmetic. For a right-side derivative with fixed sign, move the corresponding parameter to the extremal endpoint of its interval. For the remaining coordinates, evaluate at the midpoint and add the product of the enclosed absolute derivative and the distance to that midpoint. The mean value theorem justifies the result over the whole box. Check the nonnegativity of the multipliers over the original box. Bisect unresolved boxes with two choices of splitting priorities. They give 46 and 44 accepted leaves, with each weight at least $181047/10^6$ and right sides at most $-68/10^6$ and $-9/10^6$. The algebraic cancellation and the resulting six-row contradiction are checked in Lean. [Exact range checker](poses/clear_corner_range.cpp)

```sh
python3 results/orourke-3d-sofa/upper/poses/bridge_end_envelopes.py
python3 results/orourke-3d-sofa/upper/poses/clear_anchor_certificate.py
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/clear_corner_range.cpp -o /tmp/sofa-clear-corner-range
/tmp/sofa-clear-corner-range
/tmp/sofa-clear-corner-range --alternate
lake env lean results/orourke-3d-sofa/upper/JointEnds.lean
```

# Extrusions near unit thickness in $K_4$

Let $S$ be a nonempty compact connected planar set in an affine plane perpendicular to a unit vector $f$. Form the body

$$
B=\{p+t f:p\in S,\ -h/2\le t\le h/2\}.
$$

If $23/25\le h\le1$ and $B$ admits a continuous rigid passage through $K_M$ with $3999/1000\le M\le4$, then

$$
|B|=h|S|_2<1877/1000.
$$

For $197/200\le h\le1$ the stronger bound $|B|<7/4$ holds down to clear length $3877/1000$. For $1\le h\le944/875$ and $3877/1000\le M\le4$, every passage has volume below $236/125$. An extrusion of volume at least $236/125$ would have planar area at least $7/4$. The central unit-thickness sub-extrusion would follow the same passage, contradicting the stronger bound.

The motion can use arbitrary spatial rotations and both exterior wings. In particular this family cannot match the [certified lower volume](../README.md).

## A narrow planar width forces a forbidden center

From now on assume $23/25\le h\le1$ and $hA\ge1877/1000$, where $A=|S|_2$. Let $w>0$ be the minimum planar width of $S$. The minimum is attained by continuity of width on the planar unit circle. In the direction perpendicular to a minimizing width direction, the span $L$ satisfies $Lw\ge A$ by bounding the center set by a rectangle.

Take $p,q\in S$ at the two longitudinal extremes. If the absolute difference of their width coordinates is $\delta\le w$, their distance is $D=\sqrt{L^2+\delta^2}$. Connectedness forces a point of $S$ in their perpendicular bisector plane. Its intersection with the center plane is a line whose unit direction has width component $L/D$ in magnitude. The midpoint $m=(p+q)/2$ is at least $\delta/2$ inward from either width boundary. Thus every candidate bisector point has distance from $m$ at most

$$
(w-\delta/2)D/L
\le(w-\delta/2)\left(1+\frac{\delta^2}{2L^2}\right)
\le w
$$

when $L\ge w$. The last step uses $w\delta\le L^2$.

At the compulsory chord diagonal, the normalized reaches are $P=Q=\sqrt{(1-D^{-2})/2}$. For $D\ge3943/1000$ and $w\le119/250$, both wall inequalities for a midpoint disk of radius $w$ hold, since

$$
\frac{3943}{2000}\frac{6839}{10000}
-\frac{119}{250}\frac{73}{100}>1.
$$

For $D\ge3993/1000$ and $w\le1/2$ the corresponding lower margin is $(3993/2000)(6845/10000)-(1/2)(73/100)>1$. The projected normal lengths are below $73/100$ in both cases. The bounds exclude the required bisector point. [Compulsory chord disk](../upper/AXIAL_CHORD.md#excluded-disks-in-the-planes-of-the-chord) · [Lean arithmetic](UnitExtrusion.lean)

Apply this comparison using $L\ge1877/(1000hw)$. The following upper trials for $w$ all lead to the contradiction.

| Thickness range | Width trial | Lower bound on $L$ if width is at most the trial |
| --- | --- | --- |
| $[19/20,1]$ | $119/250$ | $1877/476>3943/1000$ |
| $[47/50,19/20]$ | $49/100$ | $3754/931>3993/1000$ |
| $[23/25,47/50]$ | $1/2$ | $1877/470>3993/1000$ |

## Two ranges of unit slab projections

Write $F$ for the carried extrusion direction. For a unit slab normal $n$, put $b=|n\cdot F|$. The width of the body is the width of the center set in the projected normal plus $hb$. A containing unit slab therefore gives

$$
w\sqrt{1-b^2}+hb\le1 .
$$

For each row of the preceding table, the left side exceeds one at both $b=7/10$ and $b=49/50$, using the row's lower thickness and width bounds and $\sqrt{1-(7/10)^2}>357/500$, $\sqrt{1-(49/50)^2}>99/500$. Concavity then gives either $b<7/10$ or $b>49/50$. Call these projections low and high, respectively.

When two orthogonal unit slabs contain $B$, exactly one of their projections is high. Both cannot be high for a unit vector. Suppose both projections $a,b$ are low. Project the center set onto the plane of the two slab normals. The area factor is $J=\sqrt{1-a^2-b^2}>7/50$, and the projected widths are at most $1-ha,1-hb$. On $[0,7/10]^2$ one has

$$
(1-a)(1-b)\le\sqrt{1-a^2-b^2}.
$$

After squaring, the required bound is $(1-a)^2(1-b)^2+a^2+b^2\le1$. This polynomial is convex in each coordinate with the other fixed, so its maximum is at a corner. Where one coordinate vanishes the result follows from $(1-a)^2\le1-a^2$. At $(7/10,7/10)$ it follows from $(9/100)^2<1/50$. Consequently

$$
A\le\frac{(1-ha)(1-hb)}{J}
\le1+\frac{(1-h)(a+b)}{J}\le9/5,
$$

contradicting $A\ge1877/1000>9/5$.

## Both wings keep the extrusion direction off the horizontal bisectors

Consider a pose in the closure of the times with material in both strict exterior wings. At that pose there is material at height at most one and at height at least $M+1$. At a limit pose these points are obtained by taking subsequences of their material labels. Write $a=|F_x|$, $b=|F_z|$ and $c=|F_y|$.

By connectedness the center set has points at all heights from $1+hc/2$ to $M+1-hc/2$. At each interior height of this interval, the entire extrusion fiber lies between heights one and $M+1$. Its center is in the rectangle with horizontal side ranges $[ha/2,1-ha/2]$ and $[hb/2,1-hb/2]$. By compactness there are also centers $p,q$ in this rectangle at the two indicated endpoint heights. Since their displacement is perpendicular to $F$,

$$
c(M-hc)\le a(1-ha)+b(1-hb)\le1/(2h).
$$

As $h\ge23/25$, this gives $c<141/1000$ by comparison with $c(3999/1000-c)$. Suppose now that $a=b$. Then $a=\sqrt{(1-c^2)/2}>7/10$ and the right side is at most $2(7/10)(1-(23/25)(7/10))=2492/5000$, using monotonicity for $a\ge7/10$. This gives $c<13/100$.

Measure horizontal position from $(x,z)=(1/2,1/2)$, with coordinate $u$ along the horizontal projection of $F$ and $v$ perpendicular to it. The rectangle of centers is the diamond $|u|+|v|\le R$, where

$$
\rho=\sqrt{1-c^2},\qquad 2R=\sqrt2-h\rho\le495/1000+(67/1000)c<504/1000.
$$

Here $\rho\ge1-(51/100)c^2$ follows by squaring at $c\le13/100$. At the middle height $1+M/2$ the center plane fixes $u=u_0$, and the anchor $u$ coordinates are $u_0\pm\tau$ with $\tau=c(M-hc)/(2\rho)\ge(1934/1000)c$. Put $m=(p+q)/2$ and $z=|v(m)|$. Then $z\le R-\tau$, since the two anchor allowances sum to at most $2R-2\tau$. Independently $|v(q)-v(p)|\le2(R-z)$ because both anchor $v$ coordinates lie in $[-R,R]$.

For any other center at the middle height, its displacement from $m$ is in direction $v$ with length at most $R+z$. The axial component along the chord $pq$ has magnitude at most $(R+z)2(R-z)/D$, and the perpendicular component is at most $R+z$. Here $D\ge M-hc\ge3869/1000$. At the compulsory chord diagonal take $683/1000\le P=Q\le71/100$, with projected normal lengths at most $731/1000$. The combined loss from both displacement components in either wall test is at most

$$
(R+z)\left(\frac{731}{1000}+\frac38(R-z)\right),
$$

since $2P/D\le3/8$. This quadratic is increasing in $z\in[0,R-\tau]$. At the right endpoint its value is at most

$$
(2R-\tau)\left(\frac{731}{1000}+\frac38\tau\right)
\le\frac{731}{1000}\left(\frac{495}{1000}+\frac{67}{1000}c\right)
-\frac{542}{1000}\frac{1934}{1000}c.
$$

The axial reach from the midpoint is at least $(683/1000)(3999/2000-c/2)$. Subtracting the displayed loss leaves strictly more than one for $c\ge0$. Both wall tests therefore exclude every such center. Connectedness of $S$ requires a center at the middle height, a contradiction. In particular $|F_x|\ne|F_z|$ throughout the closed simultaneous-wing set. [Lean arithmetic](UnitExtrusion.lean)

## The slab labels at the ends differ

Let $A_z$ and $A_x$ be the closed sets of times at which the body is in the world unit $z$ and $x$ slabs. Suppose the passage starts with $|F_z|$ low. In the entrance tube the two containing slab normals are $e_y,e_z$, so $|F_y|$ is high and $|F_x|<|F_y|$.

At the first boundary of the times outside $A_z$, the continuous $|F_z|$ is still low. Such times exist because in the exit tube a body of volume above one must reach $z>1$. The boundary is after the entrance since $z>1$ requires some height at least $M+1$. The boundary is in $A_z\cap A_x$ or in the closure of the simultaneous-wing set, by taking a subsequence of times outside $A_z$. In the first case $|F_x|$ is high. In the second case $|F_y|<141/1000$ and $|F_z|<7/10$ imply $|F_x|>7/10$. In either case $|F_x|>|F_y|$ there. Thus the preceding part of the path has a low-$z$-slab pose with $|F_x|=|F_y|$.

At any low-$z$-slab pose take the sign of $F$ so that $F_z=b\ge0$ and put $\kappa=\sqrt{1-b^2}$. In the center plane one unit direction $e$ is horizontal and perpendicular to $F$, and the other is $g=(e_z-bF)/\kappa$. The projection of $g$ onto the horizontal plane has magnitude $b$ along the horizontal projection of $F$. If $U$ is the width of the center set along $g$, the containing $z$ slab gives $\kappa U+hb\le1$. The projected extrusion fibers have length $h\kappa$ along the horizontal projection of $F$, with shifts in that direction ranging over an interval of length $bU$. Their common interval has length at least

$$
h\kappa-bU\ge\frac{h-b}{\kappa}>0.
$$

By connectedness its center projection along $e$ is a full interval of length $L$, with $LU\ge A$. Consequently the horizontal projection of the body contains a rectangle of length $L$ and that common width. We have $U\le1$ since $b\le7/10<2h/(1+h^2)$. For $b\le1/3$ the length plus twice the width is at least $A+2(23/25-1/3)>2\sqrt2$. For $1/3\le b<7/10$, the bound $(1-hb)/\sqrt{1-b^2}$ on $U$ is decreasing up to $b=h$. At $1/3$ it is below $3/4$. In this case the length plus twice the width is at least $(4/3)A+2(23/25-7/10)>2\sqrt2$.

At the indicated equality $|F_x|=|F_y|$ the rectangle is diagonal in the lower elbow. A diagonal rectangle of length $\ell$ and width $d\le\ell$ cannot fit when $\ell+2d>2\sqrt2$. Normalize by translating its outer extrema to $x_{\max}=1,y_{\min}=0$. For positive slope, the point halfway along the long side on the high transverse edge has $y=(\ell+2d)/(2\sqrt2)$ and $x=1-y$. For negative slope the midpoint of the rear short edge has $y=(2\ell+d)/(2\sqrt2)$ and again $x=1-y$. Both points violate the reentrant inequalities in their respective cases. Here the rectangle's width is at most $h\le1$ and length at least $A>1$. This contradiction proves that the entrance has high $|F_z|$. Reversing the corridor proves that the exit has high $|F_x|$.

On $A_z$ use a positive label for high $|F_z|$ and a negative label for low $|F_z|$. On $A_x$ use a negative label for high $|F_x|$ and a positive label for low $|F_x|$. The two-slab argument gives agreement on $A_z\cap A_x$. On the closure of the simultaneous-wing times use the sign of $|F_z|-|F_x|$. This is nonzero by the chord argument. At overlaps with either slab a low horizontal projection forces the other above $7/10$, and a high projection also determines the sign. These three closed sets cover the time interval. Their continuous labels paste to a constant, contradicting the different labels at the two ends. This proves the bounds for the extrusion family.

## The stronger bound close to unit thickness

Suppose $197/200\le h\le1$, $3877/1000\le M\le4$ and $|B|\ge7/4$. For $w\le11/25$, the chord from the longitudinal extremes has $D\ge L\ge175/44$. The same perpendicular bisector argument confines its possible centers to radius $w$. The diagonal reaches exceed $684/1000$, the projected normal lengths are below $73/100$, and $(175/88)(684/1000)-(11/25)(73/100)>1$. Thus $w>11/25$. The chord disk is available throughout this length range. [Compulsory diagonal at shorter lengths](../upper/AXIAL_CHORD.md#the-compulsory-diagonal-down-to-clear-length-165)

With these width and thickness bounds, $w\sqrt{1-b^2}+hb$ still exceeds one at $b=7/10,49/50$. Both low projections now imply $A\le1+(1-h)(a+b)/J\le23/20<7/4$. The projected rectangle argument uses $A\ge7/4$. For $b\le1/3$ the length plus twice the width is at least $A+2(197/200-1/3)$. For $1/3\le b<7/10$ the bound on $U$ from the $z$ slab is below $18/25$, using $h\ge197/200$. The length plus twice the width is then at least $(25/18)A+2(197/200-7/10)$. Both sums exceed $2\sqrt2$.

On the closed simultaneous-wing set, $c(M-hc)\le1/(2h)\le100/197$ gives $c<137/1000$. At $a=b$ we again obtain $a>7/10$. The sharper $c(M-hc)\le4347/10000$ at this equality gives $c<3/25$. These bounds give $2R\le430/1000+(62/1000)c<438/1000$, $\tau\ge(939/500)c$, and $D\ge3757/1000$. At the chord diagonal we have $1363/2000\le P=Q\le71/100$ and projected normal lengths at most $733/1000$. The same combined displacement comparison, now with $2P/D\le19/50$, bounds the loss in either wall test by

$$
(2R-\tau)\left(\frac{733}{1000}+\frac{19}{50}\tau\right)
\le\frac{733}{1000}\left(\frac{430}{1000}+\frac{62c}{1000}\right)
-\frac{566}{1000}\frac{939c}{500}.
$$

Subtracting this loss from $(1363/2000)(3877/2000-c/2)$ leaves strictly more than one for $c\ge0$. Hence balanced horizontal projections are excluded at every pose in this closed set. The bound $c<137/1000$ still forces a horizontal component above $7/10$ when the other is low. The first and last slab arguments and the same closed-set label contradiction complete the stronger bound. [Lean arithmetic](UnitExtrusion.lean)

## Separation from unit extrusions in Hausdorff distance

Every compact connected body of volume at least $236/125$ passing $K_4$ has Hausdorff distance greater than $1/200$ from every unit-thickness extrusion of a compact connected planar set.

Suppose the distance to $S+[-1/2,1/2]f$ is $\epsilon\le1/200$. Enlarge the planar profile to its closed planar $\epsilon$-neighborhood and thicken the extrusion to $1+2\epsilon$, keeping its midpoint plane. The new compact connected prism contains the passing body. Each point of it is within $\sqrt2\,\epsilon$ of the unit extrusion and hence within $\delta=(1+\sqrt2)\epsilon<1/80$ of the passing body. It follows the whole original path in the closed $\delta$-neighborhood of the corridor.

Scale by $s=1/(1+2\delta)$ and shift by $s(\delta,\delta,\delta)$. The enlarged corridor fits the resulting standard corridor of clear length $M'=(4-2\delta)/(1+2\delta)>159/41>3877/1000$. At entry and exit the transverse slab bounds hold, so continuous axial end slides give the required endpoint placements. The scaled prism's thickness is at least $(1+2\epsilon)/(1+5\epsilon)\ge202/205>197/200$ and at most one. Its volume is at least $s^3(236/125)>(40/41)^3(236/125)>7/4$. This contradicts the stronger extrusion bound. [Corridor neighborhood inclusion](../upper/CENTRAL.md#a-quantitative-asymmetry-consequence) · [Lean arithmetic](UnitExtrusion.lean)

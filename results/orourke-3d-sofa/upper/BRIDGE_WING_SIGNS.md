# Signed bridge tilt from opposite-wing points

At a simultaneous-wing pose with a polar bisector, the direction of horizontal tilt is constrained by the positions of the two wings. For $K_4$ and inclination $k\le15/17$, both wings require $d_x+d_z>0$. This removes a full half-circle of signed tilt directions in that inclination range. The result uses the existence of a point in each strict wing. It applies to bodies with arbitrary wing volumes.

## The opposite-wing displacement polygon

In the material entrance frame write the bridge height as $y=ks+Y\cdot w+b_y$, where $k>0$, $w\in Q=[-1/2,1/2]^2$ and the transported longitudinal unit vector has horizontal component $d$. At a polar bisector, the horizontal part after eliminating $s$ is

$$
(x,z)=\frac d k y+A w+B_\perp,\qquad A=S^{-1}O,\qquad S=I-\frac{dd^{\mathsf T}}{1+k},
$$

where $O$ maps the material square to a horizontal square with its vertices on the coordinate axes. Thus $O[-1,1]^2=\{(x,z):|x|+|z|\le\sqrt2\}$. In particular $Sd=kd$. [Polar frame formula](BRIDGE_ABSOLUTE.md#the-two-poses-in-the-same-material-coordinates)

Let $P$ and $Q'$ be material points in the strict lower and upper wings, respectively. Their world height difference is at least $M$, the clear length. Their horizontal differences are both strictly positive, since $P_x<0\le Q'_x$ and $P_z\le1<Q'_z$. Rescale the pair displacement by $M/(Q'_y-P_y)$. The resulting transverse difference $\delta$ still lies in $[-1,1]^2$ and satisfies

$$
M d/k+A\delta\in(0,\infty)^2. \tag{1}
$$

For any observed whole-body unit slab with material normal $(p_i,n_i)$, the rescaled displacement also satisfies

$$
\left|M p_i/k+(n_i-p_iY/k)\cdot\delta\right|\le1. \tag{2}
$$

Indeed the longitudinal displacement after rescaling is $M/k-(Y/k)\cdot\delta$. Both statements follow from the same actual pair and eliminate all translations. Conversely, these conditions suffice for two abstract points to fit the two wings and the given slabs with independent slab translations. Use transverse coordinates $-\delta/2,\delta/2$ and choose their longitudinal coordinates to give heights one and $M+1$. The strictly positive horizontal differences permit a common horizontal translation with upper $x\in[0,1]$ and lower $z\in[0,1]$, while lower $x<0$ and upper $z>1$. The signed widths in (2) allow each slab to be translated to contain both points.

## Exact signed conditions from the two wings alone

For $k\ge1/2$ and $M\ge3$, the following conditions characterize (1). In a mixed quadrant put $a$ equal to the magnitude of the negative component of $d$.

| Horizontal tilt | Condition on a pair of strictly protruding points |
| --- | --- |
| Both components nonnegative | Always possible |
| Both components nonpositive | $M(|d_x|+|d_z|)<\sqrt2$ |
| One negative and one positive | $M a<\sqrt2\big(k+a^2/(1+k)\big)$ |

When the components are nonnegative, use $\delta=0$ for positive components and a sufficiently small perturbation of $A\delta$ for a zero component. For the nonpositive case write $X=M d/k+A\delta$, so $O\delta=SX-Md$. Both column sums of $S$ are positive, because $|d_i(d_x+d_z)|/(1+k)\le\sqrt2(1-k)<1$. For $X$ strictly positive, the sum of the coordinates of $O\delta$ is therefore strictly larger than $M(|d_x|+|d_z|)$. The diamond bounds that sum by $\sqrt2$. If the inequality in the table holds, take a sufficiently small strictly positive $X$, for which $SX-Md$ still lies in the diamond.

In the mixed case suppose $d_x=-a<0<d_z$. The maximum of the first coordinate of $A\delta$ is $\sqrt2(1+a^2/(k(1+k)))$. The reason is that the corresponding diagonal entry of $S^{-1}=I+dd^{\mathsf T}/(k(1+k))$ is at least one, and the absolute off-diagonal entry is at most $(1-k)/(2k)\le1/2$. Apply the support function of the diamond to its row. Positivity of $X_x$ requires the stated inequality. The choice $O\delta=\sqrt2(1,0)$ attains the maximum and has

$$
X_z=\frac{d_z}{k}\left(M+\frac{\sqrt2 d_x}{1+k}\right)>0.
$$

This proves the mixed condition. The other mixed quadrant follows by exchanging $x,z$. At $d=0$ the first and second conditions agree.

The lower-inclination consequence is uniform over the direction of the transported entrance square within the polar class. In a mixed quadrant with $d_x+d_z\le0$, the negative magnitude satisfies $a\ge\sqrt{1-k^2}/\sqrt2$. For fixed $k$, $M a-\sqrt2(k+a^2/(1+k))$ increases for $0\le a\le1$. This follows by factoring its difference at two values of $a$, since $M-2\sqrt2/(1+k)>0$. The test at $a=\sqrt{1-k^2}/\sqrt2$ then forces

$$
M\sqrt{1-k^2}<1+k,
\quad\text{or equivalently}\quad k>\frac{M^2-1}{M^2+1}.
$$

If both components are nonpositive and $k\le(M^2-1)/(M^2+1)$, their absolute sum is at least $\sqrt{1-k^2}\ge2M/(M^2+1)$. The second condition in the table fails since $2M^2/(M^2+1)>\sqrt2$. In particular $d_x+d_z>0$ is necessary for $k\le15/17$ in $K_4$. The threshold in the mixed-quadrant comparison is sharp for the two-point problem at equal opposite components.

## Combined wing mass tightens the signed test

At a polar bisector let $a=-d_x-d_z>0$ and put $c_i=1+a d_i/(1+k)$ for $i=x,z$. Assume $c_x,c_z>0$. Write $(X_x,Y,X_z)$ for the actual displacement from any point in the lower wing to a point in the upper wing, without rescaling it. The polar comparison gives $O\delta=S(X_x,X_z)-Yd$. Thus the diamond on $O\delta$ gives
$$
aY+c_x X_x+c_z X_z\le\sqrt2 .
$$
Using the maxima over the two wing closures of $a(1-y)+c_x(-x)$ and $a(y-M-1)+c_z(z-1)$, respectively, yields
$$
Ma+\sqrt{2ac_x m_-}+\sqrt{2ac_z m_+}\le\sqrt2,
$$
where $m_-,m_+$ are the two wing masses. Each square root follows from the area of the corresponding deficit triangle and the unit thickness in the unused horizontal coordinate. The same inequality holds if one wing consists only of a wall support at a one-slab boundary, using its mass zero and its nonnegative deficits. [Deficit triangle argument](BRIDGE_ROLL.md#a-longer-chord-forced-by-wing-mass)

In particular $Ma+\sqrt{2a\min(c_x,c_z)(m_-+m_+)}\le\sqrt2$. For $K_4$ at $V>58/25$, both projected horizontal normals at a polar bisector have transverse ratio greater than $4/5$ because $k\ge43/50$ and the polar direction error has sine at most $7/93$. The [orthogonal core bound](JOINT_TURNS.md#a-volume-cap-inside-any-orthogonal-pair-of-slabs) then gives $m_-+m_+>1/50$. This supplies a mass input for the signed comparison without requiring separate positive mass floors on the two wings.

When both lateral components are nonpositive, the point test first gives $a^2\le1/8$, so $k\ge\sqrt{1-a^2}>93/100$. Then $c_x,c_z\ge1-a^2/(1+k)>187/200$. At $a\ge163/500$ the mass inequality would give a number greater than $\sqrt2$. Indeed $(14143/10000-4(163/500))^2 < 2(163/500)(187/200)/50$ and $14143/10000>\sqrt2$. Therefore **$|d_x|+|d_z|<163/500$ and $k>189/200$** in this branch.

The rational frame $d_x=d_z=-12/73$, $k=71/73$ satisfies the point criterion since $4(24/73)<\sqrt2$. The combined mass inequality excludes it and the closed interval box $d_x,d_z\in[-0.165,-0.164]$, $k\in[0.972,0.973]$. The interval code evaluates the same inequality with both lateral signs and retains the measured values of $c_x,c_z$. [Exact interval checker](poses/check_bridge_displacement.cpp) · [Constants in Lean](JointBands.lean)

## A wing and the opposite clear-height anchor

At an actual simultaneous-wing pose, a point at the upper clear height in the world square is compulsory by connectedness. Use it as the upper point and take a point in the strict lower wing as the lower point. Rescaling their height gap to $M$ now gives $X_x>0$ and $|X_z|\le1$, instead of the two signs of (1). The same comparison uses the upper wing and the lower clear-height anchor after exchanging the horizontal coordinates and reading the end from the opposite side. [Common clear anchors](CLEAR_ANCHORS.md#a-connected-subset-between-the-two-anchor-heights)

In the mixed quadrant $d_x=-a<0<d_z=b$, evaluate $(1,-1)\cdot O\delta$ using $O\delta=SX-Md$. For $k\ge1/2$ the coefficient of $X_x$ is positive and the coefficient of $X_z$ is negative. Explicitly,

$$
(1,-1)\cdot O\delta=
\left(1-\frac{a(a+b)}{1+k}\right)X_x
-\left(1-\frac{b(a+b)}{1+k}\right)X_z+M(a+b).
$$

The diamond bound and the strict inequality $X_x>0$ therefore imply

$$
\left(M+\frac b{1+k}\right)(a+b)<1+\sqrt2. \tag{4}
$$

The reflected comparison applies if the negative component is $d_z$. The bound is sharp for this mixed-sign two-point problem whenever $M b\ge S_{zz}=1-b^2/(1+k)$. In fact $X=(0,1)$ then gives $SX-Md$ with nonnegative first and nonpositive second coordinates, and its $\ell^1$ norm is the left side of (4) minus one. Under strict (4), perturb $X_x$ slightly above zero to remain inside the diamond.

For $3999/1000\le M\le4$ and $k\le22/25$, these conditions give a substantial signed reduction. The previous result excludes two nonpositive components, and in a mixed quadrant $b>a$, since $(M^2-1)/(M^2+1)>22/25$. Put $r_0=\sqrt{141/625}$, so $\sqrt{a^2+b^2}\ge r_0$. If $a\ge3/25$, then

$$
a+b\ge3/25+\sqrt{r_0^2-(3/25)^2}>579/1000.
$$

For each fixed radius the sum increases as the smaller component increases up to the equal-components point. The bound then increases with the radius. Also $b\ge r_0/\sqrt2>1/3$ and $1+k\le47/25$. The left side of (4) is greater than $(3999/1000+25/141)(579/1000)>1+\sqrt2$, a contradiction. Thus a negative horizontal component has magnitude less than $3/25$ in this inclination interval. Its magnitude divided by the total tilt is less than $3/\sqrt{141}<\sin(\pi/12)$. The permitted signed directions are confined to the nonnegative quadrant and its two adjacent arcs of angle less than $\pi/12$ each. In particular this excludes two thirds of the horizontal direction circle. The derivation uses three material points and holds without a wing-volume assumption.

At $V>58/25$ in exact $K_4$, the [absolute interval comparison](BRIDGE_ROLL.md#an-absolute-comparison-using-the-gap-at-the-lower-wall) gives a further reduction at a strict polar bisector. Either positive lateral component is less than $12/25$. In the mixed quadrant with $k\le22/25$, the preceding negative magnitude bound gives $k^2>1-(12/25)^2-(3/25)^2>(869/1000)^2$. Accordingly **both lateral components are nonnegative when $k\le869/1000$**. The two-nonpositive branch is already excluded there by the combined wing-mass bound. [Exact squared comparison in Lean](JointBands.lean)

## The sign domain up to inclination \(9/10\)

At a polar bisector with $43/50\le k\le9/10$, the two wing points and the clear-height anchors imply $d_x+d_z>0$. Every negative component has magnitude less than $19/100$. The following argument uses exact clear length four.

The two-nonpositive case contradicts $4(|d_x|+|d_z|)\ge4\sqrt{19/100}>\sqrt2$. In a mixed quadrant use $a$ for the negative magnitude and $b$ for the positive magnitude. The two-point criterion gives $a<7/20$. For fixed $a$ its right side $\sqrt2(k+a^2/(1+k))$ increases with $k$. At $k=9/10$ the difference between the left and right sides increases with $a$. At $a=7/20$ that difference is positive.

If $a\ge b$, then $a\ge\sqrt{19/200}$ and $a+b\ge a+\sqrt{19/100-a^2}$. The expression decreases on the resulting interval of $a$, so $a+b>7/20+259/1000$. This contradicts (4), even using just the factor four on its left. Therefore $b>a$. If $a\ge19/100$, then $a+b\ge19/100+\sqrt{19/100-(19/100)^2}>19/100+392/1000$. This uses monotonicity of the sum in the smaller of two components at fixed Euclidean norm. Also $b>\!308/1000$, hence $b/(1+k)>77/475$. The product in (4) exceeds $(4+77/475)(19/100+392/1000)>1+\sqrt2$. This proves the stated bound.

After reversal one may take $u=w_x\ge|p|$ and $u>308/1000$, with $-19/100<p=w_z<361/1000$. At the $58/25$ trial the earlier absolute estimate gives $u<12/25$. On the new inclination band $22/25\le k\le9/10$, a material line using both wings has span at least $40/9$. The paired-yaw comparison then bounds its occupied length below $2124/1000$. The clear-height volume cap $2129999/10^6$ also covers this band. These are inputs for the next polar comparison. [Exact margins in Lean](WingAperture.lean) · [Clear-height cap](BRIDGE_LAYERS.md#the-drift-of-the-entrance-tube-across-the-clear-interval)

~~~sh
/tmp/sofa-zero-pitch-wing --low-polar --wing-volume --next-polar-band
~~~

## A joint test using observed slabs

Set $b_i=n_i-p_iY/k$. Given signed weights $\lambda_i$ on the observed slabs and a nonzero covector $c\ge0$ in the horizontal coordinates, (1) and (2) imply

$$
\frac{M}{k}\left(\sum_i\lambda_i p_i-c\cdot d\right)
-\left\|\sum_i\lambda_i b_i-A^{\mathsf T}c\right\|_1 < \sum_i|\lambda_i| . \tag{3}
$$

For the proof add the signed slab bounds and subtract the strictly positive horizontal projection onto $c$. Bound the remaining transverse linear term below on $[-1,1]^2$. With $c=0$ use the non-strict inequality. These tests characterize existence of the two points. If the square intersected with the slab bounds is empty, a Farkas certificate violates the test with $c=0$. Otherwise its horizontal image is compact and convex. If that image misses the open positive orthant, a separating hyperplane has some nonzero $c\ge0$ and the maximum horizontal projection onto $c$ is at most zero. Linear programming duality for this maximum yields signed slab weights violating (3), since the coordinate bounds for $\delta$ contribute exactly the displayed $\ell^1$ norm.

For an exact example take $M=4$, $k=15/17$ and $d=(-960,1672)/4097$. The total horizontal tilt is $8/17$. The first row of $A$ in the fixed polar frame is

$$
A_x=(a_0-b_0,\ a_0+b_0)/\sqrt2,\qquad
a_0=1+d_x^2/(k(1+k)),\quad b_0=d_xd_z/(k(1+k)).
$$

Two observed slabs of zero pitch have transverse normals $(4/5,3/5)$ and $(3/5,4/5)$. The row $A_x$ is their nonnegative combination, with sum of weights $(5\sqrt2/7)a_0$. The two slabs jointly give $A_x\cdot\delta\le(5\sqrt2/7)a_0< -4d_x/k$. This contradicts the strict lower bound on $A_x\cdot\delta$ in (1). With just the first slab, $\delta=(1/2,1)$ works. With just the second slab, $\delta=(1,1/2)$ works. The horizontal displacement is strictly positive in both comparisons. This is an exclusion for common wing positions across two slab observations.

## Use in the bridge verifier

The optional bridge displacement stage checks the signed conditions and selected dual vectors from (3) with one observed diagonal slab. It also checks the clear-height displacement condition with the same observed slab and horizontal directions of both signs. For a given horizontal covector, weights that cancel one residual component at the midpoint of the coefficient enclosure give rational candidates. The outward comparison then tests that fixed weight over the entire box. This gives sufficient exclusions even if the midpoint suggestions omit the strongest weight. The implemented length is the common lower bound $3999/1000$, valid for the larger tested lengths by the scaling of the displacement. [Interval implementation](poses/bridge_displacement.hpp) · [Clear-height displacement test](CLEAR_ANCHORS.md#an-exact-polygon-for-the-common-displacement)

The exact $K_4$ low-inclination layer stage combines these displacement tests and the common placement bounds from both core heights. It tests the branch of equal signed material sectors at the two marked diagonals, with full-body compatible slab pitch at most $9/100$ and transverse ratio at most $7/20$. It considers polar inclinations in $[0.86,0.90]$. This stage has clear-volume cap $2129999/10^6$. To bound the remaining volume, integrate the portions of the absolute mask below height one or above height five, including their material in the square tube. Every point of a lower end band must use the left marked window, since the opposite wing supplies a point separated by at least four in height. Every point of the upper band uses the right window by the reflected argument. The single-window and reversed-assignment bounds used for the two wings also apply to these end points. The program merges each end's outer intervals on every transverse cell and adds the resulting end cap to the clear cap. The exact replay commands for this in-progress cover are given below. [Complete end bands](BRIDGE_LAYERS.md#the-drift-of-the-entrance-tube-across-the-clear-interval) · [Ordered end points](BRIDGE_ABSOLUTE.md#a-compulsory-material-point-in-the-overlap-of-the-diagonal-windows)

```sh
python3 results/orourke-3d-sofa/upper/poses/clear_anchor_certificate.py
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/check_bridge_displacement.cpp -o /tmp/sofa-check-bridge-displacement
/tmp/sofa-check-bridge-displacement
lake env lean results/orourke-3d-sofa/upper/JointEnds.lean
python3 -u results/orourke-3d-sofa/upper/poses/crossed_230.py --low-layers
python3 -u results/orourke-3d-sofa/upper/poses/crossed_230.py --low-layers --alternate
```

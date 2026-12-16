# Longitudinal span forced by simultaneous protrusions

In a bridge pose, write $A$ for the part of the body with $x<0$ and $C$ for the part with $z>1$. Their world $y$ coordinates obey $y_A\le1$ and $y_C\ge M+1$. Let $L$ be the material longitudinal span in any unit-square tube containing the body. This may be the entrance or exit tube carried with the body. For $M>\sqrt2$, at any pose with both wings nonempty,
$$
\min(|A|,|C|)\le \tfrac12\max\{L-M,\ M/[6(M^2-2)]\}.
$$
For $K_4$ the second entry of the maximum is $1/21$. The mass bound for the [two-elbow obstruction](TWO_ELBOWS.md) consequently forces $L>4.2143$ in **both** terminal tube frames whenever the total volume exceeds $2.65$.

### Inclination at a bridge

By connectedness, every level $1<y<M+1$ contains a point of the body. Such points have $x,z\in[0,1]$. By compactness, points with these same transverse bounds occur at $y=1$ and $y=M+1$. Their horizontal displacement $r$ is at most $\sqrt2$, and the component of their chord perpendicular to the material tube axis has length at most $\sqrt2$. Write $p$ for the absolute $y$ component of the axis and $k=\sqrt{1-p^2}$. As in the [first-crossing argument](README.md), $M^2+r^2-2\le(Mp+rk)^2$, so $Mk\le\sqrt2(1+p)$. Thus $p\ge(M^2-2)/(M^2+2)$; in particular $p\ge7/9$ at $M=4$.

### Volumes in the ends of a square prism

Enclose the material in its rectangular prism of longitudinal length $L$ and transverse unit square. Orient the longitudinal coordinate so the $y$ component is $p>0$. The world planes bounding the two wing half-spaces are $M$ apart. At least one of the two caps cut out of this prism is no larger than the cap obtained at offset $M/2$ from its center: the prism is centrally symmetric and the two signed offsets have sum $M$.

For a uniformly distributed transverse coordinate in the centered square, its contribution $X$ to world height has mean zero and variance $(1-p^2)/12$. Put $a=(pL-M)/2$. The central-offset cap has volume at most $F(L)=\mathbb E[(X+a)_+]/p$, by integrating the available longitudinal length. The positive part may overestimate that length if a whole fiber is included. By Cauchy–Schwarz,
$$
F(L)\le \frac{\sqrt{a^2+(1-p^2)/12}+a}{2p}.
$$
When $L\ge M+(1+p)/(12Mp)$ this last quantity is at most $(L-M)/2$. Indeed $p(L-M)-a=[p(L-M)+M(1-p)]/2$ is nonnegative, and
$$
[p(L-M)-a]^2-a^2=pM(1-p)(L-M)\ge(1-p^2)/12.
$$
For smaller $L$, increase the length to the threshold and use monotonicity of $F$. Since $(1+p)/(12Mp)\le M/[6(M^2-2)]$, this proves the claim, including $p=1$. At $M=4$, a wing mass $m>1/42$ yields $L\ge4+2m$. The same span lower bound applies to the axial extent of $A\cup C$, because the cap integration only has to enclose those two sets; the inclination estimate uses the connected original body.

The sharp [square absolute-moment inequality](TWO_ELBOWS.md#a-sharp-square-absolute-moment-inequality-for-all-angular-offsets) gives the same argument with $(1-p^2)/16$ in place of $(1-p^2)/12$. Indeed $2\mathbb E[(X+a)_+]=a+\mathbb E|X+a|$, and the two squared coefficients of the transverse height sum to $1-p^2$. The threshold for $L-M$ is then $(1+p)/(16Mp)\le M/[8(M^2-2)]$. In $K_4$ each simultaneous wing having mass at least $m>1/56$ therefore suffices for $L\ge4+2m$.

## A region whose material sections cannot switch windows

Consider a passage of volume greater than $\sqrt3$ through $K_4$. Set $\alpha_i=\arctan(3/4)$ and $\alpha_j=\arctan(4/3)$. Both are compulsory before or at the first height-five crossing. For the later angle, $\sqrt3\cos\alpha_j>1$ and $4\cos\alpha_j-\sin\alpha_j=8/5>\sqrt2$, so the [first-height argument](SLAB_REFINEMENT.md#compulsory-yaw-angles-from-a-square-width) uses the full square. Choose the first hit of $\alpha_j$ and the last hit of $\alpha_i$ before it. Suppose the absolute pitch $|w_z|$ is at most $1/6$ on this time interval. A simultaneous protrusion at any time in the passage then forces a region of area greater than $1/25$ in the entrance material square whose longitudinal sections all have length less than $51/20$.

In fact any material chord of Euclidean length at least four suffices. Write its endpoints as $(s_-,v_-),(s_+,v_+)$ with $s_-<s_+$ and let $t=|v_+-v_-|\le\sqrt2$ and $v_0=(v_-+v_+)/2$. Then $s_+-s_-\ge\sqrt{16-t^2}$. At a pose in the chosen interval, let $L,R$ be the outer endpoints of the longitudinal windows and $J=(L+R)/2$. The constraints $L(v_-)\le s_-$ and $R(v_+)\ge s_+$ imply
$$
(R-L)(v_0)\ge s_+-s_- -\nabla J\cdot(v_+-v_-).
$$
With $\kappa=\sqrt{1-w_z^2}\ge\sqrt{35}/6$, the gradient of $J$ has orthogonal coefficients $(\tan\alpha-\cot\alpha)/(2\kappa)$ and $w_z/\kappa$. Since $|\tan\alpha-\cot\alpha|\le7/12$, its norm is at most $\sqrt{65}/(4\sqrt{35})<7/20$. The norm of $\nabla(R-L)$ is at most $25/(2\sqrt{35})<17/8$. The sum of window lengths is at most $(35/12)/\kappa\le\sqrt{35}/2<3$. This follows by convexity of $\csc\alpha+\sec\alpha$ across the interval. Thus the windows stay disjoint through the entire time interval whenever
$$
\sqrt{16-t^2}-\frac7{20}t-\frac{17}{8}|v-v_0|>3.
$$

If $t\le1$, this holds on the disk of radius $6/25$ about $v_0$. At least one quarter of that disk lies in the square. If $1<t\le6/5$, use radius $9/50$. One transverse coordinate difference exceeds $1/\sqrt2$, which puts $v_0$ more than $1/(2\sqrt2)$ from both corresponding edges. At least half of this disk lies in the square. If $6/5<t\le\sqrt2$, both absolute transverse coordinate differences are at least $\sqrt{11}/5$, and the entire disk of radius $29/250$ lies in the square. In the three cases the left side of the displayed inequality is bounded below by $\sqrt{15}-.86$, $\sqrt{364}/5-.8025$, and $\sqrt{14}-7\sqrt2/20-.2465$, respectively. All exceed three, by squaring positive rational bounds for the roots. With $\pi>3$, each retained disk portion has area greater than $1/25$.

On this region apply the [continuous separation argument](JOINT_TURNS.md#following-the-two-windows-between-yaws). Each material point is in the right window at the first pose or the left window at the last pose. Both of those windows have length at most $15/(2\sqrt{35})$, so every section in the region has length at most $15/\sqrt{35}<51/20$. Opposite exterior points have height difference at least four and positive transverse separation, supplying the asserted chord. The result locates the restriction relative to the marked chord rather than imposing a uniform reduction on the rest of the square.

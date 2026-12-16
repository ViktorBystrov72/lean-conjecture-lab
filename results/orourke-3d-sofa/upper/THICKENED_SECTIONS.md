# Thicker chord exclusions between horizontal sections

Let a compact connected body pass continuously through $K_4$, and consider a pose with material in both exterior wings. Suppose the intersection of the carried entrance tube with the middle square tube has horizontal section areas at most $C$. The volume between the two wing heights is at most $(669/250)C$. At a polar bisector with volume greater than $23/10$, the clear part has volume below $1109/500$ and the full height span is greater than $407/100$. Every compulsory marked diagonal has outer span intercept $D_0>31/10$ in this case, for all signed marked directions and all translations.

The nonlinear station certificate strengthens the coefficient to $66/25$ and the marked intercept to $79/25$ at exact clear length four. [Nonlinear height densities](HEIGHT_DENSITIES.md)

## A forbidden ball contained in the section estimate

Let $W$ be the intersection of the two tubes, and write $W_y$ for its horizontal section and $B_y$ for the part of the body in $W_y$. On the clear interval $[1,5]$ each $B_y$ is nonempty. Connectedness supplies the interior heights, and approaching the endpoints from inside the clear interval gives the two closed endpoint sections. Write $A(y)=|B_y|_2$ and $c(y)=|W_y|_2$. The argument below works with any convex $W$ in the same square tube and the same bounds on the areas. [Section setup](BRIDGE_LAYERS.md#three-sections-and-a-translated-family)

Take heights $y_i<y_k$ a distance $s$ apart and weights $a,b>0$ with $a+b=1$. Put $y_j=a y_i+b y_k$. If $\delta\ge0$ satisfies
$$
(1+\delta)^2(a^{-2}+b^{-2})<s^2-1, \tag{1}
$$
then the closed ball of radius $\delta$ about $a p+b q$ is disjoint from the body for every $p\in B_{y_i},q\in B_{y_k}$. Indeed the chord length $D\ge s$ permits positive projected reaches $X,Y$ with $X^2+Y^2=D^2-1$, $aX>1+\delta$ and $bY>1+\delta$. Choose the yaw from these reaches, using the complementary yaw at the other turn if needed. The compulsory chord yaw gives actual reaches at least $X,Y$. At that pose the outer walls give $q_x\le1$ and $p_y\ge0$, so the average has $x<-\delta$ and $y>1+\delta$ in the local elbow frame. Adding a vector of norm at most $\delta$ preserves both strict wedge inequalities. Rigid motion preserves the ball. Condition (1) implies $s>3$ and $X,Y>1$, as required by the continuous yaw argument. [Compulsory yaw for a marked chord](AXIAL_CHORD.md#excluded-disks-in-the-planes-of-the-chord)

Put $Z=a B_{y_i}+b B_{y_k}\subset W_{y_j}$. For $0\le e\le1$ and $e\sqrt2\le\delta$, the set $(1-e)Z+eW_{y_j}$ lies in $W_{y_j}$ by convexity. Each point in this set is within $e\sqrt2$ of its originating point of $Z$, because $W_{y_j}$ lies in the unit square. It is therefore disjoint from $B_{y_j}$. This uses the full allowed cross-section in the interpolation and requires no clearance from its boundary. Brunn–Minkowski first on $Z$ and then on the enlarged set gives
$$
A(y_j)+\left((1-e)\bigl(a\sqrt{A(y_i)}+b\sqrt{A(y_k)}\bigr)+e\sqrt{c(y_j)}\right)^2\le c(y_j).
$$

## Two weighted section inequalities

For $C>0$ normalize the areas by $C$. Write $f=a\sqrt{A(y_i)/C}+b\sqrt{A(y_k)/C}$ and $d=\sqrt{c(y_j)/C}$. Since $Z\subset W_{y_j}$, another use of Brunn–Minkowski gives $f\le d\le1$. The identity
$$
\begin{aligned}
&1-((1-e)f+e)^2-(1-e)(1-d^2)\
&\qquad{}-\bigl(d^2-((1-e)f+ed)^2\bigr)
= e(1-e)(1-d)(1+d-2f)\ge0
\end{aligned}
$$
keeps the actual target cap $c(y_j)$ when replacing its square root inside the exclusion term. Set $u=(1-e)a$, $v=(1-e)b$. For $x,z\in[0,1]$ we have $\sqrt x\ge x$ and $\sqrt{xz}\ge\max(0,x+z-1)$, since a positive $x+z-1$ is at most each factor. Expanding the preceding squared term gives, for $h\in\{0,1\}$,
$$
A(y_j)+(u^2+2eu+2huv)A(y_i)+(v^2+2ev+2huv)A(y_k)
\le (1-e)c(y_j)+(e(1-e)+2huv)C . \tag{2}
$$
The case $C=0$ has zero section areas. With $e=0$ equation (2) gives the earlier three-section bounds. Positive $e$ improves their coefficients while retaining the nonuniform target area.

## Exact multipliers and integration

Use $N=96$ or $N=88$ stations, separated by $h_0'>4/N$ and with a common residue $r\in[0,4-(N-1)h_0']$. Relative height at station $i$ is $r+i h_0'$. An entry $(i,j,k,h,E,W)$ in the checker uses $a=(k-j)/(k-i)$, $b=(j-i)/(k-i)$, $e=E/10000$ and multiplier $W/100000$. It contributes equation (2) and its reflection under $i\mapsto N-1-i$. The program tests (1) using distance $4(k-i)/N$ and using $\delta=(1414213563/10^9)e$, with a weak comparison at this base distance. Since $h_0'>4/N$, the comparison at the actual distance is strict, including when $e=0$ and the base distance is three.

Collect coefficients of the paired station areas $b_i=A_i+A_{N-1-i}$. Where a coefficient is below one, add its deficit times the direct bound $b_i\le c_i+c_{N-1-i}$. Coefficients above one can be discarded on the left because $b_i\ge0$. This proves an inequality of the form
$$
\sum_{i=0}^{N-1} A_i\le \sum_{i=0}^{N/2-1} w_i(c_i+c_{N-1-i})+qC
$$
with explicitly checked nonnegative $w_i,q$. The rational verifier calculates both the weights and the uniform coefficient $S=2\sum_i w_i+q$. For exact $K_4$, integrate over all residues and take $h_0'\downarrow4/N$. The parts left between residue intervals have total height tending to zero and area at most $C$. This gives the volume cap $4SC/N$. The nonuniform $c_i$ version can be integrated on its own paired height intervals since all section caps are bounded and moving the integration endpoints is continuous.

The two exact checks give $4S/N\le267593195/10^8$ and $4S/N\le267727177/10^8$, respectively. In particular the first is below $669/250$ and the second is below $1071/400$. The same integration at clear length $M\in[3999/1000,4]$ uses residues from zero to $M-(N-1)h_0'$ and direct area bounds on the remaining intervals. With any upper cap $\xi\ge4S/N$, the clear-volume bound becomes $[\xi+N(1-\xi/4)(4-M)]C$. The multipliers were selected by a linear program and are checked using only exact rational inequalities. The level spacing is part of the proof, and the residue integration covers the complete clear range in the limit.

## Paired translations at opposite heights

At a polar bisector use the sharp horizontal area cap $C(k)=1-(1+k-\sqrt2)^2/(2k)$. It decreases on $[43/50,1]$ and $C(k)\ge C(1)>4/5$. Let $y_0=1+M/2$, $d_h$ be the horizontal component of the carried longitudinal axis, and $b_0$ its horizontal translation at height $y_0$ relative to the center of the middle square. In centered horizontal coordinates the entrance slices at $y_0\pm t$ are translates of the same centered parallelogram by $b_0\pm t d_h/k$. Reflect the lower slice and its centered middle square through the origin. The average of that reflected intersection with the upper intersection is contained in the intersection obtained at displacement $t d_h/k$. Brunn–Minkowski gives
$$
\sqrt{c(y_0+t)}+\sqrt{c(y_0-t)}\le 2\sqrt{c_{\rm axis}(t)},
$$
where $c_{\rm axis}(t)$ is the section area for $b_0=0$ at offset $t$. The same translation is used in both original sections. [Sharp horizontal area](BRIDGE_LAYERS.md#exact-horizontal-area-at-a-polar-bisector)

The [quadrant loss proof](BRIDGE_LAYERS.md#a-uniform-drift-bound-by-hand), before integration, gives
$$
c_{\rm axis}(t)\le C(k)-D(t),\qquad
D(t)=\Lambda(t\sqrt{2(1-k^2)}),
$$
where $\Lambda(s)=s^2-\tfrac12[(s-3/20)_+^2+(s-19/100)_+^2+(s-9/25)_+^2]$ up to $s=7/10$, and $\Lambda$ is constant thereafter. The two row offsets have magnitudes $t|d_x+d_z|$ and $t|d_x-d_z|$. Their squares sum to $2t^2(1-k^2)$, and the ratio $\Lambda(s)/s^2$ decreases for $s>0$, so the two pointwise losses sum to at least $D(t)$. In particular $0\le D(t)\le1509/10000$.

For $x,z\in[0,1]$ with $x+z\le2r$, $1/2\le r\le1$, the sum of their squares is at most $1+(2r-1)^2$. For $x+z\le1$ use $(x+z)^2\le1$. For $x+z>1$ use $(1-x)(1-z)\ge0$, which gives $x^2+z^2\le1+(x+z-1)^2$. Apply this with $x,z$ the original square roots divided by $\sqrt{C(k)}$, and $r=\sqrt{1-D(t)/C(k)}$. The bounds on $D(t),C(k)$ give $r>189/211$. Since
$$
2-\frac{189}{100}(1-r^2)-\bigl[1+(2r-1)^2\bigr]
=(1-r)\left(\frac{211}{100}r-\frac{189}{100}\right),
$$
we can use the paired estimate
$$
c(y_0+t)+c(y_0-t)\le 2C(k)-\frac{189}{100}D(t).
$$
It applies with any of the nonnegative paired weights $w_i$ in the preceding certificate.

At $M=4$ the distance interval for pair $i$ is $[2-4(i+1)/N,2-4i/N]$. For $M=4-\varepsilon$ trim $\varepsilon/2$ off each end of this interval. Integrate $D(t)$ on all these intervals with their weights and subtract $189/100$ times the result from the uniform clear-volume bound. The integral uses a piecewise cubic primitive of $\Lambda$ and its constant continuation. On an inclination box the upper value of $C(k)$ uses its left endpoint and the lower slope in $D(t)$ uses its right endpoint. On a length interval the larger shortening increases the uniform term and reduces the integrated loss. All these operations use outward rational bounds.

| Clear length | Clear-volume cap, 96 stations | Clear-volume cap, 88 stations |
| --- | ---: | ---: |
| $4$ | $22174208/10^7$ | $22179679/10^7$ |
| $[3999/1000,4]$ | $22443666/10^7$ | $22448329/10^7$ |

At volume greater than $23/10$, the [closed bridge inclination bound](FIRST_CROSSING.md#the-first-crossing-sine-at-volume-2310) gives $k>43/50$ for every simultaneous-wing pose in these corridors. At exact length four, the polar estimate leaves more than $82/1000$ outside $[1,5]$. The transported entrance tube has horizontal area $1/k$, so the end volume is at most $(S_y-4)/k$, where $S_y$ is the full height span. Thus $S_y>407/100$, and $k\ge99/100$ improves this to $S_y>102/25$. For the shorter family the same argument gives $S_y>M+47/1000$.

## An intercept exclusion at all polar inclinations

For exact length four the end-volume demand bounds the absolute intercept of every marked diagonal. In the material coordinate with the diagonal midpoint row as reference, write the outer span as $D_0+2g\cdot w$, its center slope as $m$, and the world height as $ks+Y\cdot w+b_y$. Use $W=m+Y/k$. The [two-end budget](BRIDGE_LAYERS.md#span-required-by-the-end-volumes-at-larger-tilts) gives headroom sum $H=D_0-4/k+\sum_i\max(|g_i|,|W_i|)$ and end coefficient rows $g\pm W$. Convexity of their positive-part moments bounds the combined end volume by the larger single-row moment at headroom $H$. Both strict wings imply both actual headrooms are nonnegative. The estimate includes all material in the end bands, including the part inside the square tube.

The [pitch bound at $23/10$](JOINT_TURNS.md#the-first-pitch-bound-at-trial-2310) gives $1\le|g|\le1000/987$ and $|m|\le(15976/100000)/(987/1000)$. After a signed permutation put $A=|g_1|\ge B=|g_2|$. Then $B\le717/1000$. On an inclination interval $[k_-,k_+]$ we have $|W|\le |m|+\sqrt{1-k_-^2}/k_-$. If $D_0\le31/10$ then
$$
H\le31/10-4/k_++\max(A,|W_1|)+\max(B,|W_2|).
$$
The magnitudes of the two coefficients of either end row are at least $(A-|W_1|)_+$ and $(B-|W_2|)_+$, respectively. On a pair of closed intervals for $B,|W_1|$, use $A$ between the outward bounds from $A^2+B^2\in[1,(1000/987)^2]$ and $A\ge B$. The bound on $|W|$ gives the remaining upper bound for $|W_2|$. The positive-part integral on the unit square increases with headroom and decreases with each magnitude, so these comparisons enclose each complete box.

The checker adds the clear-volume bound for the same inclination interval to the end cap. An interval is accepted when its entire two-dimensional angle cover falls below the trial. Otherwise the inclination interval is halved and both parts are tested. The 96-station calculation uses 16 inclination intervals and 14,722 angle boxes, with cap $22999997/10^7$. The 88-station calculation uses 18 inclination intervals and 17,123 angle boxes, with cap $22999998/10^7$. Both cover $[43/50,1]$. Thus $D_0>31/10$ at every observed marked diagonal under the claimed exact-$K_4$ hypotheses.

## A continuous roll interval around the bisector

At a simultaneous-wing pose write $\alpha$ for the signed angle from the nearest polar bisector, reduced to $[-\pi/4,\pi/4]$. Keep the same inclination $k$, horizontal tilt vector, and horizontal translation at the center height. Compare the actual horizontal entrance slice to that for a polar bisector with these parameters. Each slice is the image of a centered square under the same horizontal linear map $S^{-1}$ with determinant $1/k$, followed by the same translation. The input squares differ by a rotation of $\alpha$.

For two centered unit squares at this relative angle the area of the part of one outside the other is
$$
f(\alpha)=\frac{\cos|\alpha|+\sin|\alpha|-1}{\cos|\alpha|+\sin|\alpha|+1}\le \frac{\tan|\alpha|}{2}.
$$
For $\alpha=0$ this is zero. Otherwise, put $c=\cos|\alpha|$, $s=\sin|\alpha|$ and $l=(c+s-1)/2$. The four strip violations at the square vertices cut triangles of side lengths $l/c,l/s$ along their incident edges. Each side is at most $1/2$ since $c,s\le1$, so the triangles have disjoint interiors. Their total area is $(c+s-1)^2/(2cs)$, which equals the displayed fraction by $c^2+s^2=1$. The inequality uses $c+s\ge1$ and $s\le\tan|\alpha|$.

Intersecting the two entrance slices with the same middle square bounds each actual area by its bisector comparison area plus $f(\alpha)/k$. The paired area inequality for the bisector comparison still applies if one slice is empty, since then the sum is at most $C(k)$ and $C(k)>(189/100)(1509/10000)$. In equation (2) use the uniform cap $C(k)+f(\alpha)/k$. The same weights add at most $(669/250)f(\alpha)/k$ to the bisector clear-volume estimate. Thus throughout $k\ge43/50$ and $|\tan\alpha|\le1/50$, at exact length four,
$$
V_{\rm clear}\le \frac{1109}{500}+\frac{669}{250}\frac{f(\alpha)}{k}<\frac94.
$$
The end demand then gives $S_y>4+43/1000$ throughout this angular interval. Indeed $S_y-4\ge k(V-V_{\rm clear})$ exceeds $(43/50)(23/10-1109/500)-(669/250)/100>43/1000$.

Suppose further that all compatible full-body slab directions have transverse ratio at most $87/100$ and that the two marked directions belong to the same material-axis sector. A continuous passage with volume greater than $23/10$ must then execute a single roll interval between $\pi/4-\arctan(1/50)$ and $\pi/4+\arctan(1/50)$, modulo the quarter-turn symmetries and up to reversing the angular order. Both strict wings and the height-span lower bound hold throughout that interval of motion.

To see this, use the [column angular error](BRIDGE_ROLL.md#using-the-pitch-of-the-particular-containing-slab) when either slab contains the whole body. The compatible pitch is at most $4/25$ and the inclination on the closed bridge set is at least $43/50$. The tangent of the column error is at most $d=(4/25)(511/1000)/(1+43/50-(4/25)^2)$. It obeys $(d+1/50)/(1-d/50)<13/187=\tan(\pi/4-\arctan(87/100))$. Thus on the boundary of the bridge set the containing slab's polar label is strictly outside the given bisector band. The two slab labels agree where both slabs contain the body, since the two polar axes are orthogonal and the same angular margin applies there. The two marked times have different labels. By the [closed-cover argument](BRIDGE_ROLL.md#a-whole-arc-of-bridge-poses-on-the-same-material-sections), some open component of the strict bridge times has endpoints with different labels. A continuous lift of its polar angle crosses a full bisector band. Take the first hit of the far band edge and the last hit of the other edge before it. In between, continuity keeps the angle in the band. The entire closed subinterval is in the strict bridge set and the volume and span estimates apply at every time in it. The ratio assumption is a branch hypothesis for this roll-interval conclusion.

```sh
python3 results/orourke-3d-sofa/upper/poses/thickened_sections.py
python3 results/orourke-3d-sofa/upper/poses/thickened_sections.py --alternate
lake env lean results/orourke-3d-sofa/upper/BridgeLayers.lean
```

[Lean](BridgeLayers.lean) checks the two linear inequalities, the replacement of the target capacity, the paired square-root comparison, and the height and roll margins. The written proof gives their geometric justification and the rational program checks the weighted sums and placement-independent end caps.

# Nonlinear bounds for the clear height interval

For a passing body with both exterior wings present, let $C$ bound the horizontal section areas of the intersection of the entrance and middle tubes. In $K_4$ the body's volume between the two wing heights is at most $(263/100)C$. The first estimate below gives $(66/25)C$ by retaining the square-root products in the chord inequalities. [Larger chord balls](#larger-chord-balls-from-the-continuous-yaw-interval) strengthen that estimate and bound the clear volume below $2.181$ at a polar bisector with $k\ge37/40$. For clear lengths $3999/1000\le M\le4$ the corresponding cap is $2.190$. These cap calculations allow all marked transverse directions and absolute placements.

## Retaining the products of section areas

Use the horizontal sections and the forbidden balls from the [thickened section estimate](THICKENED_SECTIONS.md). The sections between the two wing heights are nonempty, including at the endpoints by compactness. Let $A_i$ be the area of a body section at station $i$ and $c_i$ its containing section area. Assume $C>0$, since the clear volume otherwise vanishes. Set $x_i=A_i/C$ and $r_i=\sqrt{x_i}$. At a chord source pair $i,k$ with target $j$, use the weights $a=(k-j)/(k-i)$, $b=(j-i)/(k-i)$ and the thickness $e$ from the ball test. The normalized inequality before linearization is
$$
x_j+\big((1-e)a r_i+(1-e)b r_k+e\big)^2
\le 1-(1-e)(1-c_j/C). \tag{1}
$$

For $N$ stations use spacing $h>4/N$ and a common residue in $[0,M-(N-1)h]$. In selecting chord pairs require $4(k-i)/N\ge3$. The left sources are in the first quarter of the stations and the right sources are in the last quarter. Each tested target is in the middle half. At a tested triple use the largest multiple of $10^{-4}$ for $e\in[0,1]$ allowed by the weak ball test at spacing $4/N$, with $\sqrt2$ rounded up to $1414214/10^6$. The actual spacing $h$ makes that test strict. The checker verifies the source and target index ranges and $e\le1/4$ for every retained triple. [Forbidden ball test](THICKENED_SECTIONS.md#a-forbidden-ball-contained-in-the-section-estimate)

For each target with available triples, take a convex average of its rows (1). Targets with no row use the direct section cap. All middle stations deduct at least $\tfrac34(1-c_j/C)$ on the right. Write $u=(1-e)a$, $v=(1-e)b$. The rest of the sum is bounded by
$$
F(x)=\frac N2+\sum_{i\,\mathrm{source}} x_i
-\sum_{\text{selected rows}}\lambda\,(u\sqrt{x_i}+v\sqrt{x_k}+e)^2 , \tag{2}
$$
where the weights $\lambda$ are nonnegative and sum to one separately at every target with rows. For fixed weights $F$ is convex in the source areas $x$. The expansion of each square uses affine terms and positive multiples of $\sqrt{x_i}$, $\sqrt{x_k}$ and $\sqrt{x_i x_k}$, which are concave. Convexity gives an upper bound on any box by the maximum over its vertices. The checker splits boxes in the root coordinates $r_i$ on a dyadic grid, so all their vertices and squared endpoints are rational. It tries several choices of rows and weights in each box. Every choice gives a valid inequality (2) over that complete box.

## Maximizing the vertex bound by a cut

For a left source write $r_i=\ell_i+(h_i-\ell_i)L_i$ at a vertex. For a right source write $r_k=h_k-(h_k-\ell_k)R_k$, where $L_i,R_k$ are zero or one. The corresponding negative squared loss in (2) has the form $-(t+xL_i-yR_k)^2$, with $x,y\ge0$. Its expansion on the vertices is
$$
-t^2+(-2tx-x^2+xy)L_i+(2ty-y^2+xy)R_k-xy|L_i-R_k|.
$$
Reversing the right source bits makes every coupling a nonnegative penalty for disagreement. Multiplying by $\lambda$ and collecting all terms leaves a constant plus a signed field at each bit, minus the disagreement penalties. The constant and fields are rounded up and the nonnegative penalties down at integer scale $10^9$.

A positive field $m$ is a reward $m$ minus a penalty $m$ when its bit is zero. A negative field is a penalty when its bit is one. Put the one bits on the source side of a cut. Directed source or sink edges give the field costs, and an edge of capacity equal to the disagreement penalty in each direction gives its cost once when the bits differ. The upper vertex bound is the constant plus all positive fields minus the minimum cut capacity. The program subtracts the value of an exact integer flow. Any feasible flow value is at most every cut capacity, so feasibility of that flow suffices for the upper bound. The 16-station case also has a direct vertex enumeration mode that checks the same rounded expression without flow.

On each source box the certificate either gives a bound below the trial coefficient times $N/4$, or bisects one root interval. The cover starts from the full closed source cube. Both child intervals include the split value. Thus acceptance applies to every allowed root tuple and to every residue of the height grid.

| Stations | First partition, coefficient cap | Independent partition, coefficient cap |
| --- | ---: | ---: |
| 16 | $2669976328/10^9$ | $2669974054/10^9$ |
| 32 | $2639999968/10^9$ | $2639999950/10^9$ |

The first and independent 32-station covers use 130,432 and 125,059 terminal boxes, respectively. The independent 16-station cover uses direct enumeration. The finite calculation checks the normalized upper bound. It uses only integer arithmetic and has no external optimizer dependency.

## Integrating through a common tube placement

At $N=32$ take $\xi=66/25$. Integration of the per-residue sum as $h\downarrow 4/N$ gives $\xi C$ at exact length four. At $M=4-\varepsilon$ the bound is $[\xi+N(1-\xi/4)\varepsilon]C$, retaining the direct cap for the height intervals uncovered by the residues. The deduction of $\tfrac34(C-c_j)$ at each middle station remains valid even though the branch and the selected chord weights may depend on its source areas. The middle stations have paired weights $3/4$ on the whole middle half of the height grid. The outer stations have paired weight zero. This permits the [paired drift integration](THICKENED_SECTIONS.md#paired-translations-at-opposite-heights) at the same lateral translation, using every subinterval of the middle half. For $M<4$ the distance intervals are trimmed by $\varepsilon/2$ on each side.

| Clear length | Inclination range | 32-station cap | Independent inclination partition |
| --- | --- | ---: | ---: |
| $4$ | $[43/50,1]$ | $22154269/10^7$ | $22155262/10^7$ |
| $4$ | $[37/40,1]$ | $21877441/10^7$ | $21878213/10^7$ |
| $[3999/1000,4]$ | $[43/50,1]$ | $22267026/10^7$ | $22269048/10^7$ |
| $[3999/1000,4]$ | $[37/40,1]$ | $21968141/10^7$ | $21968643/10^7$ |

For passing volume greater than $23/10$, both wings at a polar bisector give $k>43/50$ by the closed bridge inclination bound. The upper volume bound for the end bands is $(S_y-M)/k$, where $S_y$ is the full height span. At $K_4$ and $k\ge37/40$ the table forces $S_y>4.10$. If $k\ge99/100$ it forces $S_y>4.11$. At every clear length in $[3999/1000,4]$ it forces $S_y>M+1/10$ for $k\ge99/100$.

The same end-volume demand and the [headroom comparison](THICKENED_SECTIONS.md#an-intercept-exclusion-at-all-polar-inclinations) give $D_0>79/25$ for every marked diagonal at exact length four, and $D_0>157/50$ for all clear lengths in $[3999/1000,4]$. The headroom sum uses $M/k$ in place of $4/k$, and its upper estimate uses the lower length and the upper inclination of the box. The clear and end bounds use the same inclination box. The two exact calculations give total volume at most $22999999/10^7$ in the excluded intercept ranges. The compatible pitch input is the independently proved one at $23/10$. All these consequences concern simultaneous-wing polar poses.

## Sections in different convex masks

The chord comparison can also use a section below the first turn. Let $P_i,P_j,P_k$ be compact convex enclosures of the actual horizontal sections and let $P_*=aP_i+bP_k$. Choose a nonempty compact convex region $Q$ in the target plane, and suppose $e\|w-v\|\le\delta$ for all $w\in Q$ and $v\in P_*$. Here $0\le e\le1$ and $\delta$ satisfies the [forbidden ball test](THICKENED_SECTIONS.md#a-forbidden-ball-contained-in-the-section-estimate). The actual endpoint sections at $i,k$ are nonempty. The set $(1-e)(aB_i+bB_k)+eQ$ is forbidden at the target and lies in $(1-e)P_*+eQ$. Brunn–Minkowski therefore gives
$$
A_j+\bigl((1-e)(a\sqrt{A_i}+b\sqrt{A_k})+e\sqrt{|Q|_2}\bigr)^2
\le \big|P_j\cup\big((1-e)P_*+eQ\big)\big|_2 . \tag{3}
$$
Indeed each point of the forbidden average is within $\delta$ of the corresponding point of $aB_i+bB_k$. The right side counts the union with the actual containing section. A forbidden average outside $P_j$ consumes capacity only through that union. For polygonal masks, use vertex pairs to bound the squared distances in the hypothesis. Both Minkowski sums and the union area can be computed from convex hulls and a polygon intersection.

The source masks can increase the admitted value of $\delta$. If the horizontal bounding intervals of $P_i,P_k$ have gaps $d_x,d_z$ and their heights differ by $s$, every source chord has length at least $D_0=\sqrt{s^2+d_x^2+d_z^2}$. Use $D_0$ in place of $s$ in the forbidden ball test. When $D_0\ge3999/1000$, the [forbidden chord ellipsoid](AXIAL_CHORD.md#a-larger-forbidden-ellipsoid) supplies a second ball. At $D_0$ denote its axial and transverse semiaxes by $A,R$. Put $z=D_0|b-1/2|$ and $J=A^2-R^2>0$. For $z<A$ the following radius stays inside the ellipsoid at the target station:
$$
\delta_{\rm ell}=
\begin{cases}
A-z,& A-z\le z R^2/J,\\
R\sqrt{1-z^2/J},& A-z>z R^2/J.
\end{cases}
$$
To check this, the largest ellipsoid expression on a ball of radius $w$ at station $z$ is the maximum over $-w\le j\le w$ of $(z+j)^2/A^2+(w^2-j^2)/R^2$. Completing the square gives $w^2/R^2+z^2/J-J(j-zR^2/J)^2/(A^2R^2)$. In the first case the maximum is at $j=w$ for $w=A-z$. In the second case the stated square root makes the completed-square bound at most one. Both semiaxes divided by chord length increase with chord length, so a ball certified at $D_0$ remains certified at every greater chord length, at the same fraction $b$. At gap four and fraction $2/5$ even the unpadded ellipsoid gives radius at least $17/50$. The wall-ball and ellipsoid radii can be used independently, taking the larger certified one in (3).

Equation (3) permits a station to be both a source and a target. For any nonnegative row weights with sum at most one at each target, let $w_j$ be that sum. Write $U_r$ for the union area and $F_r$ for the squared term in row $r$. Summing the weighted inequalities and adding the unused station terms gives
$$
\sum_j A_j\le \sum_j(1-w_j)A_j+\sum_r\lambda_r U_r-\sum_r\lambda_r F_r .
$$
For fixed weights this is again convex in the station areas. The same vertex calculation applies. In a height interval of length at most five, use rows whose source heights differ by more than $5/2$. Left sources then lie below the interval midpoint and right sources above it, making the interaction graph bipartite. The direct station terms affect only the signed fields in the cut. This gives a method for an absolute mask at a first-crossing pose that includes the surviving exterior wing and the clear tube in the same height comparisons.

### Chords between separated parts of two sections

At a two-wing pose use two clear heights $y_i<y_k$, with gap $d$, and a strip width $0<w<1/2$. If $d^2+(1-2w)^2>9$, the left strip $x\le w$ at $y_i$ and the right strip $x\ge1-w$ at $y_k$ supply chords longer than three. Suppose the two actual section areas $A_i,A_k$ both exceed $1-w$. Their material in the two respective strips has areas at least $A_i-(1-w)$ and $A_k-(1-w)$, since the complement of either strip in the unit square has area $1-w$. The two source subsets are nonempty. The midpoint of each such chord is forbidden, and its horizontal section stays in the common convex mask. Thus at $j=(y_i+y_k)/2$,
$$
A_j+\frac14\left(\sqrt{A_i-(1-w)}+\sqrt{A_k-(1-w)}\right)^2\le c(y_j).
$$
For example, at gap $299/100$ use $w=3/8$. If both source areas are at least $4/5$, the omitted midpoint area is at least $7/40$, even though the height gap is below three. The same argument applies with the strips interchanged. The exact gap comparison is $(299/100)^2+(1/4)^2>9$.

On a source-area box wholly above $1-w$ in both coordinates, the squared term is concave in the source areas. Consequently a nonnegative mixture of these rows still admits the vertex upper test. Its cross terms stay bipartite for sources more than half an interval length apart. This supplies additional chord constraints for high-area source sections without declaring the whole vertical pair forbidden.

### A pointwise midpoint test using area deficits

Let the actual sections at $y_i,y_k$ have areas $A_i,A_k$ and containing planar sets $W_i,W_k$ of areas $C_i,C_k$. Put $d=y_k-y_i$ and choose $s>0$ with $d^2+s^2>9$. For a horizontal point $z$ at the midpoint height, consider
$$
P_z=\bigl(W_i\cap(2z-W_k)\bigr)\setminus\overline B(z,s/2).
$$
If $|P_z|_2>(C_i-A_i)+(C_k-A_k)$, then $z$ is forbidden at that height. In fact the two missing endpoint regions, one reflected through $z$, can remove at most the stated total area from $P_z$. A point left over supplies a pair of actual material points with horizontal separation more than $s$ and hence chord length greater than three. Their midpoint is the proposed point at $z$.

If both source footprints and the target footprint are one centered symmetric convex set $W$ of area $C$, then for $z\in\lambda W$ the set $W_i\cap(2z-W_k)$ contains $z+(1-\lambda)W$. This set is symmetric about $z$, and containment in $W$ follows from convexity. Thus every point of $\lambda W$ is forbidden if $(1-\lambda)^2C>2C-A_i-A_k+\pi s^2/4$. Writing $F=2C-A_i-A_k+\pi s^2/4$, the target area satisfies
$$
A_j\le C-(\sqrt C-\sqrt F)^2\qquad\text{when }F<C .
$$
The limit uses all $\lambda<1-\sqrt{F/C}$. At a polar bisector with a vertical centered tube, the common footprint has $828/1000<C<829/1000$. With $d=299/100$, $s=1/4$, and both source areas at least $4/5$, the rational estimate $\pi<22/7$ permits $\lambda=16/25$. The omitted midpoint area is then greater than $339/1000$.

### Retaining the midpoint test under a horizontal tube drift

At a fixed pose let $P$ be the centered shape of the entrance tube's horizontal section and $Q$ the centered middle square. The entrance slices at the two source heights are $P+c-V$ and $P+c+V$, where $c$ is the tube center at the midpoint height and $V$ is the drift through half the height gap. For $0\le\eta<1$, set
$$
\mathcal H_\eta=\eta Q\cap(c+\eta P),\qquad
G_\eta=(1-\eta)Q\cap(-V+(1-\eta)P).
$$
For each $z\in\mathcal H_\eta$, the reflected source intersection contains $z+G_\eta$. Indeed, if $g\in G_\eta$, then $z+g,z-g\in Q$ by symmetry and convexity. Also $z+g-(c-V)$ and $z-g-(c+V)$ belong to $P$ since $z-c\in\eta P$ and $g+V\in(1-\eta)P$. Thus $\mathcal H_\eta$ is forbidden at the target whenever
$$
|G_\eta|_2>C_i+C_k-A_i-A_k+\pi s^2/4.
$$
The available-pair test now separates the absolute center $c$ from the source drift $V$. The set $\mathcal H_\eta$ lies in the actual containing midpoint footprint.

At the polar frame with $k=399/401$ and horizontal components $(24/401,32/401)$, take $d=299/100$, $s=1/4$, and $\eta=11/20$. Suppose $|c|_1\le1/100$ and both source sections have area at least $4/5$. The symmetric parallelogram $P=S^{-1}\{|x|+|z|\le1/\sqrt2\}$ contains the diamond of radius $(707/1000)/(1+(1-k)/2)$. Indeed the absolute column sums of $S=I-(1-k)ww^{\mathsf T}$ are at most $1+(1-k)/2$ for any horizontal unit direction $w$. Intersecting its inward scaled translate with $(1-\eta)Q$ gives $|G_\eta|_2>126/1000$ by exact polygon clipping. The upper area cap $C(k)$ bounds the two deficits plus the disk area by $111/1000$. The midpoint set contains a scaled centered intersection with a diamond reduced by $|c|_1/\eta$, which gives $|\mathcal H_\eta|_2>6/25$. Thus this range of translated tilted poses loses at least $6/25$ from the available midpoint area. [Exact polygon check](poses/height_density_profiles.py)

The same comparison gives a linear section constraint without a separate area assumption at each source. Put $C_* = 831/1000$ and $S_* = 1661/1000$ for the direct target and combined-source upper areas in the preceding frame. Since $|G_\eta|_2-\pi s^2/4>19/250$, either $A_i+A_k\le S_*-19/250$ or $A_j\le C_*-6/25$. In either case the two nonnegative deficits from the direct caps obey
$$
\frac{C_*-A_j}{6/25}+\frac{S_*-A_i-A_k}{19/250}\ge1.
$$
Consequently $A_j+(60/19)(A_i+A_k)\le C_*+(60/19)S_*-6/25$. This is a linear row on three actual sections with height separation below three. [Linear implication in Lean](BridgeLayers.lean)

### Counting far pairs in all directions

Take two nonempty section sets $B_i,B_k$ in a common convex mask $W$ inside the middle square tube, at height gap $d$. At weights $a,b>0$ with $a+b=1$, let $j$ be the weighted height and let $C=\sqrt{a^{-2}+b^{-2}}$, $m=\min(a,b)$. Fix a horizontal separation $s>0$ and an intended radius $\delta\ge0$ with
$$
d^2+s^2>1+(C+\delta/m)^2 .
$$
Every pair of section points with planar separation at least $s$ excludes the closed radius-$\delta$ ball about its weighted average by the [continuous wall comparison](WALL_SWITCH.md). The corresponding average set $Z$ is compact and lies in $W_j$.

For each $q\in B_k$ this gives a one-end area estimate. The map $p\mapsto ap+bq$ sends $B_i\setminus B(q,s)$ into $Z$ and multiplies area by $a^2$. Thus
$$
|Z|_2\ge a^2(A_i-|W_i\cap B(q,s)|_2)_+ .
$$
The estimate only uses the existence of $q$. For instance, at gap $299/100$ and equal weights take $s=1/4$. If $A_i\ge4/5$, the missing midpoint area is at least $(4/5-\pi/16)/4>3/20$, even if the second section has zero area.

When $A_i,A_k>0$, let $P,Q$ be centered planar disks of areas $A_i,A_k$. Define $F$ to be the measure in $P\times Q$ of pairs whose separation is at least $s$. The Riesz rearrangement inequality for $\mathbf1_{B_i}$, $\mathbf1_{B_k}$ and the indicator of the distance-$s$ disk implies
$$
|\{(p,q)\in B_i\times B_k:|p-q|\ge s\}|_4\ge F .
$$
Indeed the integral for distances below $s$ is maximized by the two centered disks, and the total product area is fixed. Under the variable change $(p,q)\mapsto(p,ap+bq)$, the two-dimensional $q$ Jacobian is $b^2$. For a fixed average $z$, the eligible $p$ lie in the intersection of $B_i$ with $(z-bB_k)/a$ and have area at most $\min(A_i,(b/a)^2 A_k)$. Fubini then gives
$$
|Z|_2\ge J,\qquad J=\max(b^2/A_i,a^2/A_k)F .
$$
In particular $A_j+J\le c_j$. For $F>0$, choose $0\le e\le1$ with $e\sqrt2\le\delta$. The set $(1-e)Z+eW_j$ lies within distance $\delta$ of $Z$ in the common mask. Brunn–Minkowski gives the thickened row
$$
A_j+\left((1-e)\sqrt{J}+e\sqrt{c_j}\right)^2\le c_j .
$$

At gap $23/8$, equal weights and $A_i,A_k\ge4/5$, the disks $P,Q$ contain the disk of radius $1/2$. In it take the rectangle $[-12/25,-43/100]\times[-7/50,7/50]$ and its reflection. Their planar separation is at least $43/50$, with $(23/8)^2+(43/50)^2>9$. Their areas are $7/500$ each. The section areas are at most one, so their contribution forces $A_j\le c_j-49/10^6$. This example uses the same gap as 23 steps on the 32-station height grid. [Exact inequalities in Lean](WallSwitch.lean)

## Larger chord balls from the continuous yaw interval

At a simultaneous-wing pose for $K_4$, the clear volume is at most $(263/100)C$. Use the [quadratic wall-allowance theorem](WALL_SWITCH.md#retaining-the-two-weights-in-the-projected-norm) at weights $a,b$. Write $m=\min(a,b)$, $\gamma=m/\max(a,b)$, $G^2=1+\gamma^2$ and $E=\sqrt{1+\gamma^4}$. The finite check rounds $E$ up on the $1/10000$ grid by comparing squares. For each triple it then takes the largest thickness $e$ on that grid up to $1/4$ such that, for $\delta=(1414214/10^6)e$,
$$
G^2+2E_{\rm hi}\delta+\delta^2
\le m^2\left[\left(\frac{4(k-i)}N\right)^2-1\right].
$$
The actual spacing strictly exceeds $4/N$, so $e\sqrt2$ is strictly below the excluded radius for each source chord. The cap $e\le1/4$ retains the deduction of $3/4$ of the target area deficit throughout the paired middle bands.

| Stations | First coefficient cap | Independent coefficient cap |
| --- | ---: | ---: |
| 32 | $2629999995/10^9$ | $2629999929/10^9$ |

The two covers use 257,445 and 225,091 terminal boxes. The independent 16-station cover also gives $2662992136/10^9$ by direct vertex enumeration.

Using $2631/1000$ as an outward coefficient, the same drift integration and end moments give the following consequences at a simultaneous-wing polar bisector. The intercept bound concerns any observed marked diagonal of a passing body of volume greater than $23/10$. The inclination range $k\ge43/50$ for that volume follows from the [first-crossing and bridge exclusions](FIRST_CROSSING.md#the-first-crossing-sine-at-volume-2310).

| Clear length | Clear cap for $k\ge43/50$ | Clear cap for $k\ge37/40$ | Lower marked intercept |
| --- | ---: | ---: | ---: |
| $4$ | $2.208$ | $2.181$ | $D_0>3.17$ |
| $[3999/1000,4]$ | $2.220$ | $2.190$ | $D_0>3.15$ |

At exact length four and $k\ge37/40$, the height span therefore exceeds $4.11$ when the passing volume exceeds $23/10$. The clear cap leaves more than $23/10-2.181$ volume in the two end bands and their combined volume is at most $(S_y-4)/k$.

## Using the actual lateral position of the two tubes

At exact $K_4$, the station inequality deducts $3/4$ of the direct area deficits in the whole middle half of the clear height band. Let $U_1=\int_2^4 c(y)\,dy$ for the actual placement, with $c(y)$ the area of the intersection of the tubes. At a polar bisector the stronger bound is
$$
V_{\rm clear}\le \xi C(k)-\tfrac34(2C(k)-U_1),\qquad \xi=2631/1000.
$$
This follows by taking the residue integral and $h\downarrow4/N$. The target stations in the middle half cover $[2,4]$ in the limit, and their section areas are bounded. Keeping the actual placement in $U_1$ lets the estimate be added to the end-volume cap for the same translations.

Use the [absolute bridge frame](BRIDGE_ABSOLUTE.md#the-two-poses-in-the-same-material-coordinates) and write $d=(d_x,d_z)$, $b=(b_x,b_z)$ and $S=I-dd^{\mathsf T}/(1+k)$. The center of the entrance tube's horizontal slice at height $y$ is $b+d(y-b_y)/k$. Since $Sd=kd$, the two row forms $r_\pm=(1,\pm1)S$ have offsets about the center of the middle square
$$
o_\pm+t\lambda_\pm,qquad
o_\pm=r_\pm\cdot(b-(1/2,1/2))+(3-b_y)\lambda_\pm,qquad
\lambda_\pm=d_x\pm d_z ,
$$
where $t=y-3$. For either row write $a,b'$ for its two absolute coefficients and $h=(a+b')/2-1/\sqrt2$. The two opposing strip violations remove triangles clipped to their respective corner quadrants. For a sign $\sigma=\pm1$, put $H=h+\sigma o_\pm$, $s=|\lambda_\pm|$. Its excluded volume in the band is
$$
\frac{P(H,s)-P(H-a/2,s)-P(H-b'/2,s)+P(H-(a+b')/2,s)}{ab'},
$$
where $P(H,s)$ is the mean of $(H+st)_+^2$ on $[-1,1]$. This is the [quadrant integral](BRIDGE_LAYERS.md#the-drift-of-the-entrance-tube-across-the-clear-interval) for the actual offset. The four counted regions lie in distinct quadrants, so their summed volume can be subtracted from two. Bounds on $b_x,b_y,b_z$ give an interval for $H$. Using its lower endpoint in the two positive terms and its upper endpoint in the two negative terms gives an inward volume deduction by monotonicity of $P$.

For an exact local check, set $k=399/401$, $d=(24,32)/401$ and take each component of $(b_x,b_y,b_z)$ within $1/1000$ of $(13/20,3,1/2)$. Suppose the marked diagonal has zero pitch, span gradient $g=(-1,0)$, and $D_0\le3801/1000$. The above formula gives $V_{\rm clear}<2114/1000$. At the same placement the length of each material end section is at most the positive part of its outer diagonal boundary minus the appropriate height-one or height-five cut. The two means have common upper intercept $D_0/2-(2-1/1000)/k$, and slope vectors $g\pm Y/k$, where $Y=((d_z-d_x),-(d_x+d_z))/\sqrt2$. The two positive-part moments sum to less than $155/1000$. Thus every passage reaching this family of poses has volume below $2269/1000$. The check uses rational root enclosures and covers the complete translation neighborhood. [Exact calculation](poses/height_density_profiles.py)

### A uniform section deficit from the offset perpendicular to the drift

For $k\ge47/50$ let $q$ be the displacement of a horizontal entrance slice center from the middle square's center. Its intersection area is at most
$$
C(k)-\tfrac75\min(|q|^2,1/100).
$$
For $|q|\le1/10$ the shifted row offsets $r_\pm\cdot q$ have absolute values below $3/20$, since the operator norm of $S$ is one. The absolute row coefficients lie in $[91/100,109/100]$ by $1-k\le3/50$. Each centered excess lies between $k-1/\sqrt2$ and $1-1/\sqrt2$. Adding or subtracting $3/20$ keeps the excesses between zero and half of each row coefficient, so the four corner triangles stay in distinct quadrants. Their area loss increases from the centered loss by the sum of $(r_\pm\cdot q)^2/(ab')$ over the two rows. That sum is at least
$$
\frac{2|Sq|^2}{(109/100)^2}\ge\frac{2k^2}{(109/100)^2}|q|^2>\tfrac75|q|^2 .
$$
For a larger displacement compare with the displacement of norm $1/10$ on its ray. The square root of the intersection area is even and concave along the ray and its reflection on the convex overlap domain, by Brunn–Minkowski. The area thus decreases as the displacement grows.

If $d\ne0$, the smallest squared offset along the whole drift line is
$$
d_\perp^2=\frac{(d_z(b_x-1/2)-d_x(b_z-1/2))^2}{|d|^2}.
$$
When $d=0$ use the squared lateral offset itself. In the station formula this permits replacing $C(k)$ by $C(k)-(7/5)\min(d_\perp^2,1/100)$, with the same placed $U_1$. For the explicit translated neighborhood above, $d_\perp^2>1/100$ throughout the box. The new clear cap is $2099/1000$ and the total volume is below $2254/1000$. [Exact calculation](poses/height_density_profiles.py)

## Verification

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/height_densities.cpp -o /tmp/sofa-height-densities
/tmp/sofa-height-densities
/tmp/sofa-height-densities --alternate --enumerate
/tmp/sofa-height-densities --stations-32
/tmp/sofa-height-densities --stations-32 --alternate
/tmp/sofa-height-densities --wall-switch --stations-32
/tmp/sofa-height-densities --wall-switch --stations-32 --alternate
/tmp/sofa-height-densities --wall-switch --alternate --enumerate
python3 results/orourke-3d-sofa/upper/poses/height_density_profiles.py
python3 results/orourke-3d-sofa/upper/poses/height_density_profiles.py --alternate
python3 results/orourke-3d-sofa/upper/poses/height_density_profiles.py --wall-switch
python3 results/orourke-3d-sofa/upper/poses/height_density_profiles.py --wall-switch --alternate
lake env lean results/orourke-3d-sofa/upper/BridgeLayers.lean
```

The two cover programs check the arithmetic for the clear-volume and marked-intercept bounds. [Lean](BridgeLayers.lean) checks the vertex identity, the numerical height margins, the section and paired-area inequalities, and the ellipsoid ball identity.

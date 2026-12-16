# Coupled horizontal sections at a two-wing pose

Let a compact connected body $B$ pass through $K_4$ by a continuous rigid motion. At a pose with material in both exterior wings, write $B_y$ for its horizontal section and let $T$ be the transported entrance square tube. For $1\le y\le5$ suppose the area of $T_y\cap[0,1]^2$ is at most $C$. Then the material between the two wing heights satisfies

$$
\int_1^5 |B_y|_2\,dy\ \le\ \frac{96193}{35152}C.
$$

The constant is approximately $2.73649$. The estimate couples endpoint and intermediate sections over the whole height interval. The same argument applies inside a closed convex container with section areas bounded by $C$ and nonempty material sections at every height. The axial chord exclusion comes from the continuous passage. [Chord theorem](AXIAL_CHORD.md#the-exact-axial-interval-from-1)

Forbidden chord balls and a weighted comparison at paired heights improve the uniform coefficient to $669/250$. The resulting polar clear-volume cap for $k\ge43/50$ is $1109/500$ at $K_4$. [Thicker chord exclusions](THICKENED_SECTIONS.md)

## Three sections and a translated family

Use relative height $\xi=y-1$ on $[0,4]$. In the open clear interval, all material lies in the convex intersection $W=T\cap\{0\le x,z\le1\}$. At the two endpoint heights take only the part in $W$. The extreme material heights bracket $[1,5]$, and connectedness supplies each interior height. Compactness supplies the endpoint sections by approaching them from the clear interval. Write $A(\xi)$ for the section area, and $c(\xi)$ for the corresponding section area of $W$.

Take two heights $a<b$ and $0<t<1$ with $t(1-t)(b-a+1)>1$. For every choice of material points at these heights the Euclidean chord length $D$ is at least $b-a$, and hence $t(1-t)(D+1)>1$. The interpolated point at fraction $t$ belongs to $W$ by convexity and is absent from $B$ by the chord exclusion. Thus at $j=(1-t)a+tb$ the body section and the Minkowski average of the two endpoint sections are disjoint. Planar Brunn–Minkowski gives

$$
A(j)+\bigl((1-t)\sqrt{A(a)}+t\sqrt{A(b)}\bigr)^2\le c(j).
$$

The two endpoint sets must be nonempty even if their areas vanish. For $0\le A(a),A(b)\le C$ the product of the square roots is at least both zero and $A(a)+A(b)-C$. Indeed, if the latter is positive it is at most each endpoint area, so its square is at most their product. Expanding gives two linear inequalities

$$
\begin{aligned}
A(j)+(1-t)^2 A(a)+t^2 A(b)&\le c(j),\\
A(j)+(1-t^2)A(a)+\bigl(1-(1-t)^2\bigr)A(b)&\le c(j)+2t(1-t)C.
\end{aligned}
$$

Choose $1/4<h<4/15$ and a residue $u\in[0,4-15h]$. Put $A_i=A(u+ih)$ for $0\le i\le15$. The triple indices in the table below are the two endpoint stations and their target, in increasing order. Use each row together with its reflection $i\mapsto15-i$. Write $b_i=A_i+A_{15-i}$ and $c_i=c(u+ih)+c(u+(15-i)h)$ for $0\le i\le7$. The fractions in the chord tests are $1/2$ and $5/13$, or their complements. For those fractions the tests hold since $(12h+1)/4>1$ and $40(13h+1)/169>170/169>1$.

| Indices and inequality | Paired left side | Paired right side | Multiplier |
| --- | --- | --- | --- |
| Direct area at $3$ | $b_3$ | $c_3$ | $25/52$ |
| Direct area at $4$ | $b_4$ | $c_4$ | $1$ |
| $(0,5,13)$, first | $(64b_0+25b_2)/169+b_5$ | $c_5$ | $251/320$ |
| $(1,6,14)$, first | $89b_1/169+b_6$ | $c_6$ | $1787/8320$ |
| $(0,5,13)$, second | $(144b_0+105b_2)/169+b_5$ | $c_5+160C/169$ | $69/320$ |
| $(0,6,12)$, second | $3(b_0+b_3)/4+b_6$ | $c_6+C$ | $9/13$ |
| $(1,6,14)$, second | $249b_1/169+b_6$ | $c_6+160C/169$ | $773/8320$ |
| $(1,7,13)$, second | $3(b_1+b_2)/4+b_7$ | $c_7+C$ | $1$ |

The weighted sum on the left has every coefficient equal to one. On the right it gives

$$
\sum_{i=0}^{15} A_i\le \frac{25}{52}c_3+c_4+c_5+c_6+c_7+\frac{17439}{8788}C\le\frac{96193}{8788}C.
$$

Integrating over $u$ covers sixteen disjoint height intervals of length $4-15h$. The uncovered length is $4-16(4-15h)$, and there we use the bound $C$. Taking $h\downarrow 1/4$ gives the claimed volume. This treats the continuum of residues using strict chord tests and measurability of the slice areas. More generally a clear height $M$ with $15/4<M\le4$ gives the bound $C[M-(16-96193/8788)(M-15/4)]$, using residues up to $M-15h$.

The weighted sum can also retain the actual paired areas of the convex enclosing mask. In the $h\downarrow1/4$ limit the area integrals are over relative heights $[3/4,1]\cup[3,13/4]$ with weight $25/52$, and over $[1,3]$ with weight one, plus $17439C/35152$. If a smaller nonconvex mask encloses the body, its section areas can replace $c_3,c_4$ in the direct area rows and can bound the source areas in the square-root comparisons. For the Minkowski target rows the enclosing slice must contain all averages used by the proof. This distinction avoids subtracting losses already outside the smaller mask.

## Exact horizontal area at a polar bisector

At a [polar bisector pose](BRIDGE_ROLL.md#polar-coordinates-for-the-two-transverse-normals) write $k=|w_y|$ for the inclination of the entrance axis. For $17/20\le k\le1$ the sharp upper bound on the area of the horizontal section of the two tubes, over translations and horizontal lean directions at a given $k$, is

$$
C(k)=1-\frac{(1+k-\sqrt2)^2}{2k}.
$$

At fixed world height the entrance square maps to a translate of $S^{-1}D$, where $D=\{(x,z):|x|+|z|\le1/\sqrt2\}$ and $S=I-(1-k)vv^{\mathsf T}$ for a unit horizontal lean direction $v$. The row $w_y$ is nonzero, so solving for the longitudinal coordinate gives this map and its area factor $1/k$. The other tube has the unit square $Q=[-1/2,1/2]^2$ as horizontal cross-section up to translation. The half difference of any intersection of the translated symmetric convex sets lies in the centered intersection. Planar Brunn–Minkowski proves that centering attains the largest area for this $S$.

In the centered square apply the two row forms $(1,1)S$ and $(1,-1)S$ in absolute value, each with upper bound $1/\sqrt2$. The absolute coefficients of each row exceed $3/4$, since $1-k\le3/20$ and $|v_i|(|v_1|+|v_2|)\le\sqrt2<3/2$. Their signs identify four distinct corners for the four violations. Put $H=(1+k-\sqrt2)/2$ and $X=(1-k)v_1v_2$. The excesses at the respective opposite pairs of corners are $H+X$ and $H-X$, interchanging the pair labels if needed. Each is positive and less than $3/10$. Indeed the half-sums of the absolute coefficients lie between $k$ and one. The intercepts of each excluded corner triangle are therefore shorter than $1/2$ along both incident edges. The four excluded triangles have disjoint interiors.

The products of the respective absolute row coefficients are $k+(1+k)X+2X^2$ and $k-(1+k)X+2X^2$. This follows by squaring the half-sum $(1+k)/2\pm X$ and subtracting the squared half-difference $(1-k)^2(v_1^2-v_2^2)^2/4$. Adding the areas of the four triangles gives the loss

$$
F(X)=\frac{(H+X)^2}{k+(1+k)X+2X^2}+\frac{(H-X)^2}{k-(1+k)X+2X^2}.
$$

Write $P_+,P_-$ for the two positive denominators. After multiplication by $kP_+P_-$, the difference $F(X)-2H^2/k$ is

$$
2X^2\left[(k-(1+k)H)^2-2kH^2+(2k-4H^2)X^2\right].
$$

Here $0\le H\le(1-\sqrt2/2)k$. Since $(2+\sqrt2)(1-\sqrt2/2)=1$, this gives $k-(1+k)H\ge\sqrt2 H$ and proves that the first two terms in brackets have nonnegative sum. Also $2k>4H^2$. Thus the loss is minimized at $X=0$, attained by choosing a world horizontal coordinate as the lean direction. This proves the sharp bound $C(k)$. It is decreasing on this inclination range, since $(k-a)^2/k$ increases when $k>a=\sqrt2-1$.

## The drift of the entrance tube across the clear interval

The variable-area version of the layer inequality keeps the translation of the entrance tube as one common parameter at all heights. At $M=4$ put $U_w=|T\cap\{0\le x,z\le1,\ |y-3|\le w\}|$. The estimate for the clear part of the body becomes

$$
\frac{27}{52}U_1+\frac{25}{52}U_{5/4}+\frac{17439}{35152}C(k).
$$

Each $U_w$ is the volume of the intersection of two translates of centrally symmetric convex sets, the entrance tube and the stated box. In three dimensions the half difference of the intersection is contained in the centered intersection. Brunn–Minkowski then shows that both $U_w$ are maximized by centering the tube axis on the center of the box, at $y=3$. This uses a single translation of the tube for the two boxes. The horizontal center of the tube in the centered configuration now drifts as $d(y-3)/k$, where $d=(w_x,w_z)$ and $|d|=\sqrt{1-k^2}$. The two strip offsets drift with slopes $(1,1)\cdot d$ and $(1,-1)\cdot d$ since $Sd=kd$.

For either row let $a,b>0$ be its absolute coefficients, $h=(a+b)/2-1/\sqrt2$ its centered corner excess, and $m$ the absolute slope of the drift. At a height $y$ the corner excesses are $h\pm m(y-3)$. Count each excluded corner only in its own quadrant of the centered square. For an excess $l$, the cut area in that quadrant is

$$
\frac{l_+^2-(l-a/2)_+^2-(l-b/2)_+^2+(l-(a+b)/2)_+^2}{2ab}.
$$

In coordinates measured from the corner the quadrant is $[0,1/2]^2$. The excluded set is $a\xi+b\eta<l$ in it. The formula subtracts the portions of the positive-coordinate triangle beyond each edge of the quadrant and adds back their intersection. The contributions from all four quadrants have disjoint interiors.

For $s\ge0$ let $P(x,s)$ be the mean of $(x+st)_+^2$ over $-1\le t\le1$. For $s>0$ it is zero if $x\le-s$, is $x^2+s^2/3$ if $x\ge s$, and is $(x+s)^3/(6s)$ otherwise. At $s=0$ it is $x_+^2$. The function is nondecreasing in both arguments. For the second argument one can pair $t$ with $-t$ and use the convexity of the positive-part square. The two opposite quadrants remove at least the following volume from the box with half-height $w$.

$$
\frac{2w}{ab}\bigl[P(h,mw)-P(h-a/2,mw)-P(h-b/2,mw)+P(h-(a+b)/2,mw)\bigr].
$$

Subtracting the two row losses from $2w$ gives the bound on the centered $U_w$. The angle of the horizontal lean can be reduced by square symmetries to $v=(1,t)/\sqrt{1+t^2}$ with $0\le t\le1$. Together with $43/50\le k\le1$ this gives a two-dimensional closed parameter cover. The checker evaluates $P$ at the endpoints using its monotonicity, rounds the two row losses down, and bisects the remaining parameter boxes. It uses the proved monotonicity of $C(k)$ to round the last term up. All bounds use integer arithmetic at scale $10^6$. The larger of two independently subdivided covers gives the following bounds on clear volume. The last column follows at trial volume at least $23/10$.

| Inclination interval | Upper bound on clear volume | Lower bound on volume outside the clear interval |
| --- | ---: | ---: |
| $[0.86,0.90]$ | $2.129999$ | $0.170001$ |
| $[0.90,0.925]$ | $2.140999$ | $0.159001$ |
| $[0.925,0.95]$ | $2.163998$ | $0.136002$ |
| $[0.95,0.97]$ | $2.193998$ | $0.106002$ |
| $[0.97,0.98]$ | $2.214989$ | $0.085011$ |
| $[0.98,0.99]$ | $2.240994$ | $0.059006$ |
| $[0.99,1]$ | $2.268997$ | $0.031003$ |

For $3999/1000\le M\le4$ the same argument gives the same caps plus $15(4-M)C(k)$. In the grid limit the residue interval shrinks from $1/4$ to $M-15/4$. The selected height bands remain symmetric about $1+M/2$, and are contained in the centered weighted boxes of half-heights $1$ and $5/4$. The uncovered height length is $M-16(M-15/4)=15(4-M)$. In either version the end-band volumes include any part of those bands inside the square, so they can be checked directly in a common absolute mask even when the strict wings have very small volumes. [Reproduce both covers](poses/bridge_layers.cpp)

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/bridge_layers.cpp -o /tmp/sofa-bridge-layers
/tmp/sofa-bridge-layers
/tmp/sofa-bridge-layers --alternate
```

### Direct clear-volume cap for a non-bisector frame

The 16-station inequality applies whenever the body has points at or below height one and at or above height five. Its proof needs the nonempty core sections between those heights and the compulsory chord gap. Thus it applies at a one-wing boundary with the upper wall witness as well as at a strict two-wing pose.

Write $r_x,r_y,r_z$ for the transverse rows of the actual rotation. For the centered comparison translate the carried tube to have its center at $(1/2,3,1/2)$ at height three. At world coordinates $(x,3+h,z)$ in the middle square, the condition for the tube is

$$
\left|r_{x,i}(x-1/2)+r_{z,i}(z-1/2)+r_{y,i}h\right|\le1/2,\qquad i=1,2.
$$

This follows from the transverse components of the inverse rotation. The longitudinal coordinate is unrestricted in the tube. When the two coefficient products $r_{x,i}r_{z,i}$ have opposite signs, the four half-plane violations can be assigned to distinct quadrants of the horizontal middle square. For one row put $a=|r_{x,i}|$, $b=|r_{z,i}|$, $L=(a+b-1)/2$ and $s=w|r_{y,i}|$. The average area removed by its two violations in their assigned quadrants, for $|h|\le w$, is

$$
R_i(w)=
\frac{P(L,s)-P(L-a/2,s)-P(L-b/2,s)+P(L-(a+b)/2,s)}{ab}.
$$

Here $P$ is the mean positive-part square from the drift comparison. Each removed quadrant is the intersection of $[0,1/2]^2$ with a triangle $a\xi+b\eta<L+r_{y,i}h$ or its reflected version. The four terms use inclusion-exclusion for the two edges of the quadrant. The pair average uses the symmetry of the interval in $h$. Set $P(x,0)=x_+^2$ for a single height.

Consequently $C\le1-\sum_i R_i(0)$ and $U_w\le2w(1-\sum_i R_i(w))$. These are valid for every placement by the same centering argument for the square and the box. Substituting the three bounds into the 16-station clear-volume formula uses the actual rotation rows throughout. In coefficient boxes the interval test retains this deduction when the two quadrant assignments and positive denominators are certified.

For a rational example take $p=27/365$, $\kappa=364/365$, $(u,k)=\kappa(8,15)/17$, and $n=(8319,8200)/11681$ with $f=(-n_2,n_1)$. The transverse rotation rows are $(-upn+kf)/\kappa$, $(-kpn-uf)/\kappa$, and $\kappa n$. Their projected ratio satisfies the one-wing gate. The exact integral gives

$$
C_{\rm clear}\le
\frac{12006872330206872619319695170442471292863}{5860708163470952058206523749333911142400}
<2049/1000.
$$

If $V>58/25$, the end-band mass in this frame is greater than $271/1000$. Its full height span exceeds $4+23/100$, since its two end regions have horizontal area at most $1/k$ and combined height range at most the full span minus four. The counted-end interval comparison uses the actual rotation cap before bounding the two end regions. [Rational example](poses/wing_aperture.py) · [Interval evaluation](poses/one_slab_gap.cpp) · [Rational margins in Lean](BridgeLayers.lean)

### A uniform drift bound by hand

Write $\alpha=96193/35152$ and $C_0=2\sqrt2-2$. For $43/50\le k\le1$ the same weighted area inequality yields the following analytic bound for the clear volume.

$$
V_{\mathrm{clear}}\le \alpha C(k)-\frac{233}{104}\frac{8}{25}(1-k^2)
\ \le\ \alpha C_0-\frac{19}{100}(1-k).
$$

The centered quadrant cuts prove this directly. In one row put $A=a/2$, $B=b/2$, $r_0=1/\sqrt2$, $H=A+B-r_0$, $E_1=A-H$, and $E_2=B-H$. We have $H+E_1+E_2=r_0>7/10$. For $k\ge43/50$ the lower bounds on these three numbers are $3/20,19/100,19/100$. For the first use $H\ge k-r_0$. For the other two note that each row coefficient is at most $1+(1-k)(\sqrt2-1)/2$. Indeed $v_i(v_i\pm v_j)\ge(1-\sqrt2)/2$ follows from $(v_i^2-v_j^2)^2+(2v_iv_j)^2=1$ and Cauchy–Schwarz. This bounds $r_0-A$ and $r_0-B$ below by $19/100$.

For a nonnegative offset $s$, the increase in the sum of the two quadrant cut areas over its centered value is at least

$$
\frac{2s^2-(s-H)_+^2-(s-E_1)_+^2-(s-E_2)_+^2}{2ab}.
$$

This follows from the quadrant formula by dropping the positive last term for the cap with excess $H+s$. The opposite cap has excess at most $H<\min(A,B)$. The sum of the three positive-part squares in the numerator is at most the sum at thresholds $3/20,19/100,9/25$. To see this, first reduce the three thresholds to have sum $7/10$ while maintaining their individual lower bounds. Convexity gives the maximum over this simplex at a vertex. Up to permutation the vertices have thresholds $(32/100,19/100,19/100)$ or $(15/100,19/100,36/100)$. The latter gives the larger convex sum because $32/100$ and $19/100$ are complementary convex combinations of $15/100$ and $36/100$.

Define $\Lambda(s)$ by the numerator of the last display with these three rational thresholds, divided by two, for $s\le7/10$. Extend it as a constant afterwards. This function is nonnegative and nondecreasing. On each interval before $7/10$ its derivative is $2s-\sum_\ell(s-\ell)_+$. If all three terms are active the derivative is $7/10-s$. The ratio $\Lambda(s)/s^2$ is nonincreasing for $s>0$, by writing each squared term divided by $s^2$ as $(1-\ell/s)_+^2$. Since $ab\le1$, the increase of the two cuts is at least $\Lambda(s)$ through $7/10$. After this threshold the smaller cap is empty and the larger cut is nondecreasing, so the constant extension gives the same lower bound.

Let $L(t)=\int_0^1\Lambda(tu)\,du$. Then $L$ increases and $L(t)/t^2$ decreases for positive $t$. The combined extra cut volumes over a box of half-height $w$ are at least $2w[L(wm_+)+L(wm_-)]$, with $m_+^2+m_-^2=2(1-k^2)$. The decreasing ratio bounds the bracket below by $L(wm)$ for $m=\sqrt{2(1-k^2)}$. Since each half-height is at least one, the integrated decrease in the weighted boxes is at least $(233/104)L(m)$.

Here $m\le723/1000$, and $L(723/1000)=204719/2410000>(4/25)(723/1000)^2$, by integrating the four squared positive-part terms and the constant continuation. Thus $L(m)\ge(4/25)m^2$. Finally, $C(k)-C_0\le(\sqrt2-1)(1-k)$ from the identity $C(k)=1-k/2+(\sqrt2-1)-(\sqrt2-1)^2/(2k)$. The rational comparison $(233/104)(8/25)(1+43/50)-\alpha(29/70)>19/100$ completes the analytic bound. In particular $V_{\mathrm{clear}}<2.266981$ uniformly, using $\sqrt2<1414213563/10^9$. The inclination table above is stronger on the lower inclination bands.

## Two applications at the $23/10$ trial

Let $S_y$ be the full height span of the body at a simultaneous-wing polar bisector pose. The two wings give $S_y\ge4$. The entrance tube alone has horizontal area $1/k$ at every height, so the two bands outside $[1,5]$ contribute at most $(S_y-4)/k$. Consequently

$$
|B|\le \frac{96193}{35152}C(k)+\frac{S_y-4}{k}.
$$

If $k\ge99/100$ and $S_y\le201/50$, the right side is less than $2299/1000$, using $\sqrt2<99/70$. At volume $23/10$ a pose in this inclination range must have height span strictly greater than $201/50$. This statement only uses the existence of the two protrusions, with no separate lower bound on either wing's volume.

A second application bounds the end bands using one marked diagonal in the same material frame. Its two outer endpoints are $L(w)=m\cdot w-d-g\cdot w$ and $R(w)=m\cdot w+d+g\cdot w$ in the normalized coordinates of the [absolute bridge mask](BRIDGE_ABSOLUTE.md#the-two-poses-in-the-same-material-coordinates). The polar bridge height is $ks+Y\cdot w+b_y$. Suppose both forms $(g-m-Y/k)\cdot w$ and $(g+m+Y/k)\cdot w$ are at most $-u+\eta$ on the material square $w=(u,v)\in[-1/2,1/2]^2$. Here $\eta\ge0$, and a signed permutation of the material square is allowed.

In each of the two end bands the material longitudinal length on a line is at most $[a\pm e-u-1/2]_+$, where $a=d-2/k+\eta+1/2$ and $e=(b_y-3)/k$. This follows by intersecting the outer interval with $y\le1$ and $y\ge5$, respectively. The existence of both wing points implies $a\ge|e|$, since even the maximum at $u=-1/2$ must permit a point in each band. For $2a\le1$ integrating the two positive parts over the material square gives $((a+e)^2+(a-e)^2)/2=a^2+e^2$. The two end bands and the clear interval are disjoint up to null sets, so the volume is bounded by $96193C(k)/35152+a^2+e^2$.

In particular $k\ge999/1000$, $d\le5/3$, $|b_y-3|\le1/20$ and $\eta\le1/1000$ imply a volume below $2299/1000$. The proof uses $0\le a\le1/6+1/1000$ and $|e|\le50/999$. It allows unrestricted lateral translations of the two poses. The inequalities on the two forms are automatic for the vertical bridge and a zero-pitch marked diagonal with $g=(-1,0)$. A rational bound on their coefficients gives the same test for nearby nonzero tilts and pitches.

### A common static mask that needs a further cut

Take that vertical, zero-pitch model with $d=5/3$ and $b_y=3$, centering the bridge laterally. In material coordinates put $(a_0,b_0)=(u+v,-u+v)/\sqrt2$. The bridge coordinates are $(a_0+1/2,s+3,b_0+1/2)$. The marked windows are exactly $\max(0,d-u-\sqrt2)\le|s|\le d-u$. Both strict wing points are available, for example $(s,u,v)=(-49/24,-5/12,-1/3)$ and $(49/24,-5/12,1/3)$. The clear endpoint heights have core points at $(s,u,v)=(\pm2,-5/12,0)$, and the corner-plane midpoint has a core point at $(0,1/3,0)$.

The volume of this common static mask exceeds $231/100$. To check it from below, use $r=707/1000<1/\sqrt2$ and $c=707/500<\sqrt2$. For $-1/2\le u\le1/2$ the central part contains transverse width $f(u)=\min(1,2(r-|u|))$ and longitudinal length $g(u)=2(\min(2,d-u)-\max(0,d-u-c))$. The six intervals with endpoints $-1/2,-1/3,-207/1000,0,207/1000,379/1500,1/2$ make both factors affine. On an interval $[l,r']$ the integral of their product is $(r'-l)[2f(l)g(l)+f(l)g(r')+f(r')g(l)+2f(r')g(r')]/6$. Summing gives $71638713/31250000$. At each outer end $-1/2\le u\le-1/3$ also permits width at least $1/2+r+u$ and length $d-u-2$. The two integrals contribute $6863/324000$. Their sum with the central lower volume exceeds $231/100$. The dynamic bound above excludes a passing body of volume $23/10$ with those same absolute poses. This demonstrates a strict gain over using the volume of their raw intersection.

## Span required by the end volumes at larger tilts

Retain the same marked diagonal and write $D_0=2d$ for its intercept. Set $W=m+Y/k$ and let $q_-=g-W$, $q_+=g+W$ be the transverse coefficients of the two end lengths. Write $h_-=d+(1-b_y)/k+\|q_-\|_1/2$ and $h_+=d+(b_y-5)/k+\|q_+\|_1/2$. Each is nonnegative by the existence of its wing point. For any two real numbers $r,s$, $(|r+s|+|r-s|)/2=\max(|r|,|s|)$. The two headrooms therefore share the exact budget

$$
H=h_-+h_+=D_0-4/k+\sum_{i=1}^2\max(|g_i|,|W_i|).
$$

For each end, reflect and translate the transverse coordinates to put the maximum end length at the origin of $[0,1]^2$. Its volume is bounded by $J_{a,b}(h_\pm)=\int_{[0,1]^2}(h_\pm-au-bv)_+\,du\,dv$, where $a,b$ are the absolute coefficients of $q_\pm$. This counts the entire end band, even the part inside the square tube. The function $J_{a,b}$ is convex in its argument and vanishes at zero, so $J_{a,b}(h)\le(h/H)J_{a,b}(H)$ for $0\le h\le H$ and $H>0$. Hence the total end volume is at most the larger of the two functions evaluated at $H$. For $H=0$ both end volumes are zero.

The [end-cap checker](poses/bridge_layer_heads.cpp) combines this estimate with the clear-volume bounds above. In marked material coordinates take $g=\sqrt{1+q^2}\,h$ and $m=q(-h_2,h_1)$, where the unit $h$ has smaller-to-larger component ratio at most $7/20$ and the signed pitch correction satisfies $|q|\le91/1000$. A signed permutation of the material square permits $h=(1,r)/\sqrt{1+r^2}$ with $0\le r\le7/20$, changing the sign of $q$ if required. The bridge's $Y/k$ has length $\sqrt{1-k^2}/k$. Its dominant component can be taken nonnegative since changing the signs of both $q$ and $Y$ exchanges the two ends in the bound. Cover its two dominant-axis choices by signed ratios in $[-1,1]$.

The integral $J_{a,b}$ is increasing in $H$ and decreasing in either coefficient. With positive coefficients it is the alternating sum of $(H)_+^3,(H-a)_+^3,(H-b)_+^3,(H-a-b)_+^3$ divided by $6ab$. For a zero coefficient the one-variable integral gives the quadratic formula, and two zero coefficients give $H_+$. The checker rounds the total headroom up and the absolute coefficients down, then evaluates these formulas with integers. A single bound suffices for all lower $D_0$ by monotonicity. The table lists the largest all-body volume cap from the two partitions for each forbidden intercept range at $M=4$.

| Inclination interval | Intercept range excluded at volume $23/10$ | Upper bound on volume |
| --- | ---: | ---: |
| $[0.86,0.90]$ | $D_0\le3.55$ | $2.299998$ |
| $[0.90,0.925]$ | $D_0\le3.47$ | $2.299999$ |
| $[0.925,0.95]$ | $D_0\le3.37$ | $2.299999$ |

This gives lower intercept constraints from the combined end volumes, using only point existence in each strict exterior wing and allowing all translations. The larger-intercept ranges and the other marked pitches and directions need additional arguments to settle the all-trajectory trial.

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/bridge_layer_heads.cpp -o /tmp/sofa-bridge-layer-heads
/tmp/sofa-bridge-layer-heads
/tmp/sofa-bridge-layer-heads --alternate
```

### The same division of end volume at every marked pose

Several different marked diagonals constrain the same two end masses at one bridge. For marked pose $i$ let $J_{i,-},J_{i,+}$ be the positive-part moments of its two end coefficients and let $H_i$ be the shared headroom budget derived above. Each $J_{i,\pm}$ is convex and strictly increasing from zero to infinity on the nonnegative half-line. Strict increase follows by integrating near the maximizing transverse corner. Write $P_{i,\pm}=J_{i,\pm}^{-1}$. The inverse is increasing and concave, by applying convexity of $J$ to the two inverse values and then using monotonicity.

If the total end volume is at least $v>0$, choose $x\in[0,v]$ so that the actual lower volume is at least $x$ and the upper volume is at least $v-x$. The same $x$ satisfies all the inequalities

$$
P_{i,-}(x)+P_{i,+}(v-x)\le H_i.
$$

This follows from the end headrooms for each actual mark. The left side is concave in $x$. If it strictly exceeds $H_i$ at both ends of a proposed subinterval, it exceeds $H_i$ throughout that subinterval. Endpoint tests from different marks can therefore cover $[0,v]$. The tests can be made entirely rational. Whenever $J(h)<m$, the required inverse headroom for mass $m$ exceeds $h$. At zero mass the required headroom is zero.

For example, take a vertical polar bridge with two marked windows having $h=(24,7)/25$, pitch corrections $48/575$ and $-48/575$, and span intercepts at most $45363/14375$. The sign convention refers to the absolute windows after expressing both marks in the common material frame. The two budgets are at most $2/5$. The first mark's end coefficients are $(14184,2887)/14375$ and $(13512,5191)/14375$. The other mark interchanges them. At headroom $2/5$ the first moment is $57721519/1223370000>4/125$ and the second is $36589231/1165410000<4/125$. At headroom $1/5$ both moments are below $2/125$.

At trial end volume $v=4/125$ the first mark forbids the split $x=0$ and the midpoint split $x=v/2$. Concavity excludes the full first half. The other mark excludes the midpoint and $x=v$, hence the full second half. Each mark's individual translated budget permits the trial at one extreme split. Together they exclude it. The clear-volume bound $\alpha C_0$ then gives passing volume below $2299/1000$ for these two marks and the vertical bridge. [Scalar comparisons in Lean](BridgeLayers.lean)

The same comparison is available at any actual projected yaw in its full perpendicular slab. If $\kappa=\sqrt{1-p^2}$ and $h$ is the signed transverse direction of the projected turn, its absolute outer endpoints have coefficients $(p/\kappa)n-(\cot\theta/\kappa)h$ and $(p/\kappa)n+(\tan\theta/\kappa)h$, where $n$ is the transverse direction of the slab normal. This follows by solving the two outer signed wall equations for the material longitudinal coordinate. Thus with $W=(p/\kappa)n+Y/k$ the two end coefficients are

$$
q_{\theta,-}=(\cot\theta/\kappa)h-W,
\qquad q_{\theta,+}=(\tan\theta/\kappa)h+W .
$$

The derived budget is $D_\theta-4/k+(\|q_{\theta,-}\|_1+\|q_{\theta,+}\|_1)/2$ at each such yaw, where $D_\theta$ is the intercept of the outer span. The end portions use the same two physical height bands at the bridge for every yaw. Their capacities therefore have to admit a common division for the entire observed yaw range. [Signed wall equations](PROJECTED_ELBOWS.md#the-two-signed-wall-reaches) · [Compulsory yaw through sixty degrees at the trial](FIRST_CROSSING.md#the-first-crossing-sine-at-volume-2310)

For instance, at a vertical bridge and two yaw marks with $p=0$ and the signed direction $h=(1,0)$, compare $\tan\theta=4/5$ and $5/4$. The two end coefficients at one mark have magnitudes $5/4,4/5$ in that one material coordinate. The other mark interchanges them. If both span intercepts are at most $129/40$, each sum of the headrooms is at most $1/4$. For one coefficient $a$ the moment at $s\le a$ is $s^2/(2a)$. At headroom $1/4$ the two capacities straddle $4/125$. At headroom $1/8$ both are below $2/125$. The same half-interval exclusion gives end volume below $4/125$. This applies without a sign change of the pitch between the two observed yaws.

The pointwise minimum of the yaw rows and the common bridge translation give a stronger comparison. This argument removes the unknown window centres, gives an exact example of strict gain over every common convex average and excludes a low inclination interval using two actual complementary yaws. [Joint end envelopes](BRIDGE_END_ENVELOPES.md)

## Keeping the chord exclusions in the two absolute windows

The section inequality can use the union of the actual window slice and an enclosure of the Minkowski average, in place of the whole convex transverse section. This substantially strengthens the comparison near a vertical polar pose with a marked span direction close to a material axis. The following certificate covers all marked span intercepts in that neighborhood.

At the bridge write $w=(u,v)\in[-1/2,1/2]^2$ and retain the marked endpoints $L,R$ and width $c$ from the earlier absolute-mask comparison. Assume $k\ge999/1000$ and $|b_y-3|\le1/10$. Set $\tau=1/500$. On the entrance square assume $|g\cdot w+u|\le\tau$ and $c\le\sqrt2+\tau$. For every $0\le y\le6$ in the transported entrance tube use $s=(y-b_y-Y\cdot w)/k$ and suppose

$$
\begin{aligned}
|s-m\cdot w-(y-b_y)|&\le\tau,\\
|x-1/2-(u+v)/\sqrt2|&\le1/100,\\
|z-1/2-(-u+v)/\sqrt2|&\le1/100.
\end{aligned}
$$

These affine bounds hold in particular for the centered vertical example with zero marked pitch and $g=(-1,0)$. They also allow an open range of nonzero tilts, lateral translations and marked corrections near that example.

At a clear height put $s_0=y-b_y$. Both marked walls and their alternative imply $d+g\cdot w-c\le|s-m\cdot w|\le d+g\cdot w$. Thus the material slice is in the strip

$$
d-\sqrt2-3\tau-|s_0|\le u\le d+2\tau-|s_0|
$$

intersected with the material square and the enlarged diamond $|u|+|v|\le r'$, where $r'=\sqrt2(1/2+1/100)$. This diamond follows from the two clear world slab bounds. The coefficient $k$ is the absolute Jacobian of the map from $(s,w)$ to $(y,w)$, so integrated material area in these coordinates is multiplied by $1/k$ to bound volume.

The two wing points require $d\ge3/2-2\tau+|b_y-3|$ from the outer bound $|s_0|\le d-u+2\tau$. At those points the values of $s-m\cdot w$ have opposite signs, since the two heights are at most one and at least five. Connectedness therefore supplies a point with $s-m\cdot w=0$. The inner window condition at that point gives $d\le\sqrt2+1/2+2\tau$. The interval $149/100\le d\le48/25$ contains the entire feasible intercept range.

For fixed heights $y_i,y_j$ and $y_k=(1-t)y_i+ty_j$ write $I_i,I_j,I_k$ for their respective enclosing $u$ intervals after clipping to the material square. The missing Minkowski average is located in $I_*=(1-t)I_i+tI_j$ within the same enlarged diamond, by convexity. The map from $(y,w)$ to world coordinates is affine, so this average in material coordinates corresponds to the same fraction on each physical chord. If $U_i$ denotes the area of the diamond and square clipped by $I_i$, the right side of the three-section comparison can be taken as the area clipped by $I_k\cup I_*$. The area of this union uses inclusion–exclusion and takes account of the portion of the missing average that could already be outside the actual window. For a rational $0\le r_{ij}\le\sqrt{U_iU_j}$ the product term in the square is bounded below by

$$
\sqrt{A_iA_j}\ \ge\ r_{ij}(A_i/U_i+A_j/U_j-1).
$$

Use this inequality when both capacities are positive and use the zero product when one vanishes. To prove it, divide the endpoint areas by their respective positive caps. Their normalized square-root product is bounded below by their sum minus one, by the earlier scaled square comparison. If that sum minus one is positive, replacing $\sqrt{U_iU_j}$ by its lower bound preserves the result. Otherwise nonnegativity suffices.

With spacing exactly $1/4$, take triples $(0,5,13)$, $(2,10,15)$, $(1,6,14)$ and $(1,9,14)$ with weights $19/20,19/20,2/3,2/3$. The strict chord test follows from $(5/13)(8/13)(13/4+1)=170/169>1$. Each triple gives one linear inequality by expanding the square and using the scaled product bound. The multiplier of station $i$ in the weighted sum is some $M_i\ge0$. For $M_i<1$ add its direct area bound with weight $1-M_i$. This gives an upper bound on the sum of the sixteen areas. Integrating the four constraints over every residue in $[0,1/4]$ accounts for the entire clear interval.

For the bands outside $[1,5]$ put $H=d-3/2+2\tau$ and $e=b_y-3$. At $u=-1/2+t$ their height lengths are at most $(H-e-t)_+$ and $(H+e-t)_+$. The lower band has $z\le1$ and the upper has $x\ge0$, so their allowed $v$ width is at most $r'+t$ in either case. Since $0\le H\pm e<1$, integration gives a joint end bound in $(y,w)$ coordinates of $r'(H^2+e^2)+H^3/3+He^2$. Add it to the clear integral and divide by the lower bound on $k$.

The checker encloses the window intervals on closed boxes of $d,e$ and of the residue. The transverse width in the enlarged diamond and square is $\min(1,2(r'-|u|))$ with $r'$ rounded upwards. Integrating this width computes the union capacities exactly for the enlarged intervals. Each square root entering the product bound is rounded down by integer square root. The residue caps are rounded upwards before summing their integrals. The two partitions give all-body upper bounds $2272563/10^6$ and $2272179/10^6$. [Exact checker](poses/layer_window_overlap.py)

```sh
python3 results/orourke-3d-sofa/upper/poses/layer_window_overlap.py
python3 results/orourke-3d-sofa/upper/poses/layer_window_overlap.py --alternate
```

For example, in the centered vertical pose with $d=19/10$ the raw common mask of the two poses has volume greater than $59/25$. The earlier rational lower integral with $r=707/1000$ and $c=707/500$ gives $3553077667/1500000000$. Its piece boundaries are $-1/2,-207/1000,-1/10,0,207/1000,243/500,1/2$. The same two strict wing points and height anchors from the earlier example remain in their masks. A corner-plane midpoint is $(0,49/100,0)$. This part of the high-intercept range therefore needs the chord comparisons in addition to the raw volumes.

### Two-dimensional window polygons at a tilted pose

The same four section inequalities apply at larger tilts when the enclosing intervals are replaced by polygons. One certified neighborhood uses the nominal bridge inclination $k=399/401$ and horizontal axis component $d_v=(24,32)/401$. Its translation is $(1/2,3,1/2)$. The nominal marked diagonal has span intercept $19/5$, unit transverse direction $h=-(2491,300)/2509$, and pitch correction $q=2800/39951$. These parameters give $\sqrt{1+q^2}=40049/39951$. The bridge tilt and marked pitch both exceed the small affine errors used in the preceding certificate.

For this test, write the outer bridge rows and the two marked window rows as affine functions of $(y,u,v)$. At the nominal pose the two horizontal coordinates are

$$
(x,z)=(1/2,1/2)+\frac{d_v}{k}(y-3)+
\left(I+\frac{d_vd_v^{\mathsf T}}{k(1+k)}\right)O w,
\qquad O w=\frac{(u+v,-u+v)}{\sqrt2}.
$$

The four marked rows are $\rho\pm\sigma$ and $c-\rho\pm\sigma$, with $\rho=d+g\cdot w$, $\sigma=(y-3)/k-(m+Y/k)\cdot w$, and $Y\cdot w=-d_v\cdot Ow$. The test allows each actual signed row to differ from the nominal row by at most $1/1000$ on $[0,6]\times[-1/2,1/2]^2$, and assumes actual inclination at least $99/100$. It retains the actual world height cuts at one and five. At any residue bin, outward affine bounds generate two polygons per section. The checker encloses the Minkowski average of the source sections by the union of the up to four pairwise polygon averages. Each convex polygon average is the convex hull of the corresponding weighted vertex pairs. Inclusion–exclusion of convex polygon intersections gives the area of its union with the two target pieces. Inward affine bounds and exact integration of the polytope pieces give a lower volume for the nominal static window mask. The square-root row coefficient errors are less than $10^{-10}$ on the complete block, and the program includes this margin in both directions.

The two residue partitions give whole-body caps $2177565/10^6$ and $2177443/10^6$ for the stated neighborhood. The nominal static mask cut out by the bridge and the marked window inequalities has volume greater than $2312610/10^6$. Its two wing points lie in the respective left and right parts, each part contains its core end anchor, and both core windows meet at $(y,u,v)=(3,49/100,2/25)$. The dynamic upper bound uses the continuous passage through the chord theorem and applies when both wings are present. [Exact polygon checker](poses/layer_window_polygons.py)

```sh
python3 results/orourke-3d-sofa/upper/poses/layer_window_polygons.py
python3 results/orourke-3d-sofa/upper/poses/layer_window_polygons.py --alternate
```

The same tilted geometry can be covered over all feasible span intercepts with row tolerance $1/125$. In the nominal marked rows let the half-intercept $d$ vary and keep the other coefficients above. The nominal $g$ has $\|g\|_1/2<14/25$. The transverse part of $\sigma$ has $\ell^1$ norm divided by two below $1/10$, and $c<71/50$. Averaging and differencing the two outer row errors gives errors at most $1/125$ in $\rho$ and $\sigma$ separately. The wing points imply $d\ge2/k-1/10-14/25-2/125>4/3$, using the nominal $k=399/401$ in this comparison. Their actual values of $\sigma$ have strictly opposite signs, so connectedness supplies a point with $\sigma=0$. The average of the inner rows there gives $d\le71/50+14/25+1/125<2$. Thus half-intercepts in $[4/3,2]$ suffice. For an affine row difference $a y+b u+c v+e$, its maximum absolute error on the stated block is exactly $|3a+e|+3|a|+(|b|+|c|)/2$.

For each half-intercept interval the checker uses its upper endpoint in the two outer marked rows and its lower endpoint in the inner rows. It keeps the same $1/125$ error for all physical rows. The two covers give whole-body bounds $2295004/10^6$ and $2294698/10^6$. These are uniform over the intercept and use the same actual inclination restriction $k\ge99/100$ as the fixed-intercept case.

```sh
python3 results/orourke-3d-sofa/upper/poses/layer_window_polygons.py --all-intercepts
python3 results/orourke-3d-sofa/upper/poses/layer_window_polygons.py --all-intercepts --alternate
```

### Continuous placement boxes beyond the near-axis model

The polygon comparison also accepts a product of intervals in all eight orientation and placement coordinates of the absolute bridge mask. The input is $(d_x,d_z,r,q,D_0,b_x,b_y,b_z)$, where $r$ is the signed ratio of the marked transverse direction and $q$ its pitch correction. The choice of dominant transverse axis is fixed within the box. First evaluate the coefficients of the physical and marked signed walls by rational interval arithmetic after solving $s=(y-b_y-Y\cdot w)/k$. Use $y-3$ as the centered height coordinate. For each row choose the midpoint of each linear coefficient and enlarge its constant term by three times the height radius and half the sum of the transverse radii. This dominates the actual signed row throughout the fixed material square and $0\le y\le6$.

Evaluate the clear section upper bound and the two exact end-mask volumes in this common outward model. The Jacobian correction is $1/k$ and is bounded using the same orientation box. An inward calculation at the center of the box measures the corresponding nominal static volume. The upper calculation uses all four weighted chord comparisons on entire residue intervals as before.

For the negative signed roll branch, take the negative first material axis as the dominant one and the following intervals.

| Parameter | Interval |
| --- | --- |
| $d_x$ | $[0.0105,0.0115]$ |
| $d_z$ | $[0.016,0.017]$ |
| $r$ | $[-0.690,-0.670]$ |
| $q$ | $[-0.105,-0.095]$ |
| $D_0$ | $[3.30,3.36]$ |
| $b_x$ | $[0.560,0.572]$ |
| $b_y$ | $[3.200,3.222]$ |
| $b_z$ | $[0.504,0.516]$ |

The nominal bridge and projected window mask has volume greater than $2310403/10^6$. The complete box has passing-volume caps $2299226/10^6$ and $2298793/10^6$ under the two residue covers. This case includes a marked yaw substantially displaced from the material axis, and retains the three absolute bridge translations. The general checker accepts other intervals with positive inclination enclosures. [Placement-box checker](poses/layer_box.py)

```sh
python3 results/orourke-3d-sofa/upper/poses/layer_box.py
python3 results/orourke-3d-sofa/upper/poses/layer_box.py --alternate
```

## Verification

From the repository root run `lake env lean results/orourke-3d-sofa/upper/BridgeLayers.lean`. It verifies the linear inequalities, the weighted sum, the drift and inclination arithmetic, the joint end allocation, the scaled product bound and the piecewise polynomial evaluations for the examples. The geometric use of the full passage, Brunn–Minkowski and the height integration are proved in this note. [Lean verification](BridgeLayers.lean)

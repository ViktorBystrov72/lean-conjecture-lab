# Comparing different moments of the first turn

For every $M\ge4$, a compact connected body that traverses $K_M$ has volume at most $21/8=2.625$. For $2+\sqrt2\le M<4$ the same method gives $53/20=2.65$. Both bounds include arbitrary returns and simultaneous protrusions into the two exterior arms. [Previous section estimates](POSES.md) · [Material-axis sectors](TWO_ELBOWS.md#excluding-the-angular-sector-around-the-bisectors)

## Covering the same material line at two moments

Work in entrance-tube material coordinates $(s,v)\in\mathbb R\times Q$, where $Q=[-1/2,1/2]^2$. Let $S_v$ be the longitudinal section of the body and $\ell(v)$ its length. At each chosen pose $i$ with positive projected yaw at most $\pi/4$, write
$$
L_i(v)=t_y^i(v)-a_i/2,\qquad R_i(v)=t_x^i(v)+b_i/2,
$$
where $a_i=1/w_y^i$ and $b_i=1/w_x^i$ for the moving axis $w^i$. The outer walls give $S_v\subseteq[L_i,R_i]$. The two arms give the additional cover by $[L_i,L_i+a_i]$ and $[R_i-b_i,R_i]$. These are necessary conditions even if a section meets both arms or is disconnected.

Use another pose $j$ of the same elbow. The part of $S_v$ outside the right interval of $i$ and the left interval of $j$ belongs to the intersection of the left interval of $i$ and the right interval of $j$. The two omitted intervals together account for at most $b_i+a_j$. For a tail threshold $u\ge b_i+a_j$, any section with $\ell(v)>u$ therefore has a positive-length intersection of the two remaining intervals. Its length is at most $L_i+a_i-(R_j-b_j)$. Together with $\ell(v)\le R_j-L_i$, this gives
$$
u < R_j(v)-L_i(v) < a_i+b_i+a_j+b_j-u.
$$
In particular the tail lies in a band of width $a_i+b_i+a_j+b_j-2u$ in the affine coordinate $t_x^j-t_y^i$. If this width is nonpositive, the tail is empty. Both inequalities remain valid when the two windows at an individual pose overlap. The code uses the exact projected diagonal for $j$ and earlier yaw angles for $i$.

## An oriented material gradient

Suppose $V>53/20$. All chosen poses occur before or at the first projected diagonal, in the lower elbow. The projected axis has length at least $\sqrt{1-1/V^2}>0$ throughout that part of the path, by the unit $z$ slab. The first projected diagonal has positive signed yaw. [Mandatory yaws and the sign obstruction](POSES.md#5-a-sharper-finite-certificate)

At signed yaw $\alpha$, put $h=(-\sin\alpha,\cos\alpha,0)$ in world coordinates and $k=w\times h$. These two vectors are perpendicular to $w$. Write hats for their coordinates in the material transverse plane. The vector $\widehat h$ is continuous throughout the path up to the first diagonal and perpendicular to the transverse projection of the material $z$-slab normal. The sector exclusion for $V>21/8$ puts $\widehat h$ within $\arctan(1/2)$ of one of the four oriented material coordinate directions. The four open arcs are disjoint. Therefore there is a single oriented material coordinate vector $e$ for the entire section of path, with
$$
\widehat h\cdot e\ge2/\sqrt5,\qquad |\widehat k\cdot e|\le1/\sqrt5 .
$$
This use of continuity allows the chosen yaws in any order and permits the body to turn back before reaching the diagonal.

Let $p=w_z$, $\kappa=\sqrt{1-p^2}$, and $q=|p|/\kappa$. The two gradients on $Q$ are
$$
\nabla t_x=(\tan\alpha/\kappa)\widehat h+(p/\kappa)\widehat k,\qquad
-\nabla t_y=(\cot\alpha/\kappa)\widehat h-(p/\kappa)\widehat k.
$$
For either term of $\nabla(t_x^j-t_y^i)\cdot e$, set $\lambda$ equal to the corresponding tangent or cotangent. A lower bound throughout an angular box is
$$
\lambda c\sqrt{1+q^2}-d q,
$$
where $c$ bounds the cosine of the material angular deviation from below and $d$ bounds its absolute sine from above. Both boxes refer to the same oriented $e$. Their contributions add. A band in a function with coefficient at least $g>0$ along $e$ has area at most its width divided by $g$, by slicing $Q$ along that coordinate. For any pair with nonpositive lower gradient bound one may use the trivial bound one.

## Rational integration of the tail

[mixed_times.py](poses/mixed_times.py) encloses every roll and pitch using the two-tube intersection bound. For each surviving box it bounds the two arm lengths from above. It uses the sector lower bound $89442/10^5$ for $c$ and upper bound $44722/10^5$ for $d$ when the box allows improvement by either. To lower-bound the displayed function it uses ordinary integer square roots on 24 subintervals for $q$. It also uses $\sqrt{(\lambda c)^2-d^2}$ when $\lambda c\ge d$, by completing the square or minimizing the function on $q\ge0$.

At fixed $u$ and a fixed diagonal box, the certificate minimizes over any eligible comparison yaw, taking the worst result across that yaw's boxes. It then takes the worst across diagonal boxes. Larger length bounds and smaller gradient bounds can only weaken this estimate, including the eligibility test, so dominated rows can be omitted. The certificate takes the minimum with the single-pose upper tail. Integrating at left endpoints with step $10^{-3}$ is an upper bound since the true tail is nonincreasing. The values of $u$ beyond the shortest total window length have zero probability.

With 67 rational yaw angles and the exact projected diagonal, the bound under $V>53/20$ is
$$
V\le\frac{264992377}{100000000}=2.64992377<53/20.
$$
This contradiction proves the claimed universal bound. The same computation on the branch with two massive wings may use the one-pose offset ceiling imposed by the two wing volumes. This gives the larger strict margin $V\le 264268609/100000000=2.64268609$ under the contrary hypothesis. [Wing mass and intercept estimates](TWO_ELBOWS.md#positive-mass-in-both-exterior-wings)

```sh
python3 results/orourke-3d-sofa/upper/poses/mixed_times.py
python3 results/orourke-3d-sofa/upper/poses/mixed_times.py --wings
```

## Using more of the first turn

For $M\ge4$, consider the first time the top of the body reaches the height five. The entire body is in the lower elbow up to and including that time. At the last instant this follows by continuity and closedness, even if $M=4$ and the exit arm starts at height five. More generally choose the first crossing of height $1+d$ with $4\le d\le M$.

Write $\mu=|w_y|$ there. If the body lies entirely above height one, it fits the intersection of its moving square tube with the fixed middle tube. If $\mu<(d^2-2)/(d^2+2)$, that intersection has volume less than $(d^2+2)/(2\sqrt2,d)$ by the two-tube bound. For the two choices $d=4,6$ this is less than $21/8$. Otherwise the body has points at heights one and $1+d$ with $x,z\in[0,1]$, by connectedness and compactness. Their transverse displacement in the moving tube is at most $\sqrt2$. If their world horizontal displacement is $r\le\sqrt2$, the axis projection estimate is
$$
d^2+r^2-2\le(d\mu+r\sqrt{1-\mu^2})^2.
$$
It implies $d\sqrt{1-\mu^2}\le\sqrt2(1+\mu)$ and hence $\mu\ge(d^2-2)/(d^2+2)$.

At any earlier time in the lower elbow the sign of $w_x+w_y$ stays positive. A zero gives the wrong diagonal, where all the material sections have length at most $\sqrt3$ by the outer-wall and slab constraints. If both components vanish, the $z$ slab alone gives length at most one. Therefore the signed yaw on this part of the path has a continuous choice in $(-\pi/4,3\pi/4)$. Its initial value is zero, and the forced inequality for $\mu$ yields every yaw with $0\le\alpha\le\arcsin((d^2-2)/(d^2+2))$. The material gradient continues in the same oriented sector throughout this longer path. In particular $\sin\alpha$ can reach $7/9$ for $d=4$ or $17/19$ for $d=6$.

The mixed-window lemma is independent of the ordering of the two lengths at each pose. At $\alpha>\pi/4$ the incoming window is shorter and the outgoing window longer. For the mixed comparison, choosing the outgoing window from a later pose and the incoming window from an earlier pose gives useful bands at smaller thresholds. The single-pose comparison first sorts the two lengths at each pose, since that comparison only uses their sizes. The verifier includes every rational half-angle parameter $i/256$ above the diagonal whose sine is smaller than the relevant forced value. All rotations between the selected yaw angles are permitted.

For $d=4$, 84 mandatory angles give the conditional upper integral $3238693283/1250000000=2.5909546264$ under the assumption $V>21/8$. Changing the yaw, roll and pitch denominators to $267,297,641$ gives $1294801637/500000000=2.589603274$ under the same assumption. Both imply $V\le21/8$. For $d=6$, 120 angles give $1596070729/625000000=2.5537131664$ under that assumption. This is the corresponding contradiction for the stabilized distant-turns geometry. These conditional integrals rely on the sector exclusion at $V>21/8$. The smaller output values are integrals under that hypothesis.

```sh
python3 results/orourke-3d-sofa/upper/poses/mixed_times.py --threshold 21/8 --clear-length 4 --roll-den 256 --pitch-den 512
python3 results/orourke-3d-sofa/upper/poses/mixed_times.py --threshold 21/8 --clear-length 4 --angle-den 267 --roll-den 297 --pitch-den 641
python3 results/orourke-3d-sofa/upper/poses/mixed_times.py --threshold 21/8 --clear-length 6 --roll-den 256 --pitch-den 512
```

## Comparing the same endpoints at both turns

The opposite material direction at the reverse turn interchanges its two windows. This gives two further bands without a mass hypothesis for the exterior wings.

At any pose with outer interval $[L,R]$ and window lengths $a,b$, put $S=a+b$. If $\ell(v)>b$, the left window contributes positive measure. The interval from $L$ to the minimum $m$ of the section therefore lies in that window and misses the section except at $m$. Its length is at most $S-\ell$. Thus $L\le m\le L+S-\ell$. For two poses $i,j$, if $u\ge\max(b_i,b_j)$, every section of length greater than $u$ satisfies
$$
u-S_i<L_i-L_j<S_j-u.
$$
Reflecting the line gives the corresponding comparison for the right endpoints when $u\ge\max(a_i,a_j)$. Each comparison uses the same body minimum or maximum at both poses. It permits arbitrary relative translations of the two poses. [Lean verification of the inequalities](MixedWindow.lean)

For the lower turn choose positive material direction $s$. At the reverse turn the directed local material coordinate is $-s$ because the terminal transported entrance axis points in the direction of the outward exit. Thus the reverse pose with original local lengths $a_j,b_j$ has left and right lengths $b_j,a_j$ when written in $s$. Write $h_i,h_j$ for the two signed transverse directions in the same material square. Ignoring the additive gradient terms due to pitch, $R_j-L_i$ has gradient $(\cot\alpha_i/\kappa_i)h_i+(\cot\alpha_j/\kappa_j)h_j$. For $L_j-L_i$ the gradient instead is $(\cot\alpha_i/\kappa_i)h_i-(\tan\alpha_j/\kappa_j)h_j$. The pitch terms in either case have combined norm at most $|p_i|/\kappa_i+|p_j|/\kappa_j$. The former band is eligible at $u\ge b_i+b_j$ and adds the two main gradients when their directions agree. The latter is eligible at $u\ge\max(b_i,a_j)$ and adds them when their directions oppose one another. [Longitudinal sign through both turns](TWO_ELBOWS.md#the-sign-of-the-longitudinal-axis-through-both-turns)

A bound on the absolute longitudinal component $p_*$ of every unit-slab normal also supplies more reverse yaws. At the terminal placement $|w_x|,|w_y|\le p_*$ by the two exit slabs. The absolute sine of the initial reverse yaw is at most $p_*/\sqrt{1-p_*^2}$. The first-height argument in the reversed corridor then gives every positive yaw between the arcsine of this value and its upper forced angle. Thus bounds on compatible material slabs constrain how much of the common section profile can survive both time intervals. The present numerical theorem uses the first turn. [Slab refinement](SLAB_REFINEMENT.md)

### Joint area of several bands

Given any fixed list of gradients $g_i$ and band widths $w_i$ for the same tail, the sharp area bound over all band intercepts is the area of the common intersection of the centered bands and the centered material square. Indeed, if $D=Q\cap\bigcap_i\{|g_i\cdot v-b_i|\le w_i/2\}$ then
$$
(D-D)/2\ \subseteq\ Q\cap\bigcap_i\{|g_i\cdot v|\le w_i/2\}.
$$
Taking the difference cancels each intercept. The planar Brunn–Minkowski inequality gives $|D|\le|(D-D)/2|$, and centered intercepts attain the claimed maximum. This optimizes several bands together. The true tail can occupy a proper subset of $D$.

For interval enclosures of the components of $g_i$, choose rational center coefficients $\bar g_i$ and errors $\epsilon_{i,1},\epsilon_{i,2}$ for the two components. In the centered square, replacing $g_i$ by $\bar g_i$ requires enlarging a band width by at most $\epsilon_{i,1}+\epsilon_{i,2}$. Thus simultaneous tail constraints can be checked with rational polygon clipping. The numerical bounds above use separate estimates for individual bands.

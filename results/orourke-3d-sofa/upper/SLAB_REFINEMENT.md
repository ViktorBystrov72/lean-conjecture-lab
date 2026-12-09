# A sharper upper bound from admissible unit slabs

Every traversing body in $K_4$ has volume at most $5/2$. The argument applies for every clear length $M\ge4$. It compares material sections over the complete forced part of the first turn. Its two main bounds restrict the inclination of every compatible unit slab and force a longer range of yaw angles using the transverse width of the square. [Mixed-window inequality](MIXED_TIMES.md) · [Exact verifier](poses/first_turn.py)

## Compulsory yaw angles from a square width

Fix a putative passage of volume $V>T$, where $T>\sqrt3$. Use the entrance tube material coordinates $(s,v)$, with longitudinal unit axis $w$ in world coordinates and $v$ in a centered unit square. Consider the first time the top of the body reaches $1+d$ for $d\le M$. Up to and including that time, the body is in the lower elbow. The sign of $w_x+w_y$ is positive, since the wrong diagonal limits the body to volume at most $\sqrt3$. The [signed yaw argument](MIXED_TIMES.md#using-more-of-the-first-turn) permits a continuous yaw $\alpha$ with $-\pi/4<\alpha<3\pi/4$.

Suppose the yaw at this time falls below a candidate angle $\beta\in(\pi/4,\pi/2)$. If the whole body lies above height one, it fits in the intersection of the middle tube and the moving entrance tube. Since $|w_y|\le |\sin\alpha|<\sin\beta$, that intersection has volume at most $1/\cos\beta$. This case is excluded if $T\cos\beta>1$.

Otherwise connectedness and compactness give two points at heights one and $1+d$ with $x,z\in[0,1]$. Write their difference as $D=(D_x,d,D_z)$ with $|D_x|\le1$. The unit horizontal vector $h=(-\sin\alpha,\cos\alpha,0)$ is perpendicular to $w$. Its projection of $D$ is at least $d\cos\alpha-|\sin\alpha|$. If $|\alpha|<\beta$ then this last quantity is greater than $d\cos\beta-\sin\beta$. Because $D$ is a chord of the moving square tube, $|h\cdot D|$ is bounded by the square's width in the direction $h$. In the full square this width is at most $\sqrt2$. If the ratio of the smaller to the larger absolute material coordinate of $h$ is at most $r\le1$, its width is at most $(1+r)/\sqrt{1+r^2}$. Thus the yaw must reach every $\beta$ with
$$
T\cos\beta>1,\qquad d\cos\beta-\sin\beta>\frac{1+r}{\sqrt{1+r^2}}.
$$
Here $r=1$ is available before excluding any orientations. The narrower range $r<1$ can be used after it is proved. The exact program checks both inequalities on rational half-angle parameters $\tan(\beta/2)$.

## Repeated inclination tests

Write $p\ge0$ for the absolute longitudinal component of any unit normal to a unit slab containing the entire material body. Necessarily $p\le1/V$. Let $k=\sqrt{1-p^2}$ and $h_0$ be the unit transverse component. If $j$ is the midpoint of the extreme points of a nonempty longitudinal section of length $\ell$, the slab gives $|p j+k h_0\cdot v-b|\le(1-p\ell)/2$ for a fixed intercept $b$.

The section midpoint differs from the common midpoint of the body's full longitudinal span by at most $(6-\ell)/2$, by the [uniform diameter bound](SEPARATION.md). Consequently $\{\ell>u\}$ fits in a band of width $1+p(6-2u)$ with gradient norm $k$. At the projected diagonal let $c$ be an upper bound on the common window length, and $J(v)$ the midpoint of the outer interval ends. At a level $u\ge c$, each section of length greater than $u$ meets both windows. The missing part of these windows gives $|j-J(v)|\le(2c-\ell)/2$. It yields a second band of width $1+p(2c-2u)$ with gradient $kh_0+p\nabla J$ of norm at least $k-p\sqrt{c^2/2-1}$. The [square concentration function](POSES.md#5-a-sharper-finite-certificate) bounds the probability of either band independently of its intercept. The case $u\ge 1/p$ has zero probability.

For each interval of possible $p$, integrate the minimum of these bounds and the generic mandatory-yaw tail. If its integral is less than $T$, that entire interval of slab inclinations is impossible. The code starts with $p\le1/T$. Each pass through the calculation lowers or preserves the common upper bound on $p$. After a pass the same deduction applies with shorter mandatory-pose windows, since the whole body lies in a unit $z$ slab at every pose used in the first turn. The pitch restriction follows from the assumed volume at every pass. The check uses a fixed finite number of passes.

To exclude directions near a material bisector, use the same test with the additional assumption that the transverse coordinate ratio is at least $r$. Before any perturbation, the smaller absolute coefficient is at least $kr/\sqrt{1+r^2}$ and the sum of the absolute coefficients is at least $k(1+r)/\sqrt{1+r^2}$. A perturbation of size $E$ lowers these by at most $E$ and $\sqrt2 E$, respectively. If the two resulting coefficients are $a\ge b'\ge0$, the centered band of width $W$ misses at least $q^2/(ab')$, with $q=\max(0,\min(b',(a+b'-W)/2))$. This follows from the two triangular portions of the square outside the band. Also $ab'\le(k+E)^2/2$. These bounds sharpen the tail for the alleged bisector-near unit slab. If the transverse ratio test excludes $r$, the direction $\widehat h$ of the first-turn gradient stays within one oriented material sector throughout this turn. This uses continuity and the disjointness of the open sectors, also when $r=1$.

## Exact calculation

The checker represents angles by rational half-angle parameters, encloses pitch and roll by outward integer bounds, and integrates tail bounds at left endpoints. Every pass tests actual necessary inequalities for the original passage. The final calculation uses the mixed-window inequality with the proved pitch and sector limits and the larger compulsory angle set allowed by that sector. For $T=5/2$ and the compulsory range of $K_4$ it gives the following rational bounds.

| Yaw, roll, pitch denominators | Pitch upper limit | Integral under the excluded sector | Integral under the remaining orientations |
| --- | ---: | ---: | ---: |
| 267, 223, 541 | $3281/25000$ | $779922563/312500000$ | $249739153/100000000$ |
| 259, 227, 523 | $6501/50000$ | $623779201/250000000$ | $62440983/25000000$ |

The integrals in each row are strictly below $5/2$. The two calculations use sixteen and seventeen refinement passes, respectively, with sector ratio $r=4/5$. The final unconditional bound is the threshold. The smaller rational integrals depend on the contrary hypothesis $V>5/2$. The argument covers passages where the body reaches both exterior arms at once, since the poses in the certificate are all forced before or at the first height-five crossing.

```sh
python3 results/orourke-3d-sofa/upper/poses/first_turn.py
python3 results/orourke-3d-sofa/upper/poses/first_turn.py --angle-den 259 --roll-den 227 --pitch-den 523 --sweeps 17
```

## Distant turns

For $M\ge6$, a separate check uses the longer set of compulsory yaws at the first height-seven crossing. With angle, roll and pitch denominators $256,256,512$ and sixteen passes at $T=5/2$, the pitch bound is $6543/50000$. The excluded-sector integral is $6237986483/2500000000$ and the integral for the remaining orientations is $193065069/78125000$. Both are below the assumed threshold, giving $V^*(K_M)\le5/2$ in the stabilized problem. [Length comparison](SEPARATION.md)

```sh
python3 results/orourke-3d-sofa/upper/poses/first_turn.py --length 6 --angle-den 256 --roll-den 256 --pitch-den 512
```

## A bound for the relaxed supremum at length four

The main certificate also works at clear length $3999/1000$. At yaw denominator 267 the largest late half-angle index is 141 with the full square width and 142 with sector ratio $4/5$, for both $d=3999/1000$ and $d=4$. The tests defining the additional angle sets are strict rational comparisons. They give identical sets at these two lengths and include every selected angle for any intermediate or greater length. The diameter bound applies throughout this range, and the rest of the computation depends on the angle sets alone. Thus $V(M)\le5/2$ already for all $M\ge3999/1000$. Taking the left limit at four proves the same bound for the maximum $W(4)$ in the relaxation to compact connected continua of poses. [The left-limit theorem](../extremal/RELAXATION.md)

```sh
python3 results/orourke-3d-sofa/upper/poses/first_turn.py --length 3999/1000
```

## Transverse area during an axial twist in an elbow

Suppose the transported longitudinal axis stays in the bending plane during a part of a passage. The material normal of the unit slab perpendicular to that plane then has longitudinal component zero. At each such time the entire transverse projection of the body lies in a unit strip with that normal. A continuous rotation of this normal through a material angle $\phi\in[0,\pi/2]$ therefore constrains the same transverse footprint at every angle in the arc. Assume the arc starts along one of the material square axes. The largest possible footprint area under these strip restrictions and the original unit square is exactly
$$
\frac12+\frac\phi4+\frac12\tan\left(\frac\pi4-\frac\phi2\right).
$$
The statement concerns the strip restrictions alone. In a complete passage the longitudinal sections also satisfy the elbow windows. For a quarter-turn of this single normal the area cap is $1/2+\pi/8$.

For any such footprint $D$, take $(D-D)/2$. This cancels all strip offsets and keeps the set inside the centered unit square. Brunn–Minkowski gives $|D|\le|(D-D)/2|$. The largest possible centered set is the intersection of the centered strips, and that intersection is itself attainable for these restrictions. In polar angle modulo $\pi$ its maximum radius is half the secant of the distance to the nearest allowed normal. On the normal arc the squared radius contributes $\phi/4$ to the area. There are two gaps between allowed normals, of respective lengths $\pi/2-\phi$ and $\pi/2$, since the unit square supplies both axes. A gap of length $d$ contributes $2(1/4)\int_0^{d/2}\sec^2\theta\,d\theta=\tfrac12\tan(d/2)$. Adding these contributions gives the formula. For a section tail one may intersect the same centered set with the other affine bands, using the half-difference of that tail in place of the whole footprint.

### Adding a pure planar first bend

Consider the class in which the first bend is purely planar around the world axis perpendicular to its plane, and the second bend has the single-normal arc of angle $\pi/2$ just described. The first phase must complete a planar passage of the material projection. In this class $V<21/10$. The proof uses the [planar moving-sofa area theorem](https://arxiv.org/abs/2411.19826).

In material coordinates $(s,u,v)$ the planar projection in $(s,u)$ is a connected planar sofa. Let $w(u)$ be its longitudinal section length. Then $\int w\le K=111/50$ by the planar area theorem, and $w\le2\sqrt2$ by the two windows at projected yaw $45^\circ$. Write $d(u)$ for the $v$-length of the transverse footprint. Fubini bounds the volume by $\int w(u)d(u)du$. Taking the convex hull of the footprint preserves all its strip restrictions and increases $d$. The resulting chord length is concave on the projection interval. Among densities $0\le w\le2\sqrt2$ of mass at most $K$, its integral is greatest by filling the largest chord lengths first. Since the chord superlevel sets are intervals, this gives at most $2\sqrt2$ times the area of the footprint in a strip $u\in I$ of width $K/(2\sqrt2)$. Ties can be filled by extending the selected interval. The half-difference argument centers this additional strip at the same time as the rotating strips.

Put $s_0=K/(4\sqrt2)$. The centered footprint has chord length $1/2+\sqrt{1/4-u^2}$ at each $|u|\le1/2$. Integration over $[-s_0,s_0]$ now gives
$$
V\le 2\sqrt2\left(s_0+s_0\sqrt{1/4-s_0^2}+\tfrac14\arcsin(2s_0)\right)<21/10.
$$
For the last comparison, $0.3924<s_0<0.393$ gives $\sqrt{1/4-s_0^2}<0.31$. Also $\arcsin(2s_0)<0.91$ since the four-term alternating lower bound for $\sin(0.91)$ exceeds $0.786$. With $\sqrt2<1.4143$ the upper expression is bounded by $2.8286(0.393\cdot1.31+0.91/4)<2.1$.

### A narrower bound from the planar section spans

If the pure planar first bend sweeps every yaw from zero to $\pi/2$, the same class satisfies $V<257/125=2.056$. The extra restriction bounds the area of its planar projection in every transverse interval of a given length.

At yaw $45^\circ$ the outer span $D(u)$ has absolute transverse slope two, and each window has length $\sqrt2$. If a planar section of length $w(u)$ exceeds $\tau\in(2,2\sqrt2)$, the [exact line-section envelope](JOINT_TURNS.md#exact-envelope-for-a-single-longitudinal-section) bounds its span by $P(\tau/2)$, where $P(m)=m+m/\sqrt{m^2-1}$. Both windows contribute. The outer-endpoint inequalities therefore give $\tau<D(u)<P(\tau/2)+2\sqrt2-\tau$. Dividing the length of this permitted range by two bounds the transverse measure of the tail by
$$
g(\tau)=\sqrt2-\frac{3\tau}{4}+\frac{\tau}{2\sqrt{\tau^2-4}}.
$$
Hence every transverse interval of length $p$ carries at most
$$
K(p)=2p+\int_2^{2\sqrt2}\min(p,g(\tau))\,d\tau
$$
of planar area. The function $g$ decreases from infinity to zero, so $K$ is increasing and concave, with derivative $U(p)$ solving $g(U(p))=p$. At $p=0$ take $U(0)=2\sqrt2$. The planar area theorem additionally gives the cap $111/50$, so write $A(p)=\min(111/50,K(p))$.

As above replace the transverse footprint by its convex hull and let $d(u)$ be its other-coordinate chord length. For each level $t$, the points with $d(u)>t$ are an interval of length $p_t$. Integrating the planar area bounds in $t$ gives
$$
V\le \int_0^1 A(p_t)\,dt=\int_0^1 A'(p)d^*(p)\,dp,
$$
where $d^*$ is the decreasing rearrangement of the chord length by rank on $[0,1]$. For every rank $p$ its cumulative integral is bounded by that of $d_0^*(p)=(1+\sqrt{1-p^2})/2$. In fact the largest chord lengths in the convex footprint can be selected on an interval of length $p$, and its half-difference lies in the centered footprint restricted to $|u|\le p/2$. Since $A'$ decreases and is nonnegative, integrate the cumulative inequalities over the superlevels of $A'$ to obtain
$$
V\le \int_0^1 A'(p)d_0^*(p)\,dp.
$$

The [integer check](poses/weighted_planar.py) proves $K(449/500)>111/50$ by a lower sum on the decreasing function $\min(p,g)$. Thus $A'$ vanishes beyond that rank. Below it use $A'\le U$. The product $U(p)d_0^*(p)$ decreases, so summing its upper values at 4096 left endpoints bounds the last integral by $42085746408620968320607/20480000000000000000000<257/125$. Each root is bracketed by rational bisection with outward square roots. This argument uses the pure planar first sweep and the quarter arc of the transverse slab normal in the second bend.

```sh
python3 results/orourke-3d-sofa/upper/poses/weighted_planar.py
```

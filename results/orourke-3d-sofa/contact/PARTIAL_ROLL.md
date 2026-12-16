# Two planar Hammersley sweeps with any intervening axial roll

For the class below, every connected or disconnected body has volume **strictly less than $15/8=1.875$**. The [connected $K_4$ witness](../README.md) exceeds this by 0.0065284764…. Thus the two planar Hammersley sweeps cannot reach the record, even when the roll angle, both radii and the relative longitudinal placement are chosen freely.

The longitudinal material axis at the end of the first sweep and at the start of the second points along the straight tube. The first material footprint lies in an extrusion of $H_r$ with the planar transverse coordinate along the first bending plane. The corresponding footprint for the second bend lies in an extrusion of $H_{r'}$ in the second bending plane. The two radii are in $[0,1]$. Between sweeps the whole body stays in the square tube, the longitudinal axis stays parallel to it, and its roll angle varies continuously. Arbitrary shifts, either longitudinal direction and either sign of the planar transverse coordinates are allowed. This class contains the two classical cuts and all intermediate distributions of axial rotation in the straight section. It excludes the simultaneous bend and twist used by Tang. [Definition of $H_r$ and the complete planar sweep](STRAIGHT_ROTORS.md)

## The square orientations seen during the roll

In material transverse coordinates, let $u,u'$ denote normals for the two planar transverse coordinates, with acute unoriented angle $\delta\in[0,\pi/2]$. With zero roll these normals are perpendicular. A full quarter-roll makes them parallel. Choose coordinates with $u$ at angle zero and $u'$ at angle $\delta$. At the initial seam the square wall normal corresponding to the first bend is $u$. At the other seam the same physical wall is perpendicular to the second bending plane and hence its material normal is perpendicular to $u'$. Continuity therefore forces the square to see all orientations from $\delta-\pi/2$ to $0$, or an arc at least a quarter-turn long. In the latter case every square orientation occurs.

Let $C_\delta$ be the intersection of the **centered unit squares** on the specified arc. For any transverse footprint $D$ that fits all these squares after arbitrary translations, $(D-D)/2\subseteq C_\delta$. Indeed each square is convex and centrally symmetric, so taking half the difference eliminates its translate. The plane Brunn–Minkowski inequality gives $|D|\le |(D-D)/2|\le|C_\delta|$ for every compact footprint.

The allowed wall normals modulo $\pi$ cover $[\delta-\pi/2,0]\cup[\delta,\pi/2]$. Put $a=\delta/2$ and measure polar angle $\phi$ from the bisector of $u,u'$. Within a quadrant, the radial bound of $C_\delta$ is $1/2$ except in the angular gaps $0\le\phi<a$ and $\pi/2-a<\phi\le\pi/2$, where it is half the secant of the distance to the nearest allowed normal. Integrating the squared radius gives
$$
 |C_\delta|=\pi/4+\tan a-a .
$$
In particular this area increases monotonically in $a$. The set is symmetric under the reflection interchanging $u$ and $u'$.

## Two volume inequalities

The global footprint estimate of [the quarter-roll proof](STRAIGHT_ROTORS.md) used $|D|\le\pi/4$ and $d(y)\le1$. Replacing the first upper bound by $|C_\delta|$ gives
$$
 V\le U_*+2(\tan a-a),\qquad
 U_* = \pi/2+2\arctan(2/\pi)-4\pi/(4+\pi^2).
 \tag{1}
$$

A second bound retains the width at each longitudinal station $s$. The transverse interval cut out by $H_r$ has length
$$
h_r(s)=\begin{cases}
  1-\sqrt{r^2-s^2},&|s|\le r,\\
  \sqrt{1-(|s|-r)^2},&r\le |s|\le r+1,\\
  0,&|s|\ge r+1 .
\end{cases}
$$
Let $h=h_r(s)$, $k=h_{r'}(\pm s+s_0)$ for the second sweep. Write $F_s$ for the body's transverse section and $S_u(h)=\{p:|p\cdot u|\le h/2\}$. Its centered half-difference body lies in $C_\delta\cap S_u(h)\cap S_{u'}(k)$. Thus
$$
 |F_s|\le A(h,k),\qquad A(h,k)=|C_\delta\cap S_u(h)\cap S_{u'}(k)|.
$$
The reflection noted above gives $A(h,k)=A(k,h)$. For $h\le k$, the nonnegative area inside $C_\delta$ belonging to both $S_u(k)\setminus S_u(h)$ and $S_{u'}(k)\setminus S_{u'}(h)$ equals $A(k,k)-2A(h,k)+A(h,h)$. Consequently $A(h,k)\le(A(h,h)+A(k,k))/2$, also when $k<h$. If $\delta>0$, two strips of width $h$ intersect in a parallelogram of area $h^2/\sin\delta$. Integrating over $s$ gives
$$
 V\le \max_{0\le r\le1}\int_{\mathbb R}
          \min\{|C_\delta|,h_r(s)^2/\sin\delta\}\,ds.
 \tag{2}
$$
All bounds hold without an assumed alignment of the two notch centers.

The exact squared-thickness integral and its maximum are
$$
 I(r)=\int h_r^2 = \frac43+2r-\pi r^2+\frac43r^3,\qquad
 I_* = I\!\left(\frac{\pi-\sqrt{\pi^2-8}}4\right)
 =1.7187170952\ldots .
$$
The integral follows by integrating each of the two pieces, and the derivative $2-2\pi r+4r^2$ changes from positive to negative at the indicated root (its other root is above one).

For the **zero-roll subclass** this value is sharp. At $\delta=\pi/2$ condition (2) gives $V\le I_*$. With both radii equal to the maximizing radius, take the full body cut out by $(s,y)\in H_r$ and $(s,1-z)\in H_r$ in material coordinates $(s,-y,z)$. Its sections are squares of side $h_r(s)$ and its volume is $I_*$. The continuous planar sweep in the other note puts this body at $(y,1+r+s,z)$. Slide it along the middle to $(y,5-r+s,z)$ and replay the cyclic copy of the first sweep with transverse material coordinates $y'=1-z,z'=y$. This supplies both bends of $K_4$ with no intermediate roll. The square sections are connected, positive on $|s|<1+r$, and have a continuous center; the union is path-connected. At $r=2/\pi$ the same integral recovers O'Rourke's published $4(8+\pi^3)/(3\pi^3)$.

For general planar quarter-turn profiles, the no-roll objective has an exact [reduction to a single planar squared-section functional](NO_ROLL.md). The restricted computation above evaluates that functional on the Hammersley family.

## Uniform comparison with the record

Use $q=\tan a$, so $\sin\delta=2q/(1+q^2)$. Three estimates cover the entire interval.

1. For $q\le1/2$, (1) gives $V\le U_*+1-2\arctan(1/2)=1.8712874177\ldots$.
2. For $1/2\le q\le2/3$, one has $\sin\delta\ge4/5$ and $|C_\delta|\le\pi/4+2/3-\arctan(2/3)<7/8$. Use $5h_r^2/4$ for the center $|s|\le r$ in (2). On the two ends the cap gives
$$
 2\int_0^1\min\{7/8,(5/4)(1-v^2)\}\,dv
 =\frac53\big(1-(3/10)^{3/2}\big).
$$
The crossover is $v=\sqrt{3/10}$. The resulting bound is
$$
 V\le (5/4)(I_*-4/3)+(5/3)\big(1-(3/10)^{3/2}\big)
 =1.8745350902\ldots .
$$
3. For $q\ge2/3$, $\sin\delta\ge12/13$ and (2) gives $V\le13I_*/12=1.8619435198\ldots$.

The [exact rational check](rotor_check.py) proves all three bounds strictly below $15/8$, independently of their displayed decimal expansions. The comparisons use Machin’s identity, $333/106<\pi<355/113$, lower alternating-series bounds for arctangent, and a rational enclosure of the maximum of a cubic. The only computation over roll angles in this proof is the preceding analytic three-interval split.

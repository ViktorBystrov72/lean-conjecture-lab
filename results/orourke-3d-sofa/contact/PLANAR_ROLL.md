# An area kernel for arbitrary separated planar sweeps

**Theorem.** Suppose a passage consists of two planar sweeps, with a continuous axial roll inside the middle square tube joining them. In each sweep the longitudinal material axis rotates in the bending plane, the material direction perpendicular to that plane remains fixed, and the two end poses have their longitudinal axes along the two arms. Translations and angular backtracking within the phases are allowed. The volume satisfies
$$
V\le \frac{8763728112648923}{4180377600000000}<\frac{2097}{1000}.
$$
The planar footprints may be arbitrary compact connected planar sofas. The result uses the planar area bound from Baek's theorem and the earlier squared-section bound. [Squared-section certificate](THREE_POSES.md) · [Baek's planar theorem](https://arxiv.org/html/2411.19826v1#Ch1.S1.Thmtheorem1)

## The transverse area kernel

Let $u,u'$ be the unit transverse material directions of the two planar footprints and let $\delta\in[0,\pi/2]$ be their acute unoriented angle. On each material station $s$, take the interval between the two extremes of each planar fiber and write $h(s),k(s)$ for the interval lengths. These filled planar profiles still have ordinary planar passages, by the normalization argument below.

The roll forces the square orientations on the arc of length $\pi/2-\delta$ used in the [centered square intersection](PARTIAL_ROLL.md#the-square-orientations-seen-during-the-roll). If the actual roll uses the other direction and traces at least a quarter-turn, that arc is also available modulo the quarter-turn symmetry. Write $C_\delta$ for the centered intersection on this arc and $S_u\!(h)=\{w:|w\cdot u|\le h/2\}$. A material section $E_s$ has its centered half-difference in $C_\delta\cap S_u\!(h(s))\cap S_{u'}\!(k(s))$, even when the translations of the square and the two intervals vary. Thus
$$
|E_s|\le A_\delta(h,k)
    = |C_\delta\cap S_u\!(h)\cap S_{u'}\!(k)|.
$$
Reflection interchanges the two directions. For $h\le k$, the part of $C_\delta$ in the two differences $S_u\!(k)\setminus S_u\!(h)$ and $S_{u'}\!(k)\setminus S_{u'}\!(h)$ has nonnegative area. Expanding its indicator and using the reflection gives
$$
A_\delta(h,k)\le \tfrac12\big(G_\delta(h)+G_\delta(k)\big),\qquad
G_\delta(h)=A_\delta(h,h).
$$

The equal-width kernel has a closed form. Put $a=\delta/2$, $r=\tan a$, $S=\sin\delta$, $C=\cos\delta$, and
$$
F(h)=\tfrac12\big(h\sqrt{1-h^2}+\arcsin h\big).
$$
For $0<\delta<\pi/2$ and $0\le h\le1$,
$$
G_\delta(h)=
\begin{cases}
h^2/S,&0\le h\le r,\\[2pt]
\big(h-\tfrac r2(1+h^2)\big)/C,&r\le h\le S,\\[2pt]
F(h)-a+\tfrac r2(1+h^2),&S\le h\le1.
\end{cases}
$$
At $\delta=0$, use $G_0=F$. At $\delta=\pi/2$, use $G_{\pi/2}(h)=h^2$.

Measure polar angle $\phi$ from the bisector of $u,u'$. The intersection of the centered equal-width strips has radial bound $h/(2\cos(\phi-a))$ in $0\le\phi\le\pi/2$. The radius of $C_\delta$ is $\tfrac12\sec(a-\phi)$ on $[0,a]$, $\tfrac12$ on $[a,\pi/2-a]$, and $\tfrac12\sec(\phi-(\pi/2-a))$ on the remaining interval. The region is invariant under reflection in both bisectors, so its area is twice the integral of its squared radius on the quadrant.

For $h\le r$, the strip bound holds throughout and gives the parallelogram area $h^2/S$. For $r<h<S$, set $t=\phi-(\pi/2-a)$ on the last interval. The switching equation is $h=S-C\tan t$, with $t_*$ in $[0,a]$. The integrated strip radius up to $\phi_*=\pi/2-a+t_*$ and cap radius thereafter give
$$
\frac{h^2}{2}\big(\tan(\phi_*-a)+r\big)+\frac{r-\tan t_*}{2}
=\frac{h-\tfrac r2(1+h^2)}{C}.
$$
Here $\tan(\phi_*-a)=(C+S\tan t_*)/h$ and $S-Cr=r$. For $h\ge S$ the switch is at $\phi_*=a+\arccos h$ in the middle interval. Integrating the squared radius on both sides gives $F(h)-a+r(1+h^2)/2$. The formula at zero angle also follows by integrating a single strip in the diameter-one disk.

## A uniform cubic inequality at smaller separation angles

Let $\delta_0=\arcsin(9/10)$. For $0\le\delta\le\delta_0$,
$$
G_\delta(h)\le h-h^3/7\qquad(0\le h\le1).
$$
In the first range $G_\delta(h)/h\le r/S=(1+r^2)/2<6/7$, using $r\le r_0=\tan(\delta_0/2)<627/1000$. In the second range $h+1/h$ decreases up to one, so $G_\delta(h)/h$ is at most its value at $h=S$. This value is $(2+C)/(2(1+C))\le6/7$ since $C\ge\sqrt{19}/10>2/5$. In either range $6h/7$ is below the stated cubic bound.

For fixed $h$ in the third range the expression is convex in $r$, because its only nonlinear term in $r$ is $-\arctan r$. Its maximum is at $r=0$ or at the largest permissible $r$. At zero use $F(h)=\int_0^h\sqrt{1-z^2}\,dz\le h-h^3/6$. If $h\le9/10$, the other endpoint is the boundary $h=S$ and the second-range estimate applies. If $h\in[9/10,1]$, the other endpoint is $r_0$. On this interval put
$$
J(h)=h-h^3/7-F(h)+\arctan r_0-\tfrac{r_0}2(1+h^2).
$$
On $[9/10,1)$ the derivative $J'(h)$ is increasing, since
$$
J''(h)=\frac{h}{\sqrt{1-h^2}}-\frac67h-r_0
      >\frac{9/10}{11/25}-\frac67-\frac{627}{1000}>0.
$$
Its limit at one is $4/7-r_0<0$, using $r_0>5/8$. Hence $J(h)\ge J(1)>0$. For the final endpoint use $\pi/4<11/14$ and the alternating arctangent series at $5/8$ to get
$$
G_{\delta_0}(1)
<\frac{11}{14}+\frac{627}{1000}
 -\left(\frac58-\frac{(5/8)^3}{3}+\frac{(5/8)^5}{5}-\frac{(5/8)^7}{7}\right)
<\frac67.
$$

## Retaining both tapers of the planar diagonal

Consider either planar footprint. Its initial transverse width is at most one. A continuous lifted angle starting at zero must first reach one of $\pm\pi/2$. If it reaches the negative angle first, the negative diagonal bounds its area by $\sqrt2$ as in the squared-section certificate. The solid has width at most one in the unused transverse direction of that sweep, so this bounds its volume and proves the theorem in this case.

In the positive case keep the subpath from the last angle-zero time before the first angle-$\pi/2$ time. Its angles lie in the closed yaw quadrant. At either endpoint any feasible translation of that orientation can be joined to the canonical pose with maximum $x=1$ and minimum $y=0$. Increase $x$ and decrease $y$ to those extremal positions, preserving all outer and reentrant inequalities. At angle zero the material width bound also supplies a placement wholly in the horizontal arm, and at $\pi/2$ it supplies a placement wholly in the vertical arm. Connect those placements to their canonical poses by the same rule. This yields a planar passage staying in the quadrant, including the endpoint translations. At every such pose the mask in a fixed longitudinal fiber is an interval. Filling the planar profile inside each of its fibers therefore preserves the entire constructed passage, compactness and connectedness. [Interval-fill argument](NO_ROLL.md#filling-transverse-intervals-along-the-entire-motion)

At the compulsory positive diagonal use a longitudinal origin for which the necessary window is
$$
|s|+d-\sqrt2\le u_{\rm mat}\le |s|+d,\qquad 0\le u_{\rm mat}\le1 .
$$
If $d<0$ a compact connected footprint is confined to one component of the mask. Its area and the solid's volume are at most $\sqrt2$, by integrating along the planar transverse coordinate. For $d\ge0$, on each half of the $s$ axis use $w=|s|+d$ and extend the length function by zero where the image is missing. Each of the two resulting functions satisfies
$$
0\le h\le H(w)=\min(w,1,\Lambda-w),\qquad
0\le w\le\Lambda,\qquad \Lambda=29/12>1+\sqrt2 .
$$
Both tapers follow from the window, including the one near $w=0$. Let $A$ be the integral of $h$ on the two copies of this interval. For $0\le A\le111/50$, choose $t\in[0,37/60]$ so that $2\Lambda t-2t^2=A$. On each copy the function $\psi=\min(t,H)$ minimizes $x^3-3t^2x$ pointwise on $0\le x\le H$. Its total integral is $A$. Integrating therefore gives
$$
\int h^3\ge\int\psi^3=2\Lambda t^3-3t^4.
$$
Equality in the numerical relation $A=111/50$ occurs at $t=37/60$. This moment bound uses only the diagonal window and the area of the footprint. [Lean scalar inequalities](PlanarRoll.lean)

Baek's planar theorem applied to the filled footprint gives $A\le111/50$. For either filled footprint, $A-(2\Lambda t^3-3t^4)/7$ increases with $t\in[0,37/60]$, since its derivative is $(2\Lambda-4t)(1-3t^2/7)>0$. Applying the cubic kernel bound gives the preliminary upper bound $192331513/90720000$ for $\delta\le\delta_0$.

## A sharper integral using the disk strip

Two further pointwise consequences of the same kernel formula hold for $\delta\le\delta_0$:
$$
G_\delta(h)\le F(h)\quad(0\le h\le4/5),\qquad
G_\delta(h)\le h-h^3/6\quad(0\le h\le9/10).
$$
In the first two ranges of the formula, $G_\delta(h)\le6h/7$. For $h\le4/5$, the identity
$1-\sqrt{1-z^2}=z^2/(1+\sqrt{1-z^2})$ gives $F(h)\ge h-5h^3/24\ge13h/15$. For $h\le9/10$, one has $6h/7\le h-h^3/6$. In the third range, use convexity in $r$ between zero and the boundary $h=S$. At zero, $G_\delta(h)=F(h)\le h-h^3/6$, and at that boundary the second-range bound applies.

Fix $t=37/60$ and $\lambda=F'(t)=\sqrt{1-t^2}>787/1000$. For $h\le4/5$ and $h\le H(w)$, concavity of $F$ gives
$$
G_\delta(h)-\lambda h\le F(\psi)-\lambda\psi,\qquad
\psi=\min(t,H(w)).
$$
For $h\ge4/5$, the comparison point is $\psi=t$. On $[4/5,9/10]$, use $(1-\lambda)h-h^3/6$ as an upper bound, which decreases on that interval. On $[9/10,1]$ use $(1-\lambda)h-h^3/7$, also decreasing there. Their values at the respective left endpoints are bounded above by $319/3750$ and $6129/70000$, both strictly below $F(t)-\lambda t$. To see the last comparison, integrate by parts and use
$$
F(t)-\lambda t=\int_0^t\frac{z^2}{\sqrt{1-z^2}}\,dz
 \ \ge\ \frac{t^3}{3}+\frac{t^5}{10}+\frac{3t^7}{56}.
$$
The integrand bound uses $(1-x)(1+x/2+3x^2/8)^2\le1$ at $x=z^2$.

Integrating the pointwise inequality and using $\int h\le111/50=\int\psi$ proves $\int G_\delta(h)\le\int F(\psi)$. The latter equals
$$
U=2\Lambda F(t)-\frac43\bigl(1-(1-t^2)^{3/2}\bigr).
$$
Indeed the integral is $4\int_0^t F(w)\,dw+2(\Lambda-2t)F(t)$ and integration by parts gives the formula. For a rational bound use $\sqrt{1-x}\le1-x/2-x^2/8-x^3/16$ on $[0,1]$, verified by squaring the positive right side. Then $F(h)\le h-h^3/6-h^5/40-h^7/112$. On the two copies of the diagonal window, $\int\psi^m=2\Lambda t^m-\frac{4m}{m+1}t^{m+1}$ for $m\ge1$. The resulting bound on $U$ is $8763728112648923/4180377600000000<2097/1000$.

At $\delta\ge\delta_0$, the two strips give $G_\delta(h)\le h^2/\sin\delta$. The squared-section estimate for the two passing footprints gives $V\le(15/8)/(9/10)=25/12<2097/1000$. Thus the whole separated planar class with axial roll has volume below $2097/1000$. [Lean scalar comparisons](PlanarRoll.lean)

## An exact variational reduction for the separated class

For $M\ge4$, the supremum in this class is the supremum of the volumes of the largest connected components of
$$
C(P,Q,D,\gamma)=
\{(s,v):v\in D,\ (s,u\cdot v)\in P,\ (s,u'\cdot v)\in Q\}.
$$
Here $P,Q$ range over compact connected planar passing profiles with filled transverse fibers and positive yaw-quadrant passages. Material translations of each profile are allowed. The first seam uses the frame after a positive planar quarter-turn, with its longitudinal direction along the world middle axis. The direction $u$ is the first planar transverse direction. For $\gamma\in[-\pi,\pi]$, let $u'$ be the material pullback of the second planar transverse direction after rolling that frame by $\gamma$. The set $D$ is a compact convex transverse set with width at most one along both square normals throughout the prescribed roll from zero to $\gamma$. The formula retains the absolute centers of both profile fibers and the same set $D$ at every station.

For the upper comparison, take the two projections of a passing body and the convex hull of its entire transverse projection as $D$. Positive quadrant subpaths and the endpoint normalization preserve the two filled profiles. A planar phase that uses a negative-slope diagonal has volume at most $\sqrt2$, which is below the volume of the explicit positive two-sweep example. Phases with a positive lifted quadrant and an oppositely directed final axis must also pass a negative-slope diagonal before reaching that final axis. Any continuous axial roll between the seam frames either covers the indicated short roll, or covers a full interval of square orientations through at least a quarter-turn. In either event $D$ satisfies the required width inequalities. The body lies in one component of $C(P,Q,D,\gamma)$. [Explicit positive two-sweep example](PARTIAL_ROLL.md#two-volume-inequalities)

For the lower comparison, let a component of $C(P,Q,D,\gamma)$ be the material body. During its first sweep, use the planar path of $P$ and a fixed translation in the perpendicular world coordinate. The width of $D$ in the initial square supplies the latter translation. Each planar profile has diameter below five by the compulsory-diagonal argument, so the two planar paths may be clipped to the corner height ranges as in the no-roll construction. In the second sweep, use the planar path of $Q$ in the upper bending plane and its fixed perpendicular translation, available by the final square width of $D$.

The body fits the middle square tube at both seams. At every roll angle, translate the carried $D$ into the square by its two coordinate minima. These minima depend continuously on the angle. Choose one longitudinal offset that places the full material span in $[0,M+2]$ during the roll. The span is below five and stays fixed during that roll. At each seam, interpolate the translations within the square tube from the planar placement to the roll placement. Both endpoints of each interpolation put the same oriented body inside the tube, whose convexity gives all intermediate positions. This supplies a continuous rigid passage for the whole component. [Clipping and seam translations](NO_ROLL.md#why-clear-length-four-suffices-for-the-converse)

Each station of $C$ has a convex transverse fiber, as the intersection of $D$ and two planar strips. Its components therefore correspond to the interval components of its longitudinal projection, including singleton stations. This follows from compactness and the connected-fiber projection argument. The variational reduction leaves the optimization over the planar profiles, roll angle, and common translated footprint open. The area kernel above supplies an exact relaxation of the last optimization.

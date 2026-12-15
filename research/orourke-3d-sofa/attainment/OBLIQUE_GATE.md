# A lower threshold cannot have the planar branch

Use the assumptions of [the profile theorem](THRESHOLD_PROFILES.md)
and write $X,y=Y-1,U$ for coordinates in row $j$.

**Theorem.** At any lower threshold contact, no active foreign
gate branch has inward unit normal $(-a,b,0)$ with $a,b>0$.
This includes branches of a tied gate.

**Consequence.** At least two distinct lower threshold contacts
with oscillating height profiles have a foreign tie and a
[normal certificate](THRESHOLD_NORMALS.md). Indeed this is the
remaining alternative in [the cap theorem](THRESHOLD_CAPS.md).
The result needs a free low point in row $i$ only. It is conditional
on the other hypotheses of the profile theorem. It does not resolve
the general existence of a continuous maximizing passage.

The [planar branch argument](PLANAR_GATE.md) and the
[backward section bound](BACKWARD_GATE.md) reduce the proof to
$a>.8$ and a negative companion coefficient. We use a second
pose, with a prescribed ratio $3/4$ of longitudinal projections.
The proof below includes a finite calculation with the
[integer checker](oblique_gate_check.cpp). It uses
$V>v=1.9294$ by [the lower bound](BOLT_EXTENSION.md).

## An angle between any two enclosing tubes

Suppose two unit square tubes containing the material have axes
forming angle $\theta$. Then
$$
                          V |\sin\theta|\le 1.                  \tag{1}
$$
For nonparallel axes slice perpendicular to a common unit normal
of the two axes. At each level the sections of the tubes are strips
of widths $f_1,f_2$ coming from sections of their unit squares.
Their intersection has area $f_1 f_2/|\sin\theta|$. Each width
function, up to translation, is the density of a unit projection
of a uniform unit square. For absolute projection coefficients
$c\ge d\ge0$ the plateau has length $c-d$ and height $1/c$,
and the two linear ramps have length $d$ each. Thus
$$
                 \int f_i^2=1/c-d/(3c^2)\le1 .
$$
Indeed $3c(1-c)\le d$ follows by squaring from
$9c^2(1-c)\le4/3\le1+c$. The formula also holds for $d=0$.
Cauchy-Schwarz proves (1).

## A compulsory oblique pose

Use the [normalized rotation labels](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md#two-tests-on-rotations).
For $j=2$ first reverse the corridor by the proper isometry
$(x,y,z)\mapsto(1-z,M+2-y,1-x)$ and exchange the marks.
The increasing material axis of row $j$ is now the longitudinal
axis of the middle tube at the limiting switch. Write
$(w_x,w_y,w_z)$ for this transported unit vector at any rotation.

Every compatible unit slab has absolute axial coefficient
at most $1/V<.52$ by integration along the material tube.
On the lower label $w_x+w_y$ never vanishes. Otherwise
$|w_x|=|w_y|=\sqrt{1-w_z^2}/\sqrt2$. Orient a line in this
direction with increasing world $x$ and decreasing world $y$.
In the outer bounds $x\le1$, $y\ge0$, both inner alternatives
give terminal subintervals at the same end. Each has length at
most $\sqrt2/\sqrt{1-.52^2}<v$, a contradiction by integration.
The analogous nonzero sum on the upper label is $w_y+w_z$.
At an overlap the two sums have the sign of $w_y$, by (1)
for the middle tubes. Their signs give a continuous sign on the
whole connected trace, positive at the limiting switch.

The component of the entrance mark within the lower label meets
the upper label. Otherwise a clopen neighborhood of this component
in the compact lower label would miss the overlap, separating the
trace. At the entrance $w_x\ge\sqrt{1-.52^2}$ by (1) and the
sign just proved. At the overlap $w_y\ge\sqrt{1-.52^2}$.
Therefore some lower pose on this component has
$$
          w_x=4\lambda/5,\quad w_y=3\lambda/5,\qquad
                        \lambda=\sqrt{1-w_z^2}.
$$
Indeed $4w_y-3w_x$ changes sign. Both arms must be used at
this pose. If one arm sufficed the material would be in a
second square tube with sine of the angle at least $3/5$,
contrary to (1). Connectedness of the material implies that
the two closed arm tests hold together at some point.

Put $x'=X-1/2$, $u'=U-1/2$. For a unit pair $(C,S)$ set
$j'=Cx'+Su'$ and $v'=-Sx'+Cu'$. The world coordinates of
the bending plane are linear combinations of
$R=\lambda y+p v'$ and $j'$, up to translations. Choose $j'$
along the world direction $(-3,4,0)/5$, perpendicular to the
transported axis. The form along $(4,3,0)/5$ has axial
coefficient $\lambda$ and transverse part $p v'$ for a signed
$p$ with $p^2=1-\lambda^2$. The remaining form is
$Z=py-\lambda v'$ up to translation and sign. This argument
allows either transverse coordinate convention and $p=0$.

Divide the world $x$ and negative world $y$ forms by their
positive absolute axial coefficients and omit additive constants.
In the resulting coordinates the forms, maxima and widths are
$$
 \begin{aligned}
 F&=(R-3j'/4)/\lambda,& A&=\max F,& c_F&=5/(4\lambda),\\
 G&=(-R-4j'/3)/\lambda,& B&=\max G,& c_G&=5/(3\lambda).
 \end{aligned}
$$
Thus throughout the body
$$
 F\le A,\quad G\le B,\quad Z_0\le Z\le Z_0+1,\qquad
                    F\ge A-c_F\ \text{or}\ G\ge B-c_G.         \tag{2}
$$
At the common point in both arms add the two lower bounds.
This yields
$$
              A+B\le c_F+c_G+\frac{25(|C|+|S|)}{24\lambda}.    \tag{3}
$$

## Witnesses of the backward gate

We continue in the [reflected convention](BACKWARD_GATE.md#coordinates)
in which $q=-s(bX+ay)+dU$, $h=d(bX+ay)+sU$, $s,d>0$.
Use parameters
$$
 \begin{aligned}
 r&=a/b,& u&=1/r,& L&=\sqrt{1+r^2}=1/b,\\
 m&=d/(sa),& k&=m/(1+u^2),& H&=\sqrt{1+mk}=1/s,\\
 g&=\sqrt{1+u^2+m^2}=1/(sa),&
 w&=\max(0,z/s),& W&=1-(g-1)/m .
 \end{aligned}
$$
Here $z$ is the lower wall for $h$ in that note. In this proof
$H$ denotes the rescaled slab width. Let $U_0$ be the coordinate
of the given threshold contact *after* any reflection. Then
$w\le U_0\le W$. The upper bound follows from $\max q\ge1+dU_0$
and $y\ge-1$. In these parameters the necessary inequalities are
$$
 \begin{gathered}
  0\le X,U\le1,\qquad -1\le y\le\min(4.745,L+rX),\\
      y\ge rX\quad\text{or}\quad y\le m(U-w)-uX,\\
  U+k(y+uX)\le w+H,\qquad U+k(y+uX)\ge w\quad\text{if }w>0 .
                                                                    \tag{4}
 \end{gathered}
$$
The axial bound uses the [diameter estimate](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md#a-short-diameter-argument-for-the-distant-case).
Also $kV\le H$ by the actual slab. We use the following witnesses.

1. At $N$ realizing $\max n=1$, $y=L+rX$. With
   $J=w+H-kL$, we need $J\ge0$ and
   $$
       U\le U_N=\min(1,J),\qquad X\le X_N=
        \min\left(1,\frac{4.745-L}{r},\frac{J}{k(r+u)}\right).
   $$
2. At $Q$ realizing $\max q\ge1+dU_0$,
   $$
       uX+m(1-U)+(y+1)\le \Delta=1+m(1-w)-g .
   $$
   All three terms are nonnegative. In particular
   $\Delta\ge0$ and $y<0$ there because $g>m$.
3. There is a low outer point with
   $$
       X=1,\qquad
       w\le U\le \min(1,(1+u)W),\qquad
       -1\le y\le -\frac{u}{1+muW}.                              \tag{5}
   $$
4. There are points with $y=-1$, with $(X,y)=(0,0)$ and
   $U=U_0$, and in the convex hull with $(X,y)=(1,0)$.
   If $m(1-w)<u$ there is also an actual outer point with
   $y\ge r$.

To prove (5), first take the outer point maximizing the
**original signed** transverse coordinate, before the optional
reflection for the backward gate. This coordinate is strictly
above the given lower contact. By the
[full tilt inequalities](SWITCH_FIBERS.md) there is $K>0$
such that every outer point, in the original signed coordinate
$U^{\rm old}$, satisfies
$$
                 U^{\rm old}+Ky\le U_0^{\rm old} .
$$
The chosen point has $y<0$ and therefore uses the $q$ branch,
so $y+u\le m(U-U_0)$ with the reflected coordinates.
If the reflection was used then $U<U_0$ and $y\le-u$.
Otherwise there is an outer point with $y>0$ by strict
straddling. There $U<U_0$ and the $q$ branch fails, so $y\ge r$.
This proves $K\le U_0/r$. At the chosen low point it follows
that $U-U_0\le -uU_0 y$, proving both upper bounds of (5).
For the lower bound on $U$ it suffices to consider $w>0$.
By the lower wall and $y+u\le m(U-U_0)$ we have
$w\le U+km(U-U_0)$, hence $U\ge w$. The convex hull witness
in item 4 follows by interpolating the low outer point with any
strictly high outer point. In the indicated range every such
high point must have $y\ge r$ by (4).

## Enclosing the three supports

Here are details of the box tests, including the directions
of the roundings. For a form $P=\alpha x'+\beta u'+\gamma y$
the function `support` returns a lower bound for $\max P$.
Choose interval midpoints $x_0,u_0$ for the transverse coefficients
and write $\gamma_-,\gamma_+$ for the axial bounds. Work first
with uncentered $X,U$. The contributions from $N,Q$ are at least
$$
 \begin{aligned}
   &\gamma_- L+\min(0,x_0+\gamma_-r)X_N+\min(0,u_0)U_N,\\
   &-\gamma_++u_0-\Delta\max(0,-\gamma_+,-x_0/u,u_0/m).
 \end{aligned}
$$
The second formula uses the three nonnegative expenditures at $Q$.
For (5) minimize $x_0+u_0U+\gamma_+ y$ over the displayed intervals.
Item 4 gives four further elementary bounds by minimizing each
linear expression on the listed boxes. For the high point use
$\gamma_-$ since its height is positive. Take the largest bound,
subtract $(x_0+u_0)/2$ and subtract half the sum of the two transverse
coefficient radii. A linear form has the same supremum on the
body and on its convex hull.

This bounds $A,B$ below. Bound them above by (3), using the
lower bound on the other one. For the remaining slab use
$\max Z-1\le Z_0\le-\max(-Z)$. Every comparison uses outward
interval bounds, including $g$ from below in $\Delta,W$.
Where only a positive part of a coefficient is needed, zero is
also included in the maximum.

## Affine bounds and integration

On a closed parameter box write subscripts $-,+$ for interval
bounds. From (4) use $y\ge r_-X$ or $y\le m_+U-m_-w_- -u_-X$.
The upper slab wall gives
$$
          y\le(w_++H_+-U)/k_- -u_-X,
$$
since the numerator is nonnegative. When $w_->0$ use also
$$
          y\ge(w_--(k_+-k_-)-U)/k_+ -u_+X
$$
because $y+uX\ge-1$. The two remaining axial bounds in (4)
are direct. For $F,G$ use the coefficient midpoints and transverse
error as in the support estimates. Use the smaller axial
threshold on the lower side of each band and the larger one on
the upper side, accounting for the sign of the $y$ coefficient.
These enclose the entire disjunction (2).

For the slab $Z$ first negate it and replace $Z_0$ by $-Z_0-1$
if the pitch is negative. With the resulting pitch in
$[p_-,p_+]\subset[0,.52]$ use the positive coefficients
$a'=\max(1/256,p_-)$ on the upper wall and
$b'=\max(1/256,p_+)$ on the lower wall. The respective additional
errors are at most
$$
     (p_+-p_-)+5(a'-p_-),\qquad (p_+-p_-)+(b'-p_+)
$$
by $-1\le y\le4.745$. This permits division even at pitch zero.

The resulting constraints bound $y$ between a maximum of lower
planes and a minimum of upper planes, with two extra conditions
$$
         (y\ge N\ \text{or}\ y\le Q),\qquad
         (y\ge F_0\ \text{or}\ y\le G_0)
$$
for affine functions on the transverse square. Split the first
into $y\ge N$ and $y\le\min(N,Q)$, and the second in the same
way. These are splits of the **enlarged** sets. Each of the
four resulting fiber lengths is the positive part of a minimum
of affine differences. On a transverse grid cell choose the
tightest upper and lower planes at its center. Their difference
bounds the signed length from above everywhere on the cell.
Only the choice of planes uses this center evaluation.

In local coordinates $s,t$ uniform on $[-1,1]$, let the chosen
difference be $c+is+jt$ and $R=|i|+|j|$. By convexity its mean
positive part is at most the mean of $(c+Rs)_+$. Indeed split
with weights $|i|/R,|j|/R$ and use symmetry. Four times the bound is
$$
  4c_+ + (R-|c|)_+^2/R
$$
with the second term zero for $R=0$. This is `part`.
For each cell one may take the least of several integral bounds,
including those dropping one or both disjunctions or the last slab.
With a grid of side count $n$ and fixed point denominator $D$,
local coefficients have scale $2nD$. Thus the total bound is the
sum divided by $8n^3 D$. No sampling assumption is needed.

## Coverage and replay

The starting intervals are
$$
 \frac43\le r\le\frac{14}3,\quad .02\le m\le1.08,\quad
 0\le w\le1,\quad |p|\le.52,\quad |A|,|B|,|Z_0|\le10 .
$$
Indeed $L\le4.745$ and $1+m\ge g$ give $r<14/3$ and
$m\ge u^2/2>.02$. The slab bound $ad\le1/V<.52$ gives
$m\le .52/(a\sqrt{a^2-.52^2})<1.08$. The centered transverse
coordinates and the axial range give the three coarse wall
bounds. For $0\le t\le1$ use
$(|C|,|S|)=(1-t^2,2t)/(1+t^2)$. The two signs, the pitch sign
and sixteen closed $r$ intervals give 128 initial parts. Subsequent
bisections always cover both closed halves.

The program uses signed integers with $D=2^{20}$. C++20 signed
right shift rounds down. Square root guesses are corrected by
integer comparisons. Division of affine coefficients after
uncentering uses $X,U\ge0$. The volume comparison rounds $v$
down. The minimum box size is a failure condition, never an
acceptance rule. Run from this directory, with the last argument
giving the number of worker threads.

```sh
clang++ -O3 -std=c++20 -pthread -fsanitize=undefined -fno-sanitize-recover=all \
  oblique_gate_check.cpp -o /tmp/oblique_gate_check
/tmp/oblique_gate_check 5
```

The cover visits 408681998 boxes, with maximum recursion depth
52. The counts include internal boxes. Every terminal box is
infeasible by a necessary condition or has the integrated upper
bound at most $v$. This contradicts $V>v$ and finishes the proof.

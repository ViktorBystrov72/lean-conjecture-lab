# A second gate at the remaining threshold contacts

**Theorem.** The configuration (1), (2), (6) of the
[displacement reduction](THRESHOLD_GATE.md) with its support
and outer witnesses is impossible for a relaxed maximizer.

In particular, suppose both labels on the whole marked component
have only finitely many components above each positive diameter,
and there is no finite chain of connected label pieces joining the
marks. At the switch and label selected in
[the trace lemma](SWITCH_SELECTION.md), the following conditions
cannot hold together.

1. In each row the height differences between the outer and inner
   contacts take both strict signs, using the whole inner face.
2. The row full in the selected label has a free low point.
3. The distinct nearby rotations in that label approach with one
   sign of the transverse slope of that row.

Indeed [the whole-face argument](FULL_HEIGHTS.md) and the
[end cuts for negative tilts](NEGATIVE_TAIL.md) give a nonextreme
lower contact with a combination of normals pointing out and up.
The first finite test then gives the configuration excluded here.
This includes the hypotheses of [the component replacement](SWITCH_BARRIERS.md).
No conclusion about arbitrary switches or the regularity of a
single label is implicit in the theorem.

## Setup

Use (1), (2) and (6) of the reduction. Here $w$ already incorporates
any reflection. Use $z$ for the **positive part** of the lower
slab coordinate in (6). Thus
$$
 \begin{gathered}
 0\le X,U\le1,\quad -1\le y\le4.745,\qquad
 0\le z\le w,\\
 y\le N-dw+RX+dU,\qquad
 y\ge RX+d(U-w)\quad\text{or}\quad y\le -SX+e(U-w),\\
 U+Ky+cX\le z+H,\qquad U+Ky+cX\ge z\quad(z>0).
 \end{gathered}                                                     \tag{1}
$$
The upper wall is relaxed when the original lower coordinate is
negative. The disjunction drops $\epsilon\ge0$. Keep both support
witnesses with their original values. The following identities will
be useful:
$$
 \begin{aligned}
 K-Rc&=d,& K+Sc&=e,& H&=NQ/(R+S),\\
 KR+c&=eN^2/(R+S)>0,&
 c-KS&=-dQ^2/(R+S)\le0 .
 \end{aligned}                                                     \tag{2}
$$
They follow from $RS=1+de$ and the formulas for $K,c,H$.
In particular $K>0$ and $KV\le H$ from the actual full slab.

We apply (2) and (3) of the [compulsory pose proof](OBLIQUE_GATE.md#a-compulsory-oblique-pose)
in the current $X,y,U$ coordinates. These are the inequalities on
$F,G,Z,A,B,Z_0$ with the $3/4$ ratio. Their proof only needs the
connected marked trace, the material tube and the volume bound.
It does not assume that the branch of (1) is planar.

## Eight witnesses

At each of the following points the oblique pose must satisfy
its two outer bounds, its full slab, and at least one inner bound.

1. At the first support $y=T+RX+dU$, where $T=N-dw$,
   $1.3\le T\le4.745$ by (2) of the reduction and $N\ge R$.
   We have
   $$
   RX+dU\le4.745-T,\qquad
   (KR+c)X+(1+Kd)U\le z+H-KT .
   $$
   These give separate upper bounds $x_N,u_N$ for $X,U$,
   using also the unit bounds.
2. At the second support $-y-SX+e(U-w)\ge Q$, hence
   $$
           SX+e(1-U)+(y+1)\le \Delta=1+e(1-w)-Q .
   $$
   In particular $S^2\le2e$, $w\le W=1-(Q-1)/e$ and $y<0$.
3. There is a low outer witness with
   $$
      X=1,\quad z\le U\le w+\frac{w}{R-dw},\qquad
      -1\le y\le-\frac S{1+ew/(R-dw)}.                          \tag{3}
   $$
4. There is an outer witness with $X=1,y\ge0$. If $e(1-w)<S$
   then $y\ge R-dw$.
5. The chosen threshold contact is $(0,0,w)$.
6. There is a material point with $y=-1$.
7. At a point of $U=0$, if $z>0$, we have
   $$
       Ky\ge z-c_+,\qquad y\ge-dw,\qquad
       (KR+c)y\ge Rz-cdw\quad\text{when }c\ge0 .
   $$
8. At a point of $U=1$, $Ky\le z+H-1+(-c)_+$.

For (3), write $U^*$ for the original signed coordinate of the
profile argument. By [the full direction test](SWITCH_FIBERS.md)
there is a $k>0$ with $U^*+ky\le w^*$ on the outer face
$X=1$. Take the outer point maximizing $U^*$, so $U^*>w^*$ and
$y<0$. It uses the second branch of (1) since $R-dw\ge1.3$.
In the reflected case $U<w$, giving the two upper bounds at once.
In the unreflected case take an outer point with $y\ge0$.
There $U\le w$, so the second branch fails and $y\ge R-dw$.
Hence $k\le w/(R-dw)$. At the low point
$U-w\le-ky$ and $y+S\le e(U-w)$ give the claimed bounds.

For the lower bound on $U$ consider any second-branch point
when $z>0$. By (2)
$$
 z\le U+Ky+cX\le (1+Ke)U-Kew+(c-KS)X\le (1+Ke)U-Kew .
$$
Thus $U\ge z$, since $w\ge z$. In particular a point of $U=0$
must use the first branch if $z>0$. Combining $y\ge RX-dw$
and $Ky\ge z-cX$ there with coefficients $c,R$ when $c\ge0$
gives item 7. Item 8 follows directly. All existence statements
use actual material points. None requires the convex hull to
satisfy a disjunction.

## The second calculation

The [integer checker](paired_gate_check.cpp) splits boxes in
$$
 (R,d,e,z,p,t,A,B,Z_0).
$$
Use the ranges in (2) of the reduction, $0\le z\le1$ and
the ranges in [the oblique cover](OBLIQUE_GATE.md#coverage-and-replay)
for the last five parameters. These include $|p|\le.52$.
There is no need to subdivide the contact coordinate $w$.
Retain
$$
  z\le w\le \min(1,W),\qquad dw\le R-1.3,\qquad
  dw\ge N-4.745 .
$$
The first support also gives $z\ge KN-H-Kdw$.
Tighten $K$ by (2) and by its being a weighted average of $d,e$.
Use either expression for $H$, and either positive lower bound
for $KR+c$. All divisions use outward rounding with a positive
denominator. In estimating item 7 with an interval for a numerator,
divide the lower bound by the lower denominator if negative and
by the upper denominator otherwise.

For a centered form $x(X-1/2)+u(U-1/2)+h y$ use transverse
midpoints $x_0,u_0$. Bound its uncentered value below at each
witness. In item 1 use
$$
 h_- T+\min(0,x_0+h_-R)x_N+\min(0,u_0+h_-d)u_N,
$$
with the smaller axial coefficient since $y>0$.
In item 2 use
$$
 -h_++u_0-\Delta\max(0,-h_+,-x_0/S,u_0/e),
$$
by the three nonnegative expenditures there and $y<0$.
For the remaining witnesses minimize over the individual
coordinate intervals. Subtract $(x_0+u_0)/2$ and half the sum
of the transverse coefficient radii. Indeed, for each term the
exact difference before subtracting this allowance is
$$
    x(X-1/2)-x_0 X=-x_0/2+(x-x_0)(X-1/2)\ge-(x_0+r_x)/2,
$$
where $r_x$ is the coefficient radius. The same identity holds
in $U$. This is checked by `centering` and `score` in
[ThresholdGate.lean](ThresholdGate.lean). This proves the bounds
in `scores`, including for the negative of each form.
The greatest lower bound from these witnesses is valid for the
maximum of the form.

Use the [shared oblique test](oblique_sections.hpp) to bound
$A,B,Z_0$. In addition, suppose the lower bound on $-F$ at
one witness is $a$ and that on $-G$ at the same witness is $b$.
If $A>c_F-a$, the first branch must fail there, so $B\le c_G-b$.
Use the symmetric test as well. This is the only part of the
oblique support test that needs the individual witnesses to
belong to the actual material.

## Enclosing the axial sections

In (1) use coefficientwise interval bounds on $X,U\ge0$.
For the lower slab plane with $z_->0$ use
$$
             K_+ y\ge z_--(K_+-K_-)-U-c_+X
$$
since $y\ge-1$. For the upper plane put
$$
 L=z_++H_+-U-c_-X,\quad a=\max(K_-,1/256),\qquad
 \eta=\min\left(1,\frac{(1+\max(c_-,0)-z_+-H_+)_+}{K_+}\right).
$$
Here subscripts denote interval endpoints. The program uses
$$
          a y\le L+\eta(K_+-a)_++5(a-K_-) .
$$
For positive $y$ use $y<5$. For negative $y$ we have $K_+y\le L$.
If $a\ge K_+$ or $L\ge0$ there is no extra cost. Otherwise
$a y\le a L/K_+$, so $(-L)/K_+$ suffices as the multiplier of
$K_+-a$. Also the multiplier one suffices by $y\ge-1$, proving
the use of $\eta$.

Intersect with the oblique bounds. The two disjunctions, four
pieces, cell integrals and normalization are as in
[the first oblique calculation](OBLIQUE_GATE.md#affine-bounds-and-integration).
The [fiber estimate](ROOF.md#a-bound-using-intervals-on-the-axial-lines)
with $c=.2645$ gives a second bound as in the
[first displacement calculation](THRESHOLD_GATE.md#fiber-integration-on-every-other-box).
A box is discarded only by a necessary condition or by a volume
upper bound at most $1.9294$. A box too small to continue without
a proof aborts the run.

## Replay

Run from this directory after the
[first calculation](THRESHOLD_GATE.md#replay).

```sh
clang++ -O3 -std=c++20 -pthread -fsanitize=undefined -fno-sanitize-recover=all \
  paired_gate_check.cpp -o /tmp/paired_gate_check
/tmp/paired_gate_check 5
```


The two transverse signs, the pitch sign and sixteen closed
intervals of $R$ give 128 parts. The complete cover visits
4593798988 boxes including internal nodes, with maximum recursion
depth 62. The optimized and undefined-behavior sanitizer runs
agree on every part count and depth. There are no unresolved leaves. Thus every admissible
configuration has volume at most $1.9294$, contrary to
[the strict lower bound](BOLT_EXTENSION.md). This is a finite
integer calculation, separate from the Lean checks of the
[scalar identities](ThresholdGate.lean).

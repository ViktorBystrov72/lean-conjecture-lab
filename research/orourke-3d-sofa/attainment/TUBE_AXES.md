# A common orientation of the tube axes

Work with a compact body $B$ of volume $v>1.9294$ and a connected
marked trace for the [two rotation labels](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
This covers every relaxed maximizer by the [lower certificate](BOLT_EXTENSION.md).
A tube in this note is an infinite straight prism of unit square
cross section. Take **all** tubes containing $B$, regardless of
where they come from. Put
$$
                      p=1/v<.519,\qquad k=\sqrt{1-p^2}>.854 .
$$

* The sine of the angle between any two tube axes is at most $p$.
  All axes have a simultaneous choice of signs, unique up to
  reversal, for which their pairwise dot products are at least $k$.
* Fix the signs by the direction of travel at entry. For every one
  of these oriented unit axes $a$ write $(x,y,z)=Ra$ at any pose.
  Throughout the lower label on the trace, $x+y>0$. Throughout the
  upper one, $y+z>0$. At every switch, $y\ge k$ and $x^2+z^2\le p^2$.
  At entry $x\ge k$ and at exit $z\ge k$.
* At each turn a whole interval of **signed** ratios is compulsory.
  In the lower case it includes $y/x\in[p/k,k/p]$ with both entries
  positive. In the upper case use $z/y$. At either diagonal at
  least $v-\sqrt2>.515$ volume lies exclusively in **each** arm.
  This last comparison applies at every equal positive pair, even
  on an excursion of the trace.

The choice of axes is simultaneous. The poses realizing the ratios
can depend on the axis.

## Intersection of two tubes

Let $a,b$ be nonparallel axes with $\rho=|a\times b|$ and
$n=(a\times b)/\rho$. Slice both tubes by $n\cdot P=t$. In that
plane each tube gives a strip along its axis. Its width is the
length of the corresponding chord of the transverse square, say
$F(t)$ or $G(t)$. The area common to the strips is $F(t)G(t)/\rho$.
On an empty slice use zero. Hence
$$
      |\mathcal T_a\cap\mathcal T_b|
           \le \frac{\|F\|_2\|G\|_2}{\rho}\le\frac1\rho .        \tag{1}
$$
To check the last inequality, let $c\ge d\ge0$ be the absolute
components of $n$ in the transverse square, $c^2+d^2=1$.
The chord length is the density of a sum of independent uniform
coordinates of lengths $c,d$. For $d>0$ the plateau of height $1/c$
has length $c-d$ and both linear parts have length $d$. Thus
$$
        \int F^2=\frac{c-d/3}{c^2}\le1 .
$$
Indeed $c\ge1/\sqrt2$ and
$1+c-9c^2(1-c)=(3c-2)^2(c+1/3)+c-1/3>0$.
Multiplying $9c^2(1-c)\le1+c$ by $1-c$
gives $3c(1-c)\le d$. The axis case $d=0$ gives equality.
The calculation for $G$ is identical. Parallel axes already have
sine zero. This proves the first estimate, since $B$ lies in
the intersection.

Choose the positive axial direction of the entrance tube as a
reference. Orient each other axis to have positive dot product with
it. These dot products are at least $k$. Two such axes have mutual
dot product at least $k^2-p^2>0$ by Cauchy–Schwarz in the transverse
plane. Using (1) for the pair gives the stronger lower bound $k$.
The reference includes the entrance frame itself and determines
every sign uniquely.

## The signs along the trace

Any unit slab containing $B$ has normal of absolute dot product
at most $p$ with $a$, by integration along the fibers of its tube.
Thus $|z|\le p$ in the lower label. If $x,y$ have opposite strict
signs then $\min(|x|,|y|)\le p$ too. Indeed along a fiber orient
time so that the two forms $x_{\rm world}$ and $-y_{\rm world}$
increase. Each has an outer upper bound and its inner threshold
one below that bound. The first threshold reached starts the only
possible interval of material. The outer bound of that same form
ends the interval within $1/\min(|x|,|y|)$, proving the claim.
It follows that $x+y$ cannot vanish, since then
$1=x^2+y^2+z^2\le3p^2<1$. The same argument with
$y_{\rm world},-z_{\rm world}$ excludes $y+z=0$ on the upper label.

At a switch the tube along the world $y$ axis contains the body.
Consequently $|y|\ge k$ by (1), so both signs just found agree
with the sign of $y$. The two locally constant signs on the
closed label sets therefore glue to a continuous sign on the
whole trace. At entry $x\ge k$ by the reference orientation and
$|y|\le p$. Connectedness makes the sign positive everywhere.
At exit $|z|\ge k$, $|y|\le p$ and hence $z\ge k$. In particular
on the entire trace $x,y,z\ge-p$. For example if $x<0$ on the
lower label, $y>|x|$ and the opposite-sign estimate applies.

## Compulsory poses and volume in the two arms

In the lower label take the connected component of the entrance
mark. It meets the switch set, since otherwise it has a clopen
neighborhood in the lower label missing the upper label, contrary
to connectedness of the trace. On that component
$ky-px$ is nonpositive at entry and $py-kx$ is nonnegative
at the switch. For each $\tau\in[p/k,k/p]$, the continuous
function $y-\tau x$ therefore vanishes somewhere. Both entries
there are positive by $x+y>0$. The proof starting at the exit
gives the upper ratios.

In a lower pose let $B_x,B_y$ denote the parts in the two closed
arms, allowing intersection. They cover $B$. The first lies in
a tube along the world $x$ direction, the other in one along
the world $y$ direction. Formula (1) gives
$$
 |B\setminus B_x|\ge v-\frac1{\sqrt{1-x^2}},\qquad
 |B\setminus B_y|\ge v-\frac1{\sqrt{1-y^2}}                     \tag{2}
$$
whenever the respective denominator is positive. In particular
at $x=y$ we have $x^2=y^2\le1/2$, proving the stated two lower
bounds. The same calculation applies at $y=z$ in the upper label.
These bounds do not presuppose that an exclusive piece or an
axial fiber is connected.

The argument places no order in time on the different compulsory
poses. A connected component need not have a parametrization by
an interval.

[The Lean module](TubeAxes.lean) verifies the scalar bounds on
the squared density integral, the angle and signs, the positive
ratio and the exclusive volumes.

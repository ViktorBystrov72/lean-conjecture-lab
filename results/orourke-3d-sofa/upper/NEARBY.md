# A bound for nearby turns

**Theorem.** For clear length $M\ge3$, every compact connected
body admitting a compact connected set of legal poses joining the arms
has volume **strictly below** $23/10$. In particular
$$
 V(M)\le W(M)\le 23/10 .
$$
This includes ordinary continuous motions and the exact gap four.
The [previous bound at four](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/upper/JOINT_TURNS.md#the-upper-bound-23291000-at-exact-clear-length-four)
was $2.329$. At $M\ge16/3$ use the [stronger bound of $2.19$](REMOTE_SEPARATION.md).

Here the body can occupy the two outer arms simultaneously. We use a
connected set of poses at each end, extending only as far as the first
positive diagonal. These two sets may be disjoint. In particular we
need no change of labels at a pose with two full slabs. The numerical
part uses two integer programs below.

## Reaching the two diagonals

Assume $|B|\ge2.30$. Use the [entrance coordinates and notation](REMOTE_LAYERS.md#coordinate-choice-and-compulsory-angles)
$(s,v)$, $v\in[-1/2,1/2]^2$, station sections $S_v$ of length
$\ell(v)$ and span $\sigma(v)$, $E_t=\{v:\ell(v)>t\}$ and
$|B|=\int_0^\infty |E_t|\,dt$. The greatest absolute station component
of a unit normal of any full-body unit slab is $P\le10/23<0.435$.
Use $0<k\le\sqrt{1-P^2}$ and put $c=\sqrt2$. Write $w$ for the
transported unit station vector. Let $K$ be the joining continuum of
poses, with a chosen entrance and exit.

Use the following relatively closed cover of $K$.
$$
 Z=\{\max z\le1\},\qquad X=\{\min x\ge0\},\qquad
 D=\overline{K\setminus(Z\cup X)}^{\,K}.
$$
On $Z$ we have $|w_z|\le P$ and $w_x+w_y\ne0$ by the
[negative diagonal argument](REMOTE_LAYERS.md#coordinate-choice-and-compulsory-angles).
Indeed at equality the two allowed intervals extend to the same end
of the outer interval, of occupied length at most $c/\sqrt{1-P^2}<2.30$.
The corresponding facts on $X$ are $|w_x|\le P$ and $w_y+w_z\ne0$.
Use the reversed coordinates $(1-z,M+2-y,1-x)$ and station $-s$.
On $X\cap Z$, $|w_y|\ge\sqrt{1-2P^2}>P$.

For a pose outside $X\cup Z$ there are points at $x<0$ and at $z>1$,
so the connected body meets every height between $1$ and $M+1$.
At strictly intermediate heights it lies in the unit transverse
square. Taking limits from inside supplies points at both end heights
in this square. Their displacement is $(a,M,b)$ with $|a|,|b|\le1$.
In the
entrance frame the transverse part of this same chord lies in
$[-1,1]^2$. Transport it back, writing
$$
 (a,M,b)=t w+(u,v,r),\qquad u^2+v^2+r^2\le2 .
$$
We use a planar projection for each transverse coordinate separately.
For the first,
$$
 (M w_x-a w_y)^2=(v w_x-u w_y)^2\le 2(w_x^2+w_y^2).
$$
If $|w_x|>|w_y|$, the absolute determinant is at least
$3|w_x|-|w_y|>2|w_x|$, a contradiction. The last coordinate has
the same proof. Hence on these poses and by continuity throughout $D$,
$$
 |w_x|\le |w_y|,\qquad |w_z|\le |w_y|,\qquad w_y\ne0.             \tag{1}
$$
This is why the argument applies at three. Bounding the norm of both
transverse components together would require $M\ge 2+\sqrt2$.

The three signs of $w_x+w_y,w_y+w_z,w_y$ on $Z,X,D$, respectively,
are nonzero and agree on overlaps, even at equality in (1).
The two sign classes are closed in $K$ and cover $K$. Thus all signs
are positive by the entrance. In particular a pose of $Z$ also in
$X\cup D$ has $w_y\ge w_x$. The analogous conclusion holds in reverse.

Here is the precise connected-set version of stopping at a mark.
If a continuum is covered by two closed pieces $A,C$ with $C$ nonempty,
each component of $A$ meets $C$. Otherwise a clopen neighborhood in
$A$ of the missed component could be chosen disjoint from $C$, by
compactness and equality of components and quasicomponents. It would
disconnect the continuum.

Apply this to $A=Z\cap\{w_y\le w_x\}$ and
$C=X\cup D\cup\{w_x\le w_y\}$ in $K$. The component of $A$ containing
the entrance meets the **positive** diagonal $w_x=w_y$.
Throughout this component $w_x>0$ and the yaw
$\alpha=\arg(w_x+iw_y)$ ranges from zero to $\pi/4$, possibly also
taking negative values. In reverse apply the same argument starting
in $X$, with planar components $(w_z,w_y)$. The exit has
$|w_x|,|w_y|\le P$, so $w_z>0$ and the absolute starting sine is at
most $P/\sqrt{1-P^2}<1/\sqrt2$. Fix one diagonal mark on each of
these two components.

For each $\alpha_0\in(0,\pi/4)$ above both starting yaws, cut the
component again by the two closed conditions $\alpha\ge\alpha_0$
and $\alpha\le\alpha_0$. The component on the upper side containing
the fixed diagonal mark meets $\alpha_0$. It has only yaws in
$[\alpha_0,\pi/4]$. We call the two resulting connected ranges half
turns. The lower cutoff may depend on the layer, while the two
diagonal marks stay fixed.

## A paired span and the first five checks

Use (1)–(4) of the [two-window calculation](REMOTE_LAYERS.md#the-two-end-intervals-and-any-containing-slab)
at each mark, reversing $s$ at the second and keeping the same $v$.
These estimates require just the corresponding full slab and the
inner and outer walls at that mark. In particular $p$ is the signed
pitch there, $\kappa=\sqrt{1-p^2}$, and $h,\nu$ are perpendicular
unit directions of the transverse square. Use the [centered strips](REMOTE_LAYERS.md#centering-and-comparing-the-two-marks)
(6) and (8) unchanged.

For $P\le0.30$ and $kt\ge2.11$, let $m=kt/2$ and assume $E_t$
nonempty, so $m<c$. Then $\alpha_0=\arccos(1/m)$ exceeds both
starting yaws by the [yaw margins](RemoteLayers.lean). On a line
$v\in E_t$ rescale the occupied station coordinates by $k$, with
extremes $0,D'=k\sigma(v)$. For every yaw in the first half turn,
the scaled set is contained in
$$
 [0,\csc\alpha]\cup[D'-\sec\alpha,D'] .
$$
The second half turn gives reflected intervals, precisely the same
formula at $\pi/2-\alpha$. Thus the **one-dimensional bounds**
hold on the entire interval $[\alpha_0,\pi/2-\alpha_0]$, as in the
[earlier paired envelope](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/upper/JOINT_TURNS.md#an-earlier-paired-envelope-using-the-reverse-entrance-angle).
The covering endpoints in this formula depend continuously on the
angle regardless of the poses furnishing the bounds. The
[span argument](REMOTE_LAYERS.md#a-span-bound-from-a-continuous-range-of-yaws)
therefore gives (5) and (7) at both marks.

The [first three rows](REMOTE_LAYERS.md#reproduction) of
`remote_layers.cpp` now show $P<0.15$. The fourth shows that
every compatible projected normal has ratio of lesser to greater
absolute component below $0.97$. The fifth excludes **different**
dominant axes for $h_1,h_2$, using (6)–(8) with the actual relative
signs. These five checks use none of the intervening junction
argument for distant turns. We must still exclude equal dominant axes.

## A common station when both gaps persist

Along the two components up to the marks take
$h_s=-\sin\alpha\,R_x+\cos\alpha\,R_y$ in the respective local frames.
Here the subscript on $h_s$ denotes a pose. The station component of
this row vanishes, so we regard it as a unit transverse vector.
Its perpendicular direction is the projected slab normal. Thus the
dominant axis and its sign are constant on each connected component.
Use this common dominant axis as the horizontal direction $e$ of the
material square and orient it so $h_1\cdot e>0$.

Let $r$ be the maximum ratio of the two components of $h_s$ in absolute
value, minor over major, on the union of the **two fixed components
from the ends to the marks**. Compactness ensures the maximum is attained.
Put $F=\sqrt{1+r^2}$, take a cap $P\le p_*\le0.15$, and use
$k\le\sqrt{1-p_*^2}$. Thus $|h_s\cdot e|\ge1/F$. For
$(2k^2-1)t^2>4$ and $E_t\ne\varnothing$ set $m=kt/2$. Then
$1<m<c$ and $\alpha_0=\arccos(1/m)$ is above both starting yaws,
by the [sine comparison](REMOTE_EXPOSURE.md#a-meeting-time-for-each-long-section).
We claim that for $v,w\in E_t$, $v-w=de$, $d\ge0$,
$$
 d\le\max\left\{
 F\,\frac{1-\sqrt{m^2-1}}{m},\
 \frac{F(c-m)}{1-p_*r}
 \right\}.                                                       \tag{2}
$$

Write $j_i=1/\kappa_i$ at the two marks. If $h_2\cdot e<0$, the
[paired strip (8)](REMOTE_LAYERS.md#centering-and-comparing-the-two-marks)
gives $d(j_1+j_2)/F\le c(j_1+j_2)-t$, which suffices since
$m(j_1+j_2)\le t$.

Now $h_2\cdot e>0$. Use the actual inner and outer windows (10) of the
[meeting argument](REMOTE_EXPOSURE.md#a-meeting-time-for-each-long-section)
on each of the two half turns. If at $v$ the windows meet at either
turn, (11) there bounds $d$ by the first term of (2). The signed
gradient $h_s$ acts on the same $v-w$ in the reversed local frame.

Suppose instead that the windows are separated by a strict gap on
both half turns. Express everything in the forward station coordinate,
including the reversed second turn. At the first cutoff pose the right
window has length at most $m/k=t/2$. At the second cutoff pose the
left window has length at most $t/2$ by reflection. Since
$\ell(v)>t$ there is an occupied station outside **both** of these
short windows. At any fixed occupied station the sign relative to the
gap midpoint cannot change on a connected set of poses. This station
therefore belongs to the first left window and the second right window
at the respective diagonal marks.

Write $L_1$ for the lower station cut at the outer wall of the first
mark, $R_2$ for the upper station cut at the outer wall of the second,
both in forward coordinates. The two windows have lengths $cj_1,cj_2$.
The common station and the enclosure of the whole section at $w$ imply
$$
 R_2(v)-L_1(v)\le c(j_1+j_2),\qquad
 R_2(w)-L_1(w)\ge\sigma(w)>t .                                  \tag{3}
$$
These cuts at different turns can be compared because their station
origins refer to the same material. At a mark, in the local station,
the outer lower cut is $J-a/\kappa$. Reversing the second station
negates its lower cut to give $R_2$. Thus by
[formula (1)](REMOTE_LAYERS.md#the-two-end-intervals-and-any-containing-slab)
the gradient of $R_2-L_1$ is the sum of two vectors
$j_i(h_i-p_i\nu_i)$, with the appropriate signed pitches in the local
frames. Since $|\nu_i\cdot e|\le r(h_i\cdot e)$, (3) gives
$$
 d(1-p_*r)(j_1+j_2)/F\le c(j_1+j_2)-t.
$$
Again $m(j_1+j_2)\le t$, proving the second term of (2). The proof
does not require connected material sections or a continuous passage.

## Equal-axis calculation

Use [truncation (14)](REMOTE_EXPOSURE.md#truncating-chords-of-the-polygon)
along the horizontal direction with the cap (2). Also use the cap
itself as an area bound since vertical projection onto a side of the
square has width at most one. Extend both terms by their positive
parts above $m=c$ where the layer is empty. The maximum is convex
and nonincreasing in $t$ on the levels used: the first term has
[the convex opening profile](REMOTE_EXPOSURE.md#integration-and-exact-rounding)
and the second is the positive part of a decreasing affine function.
Thus linear interpolation at interval ends majorizes the cap. The
program takes the smaller of the truncated polygon integral bound and
the integral of that linear interpolation. Below the yaw threshold
it uses the slab polygon alone. The span strip (7) starts at
$kt\ge2.11$ as before.

In each slope interval $r_l\le r\le r_h$ the cap uses $r_h$.
Reflect the vertical coordinate if necessary to make the first
mark slope nonnegative. This gives its range $[0,r_h]$. Each marked
or additional slab supplies a [normalized cut](REMOTE_EXPOSURE.md#enclosing-a-range-of-pitches).
When $r_l>0$, the maximum defining $r$ gives a compatible slab with
projected normal perpendicular to $(1,s)$ for
$r_l\le |s|\le r_h$. It need not occur on the first turn.

* For $P\le0.085$ use $p_*=0.085$. Test both directed signs of
  the additional normal and both slope signs. For $r_l=0$ omit it
  by repeating a square wall.
* For $0.085\le P\le0.15$ use a directed slab of pitch $P$ and
  arbitrary projected direction (four quarter turns of slopes in
  $[-1,1]$). Set $p_*$ to the current upper endpoint of $P$.
  For positive $r_l$ keep the additional normal as well, using
  the sign-independent cut. Its pitch and the marked pitch cannot
  exceed $P$.

The orientation conventions, the two area algorithms and the
[rounding bounds](REMOTE_EXPOSURE.md#integration-and-exact-rounding)
are the same as for distant turns. In `Reach` the square root is
rounded up for $F$ and the positive denominator $1-p_*r_h$ is
rounded down. In scale $10^6$, $F<1.4$, $1-p_*r_h>0.85$, and
$F/(1-p_*r_h)<1.65$. All new products for the cap fit signed
64-bit integers. For $m>1$ the first term is less than $1.4$
and the second is less than $0.69$, within the previous chord
calculation range.

## Reproduction and scope

From the repository root, use a C++17 compiler with `__int128_t`.
The two programs are both necessary. The first checks pitch,
bisector and different-axis cases. The second checks equal axes.

```sh
u=results/orourke-3d-sofa/upper
build=$(mktemp -d)
for name in remote_layers remote_nearby
do
  c++ -std=c++17 -O3 -Wall -Wextra -Werror "$u/poses/$name.cpp" -o "$build/$name"
  "$build/$name"
  "$build/$name" --alternate
done
python3 -B -m unittest discover -s "$u/poses" -p 'test_remote_*.py'
```

The first program returns the [five pairs of caps](REMOTE_LAYERS.md#reproduction).
For the second the first two columns use scale $10^6$ and "High"
selects the larger pitch range. The maxima of accepted leaf bounds
use scale $10^{12}$. Each line of program output also includes its
node count before the leaf count.

| Lower | Upper | High | Leaves | Largest | Alternate leaves | Largest |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 250000 | 0 | 1 | 2283959014677 | 1 | 2281934535409 |
| 0 | 250000 | 1 | 24 | 2297726457261 | 24 | 2296724484026 |
| 250000 | 400000 | 0 | 4 | 2281424774560 | 4 | 2278976514834 |
| 250000 | 400000 | 1 | 8 | 2298772182601 | 8 | 2297811983658 |
| 400000 | 520000 | 0 | 4 | 2282239551678 | 4 | 2279591222223 |
| 400000 | 520000 | 1 | 8 | 2299338260609 | 8 | 2298095114405 |
| 520000 | 650000 | 0 | 4 | 2293248960122 | 4 | 2290847370888 |
| 520000 | 650000 | 1 | 226 | 2299969221369 | 210 | 2299945744475 |
| 650000 | 790000 | 0 | 24 | 2299205082520 | 24 | 2295489127500 |
| 650000 | 790000 | 1 | 899 | 2299981536386 | 814 | 2299936748367 |
| 790000 | 900000 | 0 | 45 | 2299636462278 | 34 | 2299854467687 |
| 790000 | 900000 | 1 | 1611 | 2299996067129 | 1408 | 2299995125434 |
| 900000 | 970000 | 0 | 47 | 2299988086774 | 38 | 2299720943218 |
| 900000 | 970000 | 1 | 2272 | 2299985144759 | 2007 | 2299989845136 |

All caps are below $2300000000000$, completing the contradiction.
The second partition changes both the bisections and the integration
mesh and uses a different area algorithm. The integer covers in
[remote_layers.cpp](poses/remote_layers.cpp) and
[remote_nearby.cpp](poses/remote_nearby.cpp) are separate from Lean.
[Rational tests](poses/test_remote_nearby.py) check the angle ranges,
the two terms of (2), rounding and the independent pitch signs.

[RemoteHalfTurns.lean](RemoteHalfTurns.lean) checks both planar
comparisons from the transported entrance-square displacement, gluing signs on a finite closed
cover, cutting a continuum, the common-station argument and the slope
and width implications of (3). [RemoteExposure.lean](RemoteExposure.lean)
checks the scalar meeting comparison. [RemotePlaneSum.lean](RemotePlaneSum.lean)
gives the Brunn–Minkowski comparisons for half-differences and compact
midpoint slices used by the area bounds. The reductions to projection
and window data, integration and the use of the two finite covers
are written arguments. Run [the combined checker](verify_exposure.py)
for the Lean portions.

# Testing all active branches at a nonextreme threshold contact

Assume [the component replacement hypotheses](SWITCH_BARRIERS.md).
In row $j$ use the coordinates $X,y=Y-1,U$ of
[the profile argument](THRESHOLD_PROFILES.md). The axial coordinate
satisfies $-1\le y\le4.745$ by the
[diameter bound](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
Write $v=1.9294$. The material has volume $V>v$ by
[the construction at distant lengths](BOLT_EXTENSION.md).

**Reduction.** There is a lower contact $(0,0,w)$ and a foreign
gate active there with the following properties, after a possible
reflection in $U=1/2$. In the displayed coordinates $w$ denotes the
contact coordinate *after* this possible reflection. The gate reads
$$
    y\ge R X+d(U-w)\quad\text{or}\quad
    y\le -S X+e(U-w)-\epsilon,                                   \tag{1}
$$
where
$$
 \begin{gathered}
  1.3\le R\le7,\quad 0<d\le7,\quad 1/64\le e\le1,\quad
  R-dw\ge1.3,\quad RS=1+de,\quad \epsilon\ge0.                 \tag{2}
 \end{gathered}
$$
The two outer supports and the full slab of this same gate are
retained. We give their formulas below. This is a necessary condition
under the given hypotheses. The reduction includes tied and untied
gates.

## A single displacement

Take the larger of the two distinct lower threshold contacts in the
[normal certificate theorem](THRESHOLD_NORMALS.md). In this section
$w$ is in the original signed coordinate. There are actual material
points on the line $X=y=0$ on both sides of the chosen point.
Use the smaller contact on one side and the upper contact of the
[profile theorem](THRESHOLD_PROFILES.md) on the other. Thus $0<w<1$.
There is a material point with $X=0$, $y>0$ by strict high
straddling, and there are points with $X=1$ at both strict signs
of $y$ by [the two-test result](SWITCH_FIBERS.md) and straddling.

Test the active inward unit normals on the vector
$$
                             (1,-1,1/2-w).                         \tag{3}
$$
The vector transforms by the same reflection as a normal if $U$ is
reversed and $w$ replaced by $1-w$. The convex combination
$(-A',B',0)$, with both $A',B'>0$, from the normal certificate
has negative pairing. So at least one active normal has negative
pairing.

An unconditional wall through the point has zero $U$ coefficient
by the two points on the line. Its $y$ coefficient is nonpositive
by the high inner point and its $X$ coefficient nonnegative by the
convex combination of outer points at $y=0$. Its pairing is therefore
nonnegative. At the switch itself the transverse walls are
unconditional. The partial height branch of row $j$ has normal
$(0,-1,0)$, and that of the opposite row is slack by the
[length test](SHORT_TUBE.md). Thus we need an inner branch at a
foreign rotation. Its outer support in the direction of the inward
normal is exactly one unit above its value here, by normalization.

If its $y$ coefficient is nonpositive, reflect if necessary to
write its unit normal as $(A,-b,s)$ with $b,s\ge0$. The outer support
requires
$$
  1\le A_++b+s(1-w).
$$
Its pairing is at least $1-(-A)_+-s/2$. For $A<0$ we have
$b\ge1-s$, hence $A^2\le 2s(1-s)\le(1-s/2)^2$. The last
difference is $(1-3s/2)^2$. This proves nonnegative pairing
in both cases.

Suppose the normal is $(A,B,0)$ with $B>0$. The case $A<0$ is
excluded by [the planar branch theorem](OBLIQUE_GATE.md), which
includes a tie. For $A\ge B$ the pairing is nonnegative. Otherwise
$0\le A<1/\sqrt2$. The roof $y\le(1-AX)/B$ above $y=-1$ has
mean length $1+(1-A/2)/B$ and slope $A/B$. Up through $A=1/4$
the mean is at most $2$ and the slope is below $.27$, impossible
by [the roof bound](ROOF.md). From $1/4$ to $1/\sqrt2$ the mean
is below $1.92$, already impossible by integration. Indeed the
derivative has the sign of $A-1/2$, so the largest value on each
interval is at an endpoint.

## Coordinates of the first calculation

We may now reflect $U$ to make the $U$ coefficient of the required
branch positive. Continue to use $w$ for the transformed coordinate.
Write the orthonormal frame as
$$
 f=(A,B,s),\qquad g=(C,G,-E),\qquad h=f\times g=(H,I,J),
 \qquad B,s>0.
$$
The symbols for these linear forms also denote their values on
$(X,y,U)$. We have $E\ge0$. In fact $g$ is weakly failing at the
contact and holds at the point on $X=y=0$ with smaller $U$, since
$f$ fails strictly there. If the lower threshold of $g$ is
$-\ell$, this gives $0\le\ell\le Ew$. In particular
$$
 \begin{aligned}
 &\max f=1+sw,\qquad \max g=1-\ell,\qquad -\beta\le h\le1-\beta,\\
 &f\ge sw\quad\text{or}\quad g\ge-\ell,\qquad
                         A-B+s(1/2-w)<0.                          \tag{4}
 \end{aligned}
$$
Here $-1\le\beta\le2$ suffices since $h=Jw$ at the contact.
The full slab gives $|I|\le1/V<.519$ by axial integration. For
$G>0$ one also has $\min(B,G)\le1/V$. Both alternatives then
occupy terminal intervals at the same end of the line within the
common outer bounds, each of length at most the reciprocal of
its axial coefficient.

Use three unit pairs $(a,b),(s,c),(t,p)$ with $b,c,t\ge0$ and
$s\ge0$. The signs of $a,p$ are chosen separately. Put
$$
 \begin{aligned}
 f&=(ac,bc,s),\\
 g&=(bp+ast,bst-ap,-ct),\\
 h&=(asp-bt,bsp+at,-cp).
 \end{aligned}                                                    \tag{5}
$$
These cover every required pair. Indeed $c>0$ and $(a,b)$ is the
normalized horizontal and axial part of $f$. Expand $g$ in the
orthonormal basis $(b,-a,0),(as,bs,-c)$ of $f^\perp$. Its last
coordinate gives $t\ge0$. Use
$(2x,1-x^2)/(1+x^2)$ for $(|a|,b),(s,c),(t,|p|)$ separately
with $0\le x\le1$. For $G\le0$ the identity $AC+BG=sE$ forces
$C$ to have the weak sign of $A$ if $A\ne0$. For $A=0$ choose
the sign box with the sign of $C$.

## Exclusions on a box

The [first checker](threshold_gate_check.cpp) encloses the frame,
$w,\beta,\ell$ by closed intervals. It uses (4) and the following
tests. Each tightened interval only has to contain the possible
values for a true instance.

* The last inequality of (4) bounds $w$ below. The separate
  maxima over the containing box give
  $1+sw\le A_++4.745 B+s$ and
  $1-\ell\le C_++\max(4.745 G,-G)$. The other tests for $w,\ell$
  use $0\le\ell\le Ew$.
* By [the length test](SHORT_TUBE.md) there is a point with
  $y>1.1$. It must satisfy both outer bounds. At $X=1$ there are
  points at both signs of $y$. For $A,G\le0$ test the disjunction
  on each resulting box separately.
* For an upper support $m\le k$ with $m_y>0$ the mean length and
  slope above $y=-1$ are
  $1+(2k-m_X-m_U)/(2m_y)$ and
  $\sqrt{m_X^2+m_U^2}/m_y$. Use the thirteen rows of
  [the roof bound](ROOF.md) and record when the smaller constant
  in its last estimate is available.
* The full slab must contain the value at the contact and a value
  at each of the following witnesses. Use the two points of $X=1$,
  a point of $y=-1$, a point of $y\ge1.1$, and a point on each
  of $U=0$ and $U=1$. The transverse widths are both one.
* At the two support points eliminate $y$ with the identities
  $$
         B h=I f-E X-C U,\qquad G h=I g-s X+A U.
  $$
  The first right side at $f=1+sw$ and the second at $g=1-\ell$
  must meet the corresponding multiples of $[-\beta,1-\beta]$.
  If the multiplier interval misses zero, divide first to bound
  $\beta$. Finally
  $$
         B g-G f=-J X+H U .
  $$
  Thus $B(1-\ell)-G(1+sw)+JX-HU$ is nonnegative at a maximizing
  point of $f$ and, for $G\ge0$, nonpositive at a maximizing
  point of $g$. The points need not be the same.

After these tests a box in $A<0$, $G<0$ may pass to (1) if the
whole interval calculation verifies (2). Set
$$
          R=-A/B,\qquad S=C/G,\qquad d=s/B,\qquad e=E/(-G).
$$
Reflect $U$ once more, so that the new $w$ is $1-w$ in terms of
(4). Dividing the two branches by the absolute values of their
axial coefficients gives (1), with $\epsilon=(Ew_{\rm old}-\ell)/(-G)$.
Orthogonality gives $RS=1+de$. The checker tests the bounds by
multiplication, using exactly the reversal of $w$ in the last
test for $R-dw$.

## Fiber integration on every other box

For $m_X X+m_y y+m_U U\le k$ use $a=\max(1/128,(m_y)_-)$
where the subscript means the lower interval endpoint. Replace
$m_y$ by $a$ at cost
$((m_y)_+-a)_++4.745(a-(m_y)_-)$ on the right, using the upper
endpoint in the first term. This follows by considering both
signs of $y$. For a lower bound choose $a=\max(1/128,(m_y)_+)$
and subtract $a-(m_y)_-$ from the right. Use lower transverse
coefficients for the upper plane and upper coefficients for the
lower plane. The full slab can first be reversed by replacing
$h,\beta$ by $-h,1-\beta$. For $G\le0$ use $-g$ and reverse
its inequalities.

The common inequalities now give an interval $[l,h']$ on each
axial line. Use the same [cell integration](OBLIQUE_GATE.md#affine-bounds-and-integration)
and [integer arithmetic](gate_bounds.hpp) as for the compulsory
oblique pose. In the enlarged disjunction let the first branch be
$y\ge N$ and the second $y\ge Q$ or $y\le Q$. Split at $N$,
using $y\le N$ for the second piece. In the rising case also
split in the opposite order and take the smaller integral bound.
These bounds and the full interval bound give a cell integral
upper bound on material length $P$. For the last estimate in
[the roof argument](ROOF.md) use $L=(h'-l)_+$. In particular
$(L-2.05)_+=(h'-2.05-l)_+$. The minimum of the two upper
bounds on the cell integrals is an upper bound on the integral
of the minimum. Accumulate both the direct estimate and the
estimate with the roof constant. Either one suffices.

## Replay

From this directory run

```sh
python3 -B roof_check.py
clang++ -O3 -std=c++20 -pthread -fsanitize=undefined -fno-sanitize-recover=all \
  threshold_gate_check.cpp -o /tmp/threshold_gate_check
/tmp/threshold_gate_check 4
```

The initial parts take both signs of $a,p$, both weak signs
of $G$, and sixteen closed intervals for the parameter of $t$.
Bisection covers both closed halves. An unresolved terminal box
aborts the run. Of 156467722 boxes visited in 128 parts, 32232
are passed to (1)–(2). The maximum depth is 52. Every other
terminal box is infeasible or has the integrated volume bound at
most $v$. Thus an actual obstruction must meet (1)–(2).

## The retained supports

Use the new coordinates of (1). Put
$$
 N=\sqrt{1+R^2+d^2},\quad Q=\sqrt{1+S^2+e^2},\quad
 K=\frac{dS+Re}{R+S},\quad c=\frac{e-d}{R+S},\quad
 H=\sqrt{1+K^2+c^2}.
$$
Then
$$
 \begin{aligned}
  \max(y-RX-d(U-w)) &=N,\\
  \max(-y-SX+e(U-w)) &=Q+\epsilon,\\
  z\le U+Ky+cX &\le z+H
 \end{aligned}                                                    \tag{6}
$$
for some $z\le w$. These follow from the outer supports in (4)
and the unit normal perpendicular to the two branches. Indeed
$K-Rc=d$ and $K+Sc=e$. Here $H$ denotes the rescaled slab
width, independently of its earlier use as a frame component.

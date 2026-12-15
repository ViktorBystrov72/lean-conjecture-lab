# A quadratic estimate on the missing width at a tilt

Use the hypotheses and notation of [the tilt cut](TILT_CUT.md),
including the strict reverse ordering in the sense that at
least one pair is strict. Suppose in addition that

* row $i$ has both strict signs of height differences with
  the **strictly high** inner points,
* some point of the low end $E$ in row $j$ has $X=1$,
* the two sets of signed threshold coordinates
  $A=\{U(o):X(o)=1,\ y(o)=0\}$ and
  $B_0=\{U(b):X(b)=0,\ y(b)=0\}$ satisfy
  $\min A\ge\max B_0$. Here and below face points are material.

These sets are nonempty by [the edge result](ORDERED_EDGES.md).
[Axial projection](AXIS_PROJECTION.md) forces equality in the
last assumption. Write $a$ for the common value. For $L>0$ put
$$
 \begin{split}
 \omega(L)=\max\big(&\{0\}\\
   &{}\cup\{a-U(o):1-X(o)\le 10 L^2,\ |y(o)|\le10 L\}\\
   &{}\cup\{U(b)-a:X(b)\le10 L^2,\ |y(b)|\le10 L\}\big).
 \end{split}
$$
By compactness $\omega(L)\to0$. It measures only approach from
the side missing at the threshold.

**Theorem.** For some finite $C$ and all sufficiently small $L$,
$$
                       D(L)\le C(L^4+L^2\omega(L)).             \tag{1}
$$
Consequently at all sufficiently close positive switches,
$$
                       m(L)\le C'(L^3+L^2\omega(L)) .           \tag{2}
$$
In particular there are punctured $F$ points of $S_0$ approaching
$p$ with $u/x^2\to0$. If the material obeys the respective
one-sided bounds
$$
    a-U(o)\le K(1-X(o)+|y(o)|),\qquad
    U(b)-a\le K(X(b)+|y(b)|)
$$
near the two common-coordinate points, there are such $F$ points
with $u=O(x^3)$. No bound for either quotient from below is
assumed. The small-roll points need not themselves be switches.

## A comparison pose for every small positive tilt

There are numbers $s_0,K_0>0$ such that for every $0<s<s_0$
one can use a pose of $S_0$ with
$$
             x=s,\qquad 0<u\le K_0 s^2,\quad |v|\le K_0 u,
                    \quad 0<t\le 2u .                          \tag{3}
$$
Here the pose can be in either label. In particular no choice
continuous in $s$ is needed.

Indeed the high pairs give the bound on $v$ on both labels.
The only local zero of $u$ in $S_0$ is $p$ by freeness, as in
[the axis calculation](AXIS_PROJECTION.md#the-axial-test-and-the-topological-step).
Use the fixed positive pair $z>w$ given by
[the ordered edge theorem](ORDERED_EDGES.md). For a fixed large
$k$ and $x\ge ku>0$ the transverse test on this pair is compulsory
even in $F$, since the height excess at the inner point against
the given end point is $x+O(u)+O(x^2)>0$. Thus
$(z-w)t\le (x^2+t^2)/2$, proving (3) in this sector.
In particular $x=ku>0$ is absent in a sufficiently small
ball. Restrict the closed ball in $S_0$ to $u\ge0,\ x\ge ku$.
Its boundary relative to $S_0$ is confined to $p$ and the rim,
and it contains switches approaching $p$ by (2) of the tilt cut.
Every component of the restriction containing one of these switches
meets $p$ or the rim by boundary bumping. The tilt on the rim of
the restriction has a positive minimum if the rim is met.
The interval images under $x$ therefore cover an interval from
zero, as asserted.

At a pose (3) the unnormalized transverse form is
$X+s y+tU$ up to a constant. The normalized height comparison
of any $b$ against the given end point has excess over one
$$
                  y(b)+s(1-X(b))+O(s^2).                       \tag{4}
$$
This follows by expanding the height row at $p$, since $u,v$
are $O(s^2)$. In particular every $b$ for which (4) is
positive must pass the full transverse comparison with every
$o$, also on $F$.

## The size of points in a failing axial test

Take $0<r\le L$ and let $o,b$ violate the axial transverse
test at $r$. Set
$$
        h=y(o),\quad d=-y(b),\quad P=1-X(o),\quad Q=X(b).
$$
Then $h+d>0$ and $P+Q<r(h+d)$. As $r\to0$ such pairs
approach the product of the two threshold sets uniformly.
Indeed all limits are on opposite faces and the height
ordering forces equality at zero. We claim that on all
these pairs for small $r$,
$$
                   P\ge (h_+)^2/3,\qquad Q\ge(d_+)^2/3.         \tag{5}
$$

For $h>0$ compare $o$ at tilt $s=h$ to the fixed inner
threshold point at $a$. The height comparison fails by (4).
The transverse test gives
$$
 P\ge h^2+t(U(o)-a)-(\sqrt{1+h^2+t^2}-1)
          \ \ge\ (1/2-o(1))h^2 ,
$$
since $t=O(h^2)$ is positive and every limit of $U(o)$ is
at least $a$. For $d>0$ we only need to consider $Q<d^2$.
Use $s=d+K_2d^2$ for a sufficiently large fixed $K_2$.
Now (4) is positive because $s/d\to1$. Compare $b$ to the
fixed outer point at $a$, obtaining
$$
 Q\ge s d +t(a-U(b))-(\sqrt{1+s^2+t^2}-1)
                    \ \ge\ (1/2-o(1))d^2 .
$$
This proves (5). Thus $(h_++d_+)^2\le6(P+Q)$ and
$$
                |h|+|d|<12r,\quad |h|,|d|<6r,\quad P+Q<6r^2 .
                                                                    \tag{6}
$$
Here a negative entry has magnitude below the positive one.
Both points consequently qualify for the bounds in $\omega(L)$.

## Returning to the original pair

For the axial excess it suffices to consider $h\ge0$. Indeed
if $h<0$ replacing the outer point by the fixed point at $a$
can only increase this excess and keeps all bounds in (6).

Let $K_3$ be sufficiently large, fixed independently of $r$.
Use (3) at
$$
 s=\begin{cases}
       r,&d\le r-K_3r^2,\\
       \max(r,d)+K_3r^2,&d> r-K_3r^2 .
    \end{cases}
$$
In both cases $s\le7r$ for small $r$ and (4) is positive by
(6). In the second case $0\le s-d\le2K_3r^2$. The transverse
test at $s$ gives
$$
 s(h+d)-P-Q-s^2/2
                  \le t(U(b)-U(o))+t^2/2
                  \le C(r^2\omega(L)+r^4).
$$
Changing the left side from $s$ to $r$ costs at most
$$
   -(s-r)h+\tfrac12\big((s-d)^2-(r-d)^2\big)\le 2K_3^2r^4 ,
$$
using zero cost in the first case. Finally
$0\le r^2/2-(\sqrt{1+r^2}-1)\le r^4/8$ by squaring or
rationalization. This proves (1). The use of a larger tilt
is essential here because a full test at the original pose
was never assumed.

Apply [the tilt cut](TILT_CUT.md) to get (2). At a switch
tilt $L$, choose the point realizing $m(L)$. Its tilt is at
least $L$, and since its $u$ tends to zero, compactness and
freeness force these points to approach $p$. This gives the
first sequence assertion. The extra one-sided estimates imply
$\omega(L)=O(L)$ since all points making a positive contribution
to it approach the respective point at $a$. This gives the
second assertion.

# Testing the bottom by one sign of the second tilt

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
with $\kappa_1=k\ne0$, $\kappa_2=0$. Use $d=c+kt$, $e=a$,
$v=t+ec$ as in [the reverse cuts](REVERSE_CUTS.md). We prove
$$
         \min_{B\cap\{y=0\}}z\ \le\ \alpha_1+k\ \le\
         \max_{B\cap\{y=0\}}z .                                 \tag{1}
$$
The first threshold $x=0,y=1$ must also be present. In particular
**there is a bottom point with positive abscissa**. Otherwise every
bottom point is $(0,0,\alpha_1)$ by the first line equation, contradicting
(1) since $k\ne0$.

## A comparison on rectangles

If (1) fails, choose a sign $\epsilon$ such that
$$
           \epsilon(\alpha_1+k-z_m)<0\quad(m\in B,\ y_m=0).      \tag{2}
$$
If the threshold is missing we may use either sign without (2).
Write $q=q_2$, $l=Y_2-Y_{02}$ and $X_2=1-f(q,l)$ in the free second
box. Each original plane contributes $vq+el-A$ with $A=A_2\ge0$.
Fix any $c_0>0$. Suppose for one of the two slope signs $\sigma$ we have
$$
     \Phi_2(\sigma s)\le s^2/8\quad(r\le s\le B_0T),\qquad
                 r=o(T),\qquad T\downarrow0 .                  \tag{3}
$$
For fixed $0<a<b<B_0$ and a rectangle in the box of side lengths
$w_q,w_l$ let $E$ be its differentiability points with
$$
            aT\le\sigma v\le bT,\qquad \epsilon e\ge c_0v^2,
                    \qquad (v,e)=\nabla f .
$$
Put $R=Tr\omega_1(C_*r)$ as in the reverse cuts. Then
$$
          |E|\le C R^{3/2}\big(\sqrt{w_l/T}+\sqrt{w_q}/T\big).   \tag{4}
$$

Indeed choose the cuts with a fixed enlargement of the band in
$\sigma t/T$. Only label $A$ is needed there. Each post-cut second
row is full on $B$. At fixed $t,d$ interpolate $e$ and the second
outer position towards the centered end of the reverse cuts. Use
weight one on a slightly smaller enlargement for
$\epsilon e\ge c_0a^2T^2/2$, zero for $\epsilon e\le0$ or outside
the larger enlargement and continuous piecewise linear factors in
between. The argument for (3) of the reverse cuts keeps the second
row full on $B$. The first transverse tests are unchanged.

For the first gate take a point $b'$ failing the old transverse
alternative and any new minimizing bottom witness $m$. The old
height $n_y\cdot(b'-m)$ was at most one. A new failure in a sequence
of such changes must limit to $x_{b'}=0$, $y_{b'}=1$, $y_m=0$, hence
$z_{b'}=\alpha_1+k$. This is impossible if the threshold is missing.
Otherwise the derivative of this height in $e$ at fixed $t,d$ tends
uniformly along the interpolation to $-(\alpha_1+k-z_m)$ at the
limiting pair, by [the fixed first row identity](ReverseCuts.lean).
The increment of $e$ has sign $-\epsilon$ for every nonzero change.
Thus (2) strictly decreases the height on such a sequence. Use the
actual height extrema of $B$ in the new tests.

All losses still come from the two joins at the first outer point.
The new second graph function $g$ satisfies $g\le f$ and
$\int(f-g)\le CR^3$ on the free box by maximality and
[attachment of the columns](PARTIAL_PLANES.md#separation-of-the-slopes).
Every new plane with horizontal slope sufficiently close to the target
interval comes from the smaller enlargement, since $v=t+O(T^3)$.
Its signed vertical slope is at most $c_0a^2T^2/2$. Thus at common
differentiability points of $E$ the horizontal derivatives differ by
at least $cT$ or the vertical ones by at least $cT^2$. Apply the
[line estimate](PARTIAL_PLANES.md#passing-from-volume-back-to-area)
on the respective sections of the rectangle and Cauchy–Schwarz in
the other coordinate. Keeping that length gives (4).

## The last crossing on the chosen tilt sign

We adapt [the one-sign strip](NEGATIVE_TILTS.md) to (4). This step
uses the lengths in (4), since the volume budget alone need not give
a sufficiently small bound on the whole box. For any fixed $C_1$,
suppose an original plane has
$$
      |v|=T\downarrow0,\qquad \epsilon e>0,\qquad
                A\le C_1 L T^2,\qquad L\downarrow0.
$$
For $\sigma=\operatorname{sign}v$ let $r$ be the last crossing
$\Phi_2(\sigma r)=r^2/8$ below $T$. It exists by the
[upper limit on both sides](OSCILLATING_SUPPORT.md#reaching-the-upper-coefficient)
and $\Phi_2(v)=A+o(T^2)$. Monotonicity gives $r=o(T)$. We claim
$$
                             r\le C L T.                         \tag{5}
$$
Otherwise $A=o(Tr)$ on a subsequence. The
[forced patch](NO_ISOLATED_PAIR.md#a-forced-patch-of-surface)
applies with horizontal coordinate $\sigma q$. Its witness has
$|q_*|\asymp r$ and $e l_*<0$. The patch has $|q|\le C r$,
$|l|\le C r/T$ and area at least $c r^2/T$. Almost every point
has slope of sign $\sigma$ and magnitude between $T/2$ and $C_2 T$,
with vertical slope of sign $\epsilon$ and magnitude at least
$c_0$ times the squared horizontal slope for a fixed $c_0>0$.
Indeed interpolation with the witness forces the tilt to have sign
opposite to $l_*$ and the intercept ratio tends uniformly to zero.
Use a realizing plane with an inner endpoint for the magnitude bound.

The gap extends past the occupied slopes by a fixed fraction of $T$.
Up to $T$ this follows from the last crossing. Beyond $T$ use the
uniform $o(T^2)$ support there at occupied slopes, monotonicity up
to their supremum and the $O(T)$ local Lipschitz bound. One may
pass to a limit of the essential supremum divided by $T$ to use
fixed constants. Now (4) on the enclosing rectangle gives
$$
        c r^2/T\le C (Tr\omega_1(C_*r))^{3/2}\sqrt r/T
                   \le C' T^{1/2}r^2,
$$
which is impossible. This proves (5).

## Counting short intervals of height

Set $m(l)=f(0,\epsilon l)$ and $p(l)=\sqrt{m'_+(l)}$ for small
$l>0$. Then $p$ is positive, nondecreasing and tends to zero.
For small $L>0$ put $P=p(L)$. Split $(0,L)$ into the ranges
$S/2<p(l)\le S$ for $S=2^{-n}P$, $n\ge0$. Each range of positive
length $w$ is an interval up to endpoints. Apply the
[short interval construction](HEIGHT_WINDOWS.md#short-intervals-of-the-height-variable)
through the test at its upper endpoint, with the chosen height sign.
It gives area at least $c S w^2$ in a rectangle of lengths $CSw,w$
at points $(q,\epsilon l)$ with
$$
   c_2 S\le |v|\le C_2 S,\qquad A\le C_1 L v^2,\qquad
                         \epsilon e\ge c_0 v^2 .
$$
This construction uses only the free graph, the inner equality and
the centered support bounds, so it works with $\kappa_2=0$.

Split the samples by slope sign. On each occupied part take its
supremum slope magnitude $s_*$. By (5) the last crossing is at or
before $C L S$ for every one of these planes. The gap therefore
holds from $C L S$ to $s_*$. The support at $s_*$ is $o(S^2)$ by
continuity and the uniform intercept comparison, so the gap extends
a fixed fraction past $s_*$. Use (4) at scale $s_*$, with lower
endpoint $C L S$ and rectangle lengths $C S w,w$. This yields
$$
         c S w^2\le C(S^2L)^{3/2}\sqrt{w/S},\qquad w\le C' S L .
$$
All constants are uniform, since any sequence of offending ranges
as $L\to0$ satisfies precisely the hypotheses just used. Summing the
geometric series gives $L\le 2C' P L$, impossible as $P\to0$.
This proves (1) and the threshold assertion.

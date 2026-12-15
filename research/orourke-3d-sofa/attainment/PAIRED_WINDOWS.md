# Two patches at comparable slopes

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md)
and $\kappa_1\kappa_2\ne0$, without an inward direction assumption.
Use either row order. Write $i$ for the first row, $j$ for the
other, and drop the index $i$ on the first row's functions.
By [the two end alignments](TWO_ALIGNMENTS.md) one sign $\sigma$
has $\Lambda_\sigma>0$ and the other has $\Lambda_{-\sigma}=0$.
Use
$$
  q=\sigma q_i,\quad l=Y_i-Y_{0i},\quad s=\sigma t,\quad
  \phi(s)=\Phi_i(\sigma s),\quad
  f(q,l)=\max(sq+dl-A),\quad \epsilon_*=-\operatorname{sign}(\kappa_1\kappa_2).
$$
The maximum here uses the local trace as in
[the graph argument](NO_ISOLATED_PAIR.md#the-local-graph).
Set $\beta=1/4$ and $\gamma=\gamma_i$.

**Theorem.** In both rows, on **each** sign of the slope, the
limit set of $\Phi_i(t)/(\gamma_i t^2)$ at zero is $[0,1]$.
There are scales $R\downarrow0$ on the positive side of the
signed coordinate $s$ with
$$
   \phi(R)=\beta\gamma R^2,\qquad
   \phi(s)\le\beta\gamma s^2\quad(h\le s\le R),\qquad h=o(R^2).
                                                                    \tag{1}
$$
For any such sequence and any material maximizer
$(X_*,q_*,l_*)$ at $R$, put
$$
                          L=|l_*|,\qquad P=R/L.
$$
Eventually $l_*$ has sign $-\epsilon_*$ and $P\to0$.
There are two disjoint patches of the outer graph, each of
**base area** at least $c R L$, with the following properties
almost everywhere on the respective patches.
$$
 \begin{array}{c|cc}
          & s & d\\ \hline
       1  & cP\le s\le CP & \epsilon_* d\ge cP^2\\
       2  & cP\le -s\le CP & -\epsilon_* d\ge cP^2 .
 \end{array}                                                       \tag{2}
$$
Both patches have $q\asymp R$, $l/l_*\asymp1$ and $A\le C R P$.
In particular both signs are exposed at comparable scales in
the same quadrant of the graph base. Moreover
$$
 \begin{aligned}
         L_{i,-\epsilon_*}(C_0P)&\ge L/2,&
                      L_i(c_0P)&\le C_1 L,\\
         L_i(C_0P)&\le C P m L_j(K P^2 m),&
                        m&=\omega_j(C_2P)                         \tag{3}
 \end{aligned}
$$
for suitable fixed positive constants. The first two bounds
allow a jump in the inverse slope functions. The last bound
implies $L=o(\sqrt R)$.

## A gap sufficiently long for the first test

The proof of [the two end alignments](TWO_ALIGNMENTS.md#finding-scales-in-either-row)
gives planes of positive signed slope $S\downarrow0$ with
$A=o(S^2)$ satisfying (3) there at scales comparable to $S$.
The last crossing of $\phi(u)=\beta\gamma u^2$ below such
an $S$ is $o(S^2)$. To check this for the actual plane,
the proof there bounds the crossing by $C S^2 N$, $N\to0$,
for the rectangle it produces. Its occupied slopes and $S$
are all comparable and have $\phi=o(S^2)$. Hence they have
the same last crossing by monotonicity. Take this crossing
for $h$ and the first crossing above $S$ for $R$. It exists
and tends to zero by the [upper limit](OSCILLATING_SUPPORT.md).
This proves (1).

Now take any sequence as in (1). On any fixed band
$aR\le s\le bR$ with $0<a<b<1$, the
[signed area bound](OUTER_FLUX.md) gives at most
$C R h\omega_j(C h)=o(R^3)$ of base area in the free box.
This is the only small area assertion for positive slopes
of order $R$ needed below. At every maximizer we have
$$
       c_* R\le q_*\le C_* R,\qquad
                  0\le 1-X_*\le C_*R^2,\qquad l_*\to0.           \tag{4}
$$
Use $X_*\le1$, the equality at $R$, comparison with $2R$
and uniqueness at zero.

In fact $|l_*|/R\to\infty$. For this step use
[the argument giving a larger slope](NO_ISOLATED_PAIR.md#finding-a-larger-slope-with-a-small-intercept).
Its rectangle of dimensions $\nu R,2R^2$ at fixed small $\nu$
requires only the $o(R^3)$ bound just proved. Thus on a
subsequence of any proposed countersequence there is a plane
with $s/R\to+\infty$ and $A=o(s R)$. Testing this plane at
the maximizer gives
$$
        C s^2 |l_*|\ \ge\ s q_*-A-(1-X_*)\ \ge\ c s R .
$$
Here $s\to0$, which contradicts a bounded ratio $|l_*|/R$.
In particular $P\to0$, $P/R\to\infty$.

## Two rectangles using one witness

Write $q=\xi q_*$, $l=\theta l_*$. Choose a sufficiently small
fixed $\lambda>0$. In each rectangle use
$\lambda/4\le\xi\le\lambda/2$. Take the respective height ranges
$$
 \begin{array}{ll}
     1:&\lambda/32\le\theta\le\lambda/16,\\
     2:&3\lambda/4\le\theta\le\lambda .
 \end{array}                                                       \tag{5}
$$
Everywhere $f\ge c q^2>0$ from the available slope
$s=q/(2C)$ for a sufficiently large fixed $C$, using
$|d|+A\le C s^2$ and $l\to0$. At a differentiability point
take a realizing plane with an inner endpoint by the
[contact distribution argument](NO_ISOLATED_PAIR.md#the-local-graph).
The following two inequalities hold, with $D=d l_*$:
$$
 \begin{aligned}
     0<f&\le \theta(1-X_*)+(\xi-\theta)s q_* ,\\
     (1-\xi)s q_*+(1-\theta)D&\le1-X_* .
 \end{aligned}                                                     \tag{6}
$$
The first interpolates the witness with the singleton and
uses $A\ge0$. The second subtracts the value at the sample
from the upper bound at the witness. The
[scalar checks](GapArea.lean) give these inequalities and
both tilt comparisons below.

In rectangle 1 every active $s$ is positive eventually.
Indeed for $s<0$ the first inequality gives $|s|\le C R$,
so $f\le |d| L=o(R^2)$, contrary to the fixed-$\lambda$
lower bound. In rectangle 2 every positive $s$ is at most
$C_3R$ by the first inequality, for $C_3$ independent of
$\lambda$. Zero is impossible in either rectangle.

For each fixed $B\ge C_3$, all positive slopes $s\le B R$
together cover $o(R L)$ of either rectangle. Here are the
details, including the role of choosing $\lambda$ small.
At such a point
$$
        s\ge a_\lambda R,\qquad
        \phi(s)=A+o(R^2)\le (C_*/2)\lambda R s+o(R^2).
$$
For the lower bound use $f\ge c q^2$, $A\ge0$ and $|d|L=o(R^2)$.
Convexity and $\phi(0)=0$ imply
$\phi(s)/s\ge\beta\gamma R$ for $s\ge R$. Also
$\phi(s)\ge\beta\gamma R^2/2$ on $[bR,R]$ for a fixed
$b<1$ close to one, by the $O(R)$ bound on its one-sided
slopes there. Thus for all sufficiently small fixed $\lambda$,
independently of $B$, we must have $s<bR$. The signed area
estimate above gives $o(R^3)=o(RL)$ as claimed. The errors
may depend on $B$, which is kept fixed in taking this limit.

In rectangle 1 discard these points with $B$ a sufficiently
large constant. For the remaining $s>B R$ the second inequality
of (6) gives $D\le-c s R$. Hence $s\ge c P$ by $|d|\le C s^2$.
We have $A\le s q\le C s R=o(s^2)$. At the chosen plane
the inner equality now gives $|d|\ge c s^2$. Positivity of
$f$ implies $\theta |d| L\le \xi s q_*$, so $s\le C P$.
The tilt sign is opposite to that of $l_*$.

In rectangle 2 discard the negligible positive part. For
$s<0$ we have $\theta D\ge \xi |s|q_*+A$, so $D>0$,
$|s|\ge cP$ and $A\le C s^2 L$. Again $|d|\ge c s^2$.
The second inequality of (6) gives
$$
               c s^2 L\le C(R^2+|s|R),
$$
hence $|s|\le C P$. The tilt sign agrees with that of $l_*$.
All constants in the two slope comparisons can be made
independent of sufficiently small fixed $\lambda$, since
$\xi/\theta$ stays between fixed positive constants.

## The sign and the height bounds

If $l_*$ had sign $\epsilon_*$ on a subsequence, rectangle 2
would be on the favorable tilt sign for the aligned slope sign.
Every counted plane there has $A\le C L s^2$. Its last crossing
is at most $C P L$ by the
[favorable estimate](HEIGHT_WINDOWS.md#comparing-opposite-heights-at-a-prescribed-slope).
That proof needs only $A\le C L s^2$ with $L\to0$ for this step.
The crossing is common to the counted slopes since their sizes
are comparable and their centered support ratios tend uniformly
to zero. The gap extends a fixed fraction beyond their supremum
as in the same argument. Apply (4) of the height comparison
with horizontal length $O(P L)$, vertical length $O(L)$
and cost parameter at most $C P^2 L$. This bounds the counted
area by $C P^{5/2}L^2$, contradicting its lower bound
$c P L^2$. This proves the sign assertion and (2).
Since $A=o(s^2)$ on both patches, the two lower limits vanish.
The upper limits and continuity give the asserted limit sets.

At a height $\theta l_*$ with $0<\theta<1/2$ and $q=0$,
take a plane with an inner endpoint where the restriction to
the line is differentiable. Its tilt has the sign of $l_*$,
and $A\le |d|L=o(s^2)$, so $|d|\ge c s^2$. Subtracting
its value at this point from its bound at the witness gives
$c s^2 L\le C(R^2+|s|R)$, hence $|s|\le C P$. This proves
the first bound in (3) by monotonicity of the height derivative.
Enlarge $C_0$ if necessary. On each sign of the height, one
of the two patches supplies a plane with that tilt sign,
$|d|\ge cP^2$ and $A\le C R P$. At height magnitude $C_1 L$
a test with this plane gives a secant slope at least $cP^2/2$
for fixed large $C_1$. This proves the second bound in (3).
Finally rectangle 1 supplies a plane of the nonzero slope sign
satisfying (3) of [the comparison on both sides](TWO_ALIGNMENTS.md)
at scale $C_0P$, using the first bound in (3) here. Its
[refinement](TWO_ALIGNMENTS.md#a-second-factor-from-the-opposite-graph)
gives the last inequality. Since $P=R/L$, it gives
$L^2=o(R)$.

These paired patches are necessary under the two local hypotheses.
They do not rule out the repeated changes of scale between the rows.

# An interval of constant inverse heights in the opposite row

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md),
with both line slopes nonzero. Use either row order and the
two patches and quantities $R,P,L$ of
[the paired windows](PAIRED_WINDOWS.md). In that notation there
are fixed $C,c>0$ such that, with
$$
                      m=\omega_j(C_2P),\qquad
                      B=L_j(C P^2 m),
$$
the following hold for all late indices. Here $C_2$ is taken
sufficiently large and $C$ is independent of the scale.
$$
 \begin{aligned}
       L_i(C_0P)&\le C P m B,\qquad R\le C P^2 m B,\\
       L_{j,\epsilon}(u)&=L_{j,\epsilon}(cP)
          \quad(C P^2 m B\le u\le cP,\ \epsilon=\pm1),\\
       B&=L_j(cP)=L_{j,-\epsilon_*}(cP).
 \end{aligned}                                                     \tag{1}
$$
The maximum on the last line is strict between the two height
signs. The constants $C_0$ and $C_2$ may be enlarged together
as specified below. The interval of constancy is in the slope
variable. It is not an assertion that the material has a face
of positive length at the singleton.

## A necessary condition at every balanced rotation

Use the original trace and both labels wherever available.
For the centered margins $W_i$ of
[the two profiles](SMALL_MARGIN.md#the-two-profiles) use signed
arguments here, so that
$$
       W_i(s)=\sqrt{1+(1+\kappa_i^2)s^2}-1-\Phi_i(s).
$$
There is a constant $K$ such that at every sufficiently close
rotation carrying a balanced packet, different from the switch,
$$
                     W_i(s_i)\le K\Psi_i(s_i)
             \quad\text{in at least one row }i.                  \tag{2}
$$
This part does not need either of the paired windows.

Suppose otherwise. On a sequence tending to the switch, in
**both** rows $\Delta_i>0$ and $\Psi_i(s_i)=o(\Delta_i)$,
since $W_i=\Delta_i+o(|d_i|)$ and $\Delta_i\ge c_* |d_i|$.
Pass to fixed labels, fixed signs of $d_i$, and limits of all
weights and endpoints in the four slots. Use the independent
variables $(v,d_1,d_2)$ of the
[packet calculation](PRESSURE_STRIPS.md#coordinates-and-labels).
Balance means that the weighted sum of derivatives of the unit
differences vanishes in each variable.

For a transverse pair at equality in row $i$ the inner point
$b'$ satisfies
$$
              d_i(Y_{0i}-Y_i(b'))\ge\Delta_i-\Psi_i(s_i).
$$
In particular its height difference from the singleton has
the sign of $d_i$ and magnitude bounded away from zero.
The limiting gradient in the three variables has just that
one nonzero entry, at $d_i$. Indeed the centered $v$ derivative
vanishes by the contact line equation and the other transverse
tilt has zero derivative at the switch. This conclusion uses
actual inner equalities, without a lower bound on the limiting
weight of any branch.

For an active height pair in row $i$ the companion weakly
fails, so the same inequality holds. Its inner point tends to
the threshold with $Y_i=1$, whence $d_i>0$. The row cannot
be full at these poses. Otherwise at a fixed strictly low inner
witness of height $m_i<1$ fullness gives
$\Delta_i+d_i(m_i-Y_{0i})\ge0$. At the active height point
the corresponding expression is then at least
$d_i(1-m_i)/2$, whereas it is at most $\Psi_i(s_i)=o(\Delta_i)$.
This contradicts $d_i\ge c\Delta_i$ from the displayed inequality.
There can therefore be height pairs in at most one row. Choose
the order to put those pairs in the first row, using the
[proper reversal](END_CORRECTION.md#statement) if needed.

In the absence of height pairs both transverse weights must
vanish in the limit by the two tilt equations. Otherwise a
height pair measures bottom to gate height, with gate point
tending to $b'=(0,1,\alpha_1+\kappa_1)$ and a bottom witness
$m'$ at the limit. Its limiting $d_1$ derivative is $x_{m'}\ge0$
by differentiating the middle row. The limiting first transverse
derivatives in $d_1$ are strictly positive. Thus the first
transverse weight vanishes and every height pair of positive
limiting weight has $x_{m'}=0$. The line condition then puts
$m'=(0,0,\alpha_1)$. The limiting $v$ derivative of each such
height difference equals
$$
          (\kappa_1,0,\kappa_2)\cdot(b'-m')=\kappa_1\kappa_2\ne0.
$$
The transverse terms have zero limiting $v$ derivatives, so
all height weight vanishes too. The $d_2$ equation gives zero
remaining weight. This contradicts total weight one and proves
(2). The proof never divides by a packet weight.

## Both signs have long gaps in one row

Use $B_0=L_j(K_0P^2m)$ with fixed $K_0$ large enough for
(3) of the paired windows. Write $\eta=P^2m B_0$.
In particular $R=P L\le C\eta$ and $\eta=o(P^2)$.
In the first row we have, on both signs of $s$,
$$
          \Phi_i(s)\le\gamma_i s^2/4
                    \qquad (C_3\eta\le |s|\le c_3P).            \tag{3}
$$

For the sign of the first patch, take a realizing plane
there. It satisfies (3) of
[the comparison on both sides](TWO_ALIGNMENTS.md) at scale
$C_0P$. In the proof of the
[refinement](TWO_ALIGNMENTS.md#a-second-factor-from-the-opposite-graph)
the common last crossing is at most $C P^2 m N$, with
$N\le C B_0$. It is also the last crossing below our realizing
slope, by comparability of the slopes and the vanishing
centered support ratios as in the first step of the paired
windows.

For the other sign, take a realizing plane in the second
patch. Write $S=|s|\asymp P$ and denote the last crossing
below $S$ by $r$. Either $r=O(R)$ or we can test along a
sequence $r/R\to\infty$. In the latter case $A=O(P R)=o(S r)$.
The [witness at the last crossing](NO_ISOLATED_PAIR.md#a-forced-patch-of-surface)
has height displacement of sign **opposite** to $d$, hence
of sign $\epsilon_*$, and magnitude $l'\ge c r/P$. Its
horizontal coordinate has magnitude at most $C r$ and its
outer deficit is at most $C r^2$. Testing at this witness
as in [the height bounds](PAIRED_WINDOWS.md#the-sign-and-the-height-bounds)
gives
$$
                  L_{i,\epsilon_*}(C_4P)\ge l'/2.
$$
Explicitly, a realizing plane at zero horizontal coordinate
and between zero and half this height, with inner endpoint,
has tilt of magnitude at least $c s'^2$ for its slope $s'$.
Subtracting its value from its bound at the witness gives
$c s'^2 l'\le C(r^2+|s'|r)$, so $|s'|\le C P$.
By (4) of the refined height comparison at $C_4P$,
$r\le C P l'\le C P^2 m B_0$. Take $C_0,C_2,K_0$ large
enough for both uses. The needed $C_4$ uses only the patch
constants and the witness bound. These choices do not depend
on the proposed sequence with $r/R\to\infty$. This proves
the uniform bound on $r$ by contradiction. Taking $c_3$
small and $C_3$ large now gives (3) for both signs.

## Excluding derivative values in the second graph

For a differentiability height $l>0$ of $g_{j,\epsilon}$
take a point of the graph at horizontal coordinate zero and
height displacement $\epsilon l$. It is in the free box, and
[the contact distribution](FORCES.md#surface-area-and-force-transmission)
places it on a transverse pair in a balanced packet. Indeed it
is on the essential boundary, and the compact support of
the endpoint measure is contained in the union of the endpoint
images of packets in the support of the packet law. The weight
of this pair in that packet may be zero. As $l\to0$ the
rotations tend to the switch. The plane has slope $s_j\ne0$,
tilt $|d_j|=p_{j,\epsilon}(l)^2$ and intercept at most
$l|d_j|=o(s_j^2)$. The inner equality and the gap estimates
therefore give
$$
       c'|s_j|\le p_{j,\epsilon}(l)\le C'|s_j|,\qquad
       W_j(s_j)\sim\gamma_j s_j^2 .
$$
Since $\Psi_j(s_j)=o(s_j^2)$, (2) requires
$W_i(s_i)\le K\Psi_i(s_i)=o(s_i^2)$. This contradicts (3)
if $C_3\eta\le|s_i|\le c_3P$. Recall $|s_i|/|s_j|\to1$.
Consequently $p_{j,\epsilon}$ misses $[C_5\eta,c_5P]$
at all sufficiently small differentiability heights for a
large fixed $C_5$ and a small fixed $c_5$. A contrary sequence
of heights in the fixed local interval must tend to zero
by monotonicity and strict positivity away from zero.

Each function $p_{j,\epsilon}$ is nondecreasing and the
difference of the inverse heights at two levels equals the
length between those levels in the height variable, up to
endpoints. Thus $L_{j,\epsilon}$ is constant throughout
$[C_5\eta,c_5P]$. This uses no continuity of the inverse.
In particular $K_0 P^2m$ is in this interval eventually.
Any larger fixed multiplier in place of $K_0$ has the same
property. Take $c\le c_5$ and a single sufficiently large
$C$ in (1). The first line follows from the paired windows.
The smaller height in row $j$ must be that on the side
$\epsilon_*$, since at scale $cP$ it is at most
$C' P L_i(cP)\le C'' P^2 m B$ by
[the height comparison](HEIGHT_WINDOWS.md). This proves (1).

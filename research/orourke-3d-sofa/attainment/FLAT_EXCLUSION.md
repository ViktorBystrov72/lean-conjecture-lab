# Excluding exactly one horizontal contact line

**Theorem.** A relaxed maximizer with a compact connected marked trace
cannot have an unmarked switch satisfying hypotheses 1 and 2 of
[the gap estimate](GAP_AREA.md#hypotheses-and-statement) with exactly
one of $\kappa_1,\kappa_2$ zero. There is no assumption on inward
directions at the thresholds or on the end faces of the material.

Use [proper reversal](END_CORRECTION.md#statement) if necessary to put
$\kappa_1=k\ne0$, $\kappa_2=0$. We use the original material and
supports throughout. The [bottom test](REVERSE_HEIGHTS.md) gives a
point on $y=0$ with $x>0$. Two consequences will be used separately.

* On **both** slope signs, the [end estimates](FLAT_ENDS.md) bound the
  area of the second graph with $|v|\asymp S$, $\Delta_2\ge\eta v^2$
  by $C_\eta S^2\omega_1(CS)=o(S^2)$ for fixed $\eta>0$ and fixed
  band ratios. Only the first two applications of the end boxes
  are needed, before the iteration of power bounds.
* On the sign $\sigma k<0$ we can use
  [the signed comparison](REVERSE_FLUX.md) across a second gap.

## A pair of second slopes

Use the free graph $X_2=1-f(q,l)$, $q=q_2$, $l=Y_2-Y_{02}$. We
record the single-row selection carefully since we will use a gap in
**row two** and an estimate for the opposite modulus in **row one**.
There exist $P\to0$, $0<r=o(P)$ and $L=r/P$ with the following
properties for fixed positive constants $a<b<B_0$ and $c_0$.

1. $\omega_2(Jr)\le C_J L$ for every fixed $J$.
2. $\Phi_2(v)\le v^2/8$ for $r\le |v|\le c_0P$. On the sign
   $\sigma k<0$ the gap extends to $B_0P$.
3. The base area with $aP\le\sigma v\le bP$ is at least $c r L$.

Here is a derivation. By [oscillation](OSCILLATING_SUPPORT.md), the
upper limit of $2\Phi_2(v)/v^2$ is one on both sides and the lower
limit is zero on at least one. Use an upward crossing $R$ of $1/4$
on that side after a gap starting at $o(R)$. Reflect $q,v$ together
if necessary in this selection only, so the crossing is positive.
Take a material maximizer there, with $q_0\asymp R$, $1-X_0=O(R^2)$,
$l_0\to0$. By [the test rectangle](FLAT_ROW.md#a-thicker-test-rectangle)
$|l_0|/R\to\infty$. Indeed the rectangle there uses only the graph
facts and the $o(R^2)$ area bound on the low part of the crossing,
which is available here by the first consequence above. Set
$P=R/|l_0|$. Then $P\to0$, $R=o(P)$.

Now apply [the two samples](FLAT_MATCHING.md#two-slopes-with-the-same-limiting-ratio)
to the second graph, with $(v,e,A_2)$ for the plane data. Their
small positive slopes of order $R$ again cover $o(R^2)$, negligible
compared to $R|l_0|$ at each fixed sampling fraction. This is the
only area input of that selection. It gives two planes with
$$
     v_+\asymp P,\quad -v_-\asymp P,\quad
     e_\pm/(Pv_\pm)\to m\ne0,\quad A_{2,\pm}=o(PR).             \tag{1}
$$
We have returned to the original coordinates, exchanging the two
planes and negating $m$ if the selection used a reflection.

Let $r$ be the larger of the last crossings of $1/4$ below these
slopes on their respective sides. Then $R\le r=o(P)$ by the
intercept bound and monotonicity. The two gaps therefore extend to
$c_0P$ for small fixed $c_0$. If $1-X_2\le J^2r^2$ then $|q|\le C_Jr$
by the probes at $\pm r$. Using both planes in (1) gives
$$
                    |l|\le C_J L,\qquad q+mPl=o(r).            \tag{2}
$$
Indeed the tilts have opposite signs and order $P^2$. Divide by the
signed slopes after bounding $l$ to obtain the second estimate.
This proves property 1. A material maximizer $(q_*,l_*)$ at the
crossing $r$ has $|q_*|\asymp r$, hence $|l_*|\asymp L$.

Use the [displaced samples](FLAT_MATCHING.md#enlarging-the-samples-without-losing-the-ratio)
on the required sign. Explicitly take $1/4\le\theta\le1/2$,
$\delta r\le w\le2\delta r$ for small fixed $\delta>0$ and
$(q,l)=(\theta q_*+\sigma w,\theta l_*)$. Their area is comparable
to $rL$. The plane of sign $\sigma$ in (1) gives $f\ge cPw$ by (2).
Interpolation at the witness gives $f\le Cr^2+\sigma v w$ for every
active slope, so $\sigma v\ge c'P$. For almost every sample take a
realizing plane with an inner endpoint. Then $A_2\le C(|v|r+v^2L)$,
so $A_2=o(v^2)$ and $|e|\ge c v^2$. If $el_*<0$ positivity gives
$|e|L\le C|v|r$. For the other sign, subtract the sample from the
witness to obtain $|e|L\le C(|v|r+r^2)$. Thus $|v|\le C P$.
The support is $o(P^2)$ at the occupied slopes and at the original
plane of sign $\sigma$. By monotonicity between them and the $O(P)$
local Lipschitz bound the gap extends a fixed fraction of $P$ past
the essential supremum of the occupied slopes. Pass to a subsequence
of the normalized suprema to obtain the fixed $a,b,B_0$ in properties
2 and 3. These arguments use (2) only for the second singleton. No
estimate of the first modulus has been used in (2).

## The first modulus at the same scale

We claim for every fixed $J>0$ that
$$
                           \omega_1(Jr)\le C_J L.                \tag{3}
$$
Use the [inverse heights](HEIGHT_WINDOWS.md) $L_1$ and the
[reverse cuts](REVERSE_CUTS.md) on both signs of property 2. For
fixed $0<c_1<c_0$ and a sufficiently large fixed $J_0$ this gives
$$
    \Psi_1(t)\le C|t|\rho\quad(|t|\le c_1P),\qquad
                         \rho=r\omega_1(J_0r).                  \tag{4}
$$
In particular $\rho\le C r$. We will bound $L_1(c_2P)$ for a small
fixed $c_2>0$ without any lower bound on $L$ relative to $P$.

On either height sign split the interval defining $L_1(c_2P)$ into
ranges $S/2<p_{1,\epsilon}\le S$, $S=2^{-n}c_2P$, $n\ge0$. For a
range of length $w>0$, the [short interval argument](HEIGHT_WINDOWS.md#short-intervals-of-the-height-variable)
provides first graph area $\ge c S w^2$ at $c_3S\le|t|\le C_3S$
with $\Delta_1\ge\eta t^2$ for fixed $\eta>0$. All constants here
are independent of $c_2$. The total length of the ranges with
$S\le Kr$ for any fixed large $K$ is bounded by
$$
            L_1(Kr)\le C_K\sqrt{r\omega_2(C_K r)}
                       \le C'_K\sqrt P\,L                        \tag{5}
$$
by [the first-row area bound](FLAT_ROW.md) and property 1.

Consider the remaining ranges. Choose $K$ sufficiently large and
$c_2$ sufficiently small so that $r\le |v|\le c_0P$ on every
contributing local packet, using $v=t+O(t^3)$. Thus
$\Delta_2\ge c v^2$ by property 2 and the support comparison.
Use one [packet law with end control](END_PRESSURE.md). By
[the two large margins](FLAT_CHARGE.md#a-gap-in-the-possible-margins)
there is a lower pair, $t_X\le CS^2t_L$, and the first bottom corner
$p_0=(0,0,\alpha_1)$ minimizes $ktx$ on the bottom in the limit.
Since there is a bottom point with $x>0$, necessarily $kt>0$.
These are uniform conclusions for sufficiently small scales, as
failure would give a contrary sequence in that argument.

At each minimizing bottom endpoint $m$, comparison with $p_0$ gives
$$
            x_m\le C_4 S|q_1(m)|,\qquad y_m\le C_4 S^2|q_1(m)|.
$$
Indeed $(n_y)_x=kt+O(S^2)\ge cS$, $(n_y)_y+k(n_y)_z\to1$,
$(n_y)_z=O(S^2)$ in [the end comparison](FLAT_ENDS.md#boxes-at-the-ends).
Make $c_2$ small enough that (4) applies at $\pm 2 C_4 S$. Then
$2C_4 S|q_1(m)|\le x_m+C S\rho$. Hence the bottom endpoints are
in a box about $p_0$ with side lengths of orders $S\rho,S^2\rho,\rho$.
By the end estimate the packet integrals in this band satisfy
$$
              \int t_L\,d\mu\le C S\rho^2,\qquad
              \int t_X\,d\mu\le C S^3\rho^2 .                   \tag{6}
$$
The [first outer projection](HEIGHT_CHARGE.md#how-much-area-the-other-row-can-supply)
bounds the sample area by $3V$ times the latter integral. Indeed its
first slopes and margin are determined almost everywhere, and the
second margin holds for every contributing local pose. Freeness
excludes other poses in the box. It follows that $w\le CS\rho$.
Summing these lengths and (5) gives
$$
           L_1(c_2P)\le C(\sqrt P\,L+P\rho)\le C'L ,
$$
since $r=PL$. Finally the [elementary inverse bound](HEIGHT_WINDOWS.md#comparing-opposite-heights-at-a-prescribed-slope)
gives $\omega_1(Jr)\le C(L_1(c_2P)+Jr/(c_2P))$, proving (3).

## Contradiction

Apply [the signed comparison](REVERSE_FLUX.md) at $T=P$ on the sign
$\sigma k<0$ from property 2. Its constant $C_*$ is fixed, so (3)
and property 3 imply
$$
                         c r L\le C P r\omega_1(C_*r)
                                  \le C' P r L .                 \tag{7}
$$
Since $rL>0$ and $P\to0$, this is impossible. This proves the theorem.

Together with [the exclusion for two nonzero coefficients](HEIGHT_CHARGE.md),
this leaves only two horizontal lines **within hypotheses 1 and 2**.
The hypotheses have not been proved for arbitrary accumulations of
switches. This result alone does not settle attainment.

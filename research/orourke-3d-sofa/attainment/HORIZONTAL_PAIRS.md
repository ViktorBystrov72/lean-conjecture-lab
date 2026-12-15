# Paired slopes when both contact lines are horizontal

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
with both line coefficients zero. Work in either order, applying the
[proper reversal](END_CORRECTION.md#statement) first if necessary.
Write $q=z-\alpha_1$, $l=y-Y_{01}$, $X=x$ and $1-f(q,l)$ for the
outer graph in this order. Use $t,d,A$ for its slope, tilt and
intercept. Put $\theta=1/\sqrt2$, $x_*=\sqrt2-1$ and
$\omega=\max_i\omega_i$ as in [the power bound](HORIZONTAL_POWER.md).

**Claim.** The set of limit values of $2\Phi_i(s)/s^2$ is $[0,1]$
on each side of zero for each row. In the chosen order there are
scales $P\to0$, $0<r=o(P)$, $L=r/P$ and a real $m\ne0$ such that
$$
 \begin{gathered}
 L\le C P^\theta,\qquad \omega_1(Jr)\le C_J L,\qquad
 r\omega(Jr)\le C_J P^{1+2\theta}=o(P^2),                       \tag{1}\\
 \Phi_1(s)\le s^2/8\qquad (r\le |s|\le c_0 P) .                \tag{2}
 \end{gathered}
$$
Here $J>0$ is any fixed constant. On each sign $\sigma=\pm1$, for
any sufficiently small fixed $\delta>0$, a strip of base area at
least $c\delta r L$ has, almost everywhere,
$$
 aP\le\sigma t\le bP,\qquad
 \left|\frac{d}{Pt}-m\right|\le C\delta+o(1),\qquad
 A\le C(\delta P r+r^2).                                       \tag{3}
$$
On that sign (2) extends to $B_0P$ for some $B_0>b$. One can take
a subsequence for the band constants for each fixed $\delta$.
The comparison constants in (3), including a positive lower bound
for $a$ and a finite upper bound for $b$, are uniform in $\delta$.
The signs in (3) use the original $q$ in this order.

## Producing a sufficiently long gap

Take differentiability heights $l>0$ tending to zero for $g(l)=f(0,l)$.
Use [an active plane with an inner endpoint](NEGATIVE_TILTS.md) there.
It has $d=g'(l)>0$, $0\le A\le l d$ and $T=|t|\to0$. Since
$d\le CT^2$, the small intercept gives $d\ge cT^2$. Thus
$l\le L_1(\sqrt d)\le CT^\theta$ by the power bound. Fix the slope
sign $\epsilon$ on a subsequence and let $\phi(u)=\Phi_1(\epsilon u)$.
We have $\phi(T)=o(T^2)$. Let $h<T$ be the last crossing of $u^2/8$
before $T$ and $R>T$ the first after $T$. Both exist and $R\to0$
by [the upper limit on this side](OSCILLATING_SUPPORT.md).
Monotonicity gives $h=o(T)$.

A maximizer at $h$ has $\epsilon q_h\asymp h$, $1-X_h\le Ch^2$
by testing at zero and $2h$, and $|l_h|\le\omega(Ch)$. Test the
selected plane there to get
$$
 cTh\le C h^2+C T^2(l+\omega(Ch)).
$$
Absorb the first term. Either $h\le C T^{1+\theta}$ by the height
bound or $h\le C T h^{x_*}$ by the modulus bound. Since
$1/(1-x_*)=1+\theta$, both give
$$
       h\le C R^{1+\theta},\qquad
       h\omega(Ch)\le C R^{(1+\theta)(1+x_*)}=C R^{1+2\theta}.
$$
On every fixed band $a'R\le\epsilon t\le b'R$, $0<a'<b'<1$,
we have $\Delta_1\ge c t^2$. Choose $b''\in(b',1)$ and a fixed
$\xi>0$ with $(1+\xi)b'<b''$. Since $v=t+O(R^4)$, both $v$ and
$(1+\xi)v$ are covered by [the chord estimate](END_TRANSFER.md)
up to $b''R$. Thus (2) of [the projected area bound](HORIZONTAL_POWER.md#projected-area-with-one-large-margin)
holds with $n=h\omega(Ch)=o(R^2)$. The area occupied by these slopes
on the first graph is at most
$$
                 C(R^2+n)\omega_2(CR)=o(R^2).                  \tag{4}
$$

## Matching the two signs

At a material maximizer at $R$ write $q_0,l_0$ for the original base
coordinates. We have $\epsilon q_0\asymp R$ and $1-X_0=O(R^2)$.
[The thicker rectangle](FLAT_ROW.md#a-thicker-test-rectangle) gives
$|l_0|/R\to\infty$. In that proof the only packet estimate used is
(4) on bands strictly below $R$. Put $P=R/|l_0|$ and pass to a
subsequence with $-q_0/(P l_0)\to m\ne0$. Use
[the two samples near the segment](FLAT_MATCHING.md#two-slopes-with-the-same-limiting-ratio).
They too use only (4) and the graph facts. In particular the
small positive slopes discarded in the reflected coordinate cover
$o(R^2)$ out of an area comparable to $R|l_0|$ for each fixed
sampling fraction. Undoing the reflection gives planes with
$$
       t_+^0\asymp P,\quad -t_-^0\asymp P,\quad
       d_\pm^0/(P t_\pm^0)\to m,\quad A_\pm^0=o(P R).          \tag{5}
$$
Consequently $\Phi_1(t_\pm^0)=o(P^2)$, which proves the assertion
about the limit values by continuity and the upper limits. The
construction started using only one sign. It applies in either order.

Take $r$ to be the larger of the last crossings before these two
slopes in their respective signs. Monotonicity gives $R\le r=o(P)$
and (2) holds for some fixed $c_0>0$. If $1-X\le J^2r^2$, probing
at $\pm r$ gives $|q|\le C_Jr$. The opposite tilts in (5) give
$|l|\le C_JL$, and division by the two signed slopes then gives
$$
                            q+mPl=o(r) .                        \tag{6}
$$
At a maximizer at the crossing of radius $r$ we have $|q_*|\asymp r$
and $1-X_*\le Cr^2$. Thus $|l_*|\asymp L$ by (6), and
$L\le C\omega(Cr)\le C r^{x_*}$. Substituting $r=PL$ gives (1),
using $x_* /(1-x_*)=\theta$. In particular the estimate for the
second row in (1) uses only its power bound.

For (3) use $(q,l)=(\lambda q_*+\sigma w,\lambda l_*)$ with
$1/4\le\lambda\le1/2$, $\delta r\le w\le2\delta r$. Exactly as in
[the displaced samples](FLAT_MATCHING.md#enlarging-the-samples-without-losing-the-ratio),
(5) and (6) give $cPw\le f\le Cr^2+\sigma t w$. Hence $\sigma t\ge c'P$.
At a differentiability point choose a realizing plane with an inner
endpoint. Then $A\le C(|t|r+t^2L)=o(t^2)$, so $|d|\ge c t^2$.
By positivity if $dl_*<0$, or subtraction from the witness otherwise,
$|d|L\le C(|t|r+r^2)$. Hence $|t|\le CP$. The witness and sample give
$|tq_*+dl_*|+A\le C(r^2+\delta P r)$, proving (3) by (6).
The support is $o(P^2)$ at these slopes. Monotonicity between them
and the corresponding slope in (5), followed by the $O(P)$ local
Lipschitz estimate, gives the claimed extension beyond the band.

## A sign restriction when the upper corner is missing

If $B$ misses $\{y=H,z=1\}$ in this order, then $m<0$.
Indeed, for $m>0$ take the negative slope strip in (3) with
$\delta$ sufficiently small. Its tilts are negative and $td>0$.
The first height differences have one strict sign and lower pairs
are excluded. Thus packets contributing first transverse weight
must have upper weight. By (1), (2) and the extension beyond the
band, the chord bound again gives $n=r\omega(Cr)=o(P^2)$ with room
for both probes. [The signed upper inequality](HORIZONTAL_POWER.md#a-signed-version-of-the-upper-comparison)
excludes $\Delta_2\le 2\Psi_2(v)$, since every top point has $z<1$.
For larger margins the upper mass estimate in the same proof requires
a top witness with $1-z_p=O(P^2)$, impossible by compactness. This
contradicts the projected area identity on the positive-area strip.

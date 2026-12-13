# Detecting periods in finite harmonic sums

13 December 2026 · [Harmonic sums](harmonic.md) · [Lean audit](Audit.lean) · [Reproduction](choices.md#reproduction)

For the shortcut map $T(2x)=x$, $T(2x+1)=3x+2$, take a positive cycle of least period $p$ with $u$ odd inputs. Define

$$
 g=p\log 2-u\log 3>0,\qquad k=\lceil 1/g\rceil,\qquad D=uk.
$$

At every integer depth $d$ with $d\le D\le 2d$ the cycle forces

$$
 p\le 4e^{1+g}d B_d,\qquad
 B_d=\sum_{\substack{1\le y<3^d\\2\nmid y,\ 3\nmid y}}
 \frac{3^d}{2^{C_d(y)}y}. \tag{1}
$$

Here $C_d(y)$ is the shortest time from any positive start to $y$ with exactly $d$ odd inputs, excluding the target. The limit of $B_d$ detects escape. An extra cycle would contribute zero in the limit. Its existence would force (1) at a particular finite scale. This necessary condition alone cannot certify a cycle. In particular the following bound would imply the full Collatz conjecture.

$$
 \forall j\ge14,\qquad 2^{6468+15j}B_{2^j}^{16}<1. \tag{2}
$$

**The bound (2) is open.** The reduction does not show that the conjecture implies (2). Each separate test uses rational arithmetic. The number of required tests is infinite.

## Counting distinct targets

Let $O$ consist of the odd vertices of the cycle. Then

$$
 p\le 2u,\qquad
 3g=3\sum_{x\in O}\log(1+1/(3x))\le\sum_{x\in O}\frac1x.
$$

The first assertion follows by bounding twice each successor by $4x$ for odd inputs and by $x$ for even inputs. For the second, multiply the ratios $T(x)/x$ over the cycle and take logarithms. In addition the [reciprocal bound for periodic points](periods.md) gives $g\le267$. If every vertex is at least $2^{200}$ it gives $g\le267(97/100)^{200}<1$.

For a positive start put $F(x)=3x+2^{\nu_2(x)}$ and $W_d(x)=3^d/F^d(x)$. After $d\ge1$ odd inputs, continue halving to the next odd state $y$. Write $t$ for the elapsed time. Then $F^d(x)=2^t y$, and $3\nmid y$. For $x<2^d$ the [digit split](../../ConjectureLab/CollatzArrival.lean) gives $y<3^d$ since $d\le t$. Thus $W_d(x)$ is at most the summand of $B_d$ indexed by $y$.

For fixed $d$ this assignment is injective on all positive odd periodic starts, even across different cycles. If two paths end at the same point, cancel the shorter time from both. This is possible since $T$ is injective on the set of periodic points. The remaining path has zero odd inputs, so its length must be zero because it starts at an odd number. It follows that the sum of $W_d(x)$ over any finite set of odd periodic starts below $2^d$ is at most $B_d$.

[Reciprocal charges](../../ConjectureLab/CollatzCycleRowGap.lean) · [Injection into a row](../../ConjectureLab/CollatzCycleRowInjection.lean)

## Choosing the scale

After $r$ complete laps, $W_{ur}(x)=e^{-rg}/x$. Since $W_d(x)$ decreases in $d$, any $r$ with $d\le ur$ gives

$$
 e^{-rg}(3g-p/2^d)\le
 Z_d:=\sum_{\substack{x\in O\\ x<2^d}}W_d(x)\le B_d.
$$

The discarded odd vertices each cost at most $2^{-d}$. Now choose $r=k$. From $1\le kg<1+g$ and $D\le 2d$ we have $p/2\le u\le 2dg$. As $2d\le2^d$ for $d\ge1$, this gives $4d(3g-p/2^d)\ge p$. Hence $p\le4e^{1+g}dZ_d$, proving (1).

In fact, take any finite collection of pairwise disjoint positive cycles whose $D_i$ all lie in $[d,2d]$ for the same $d\ge1$. Their $Z_d$ sum to at most $B_d$ by the injection. Consequently

$$
 \sum_i p_i e^{-g_i}\le 4e d B_d,\qquad
 \sum_i p_i\le 4e^{1+G}d B_d \quad\text{if all }g_i\le G.
$$

Cycles with the same least period count separately. For $G=1$ the factor can be replaced by $32$ since $e^2\le(16/15)^{32}<8$. The same elementary estimate gives $4e^{268}\le 2^{404}$ without a lower bound on vertices.

[Laps](../../ConjectureLab/CollatzCycleRowLaps.lean) · [Depth](../../ConjectureLab/CollatzCycleRowScale.lean) · [Interval](../../ConjectureLab/CollatzCycleRowWindow.lean) · [High cycles](../../ConjectureLab/CollatzCycleRowHigh.lean) · [Disjoint cycles](../../ConjectureLab/CollatzCycleRowJoint.lean)

## A test using only integer powers

The [two-logarithm bounds](approximations.md) give $1\le16p^{15}g$ and, for $p<2^{2049}$, also $1\le256p^3g^2$. Thus

$$
 D\le16p^{16},\qquad D^2\le289p^5\quad\text{if }p<2^{2049},
$$

where the first inequality holds for all $p$. Indeed $u\le p$, and in the second case $k\le16p^{3/2}+1$. For any bound $p\le C d B_d$ on this interval, substitution gives

$$
 1\le16(CB_d)^{16}d^{15},\qquad
 1\le289(CB_d)^5d^3\quad\text{if }p<2^{2049}.
$$

Again the first estimate is unrestricted. Take $j=\lfloor\log_2D\rfloor$, so $d=2^j$ lies in the interval. Using $C=2^{404}$ yields $2^{6468+15j}B_{2^j}^{16}\ge1$. This contradicts (2) only when $j\ge14$. The known cycle has $j=2$.

[Integer powers](../../ConjectureLab/CollatzCycleRowCertificate.lean) · [Dyadic samples](../../ConjectureLab/CollatzCycleRowDyadic.lean)

## What remains after a bound on a tail

Write $\mathrm{Test}(a)$ for (2) with $j\ge a$ in place of $j\ge14$, where $a$ is a nonnegative integer. The estimate $B_d=o(d^{-15/16})$ along powers of two would give $\mathrm{Test}(a)$ for some $a$.

Assume $\mathrm{Test}(a)$. The dyadic sums must tend to zero, so [no positive orbit escapes](harmonic.md). Also every cycle has $D<2^a$. Since $p\le2u\le2D$, this bounds $p$ by $p<2^{a+1}$. For the smallest odd vertex $m$, the identity $|O|=u$ gives $3g\le u/m$ and $3m\le uk=D$. Therefore it suffices to check

$$
 T^p(y)\ne y\quad
 (y\text{ odd},\ 2<y,\ 3y<2^a,\ 0<p<2^{a+1}).
$$

This finite condition is necessary as well, since a periodic vertex that reaches 1 must be 1 or 2. At $a=14$ all required starts are below $8192$, covered by [the earlier descent proof](tally.md). This proves the conditional implication from (2).

[Limit argument](../../ConjectureLab/CollatzCycleRowTest.lean) · [Odd minimum](../../ConjectureLab/CollatzCycleRowMinimum.lean) · [Finite reduction](../../ConjectureLab/CollatzCycleRowReduction.lean)

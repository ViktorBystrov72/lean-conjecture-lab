# Testing a harmonic sum on a linear interval of starts

14 December 2026 · [Forward test](verify_linear_scan.py) · [Tests](test_linear_scan.py) · [Lean audit](Audit.lean)

Write $T(2x)=x$, $T(2x+1)=3x+2$ and $F(x)=3x+2^{\nu_2(x)}$ for $x>0$. One application of $F$ restores all the divisions by two in a passage through **one odd input**. The most direct sufficient condition obtained here uses only integers. For every $j\ge14$ put $d=2^j$. Test
$$
 1000\,3^d d\ \le\ 1039 F^d(x)
 \qquad(d/5<x<d/2,\quad x\equiv3\bmod4). \tag{1}
$$
**If (1) holds throughout these intervals at all those depths, the Collatz conjecture follows.** We have not proved this family of inequalities. The intervals grow without bound. Below we give the proof, a different test that sums weights, and finite examples.

## A single start with no descent

Suppose $x>1$ never drops below its start under $T$. The first two steps imply $x\equiv3\bmod4$. Write $F^i(x)=2^t y$ with $y$ odd. Then $y=T^t x\ge x$ and
$$
 \frac{F^{i+1}(x)}{3F^i(x)}=1+\frac1{3y}\le\exp(1/(3x)).
$$
Choose a power of two $d$ in $[3x\log 2,6x\log 2]$. Thus $2x<d<5x$, and $x\ge8192$ implies $d=2^j$ with $j\ge14$. With $s=d/(3x)$, the chord of the exponential on $[\log 2,2\log 2]$ gives
$$
 \frac{F^d(x)}{3^d}\le x e^s\le\frac{2d}{3\log2}<\frac{1000d}{1039}.
$$
This contradicts (1). A strict drop for each $x\ge8192$ now suffices by strong induction and the [verified smaller starts](tally.md).

[Image bound](../../ConjectureLab/CollatzLinearScanMinimum.lean) · [Dyadic rounding](../../ConjectureLab/CollatzLinearScanChord.lean) · [Sufficient tests](../../ConjectureLab/CollatzLinearScanDiagonal.lean)

## An exact finite scan

At depth $d>0$ and integer cutoff $N>0$, form groups of starts $1\le x<N$ with equal image $z=F^d(x)$. Discard groups with $z\ge3^d N$ and groups containing an even start. Retain the least start in each remaining group. Call this set $S(d,N)$ and put
$$
 W_d(x)=3^d/F^d(x),\qquad A(d,k)=\sum_{x\in S(d,2^k)} W_d(x).
$$
All partners of any start passing the image threshold are already in range, since $F^d(x)\ge3^d x$. At $k\le d$ the result equals the exact truncation of the [harmonic sum](harmonic.md),
$$
 A(d,k)=\sum_{\substack{1\le y<3^d,\ 2\nmid y,\ 3\nmid y\\ b_d(y)>2^{-k}}} b_d(y),
 \qquad b_d(y)=\frac{3^d}{2^{C_d(y)}y},
$$
where $C_d(y)$ is the shortest shortcut time to $y$ with $d$ odd inputs. Indeed the retained starts are precisely the leaders passing the threshold. A leader below $2^d$ gives a target in the first ternary block. Each such target contributes at most once.

For **emptiness** no grouping is needed. For all $N,d>0$,
$$
 S(d,N)=\varnothing
 \quad\Longleftrightarrow\quad \max_{x\ge1} W_d(x)\le1/N
 \quad\Longleftrightarrow\quad \forall\,1\le x<N,\quad F^d(x)>3^dN.
$$
A minimum image comes from a leader, since an even start has twice the image of its half. Equality at the threshold is impossible because $3\nmid F^d(x)$. Once empty at a fixed $N$, the scan stays empty at every larger depth. In particular $S(d,d)=\varnothing$ is sufficient for (1) at depth $d$.

[Leader test](../../ConjectureLab/CollatzOccupancyScan.lean) · [Equality of sums](../../ConjectureLab/CollatzOccupancyAmount.lean) · [Emptiness](../../ConjectureLab/CollatzLinearScanEmpty.lean)

## Controlling the discarded terms

Let $B_d$ denote the full harmonic sum, $B$ its limit and $h=\log_2\rho$ the [critical exponent](occupancy.md). Put $\sigma_k=(k+1)^{1/4}(2/\rho)^k$. There is a nonnegative summable sequence $e_k$, independent of $d$, such that
$$
 0\le \sigma_k(B_d-A(d,k))\le e_k\qquad(5k(5k+3)\le6d). \tag{2}
$$
For sources below $2^k$, each omitted term is at most $2^{-k}$. Active starts have distinct labels at time $d$ since a common endpoint and odd count would force a common restored image at that count, when both are still leaders. The [interval bound](occupancy.md) thus gives at most $C_k$ such terms, with $C_k$ denoting interval capacity here. For sources from $2^k$ to $2^{5k}-1$, use the same count block by block and $W_d(x)\le1/x$. Beyond that, the [uniform tail bound](harmonic.md) gives $1300(243/256)^k$. This remains summable after multiplication by $\sigma_k$ because $\rho>19/10$.

For a fixed integer $b\ge1$ use $d=2^j$ and $N=d^b$. The finitely many failures of the time constraint do not affect summability. Equation (2) gives
$$
 \sum_{j\ge0} (bj+1)^{1/4}d^{b(1-h)}|B_d-A(d,bj)|<\infty.
$$
In particular $A(d,bj)\to B$ and for any $q\le b(1-h)$ the two bounds $B_d=O(d^{-q})$ and $A(d,bj)=O(d^{-q})$ are equivalent along these depths. A bound on $A$ with $b=19$ and some $q>15/16$ would suffice for the [cycle reduction](cycle-rows.md), by weakening the exponent if necessary. With the [irrationality exponent assumption](curve-periods.md), $b=10$ and some $q>1/2$ would suffice.

[Discarded terms](../../ConjectureLab/CollatzOccupancyDiscard.lean) · [Summable differences](../../ConjectureLab/CollatzOccupancySurvey.lean) · [Power bounds](../../ConjectureLab/CollatzOccupancyTests.lean)

## A cycle forces weight in a linear scan

For $r\ge0$ fixed, put $A_r(j)=A(2^j,r+j)$, so the cutoff is $N=2^r d$, $d=2^j$. For all sufficiently large $j$ this lies between $A(d,j)$ and $B_d$. Thus $A_r(j)\to B$, and convergence to zero is equivalent to **no escape**. For cycles we can do more than the power transfer in (2) by working on the cycle itself.

Consider a simple positive cycle of period $P$ for $T$, with odd vertices $O$, $u=|O|$ and gap $g=P\log2-u\log3>0$. Define
$$
 S_d=\sum_{x\in O}xW_d(x),\qquad L_d=\sum_{x\in O}W_d(x).
$$
Then
$$
 S_0=u,\quad S_d-S_{d+1}=L_{d+1}/3,\quad
 S_{d+u}=e^{-g}S_d,\quad L_1\le3g.
$$
Indeed, $xW_d(x)$ is unchanged by an initial halving. For odd $x$ the difference $(Tx)W_d(Tx)-xW_{d+1}(x)$ equals $W_{d+1}(x)/3$. Sum around the cycle, using that the successor permutes all vertices. A full lap multiplies every reciprocal weight by $3^u/2^P$. The last inequality follows by adding $1/(3x+1)\le\log(1+1/(3x))$ on the odd vertices.

Choose the unique dyadic $d=2^j$ satisfying
$$
 2dg\le u<4dg.
$$
If all odd vertices are at least $2^m$, then $3g\le u/2^m$, hence $j\ge m$. Since $L_d$ decreases,
$$
 S_d\ge u-dg\ge u/2,\qquad
 (1-e^{-g})S_d\le u L_d/3,\qquad
 3g\le 2(1+g)L_d.
$$
At $k\le d$ each odd vertex with $W_d(x)>1/N$, $N=2^k$, gives a target in the ternary block. These targets are distinct because passage to the next odd vertex permutes the odd vertices of the cycle. Replacing each path by a shortest one can only increase its weight. This proves $L_d\le A(d,k)+u/N$.

Combining these inequalities with $P\le2u$ gives
$$
 P<N A(d,k) \qquad (k\le d,\quad N=2^k\ge8(1+g)d). \tag{3}
$$
Indeed $NL_d\ge12dg$, while $u<4dg$ and $P<8dg$. The [gap bounds](cycle-rows.md) give $g\le267$ for every cycle and $g\le1$ if all its vertices are at least $2^{200}$. Hence $N=4096d$ works in general and $N=16d$ in the latter case, subject to the stated time condition.

[Shift](../../ConjectureLab/CollatzLinearScanShift.lean) · [Loss](../../ConjectureLab/CollatzLinearScanLoss.lean) · [Lap](../../ConjectureLab/CollatzLinearScanRevolution.lean) · [Choice of depth](../../ConjectureLab/CollatzLinearScanChoice.lean) · [Visible targets](../../ConjectureLab/CollatzLinearScanVisible.lean) · [Period](../../ConjectureLab/CollatzLinearScanPeriod.lean)

## Two conditional consequences

* The [logarithm bound](approximations.md) gives $1\le16P^{15}g$, hence $d\le8P^{16}$. By (3), if every odd vertex is at least $2^{13}$, then some $j\ge13$ satisfies $2^{195+15j}A_{12}(j)^{16}>1$. In case of escape the same expression tends to infinity. Thus a strict upper bound below 1 at every $j\ge13$ would prove the conjecture. The inequality is open.
* Under the [irrationality exponent assumption](curve-periods.md), a bound $A_4(j)=O(d^{-q})$ for **some** $q>1/2$ would rule out escape and bound the minimum of every positive cycle by a common finite number. Indeed the assumed gap estimate gives $d=O(P^{2+\delta})$ for each $\delta>0$ and large $P$. For sufficiently small $\delta$, (3) contradicts this at large depth. The cutoff is unspecified and the power bound is open. A bound on the cycle minimum alone also supplies no time limit for testing starts below it.

[Limit](../../ConjectureLab/CollatzLinearScanLimit.lean) · [Test](../../ConjectureLab/CollatzLinearScanDiagnostic.lean) · [Reduction](../../ConjectureLab/CollatzLinearScanReduction.lean) · [Conditional cutoff](../../ConjectureLab/CollatzLinearScanThreshold.lean)

## Reproduction

The [forward program](verify_linear_scan.py) merges equal images and drops an image once it reaches the current cutoff. At $d=3$, $N=8$, the retained starts are 1 and 7, with images 64 and 208, giving $A(3,3)=459/832$. For fixed $N=2^k$, the first positive depth giving an empty scan is as follows.

| $k$ | First empty depths, in order |
| --- | --- |
| 1–5 | 3, 5, 8, 10, 41 |
| 6–10 | 44, 46, 49, 54, 66 |
| 11–15 | 68, 85, 97, 102, 114 |
| 16–19 | 126, 131, 164, 167 |

Thus the first six instances $14\le j\le19$ of (1) hold by the stronger emptiness test. These are computations with exact integers. The [tests](test_linear_scan.py) also compare the retained images with shortest inverse paths to all 29,524 targets at depths 1 through 10, for all 55 pairs $1\le k\le d\le10$. Inverting the odd steps allows every positive gap and permits a multiple of three at the final inverse step.

Run from the repository root.

    python3 results/collatz-3x-plus-1/verify_linear_scan.py 19 400
    python3 -m unittest discover -s results/collatz-3x-plus-1
    lake build
    lake env lean --trust=0 -DwarningAsError=true results/collatz-3x-plus-1/Audit.lean
    lake env leanchecker --fresh ConjectureLab

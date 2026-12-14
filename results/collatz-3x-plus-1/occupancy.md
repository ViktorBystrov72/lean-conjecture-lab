# A summable bound for labelled images of translated intervals

14 December 2026 · [Descent moments](descent.md) · [Harmonic sums](linear-scan.md) · [Lean audit](Audit.lean)

Let $T(2x)=x$, $T(2x+1)=3x+2$. Write $d_i(x)$ for the number of odd inputs before time $i$, excluding the endpoint. Set
$$
 R(s)=2^{-s}+(3/2)^s,\qquad R'(\theta)=0,\qquad
 \rho=R(\theta),\qquad h=\log_2\rho=H_2(\log_3 2).
$$
Here $\theta\approx0.4880771$, $\rho\approx1.9318131$, $h\approx0.9499555$. For $k\ge0$ let $C_k$ be the maximum number of distinct pairs
$$
 (T^H x,d_H(x)),\qquad B\le x<B+2^k,
$$
over integers $B,H\ge0$ with $6H\ge k(k+3)$. The time $H$ is common to all starts in one interval. We prove in Lean
$$
 \sum_{k\ge0} \frac{(k+1)^{1/4}}{\rho^k} C_k<\infty. \tag{1}
$$

This uses a quadratic time allowance. The [previous explicit bound](intervals.md) also works with a linear allowance at a slightly larger exponent. [Paper 28 on rStation](https://rstation.ai/problems/collatz/papers/28) reports stronger asymptotic bounds with a quadratic allowance, including a power improvement. Here we give a proof of (1) using two moments of parity words. It requires no estimate from that paper. Sparse exceptional orbits remain possible.

[Maximum over intervals and times](../../ConjectureLab/CollatzOccupancyCapacity.lean) · [Summability](../../ConjectureLab/CollatzOccupancyUniform.lean)

## Counting different vertices

Consider any one of these sets $U$.

* A set mapped into itself by $T$ on which $T$ is injective, in particular **all periodic points together**.
* The distinct states of any one forward orbit, with repetitions counted once.

For the first kind, $T^H$ is injective on $U$. For a single orbit, remove those nonperiodic states that become periodic within $H$ steps. There are at most $H$ of them. If two of the remaining states have equal images, one is an iterate of the other. The common image would be periodic for distinct states, so the earlier state would already have to be periodic. Injectivity on periodic states then forces equality.

Set $a_k=(k+1)^{1/4}/\rho^k$ and $M_k=a_k(C_k+k(k+3))$. Choosing $H=k(k+3)$ gives a common summable bound $M_k$ for $a_k$ times any such count, even when we choose $B$ and $U$ anew for each $k$. Two consequences are
$$
 \sum_{x\in U,\ x>0}\frac{(1+\lfloor\log_2 x\rfloor)^{1/4}}{x^h}
 \le\sum_{k\ge0}M_k,\qquad
 |U\cap[B,B+D)|=o\left(\frac{D^h}{(1+\lfloor\log_2 D\rfloor)^{1/4}}\right).
$$
The second bound is uniform in both choices. Cover the interval with two intervals of width $2^{\lfloor\log_2 D\rfloor}$ and use $M_k\to0$.

[Periodic points](../../ConjectureLab/CollatzOccupancyCycles.lean) · [First entry into a cycle](../../ConjectureLab/CollatzOccupancyOrbit.lean) · [Orbit sums](../../ConjectureLab/CollatzOccupancyTotal.lean) · [General lengths](../../ConjectureLab/CollatzOccupancyLengths.lean)

## The total logarithmic error above a floor

Let $\sigma_k=2^k a_k$ and $E_k=\sum_{j\ge0}(\rho/2)^j M_{k+j}$. Then $\sum E_k<\infty$. On the block starting at $2^{k+j}$ each reciprocal $1/(x+1)$ costs at most $2^{-k-j}$. Thus for every finite $S\subset U$ with $x\ge2^k$ throughout,
$$
 \sigma_k\sum_{x\in S}\frac1{x+1}\le E_k. \tag{2}
$$
For a positive simple cycle with period $P$ and $u$ odd inputs write $g=P\log 2-u\log3$. For any finite family of pairwise disjoint such cycles with all vertices at least $2^k$,
$$
 0\le \sigma_k\sum_{\text{cycles}}g\le E_k.
$$
For a path of length $t$ starting at $x$ whose $t$ inputs are distinct and at least $2^k$,
$$
 0\le\sigma_k\log\frac{2^t(T^t x+1)}{3^{d_t(x)}(x+1)}\le E_k.
$$
Indeed, the adjusted ratio gains a factor $1+1/(y+1)$ at each even input $y$ and stays unchanged at odd inputs. These bounds remain summable when the family or path changes with $k$. They alone give no contradiction for a single small positive gap.

[Summable envelope](../../ConjectureLab/CollatzOccupancyEnvelope.lean) · [Reciprocals](../../ConjectureLab/CollatzOccupancyReciprocals.lean) · [Cycles and paths](../../ConjectureLab/CollatzOccupancyGaps.lean)

## The moment estimate

Write $w_i=3^{d_i}/2^i$, $m_k=\min_{0\le i\le k}w_i$. Define normalized sums over all parity words of length $k$,
$$
 J_k(q,s)=\rho^{-k}\sum w_k^s m_k^{q-s},\qquad A_k(q)=J_k(q,0).
$$
Take $q=17\theta/16$, $s=15\theta/16$ and $\beta=(1+\theta)/4$. We need
$$
 \sum_{k\ge0}(k+1)^\beta J_k(q,s)<\infty. \tag{3}
$$
First, appending a letter shows $J_{k+1}(q,\theta)\le J_k(q,\theta)$. Prepending a letter $r$ replaces $(w,m)$ by $(rw,\min(1,rm))$. Ignoring the minimum with 1 would multiply the unnormalized moment by $R(q)$. Loss occurs only for $r=3/2$ with $rm>1$, where the uncut term is at most the corresponding term at order 2. Consequently
$$
 (R(q)-\rho) J_k(q,\theta)\le(3/2)^2 J_k(2,\theta)
 \le\frac{18}{\sqrt{k+1}}.
$$
The last inequality uses the [square-root estimate](descent-sieve.md). Strict convexity gives $R(q)>\rho$ and $R(s)>\rho$.

Put $f=2^{-\theta}(q-\theta)/q$, $\gamma=(2-\rho)f/\rho$, $D=2^{q-s}$, $\eta=\gamma/D$ and $\lambda=(R(s)-\rho)/\rho$. The [one-step potential](descent.md) gives
$$
 B_k-B_{k+1}\ge\gamma A_k(q),\qquad B_k=J_k(q,\theta)-f A_k(q).
$$
On appending a letter, a new minimum is at least half the preceding minimum. This gives
$$
 \lambda J_k(q,s)\le J_{k+1}(q,s)-J_k(q,s)+(D-1)A_{k+1}(q).
$$
Subtract $\eta(J_k(q,s)+(D-1)A_k(q))$ from $B_k$ to obtain $Q_k$. Since $A_k(q),J_k(q,s)\le J_k(q,\theta)$ and $f+\eta D\le1$,
$$
 0\le Q_k\le \frac{18}{(R(q)-\rho)\sqrt{k+1}},
 \qquad \eta\lambda J_k(q,s)\le Q_k-Q_{k+1}.
$$
After multiplication by $(k+1)^\beta$, summation by parts costs a constant times $\sum(k+1)^{\beta-3/2}$, finite because $\beta<1/2$. This proves (3).

[Prepending](../../ConjectureLab/CollatzOccupancyClipping.lean) · [Comparison](../../ConjectureLab/CollatzOccupancyComparison.lean) · [Potential](../../ConjectureLab/CollatzOccupancyLoss.lean) · [Weighted sum](../../ConjectureLab/CollatzOccupancySummable.lean)

## From the moment to intervals

Choose a large fixed $n\ge3$ and set $c=2^{-n-2}$. Select one start for each distinct final label. On a translated interval of width $2^k$ each parity word of length $k$ occurs once. For starts satisfying both
$$
 w_k\ge c,\qquad m_k\ge c/(k+1)^2,
$$
the moment summand is at least $c^q/(k+1)^{2(q-s)}$. Since $1/4+2(q-s)=\beta$, their count times $a_k$ is at most $(k+1)^\beta J_k(q,s)/c^q$.

Every other start has a time $i\le k$ and a band $j\ge n$ with
$$
 2^{-j-2}\le w_i<2^{-j-1},\qquad
 i=k\quad\text{or}\quad i<(3/2)^j.
$$
For failure at the endpoint take $i=k$. For a low minimum take a time attaining it. In the latter case $(k+1)^2<2^{j-n}$, so $i<(3/2)^j$. This gives at most $3(3/2)^j$ possible times per band.

At fixed $i,j$ there is just one possible value of $d_i$, since the band has ratio 2 and consecutive powers of 3 have ratio 3. The [quotient identity](intervals.md) places the time-$i$ images inside an interval of width at most
$$
 3^{d_i}(2^{k-i}+1)\le2^{k-j}.
$$
They are distinct and still have distinct labels at remaining time $H-i$. Indeed they all used the same odd count in reaching this interval. Since $2^{-i}\le w_i<2^{-j-1}$, we have $j+1<i\le k$. For $j\ge3$ this gives $6(H-i)\ge k(k-3)\ge(k-j)(k-j+3)$. Thus their number is at most $C_{k-j}$.

Set $L_k=a_k C_k$. Since $(k+1)/(k-j+1)\le j+1$, the ratio $a_k/a_{k-j}$ is at most $(j+1)\rho^{-j}$. Summing over the possible bands and times gives
$$
 L_k\le c^{-q}(k+1)^\beta J_k(q,s)
 +\sum_{j=n}^k 3(j+1)\left(\frac{3}{2\rho}\right)^j L_{k-j}.
$$
Take $n$ large enough that the kernel sums to at most $1/2$. Summing over any finite initial interval and moving this half of the sum to the left proves (1) by (3).

[Regular words](../../ConjectureLab/CollatzOccupancyRegular.lean) · [Times](../../ConjectureLab/CollatzOccupancyTimes.lean) · [Width](../../ConjectureLab/CollatzOccupancyWidth.lean) · [Labels](../../ConjectureLab/CollatzOccupancyTransport.lean) · [Recurrence](../../ConjectureLab/CollatzOccupancyRecursion.lean) · [Partial sums](../../ConjectureLab/CollatzOccupancyConvolution.lean)

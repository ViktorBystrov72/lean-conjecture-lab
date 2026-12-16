# The size of balls for the Collatz count metric

16 December 2026 · Research manuscript

Let $T(2x)=x,\ T(2x+1)=3x+2$, let $u_t(x)$ count odd inputs before time $t$, and take $x$ with fair independent low bits. For a two-adic shift $a$ define
$$
 G_t=u_t(x+a)-u_t(x),\qquad J_t=|G_t|,\qquad
 g_t(a)=\mathbb E J_t,\qquad g(a)=\lim_{t\to\infty}g_t(a).
$$
The finite metric is defined on $\mathbb Z/2^t\mathbb Z$. The limit metric is finite on $\mathbb Z[1/3]$. We use
$$
 \gamma=\log_2 3,\qquad \sigma=1-\gamma/2 .
$$
We determine how many shifts can have small metric. The leading constant depends on the allowed denominators.

**Theorem 1.** As $R\to\infty$, uniformly in integers $N\ge1,\ k\ge0$,
$$
 \boxed{\begin{aligned}
 \log_2\#\{a\bmod 2^N:g_N(a)\le R\}
     &=\min(N,\pi R^2)+O(R^2/\sqrt{\log R}),\\
 \log_2\#\{a\in 3^{-k}\mathbb Z:g(a)\le R\}
     &=\min(\pi R^2,\pi\sigma R^2+\gamma k)+O(R^2/\sqrt{\log R}),\\
 \log_2\#\{a\in\mathbb Z[1/3]:g(a)\le R\}
     &=\pi R^2+O(R^2/\sqrt{\log R}).
 \end{aligned}}                                                \tag{1}
$$
In particular the integer ball has base-two logarithm asymptotic to $\pi\sigma R^2$.

An equivalent source of the upper bounds is an inequality for **any finite set** $\mathcal A$ of distinct shifts. Use the finite metric on a fixed binary quotient, or the limit metric on triadic rationals. In the latter case a stronger bound holds when the shifts have the same fractional part modulo one. Put $K=\log_2|\mathcal A|$ and
$$
 \omega=\begin{cases}
 \sigma &\text{for a set in a single coset of }\mathbb Z
                     \text{ in }\mathbb Z[1/3]\text{ with the limit metric},\\
 1 &\text{otherwise}.
 \end{cases}
$$
Then for large $K$, writing $g_*$ for the metric in use,
$$
 \boxed{\displaystyle
 \frac1{|\mathcal A|}\sum_{a\in\mathcal A}g_*(a)
     \ge \sqrt{\frac K{\pi\omega}}-O(\sqrt{K/\log K}).}            \tag{2}
$$
The constants in (1) and (2) are absolute. In particular an integer set with $2^K$ elements must have average metric at least that of a full octave of this size up to the displayed error.

**Theorem 2.** All the conclusions about typical shifts in [Typical shifts and an arcsine law](shift-typical.md) (ST), including the error estimates for every deadline and the path limit, hold outside an exceptional fraction
$$
                  O(\exp(-cr/\sqrt{\log r}))                    \tag{3}
$$
of $2^r\le a<2^{r+1}$. For the conditional versions ST (3) and §7, (3) is a fraction of each class with $k\le\sigma r$ low bits prescribed. In particular for every nonexceptional shift in the unrestricted octave,
$$
 g(a)=\sqrt{r/(\pi\sigma)}+O(\sqrt{r/\log r}).
$$

**Method and inputs.** Record all steps of a pair apart from the stretches of common parity at equal counts. On a finite quotient one bit per recorded step suffices, plus the lengths of the stretches and excursions. For shifts in one coset of the integers, decoding backwards from absorption saves the fraction $\gamma/2$ of the bits. At a return to equal counts a real bound on the affine displacement restricts the preceding displacement to a short interval in a fixed translate of the integers. A Fourier estimate converts the number of recorded steps into the mean count gap.

We use [Shift strips](shift-strips.md) (SS), [Rational approximations](shift-rational.md) (RA), [A Fourier estimate for the clock of a Collatz pair](shift-spectrum.md) (SP), and [A universal return law for late Collatz pairs](shift-entrance.md) (SE). Only SS (17) via RA (11) is needed for the cost of lengths, and that input is unnecessary for Theorem 2. The triadic domain of absorption is a result of D. Leen, [Exact rates in Collatz synchronization](https://doi.org/10.5281/zenodo.23268751), Theorem 7.3. Its elementary sufficiency also follows from RA §2 and SE §§1–2. The earlier small-exceptional-set estimate of [Prefix error](prefix-error.md) (PE) §5.3 counts parity differences on the initial binary quotient. Our estimates use lengths and real displacements as additional information. The inputs above are research manuscripts. This argument has not been externally reviewed or formally verified. No assumption on convergence of integer Collatz orbits is made.

## 1. Excursions and the cost of specifying their start times

Write $\mathcal F_t$ for the low $t$ input bits, with the shift fixed. A step is active when its two input parities differ. Its type is known at the start, and each parity marginal is fair conditional on the past because the unused common digits have odd coefficients. Thus $G$ makes a fair sign move at active times and stays fixed otherwise. A departure is an active step from $J=0$. Up to the horizon, write $M$ for the number of active steps and $B$ for the number of departures. Then
$$
                       \mathbb E B=g_*(a).                       \tag{4}
$$
This follows from the conditional drift of $J_t$, taking increasing horizons for the limit case. In the finite case use time $N$, and for the limit metric use all time until absorption. For a triadic shift absorption occurs almost surely and the expected total number of departures is finite. In fact wait until the exponent of the denominator is cleared by the odd inputs of the second branch, as in RA §2. Then use SE §§1–2.

A time is recorded if it is a departure or starts with $J>0$. Let $U$ be the number of recorded steps. Decompose them into intervals, each beginning with a departure and ending at the next zero of $J$ or the finite horizon, whichever comes first. An interval of length $l$ starting at $i$ uses steps $i,\ldots,i+l-1$. Preceding it is a wait of $m\ge0$ unrecorded steps at zero gap, starting at time $j=i-m$ at the end of the previous interval or at zero. Each such $j$ is a stopping time on the event of reaching it, before the requirement of another departure is imposed.

At equal counts the position difference
$$
 D_j=T^j(x+a)-T^j x
$$
is known, independent of remaining digits. Hence $m=v_2(D_j)$ is known, allowing infinity. After $m$ common steps the difference is $3^V b$ with $b=2^{-m}D_j$ odd and $V$ conditionally binomial with parameters $m,1/2$. These assertions are used only when a next departure exists before the horizon. With $L(m)$ as in RA (11), including $L(m)=1$ for bounded $m$, the expected number of departures in $[j,j+m+L(m))$ given the history at $j$ is at least $c(m+1)^q$ for some fixed $q>0$, for example $q=1/5$. Here $L(m)=\lfloor\epsilon_0\sqrt m\rfloor$ for large $m$.

For the infinite horizon the wait lengths can be encoded using expected total length $O(g_*(a))$ bits. For a finite horizon this also holds if we use the remaining length $d=N-j-m$ instead of $m$ for the last part of the following rule. It costs a bounded number of extra bits per interval to indicate which choice is made. A nonnegative integer $v$ needs $O(\log(v+2))$ bits with a self-delimiting code, for instance by giving the binary length of $v+1$ in unary first.

* If the interval of length $m+L(m)$ fits before the horizon, encode $m$. For $h$ a power of two, group starts with $h\le m+1<2h$. Such starts are at least $h$ steps apart, since the wait is followed by a departure. The charging intervals $[j,j+m+L(m))$ have length at most $4h$ and so bounded overlap within this group. Inclusion in this group is known at $j$. By summing the conditional estimate over all starts the expected number in the group is $O(h^{-q}g_*(a))$.
* Otherwise, if there is a departure before $N$, encode $d$ instead. Now $1\le d<L(m)$, so $d^2<m$. The expected number of departures from $j$ to $N$ given the starting history is at least $c'd^{2q}$. To see this, split $V$ into independent binomials of lengths $m-d^2$ and $d^2$. Conditional on the first, absorb its power of three into the odd factor and apply SS (17) to the second, using $L(d^2)\le d$. The current first position after the wait has fresh digits conditional on the entire wait history. Bounded $d$ is handled by the departure itself. For starts with $h\le d<2h$, the intervals $[j,N)$ have bounded overlap. In fact after this departure fewer than $2h$ steps remain, while another such start would require more than $h^2$ steps, impossible for $h\ge2$. The case $h=1$ has $d=1$ and no later departure either. The expected number in this group is therefore $O(h^{-2q}g_*(a))$.

There is no need to encode an unrecorded terminal stretch after the last interval. In the finite case its length is determined by $N$, and in the infinite case a last zero followed by no departures is absorption. The two summable dyadic bounds, multiplied by $O(\log(h+2))$, prove
$$
             \mathbb E[\text{bits for wait lengths}]\ll g_*(a).    \tag{5}
$$
All conditional cost estimates precede exposure of the steps charged, even for the truncated case, since $m,d$ are known at $j$. The count of intervals and their recorded lengths will be encoded separately.

## 2. Coding shifts at a fixed root

Choose $a$ uniformly in $\mathcal A$, independently of $x$. If $K^{-1/2}\mathbb E g_*(a)$ exceeds a sufficiently large constant then (2) holds already. Assume it is bounded by that constant. The following bounds refer to the joint experiment. By (4), (5) and Markov's inequality, except on probability $O(K^{-1/8})$,
$$
 B\le K^{5/8},\qquad \text{wait length code size}\le K^{3/4}.      \tag{6}
$$
For a recorded interval starting at $i$ let $u$ denote the number of odd inputs on the first branch during its first $l$ steps. For each branch $y$ at $i$ let
$$
 Z_l(y)=T^l y-3^{u_l(y)}2^{-l}y .
$$
These nonnegative dyadic corrections have uniformly bounded square-root mean under fair bits, by the two updates $Z/2,(3Z+1)/2$ and the contraction $(1+\sqrt3)/(2\sqrt2)<1$. At every departure, before exposing its sign, each branch has a fresh marginal parity sequence. Thus at the first $\lceil K\rceil$ departures, simultaneously for all $1\le l\le 10K/\sigma$, with error probability $O(K^{-2})$,
$$
 |u-l/2|\le C\sqrt{l\log K},\qquad
 Z_l(y)\le K^{12}\quad\text{on both branches}.                    \tag{7}
$$
Use a binomial tail and Markov's inequality followed by a union bound. In applying these estimates, condition at the departure time before testing any later property such as the length of that excursion. Supply further fair digits for tests extending past the finite horizon. The same proof applies at a random departure time by summing over its possible finite histories.

Fix the entire first input $x$. On (6), (7), if $U\le 2K/\sigma$, a header giving the intervals uses
$$
 O\big(K^{3/4}+(B+1)\log K\big)
$$
bits. Give $B$, each wait as in §1 and each recorded length as an integer code. From $N$ and the previously given lengths the alternative code of $d$ determines $m$ exactly. The next two codings need be injective only among shifts being counted for this fixed $x$.

**Forward coding.** Give one parity bit of the second branch at every recorded step. Its other parities agree with those of the given $x$. Thus modulo $2^N$ the shift is recovered uniquely by the parity bijection. On the full triadic domain the parities agree forever after the last recorded interval, determining the second two-adic input by its residues at every level. The cost beyond the header is $U$ bits.

**Backward coding in one coset.** In the limit case suppose all shifts lie in $z+\mathbb Z$ for a fixed triadic rational $z$. At a tie time $i$ the possible $D_i$ for fixed $x$ belong to a common translate of $\mathbb Z$. Indeed if $i$ is a tie for two such shifts, their second counts both equal $u_i(x)$, so the difference of their second positions is a dyadic rational by the affine formulas. As a two-adic integer it must be an ordinary integer. The translate can also be specified directly by solving
$$
 2^i D_i\equiv 3^{u_i(x)} z\pmod{\mathbb Z}
$$
in $\mathbb Z[1/3]/\mathbb Z$, where multiplication by two is invertible.

Read intervals backwards starting at the final difference zero. A common wait has deterministic multiplier $3^v2^{-m}$ known from $x$ and its length, so it is reversed exactly. On a recorded interval beginning at $i$, ending at $i+l$, the two branches have the same increment $u$ in count because both endpoints are ties. Thus
$$
 D_{i+l}=3^u 2^{-l}D_i+\Delta,\qquad |\Delta|\le 2K^{12}          \tag{8}
$$
by (7). Given $D_{i+l}$, an interval of length $4K^{12}2^l3^{-u}$ in the indicated translate of $\mathbb Z$ contains the possible $D_i$. Give its rank there. An integer number of bits sufficient for this rank is bounded by
$$
 (\ell_0)_++O(\log K)\le \sigma l+C\sqrt{l\log K}+O(\log K),
 \qquad \ell_0=l-\gamma u .
$$
The exact width to use is known to the decoder from $x$, $K$ and the header. This recovers $D_0=a$. By Cauchy–Schwarz the sum of the square-root errors is $O(\sqrt{B U\log K})$. This is the saving from the integrality constraint on the shifts.

In the respective cases the length is at most
$$
 \omega U+O\left(K^{3/4}+(B+1)\log K+\sqrt{B U\log K}\right)
        =\omega U+o(K^{7/8}) .                                  \tag{9}
$$
The error is uniform in $x,\mathcal A$ under the stated bounds. For
$L=\lfloor K/\omega-K^{7/8}\rfloor$, the number of shifts satisfying the good conditions and $U<L$ for this $x$ is at most $2^{K-cK^{7/8}}$, by counting all binary strings of the indicated lengths. Averaging in $x$, including the exceptional events, gives
$$
                   \Pr(U<L)\ll K^{-1/8}.                        \tag{10}
$$

## 3. From recorded time to the mean gap

On $U\ge L$ consider the first $L$ recorded steps, cutting the last interval if necessary. The lengths $l<K^{1/8}$ account for at most $BK^{1/8}\le K^{3/4}$ steps under (6). At the first $\lceil K\rceil$ departures and every integer length $K^{1/8}\le l\le 10K/\sigma$, use SP (1) with exponent $1/2$. The pair conditional on the history there has gap zero and fresh bits. As for (7) the estimates apply **before** the lengths are tested. A union bound costs $O(K^2\exp(-cK^{1/16}))$. On an interval that stays in the same excursion, the time spent at positive gap is $l-1$. The number of active steps in that interval is therefore
$$
                      l/2+O(l/\sqrt{\log K}).
$$
This includes the possibly shortened final interval. Summing and using (6), (10) proves that for a sufficiently large absolute constant $C$,
$$
 \Pr(M<m)\ll K^{-1/8},\qquad
 m=\left\lfloor\frac{K}{2\omega}-\frac{CK}{\sqrt{\log K}}\right\rfloor . \tag{11}
$$

Use a simple symmetric walk $S$ from zero for the active signs, supplying all inactive choices separately as in ST §3. With $a$ and those inactive choices revealed initially the number of active steps $M_t$ through a deterministic date $t$ is a bounded stopping time for this walk. Optional sampling gives
$$
 \mathbb E g_t(a)=\mathbb E|S_{M_t}|\ge\mathbb E|S_{m\wedge M_t}|.
$$
Here the expectation on the left averages the shifts. For the finite metric take $t=N$. For the limit metric pass to the limit on the right by bounded convergence, since the clipped index never exceeds $m$. This avoids any optional stopping assertion for the unbounded absorption time. By Cauchy–Schwarz and the stopped second-moment identity the difference of the last expectation from $\mathbb E|S_m|$ is at most
$$
 \left(\mathbb E|S_m-S_{m\wedge M}|^2\right)^{1/2}
   =\left(\mathbb E(m-M)_+\right)^{1/2}
   \le \sqrt{m\Pr(M<m)} .
$$
This is $O(\sqrt K\,K^{-1/16})$, and $\mathbb E|S_m|=\sqrt{2m/\pi}+O(1)$ by Stirling's estimate. This proves (2).

For each ball apply (2) to any finite subset, obtaining $K=O(R^2)$ first and then $K\le\pi\omega R^2+O(R^2/\sqrt{\log R})$ by substitution, using the trivial bound when $K<R$. Thus the limit balls are finite. There are $3^k$ cosets of $\mathbb Z$ in $3^{-k}\mathbb Z$. Summing their upper bounds, and also using the bound for all triadic shifts together, proves the upper side of every formula in (1).

## 4. Sets attaining the exponents

We first record the uniform estimate
$$
 g_n(a)\le\sqrt{n/\pi}+O(\sqrt{n/\log n})\qquad (a\in\mathbb Z_2) . \tag{12}
$$
Indeed by SP (1) the number of active steps is at most $n/2+O(n/\sqrt{\log n})$ outside probability $O(\exp(-c\sqrt n))$. Clip this stopping time from above at the deterministic upper bound and apply optional sampling for $|S_i|$, with an error of at most $n$ times the exceptional probability. The simple-walk formula proves (12).

For $0\le k\le n/2$, the following extension holds:
$$
 g(b/3^k)\le g_n(b/3^k)+O(n^{1/4})
 \qquad (|b|\le 2^{\sigma n}3^k,\ b\in\mathbb Z).                \tag{13}
$$
Use the later time $\tau$ of $n$ and the $k$-th odd input of the second branch, including that step. The latter waiting time, zero for $k=0$, has mean $2k$ and variance $2k$ by its independent fair parities. Hence $\mathbb E(\tau-n)=O(\sqrt n)$. The martingale difference $G_\tau-G_n$ has second moment $O(\sqrt n)$ by stopping first at bounded times and using Fatou.

At $\tau$ both positions are affine with integer offsets in the fresh bits, since the denominator has been cleared. Order them by count and write the positions as $X,3^jX+D$, $j=J_\tau$. As in ST (6),
$$
 |D|/3^j\le 2^{\sigma n}3^{u_\tau(x)}2^{-\tau}+Z_\tau(x)+Z_\tau(x+b/3^k).
$$
The logarithm to base two of the first term is at most $\gamma(u_\tau(x)-\tau/2)$. Its expected positive part is $O(\sqrt n)$ by the stopped second moment of the parity sum. Each $Z_\tau$ has expectation at most $\mathbb E\tau/4$ by stopping the martingale $Z_t-t/4$ and applying Fatou, since both parity marginals are fair in the common filtration. Thus
$$
 \mathbb E\log(1+|D|/3^j)\ll\sqrt n .
$$
SE (15) and concavity give expected future departures $O(n^{1/4})$ from this state. The expected number of earlier departures equals $\mathbb E J_\tau$ by (4) at bounded stops and dominated convergence using $\tau$. Together with the bound on $G_\tau-G_n$ this proves (13).

Take
$$
 n=\left\lfloor\pi R^2(1-C_0/\sqrt{\log R})\right\rfloor
$$
for a sufficiently large constant $C_0$ and large $R$. Put $k'=\min(k,\lfloor n/2\rfloor)$. By (12), (13) all shifts $b/3^{k'}$ with $0\le b<2^{\sigma n}3^{k'}$ lie in the ball of radius $R$. Their number has logarithm
$$
 \sigma n+\gamma k'+O(1)=\min(n,\sigma n+\gamma k)+O(1).
$$
This gives the second lower bound in (1) and, using $k'=\lfloor n/2\rfloor$, the third. For the binary quotient put $n'=\min(N,n)$ and take all multiples of $2^{N-n'}$. The first $N-n'$ parities agree. After conditioning on them the remaining finite metric is bounded by (12) with horizon $n'$, or by its trivial bounded-horizon version. Hence all $2^{n'}$ residues are in the ball, by increasing $C_0$ if necessary. This proves Theorem 1. $\square$

As a geometric consequence the map sending $a\bmod2^n$ to $b/3^{\lfloor n/2\rfloor}$ with $0\le b<2^n$ and $b\equiv3^{\lfloor n/2\rfloor}a\bmod2^n$ preserves all finite distances up to an additive $O(n^{1/4})$, in the direction
$$
 g_n(a-a')\le g((b-b')/3^{\lfloor n/2\rfloor})
                \le g_n(a-a')+O(n^{1/4}).                      \tag{14}
$$
For odd $n$ the numerator bound of (13) may need a fixed multiplier less than two, which affects its proof by only a bounded logarithmic term. The left inequality follows from congruence and monotonicity.

## 5. Counting long waits in a fixed octave

We prove Theorem 2 directly at the cut $n=\lfloor r/\sigma\rfloor$, with $2^r\le a<2^{r+1}$ and the low class $a\equiv b_0\bmod2^k$ prescribed, where $k\le\sigma r$. Put $s=\lceil k/\sigma\rceil\le r$. We will show that outside the exceptional fraction (3), with probability $1-O(n^{-12})$ in $x$,
$$
            \#\{k\le t<n:J_t=0\}\ll n/\sqrt{\log n}.             \tag{15}
$$
This is the only exceptional-set estimate needed in ST. All statements about further deadlines then use the same good set of shifts.

With probability $1-O(n^{-30})$ for each fixed shift, the following good conditions hold simultaneously.

* The number of departures before $n$ is $O(\sqrt{n\log n})$.
* For every subinterval of $l\ge1$ steps through $n$ each branch has odd count $l/2+O(\sqrt{l\log n})$ on that subinterval, and the correction computed from zero on it is at most $n^{80}$.

For the first condition use
$$
 B=J_n-\sum_{t<n}\operatorname{sgn}(G_t)(G_{t+1}-G_t)
$$
and the bounded-difference martingale inequality for $G$ and the sum. The second condition follows as in (7) by a union bound over all subintervals. The good conditions are now deterministic restrictions when counting shifts at a fixed $x$.

First choose $a$ uniformly in the prescribed class and independently of $x$. At each time $k\le t<s$, given $x$ and the first $t$ digits of $a$, the gap is known and the activity indicator is a fresh fair bit, by the odd coefficient of the next digit of $a$. Let $Z$ be the number of zero times from $k$ through $s-1$, and $B_0$ the departures there. Iterating conditional expectations gives
$$
                  \mathbb E[(4/3)^Z2^{-B_0}]=1 .
$$
Thus under the good restrictions the probability of $Z\ge h$ is at most $2^{-c h+O(\sqrt{n\log n})}$, for some absolute $c>0$.

Next fix $x$, and let $w$ be the number of **unrecorded** steps in $[s,n)$. We show that on the good restrictions, for $h\ge1$ the number of shifts in the class with $w\ge h$ is at most
$$
 2^{\,r-k-\sigma h+O(n^{3/4}(\log n)^{3/4})}.                  \tag{16}
$$
If such a shift exists, take $t$ to be the first time in $[s,n)$ with zero gap. Give $t$ and the decomposition of $[t,n)$ into unrecorded runs and recorded intervals, allowing a final incomplete interval. Its header requires $O((1+B)\log n)$ bits. In this argument the entire horizon is fixed and no cost estimate like (5) is needed.

For every zero gap at $i\le n$ the difference $D_i$ is an integer satisfying
$$
 |D_i|\le 2^{r+1}3^{u_i(x)}2^{-i}+2n^{80}
             \le 2^{\sigma(n-i)+O(\sqrt{n\log n})}.              \tag{17}
$$
We recover $D_t$ by going backwards.

* If the last interval starts at a departure at $i$ and does not return by $n$, give $D_i$ directly using $\sigma(n-i)+O(\sqrt{n\log n})$ bits by (17). Its length $n-i$ is entirely recorded.
* Otherwise $J_n=0$. A final unrecorded run from $i$ to $n$ implies $2^{n-i}\mid D_i$. Allow the empty run $i=n$. The number of possible multiples in (17) is at most $2^{O(\sqrt{n\log n})}$, since $\sigma<1$. Give the rank of $D_i$ among them.
* Reverse all other waits exactly and all completed recorded intervals by (8), using $n^{80}$ in the correction bound. Their total square-root error is at most $C\sqrt{(1+B)n\log n}$ by Cauchy–Schwarz.

This costs at most $\sigma(n-t-w)+O(n^{3/4}(\log n)^{3/4})$ bits including the header. Given $D_t$, recover $a$ by its rank in the prescribed class in the interval
$$
                  |D_t-3^{u_t(x)}2^{-t}a|\le 2n^{80}.
$$
The number of bits needed is at most
$$
 (t-\gamma u_t(x)-k)_++O(\log n)
   \le \sigma t-k+O(\sqrt{n\log n}),
$$
because $t\ge s$ and $\sigma s\ge k$. Adding the two costs and using $\sigma n\le r$ proves (16). A bit indicating the type of the last interval can be included in the header.

Take $h=\lceil n/\sqrt{\log n}\rceil$. The number of possible shifts in the class is exactly $2^{r-k}$. The probability of the good restrictions together with either $Z\ge h$ or $w\ge h$ is therefore $O(\exp(-c h))$. Apply Markov's inequality to this probability conditional on $a$. Outside a fraction $O(\exp(-c' h))$ it is at most $n^{-12}$. Now restore the previously removed $O(n^{-30})$ probability, which is uniform in the fixed shift. Each zero time is unrecorded or is a departure. This proves (15), and SP (1) gives ST (13) as in ST §2. All later conclusions there follow unchanged. $\square$

## 6. Consequences and limitations

For any fixed $0<c<1/\sqrt{\pi\sigma}$, the proportion of shifts in $[2^r,2^{r+1})$ with $g(a)\le c\sqrt r$ is at most
$$
  2^{-(1-\pi\sigma c^2+o(1))r}.
$$
This is an upper bound within that octave. The matching growth of the full integer ball in (1) allows shifts of all magnitudes. Neither (1) nor (3) proves the maximal order for each individual growing integer shift.

For example the ball estimate also implies
$$
 \inf\left\{s>0:\sum_{a\in\mathbb Z}2^{-s g(a)^2}<\infty\right\}
          =\pi\sigma,\qquad
 \inf\left\{s>0:\sum_{a\in\mathbb Z[1/3]}2^{-s g(a)^2}<\infty\right\}
          =\pi .
$$
For the upper comparison sum over the integer parts of $g(a)^2$, and for the lower comparison use the entire ball with the minimum weight on it. No convergence assertion is made at the endpoint. These are statements about averages in the fair-bit metric. They do not decide the fate of a given integer trajectory.

## 7. Power savings from a collision estimate

The later argument in [A power saving for the activity of a Collatz pair](shift-collisions.md) (CL) improves the remainders. Fix any $0<\delta<1/12$. With constants now allowed to depend on $\delta$, we have the following refinements.

* The three errors in (1) are $O_\delta(R^{2-2\delta})$, and the error in (2) is $O_\delta(K^{1/2-\delta})$.
* In (3) the exceptional fraction is $O_\delta(\exp(-c_\delta r^{1-\delta}))$. The errors in ST (1), (2), (3), including their upper and two-completion versions, are $O_\delta(r^{1/2-\delta})$. The relative errors in ST (4) and its §7 are $O_\delta(r^{-\delta/2})$ for every deadline and $O_\delta(r^{-\delta})$ when $N\ge2n$.
* In RA (6), (7) one can replace $\sqrt{N/\log N}$ by $N^{1/2-\delta}$, leaving the other terms unchanged.

These improvements use CL (1), (16) as additional manuscript inputs. We give the details because controlling the sum of the errors over many excursions by the worst relative error for a single short excursion would lose part of the exponent.

### 7.1. The first recorded steps

Fix $\delta<\delta'<1/12$ and then $0<\lambda<1-12\delta'$. In the proof of (2) keep $L=\lfloor K/\omega-K^{7/8}\rfloor$ and look only at the first $\min(U,L)$ recorded steps. With probability $1-O(K^{-10})$ their departure count is at most
$$
                   B_0=\lceil C\sqrt{K\log K}\rceil .
$$
In fact each departure consumes a distinct visit to zero of the simple walk of active signs up to step $L$. Extend that walk by unused signs, and apply the martingale identity of ST (9) to this walk with every step active. The number of visits before $L$ is $|S_L|-\sum_{i<L}\operatorname{sgn}(S_i)(S_{i+1}-S_i)$, giving the bound by two bounded-difference inequalities. On $U<L$ this controls the entire header. The failure probability for the wait cost alone in (6) is $O(K^{-1/4})$ by (5). Hence (9) still holds on the required event and (10) improves to $O(K^{-1/4})$.

For each dyadic $1\le v\le L$, the number of the first $B_0$ excursions whose recorded length is at least $v$ is
$$
                 O(B_0/\sqrt v+\log K)                          \tag{18}
$$
simultaneously outside probability $O(K^{-10})$. At a departure, before exposing the sign, the conditional probability of length at least $v$ is at most $C/\sqrt v$ by the descent bound from height one in RA §1. This holds also with the finite horizon. To justify iteration, for each index set the indicator to zero if the departure is absent. All previous indicators are known at the next departure. Conditioning there, or on its absence at the terminal history, the exponential moment of the indicator at argument one is at most $\exp(C'/\sqrt v)$. Iteration from the last index down gives the moment bound $\exp(C'B_0/\sqrt v)$ for the sum. Exponential Markov and a union bound give (18). The infinite-horizon case uses almost sure absorption.

At the first $B_0$ departures apply CL (1) with $\delta',\lambda$ for every integer $K^{1/8}\le l\le L$, before testing the excursion length. The exceptional probability summed over starts and lengths is smaller than any inverse power of $K$. On $U\ge L$ cut the last excursion to keep exactly $L$ recorded steps. Each resulting interval with $l\ge K^{1/8}$ contributes $l/2+O(l^{1-\delta'})$ active steps, since its positive-gap time is $l-1$. Shorter intervals have total length at most $B_0 K^{1/8}$. By (18) the total error on the others is bounded by
$$
 C\sum_{\substack{v\le L\\v\ \mathrm{dyadic}}}
       v^{1-\delta'}(B_0/\sqrt v+\log K)
      \ll K^{1-\delta'}\log K=O_\delta(K^{1-\delta}).
$$
Thus (11) holds with failure probability $O(K^{-1/4})$ and $m=\lfloor K/(2\omega)-C_\delta K^{1-\delta}\rfloor$. The stopped second-moment argument costs $O(K^{1/2-1/8})$. This proves the improved (2). The inversion for the upper bounds in (1) is unchanged. For the lower bounds use CL (1) in (12), obtaining error $O_\delta(n^{1/2-\delta})$, and use $n=\lfloor\pi R^2-C_\delta R^{2-2\delta}\rfloor$ in §4. The correction in (13) is smaller than the new error.

### 7.2. Typical shifts and rational approximants

In §5 take $h=\lceil n^{1-\delta}\rceil$. This dominates the overhead in (16). It gives (15) with bound $O(n^{1-\delta})$ and the new exceptional fraction. For two completions, one may apply the same counting in (16) with $k=s=0$, fixing $x$ and letting $a=b'-b$ range over its interval of $2^r$ consecutive signed integers. The good restrictions there hold in the joint experiment by ST (9) and the marginal estimates on both parity words. Thus no conditional shift exception is needed in that experiment.

Use CL (1) instead of SP (1) also in ST (10). For two completions use it on the portion from $r$ onward and use the maximal bounded-difference bound on the independent activity indicators before $r$. This gives ST (13) with error $O(n^{1-\delta})$. With window $e=\lceil C_\delta n^{1-\delta}\rceil$, ST (14) has error $O_\delta(n^{1/2-\delta})$. The two errors of ST (15) become respectively $O_\delta(n^{-\delta/2})$ from $\sqrt{e/n}$, and $O_\delta(\sqrt{n/l}\,n^{-\delta})$ from the drift argument. These calculations apply also to the upper bounds by the reflected walk and the low-class versions in ST §7.

To treat $l=N-n\ge n^{3/4}$ use the **first descent** proof of ST (16) with CL (16) and $\epsilon=n^{-\delta}$. The initial height is at most $n$, so the descent estimate applies with a fixed polynomial height bound. The relative cost of differencing the two first-descent probabilities, measured against $\min(1,\sqrt{n/l})$ after averaging, is $O_\delta(\epsilon+l^{-\delta})$ by $\mathbb E J_n\ll\sqrt n$. The early-zero contribution is still $O(n^{1/4}/\sqrt{\epsilon l})$ in absolute value. It costs relatively $O(n^{-1/8+\delta/2})$ for $l\le n$ and $O(n^{-1/4+\delta/2})$ for $l\ge n$. Both are within the asserted respective errors. The range $N\le n+n^{3/4}$ uses the first comparison of ST (15) and the $O(n^{-1/8})$ endpoint error as before. This proves the claims for ST. Finally CL (1) in RA (18) gives a window $e_l=C_\delta l^{1-\delta}$ with exceptional probability $O_\delta(\exp(-c_\delta l^\lambda))$. The deterministic comparison there costs $O_\delta(e_l/\sqrt l)$, proving the remaining assertion. $\square$

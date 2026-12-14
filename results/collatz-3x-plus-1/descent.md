# The critical exponent for descent in a binary block

14 December 2026 · [Tail bounds and finite tests](descent-sieve.md) · [Lean audit](Audit.lean) · [Reproduction](choices.md#reproduction)

Let $T(2x)=x$ and $T(2x+1)=3x+2$. For a positive start take the smallest value seen in as many shortcut steps as the index of its binary block, including the initial value, and divide by the start.

$$
 V(x)=\min_{0\le i\le\lfloor\log_2 x\rfloor}\frac{T^i(x)}x.
$$

For real $q,a$ we determine **exactly** when $\sum_{x\ge1}x^{-a}V(x)^q$ converges. Write

$$
 R(s)=2^{-s}+(3/2)^s,\qquad
 \theta=\frac{\log(\log 2/\log(3/2))}{\log 3},\qquad
 \rho=R(\theta),\qquad h=\log_2\rho.
$$

The minimum of $R$ occurs at $\theta$. Numerically $\theta\approx0.4880771$, $\rho\approx1.9318131$, $h\approx0.9499555$. Lean proves $\rho<31/16$, $\rho^{20}<2^{19}$ and $h=H_2(\log_3 2)$, where $H_2$ is the binary entropy.

| Quantity summed over $x\ge1$ | Necessary and sufficient condition |
| --- | --- |
| $x^{-a} V(x)^q$ for $q\le\theta$ | $2^a>R(q)$ |
| $x^{-a} V(x)^q$ for $q>\theta$ | $a\ge h$ |
| $x^{-a}\mathbf1_{\{V(x)\ge c\}}$ for fixed $0<c\le1$ | $a\ge h$ |

The endpoint changes at $q=\theta$. In particular, the starts that do not drop strictly below their initial value within this time have a finite sum of $x^{-h}$. This leaves room for individual starts that never drop.

[Minimum and entropy](../../ConjectureLab/CollatzDescentFrequency.lean) · [Entropy bound](../../ConjectureLab/CollatzDescentEntropy.lean) · [Rational upper bound](../../ConjectureLab/CollatzDescentLaw.lean) · [Moments](../../ConjectureLab/CollatzDescentActual.lean) · [Threshold sets](../../ConjectureLab/CollatzDescentBarrier.lean)

## The exact count on a translated interval

Write $d_i$ for the number of odd inputs before time $i$, $w_i=3^{d_i}/2^i$ and $m_k=\min_{0\le i\le k}w_i$. The parity words of length $k$ run once through all binary words in any $2^k$ successive starts. Set

$$
 A_k(q)=\sum_{\text{words of length }k}m_k^q,\qquad
 H_k=\#\{\text{words of length } k:m_k=1\}.
$$

For any $z\ge2^k$, exactly $H_k$ integers in $[z,z+2^k)$ stay at or above their initial value through time $k$. At $k=5$, they have offsets $7,15,27,31$ from $z=32$. The interval starting at a million has the same count. At $k=20$, Lean computes $H_{20}=27\,328$ by counting continuations.

To see why the affine constant causes no discrepancy here, write

$$
 T^i(x)=w_i\left(x+\sum_{0\le j<i,\ T^j(x)\ \mathrm{odd}}\frac{1}{3w_j}\right).
$$

Take the first index $i$ with $w_i<1$, if it exists. All earlier slopes are at least one, so the sum is at most $d_i/3$. If $T^i(x)\ge x$ at this index, then

$$
 x\le \left\lfloor\frac{d_i2^i}{3(2^i-3^{d_i})}\right\rfloor.
$$

The [logarithm estimates](approximations.md) bound this integer by $6i^{16}$ and, for $i<2^{2049}$, its square by $33i^5$. The first estimate puts it below $2^i$ from $i=128$, the second from $i=16$ up to that point. The smaller indices are checked with exact integers. Thus staying above or at the start through time $k$ is equivalent to $m_k=1$ if **any one** of the following holds.

* $2^k\le x$.
* $6k^{16}<x$.
* $k<2^{2049}$ and $33k^5<x^2$.

At $x=1$, $k=2$ the two tests disagree. The argument does not establish equivalence for all $x>1$ with no size restriction.

[Affine identity](../../ConjectureLab/CollatzDescentCorrection.lean) · [Integer bounds](../../ConjectureLab/CollatzDescentCap.lean) · [First loss](../../ConjectureLab/CollatzDescentStopping.lean) · [Translated counts](../../ConjectureLab/CollatzDescentIntervals.lean) · [Examples](../../ConjectureLab/CollatzDescentExamples.lean)

More generally, for $2^k\le x$ the minimum of $T^i(x)/x$ through time $k$ lies between $m_k$ and $4m_k/3$. Indeed $1/w_j\le2^j$. On a binary block $[2^k,2^{k+1})$, the weights $x^{-a}$ also differ from $2^{-ak}$ by at most a fixed factor in either direction. Thus the moment series has the same convergence as $\sum_k A_k(q)/2^{ak}$, including for negative $q$ and $a$.

## Why the boundary is included only on one side

Let $w$ be the final slope and $m$ the running minimum. Appending a letter replaces $(w,m)$ by $(rw,\min(m,rw))$ for $r=1/2,3/2$. In particular $\sum w^s=R(s)^k$. For $0\le s<q$ define

$$
 f=2^{-s}(q-s)/q,\qquad
 P(w,m)=w^s m^{q-s}-f m^q,\qquad
 \gamma(q,s)=\frac{(2-R(s))f}{R(s)}.
$$

On $0<m\le w$, $P\ge0$. The sum of the two child values of $P$ is at most $R(s)P(w,m)-(2-R(s))f m^q$. The only change to check is a new minimum $w/2<m$, where $w/2\ge m/2$. Summing over a level, dividing by $R(s)^{k+1}$ and telescoping gives, when $R(s)<2$,

$$
 \sum_{k\ge0}\frac{A_k(q)}{R(s)^k}\le\frac{1-f}{\gamma(q,s)}.
$$

Taking $s=\theta$ includes the boundary for $q>\theta$.

[One drop](../../ConjectureLab/CollatzDescentToll.lean) · [Potential](../../ConjectureLab/CollatzDescentPotential.lean) · [Telescoping](../../ConjectureLab/CollatzDescentUpper.lean)

For $0<q\le\theta$ suppose that $S=\sum_k A_k(q)/R(q)^k$ is finite. Fix $0\le s<q$, so $R(s)\ge R(q)$. The loss of $w^s m^{q-s}$ when updating the minimum is at most $(2^{q-s}-1)$ times the new $m^q$. If $J_n$ denotes the sum of $w^s m^{q-s}$ at length $n$, then

$$
 1\le J_n/R(q)^n+(2^{q-s}-1)S.
$$

For fixed $L>0$ with $L^{q-s}\ge2$, split according to $w\le Lm$ or $w>Lm$. This gives $J_n/R(q)^n\le1/2+L^s A_n(q)/R(q)^n$. First sending $n$ to infinity and then taking $s$ up to $q$ is impossible. For $q=0$, $A_k(0)=2^k$. For $q<0$, $R(q)>2$ and

$$
 R(q)^k\le A_k(q)\le\frac{R(q)}{R(q)-2}R(q)^k.
$$

The upper bound follows by adding the new terminal contribution to twice the preceding mass. For $q\ge0$, $A_k(q)\le R(q)^k$.

[Loss at a new minimum](../../ConjectureLab/CollatzDescentLower.lean) · [Split](../../ConjectureLab/CollatzDescentComparison.lean) · [Divergence](../../ConjectureLab/CollatzDescentDivergence.lean) · [Negative orders](../../ConjectureLab/CollatzDescentNegative.lean)

Finally suppose $q>\theta$ and $0<L<\rho$. Choose $0<r<1$ close enough to one that $L<\rho r^{q-\theta}$. Stationarity gives $0<s<\theta$ with $R(s)r^{\theta-s}<\rho$. Splitting at $m_k=r^k$ gives

$$
 \frac{A_k(\theta)}{\rho^k}
 \le\left(\frac{R(s)r^{\theta-s}}\rho\right)^k+
 \frac{A_k(q)}{(\rho r^{q-\theta})^k}.
$$

Convergence at $(q,L)$ would now contradict divergence at $(\theta,\rho)$.

[Stationarity](../../ConjectureLab/CollatzDescentTangent.lean) · [Cutoff](../../ConjectureLab/CollatzDescentCutoff.lean) · [Full region](../../ConjectureLab/CollatzDescentThreshold.lean)

## The growth rate of the count

Prepending a letter replaces the minimum $m$ by $m/2$ or $\min(1,3m/2)$. A pointwise comparison of cases gives $10 A_k(2)\le4 A_{k+1}(2)+5 H_{k+1}$. Each term at the next level is at most twice its counterpart after summation, by appending a letter. Hence

$$
 H_k\le A_k(2)\le5H_k,\qquad
 \sum_{k\ge0} H_k/L^k<\infty\ \Longleftrightarrow\ L\ge\rho\quad(L>0).
$$

Concatenating two admissible words gives $H_i H_j\le H_{i+j}$. The root limit exists and equals $\rho$ by the convergence threshold. The same threshold in the exponent $a$ applies to each fixed relative barrier $c\in(0,1]$ by comparison with the barrier at one and the second moment.

The exponential rate agrees with the known sharper estimate $H_k\asymp \rho^k k^{-3/2}$ for $k\ge1$. See [Removing the stopping-time sieve classes, Theorem 2](https://rstation.ai/problems/collatz/papers/246), which uses $\rho/2$ for the rate of the proportion. Our proof of the root limit and the subsequent bounds use no pointwise asymptotic estimate for $H_k$.

[Prepending](../../ConjectureLab/CollatzDescentPrepend.lean) · [Comparison](../../ConjectureLab/CollatzDescentCount.lean) · [Concatenation](../../ConjectureLab/CollatzDescentJoin.lean) · [Root limit](../../ConjectureLab/CollatzDescentCountRate.lean)

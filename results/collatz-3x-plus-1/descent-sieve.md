# Two finite descent tests and their rates

14 December 2026 · [Critical exponent](descent.md) · [Lean audit](Audit.lean) · [Python verifier](verify_descent.py)

Take $T(2x)=x$, $T(2x+1)=3x+2$ and write $S_t(x)$ for $T^i(x)\ge x$ for every $0\le i\le t$. Both tests bound the contribution of **permanent minima**, starts $x>1$ with $S_t(x)$ for all $t$. Any orbit that misses 1 has a least value, which is such a start. This covers both an additional cycle and an unbounded orbit.

Using the [notation for binary blocks](descent.md), we prove two facts about the cost of bounding the part outside the tested blocks.

* The true tail of the critical sum has order $1/\sqrt{k+1}$ at $2^k$.
* With a weight of $4^{-j}$ per start in binary block $j$, the first untested block determines the exponential rate. No choice of observation time improves that rate.

Neither estimate shows that every individual start eventually drops. That remains precisely the missing step.

## A rational test

Let $A(j,t)$ count the starts $x>1$ in $[2^j,2^{j+1})$ satisfying $S_t(x)$. In particular $A(0,t)=0$. Let $H_j$ count binary words of length $j$ for which every prefix has $3^{\#\mathrm{odd}}\ge2^{\mathrm{length}}$, with $H_0=1$. For integers $0\le k\le N$ and $t\ge0$ define

$$
 Q(k,N,t)=\sum_{j<k}\frac{A(j,t)}{4^j}
       +\sum_{k\le j<N}\frac{H_j}{4^j}
       +2(31/64)^N.
 \tag{1}
$$

Only the first $k$ blocks use actual trajectories. For $j\le t$, $A(j,t)\le H_j$ by the exact count at time $j$ on that block. Increasing $t$ cannot increase $Q$. The same holds for increasing $k$ up to $\min(N,t)$. Increasing $N$ strictly decreases $Q$, since $H_j\le\rho^j$ and $\rho<31/16$. In particular the diagonal $Q(n,n,n)$ strictly decreases.

If $Q(k,N,t)<4^{-b}$ for a nonnegative integer $b$, **all positive starts below $2^{b+1}$ reach 1**. In fact every such start above 1 drops strictly below itself within $t$ steps. A start still waiting in block $j\le b$ would cost at least $4^{-j}$ if tested. Otherwise $H_j\ge1$ or the final term alone gives the same lower bound. For a permanent minimum the argument works for every $t$.

Conversely, if all positive starts reach 1, any fixed finite number of blocks eventually clears. With a fixed cutoff $k$ and all sufficiently large $n$, $Q(n,n,n)\le Q(k,k,n)=2(31/64)^k$. Thus

$$
 \text{Collatz}\quad\Longleftrightarrow\quad Q(n,n,n)\longrightarrow0
 \quad\Longleftrightarrow\quad
 \forall b\in\mathbb N\ \exists n\in\mathbb N,\quad 4^b U(n,n,n)<64^n,
$$

where $U(k,N,t)=64^N Q(k,N,t)$ is an integer. Each count at $j<N$ has multiplier $4^{3N-j}$ and the last term contributes $2\cdot31^N$.

[Block counts](../../ConjectureLab/CollatzDescentSurvivors.lean) · [Monotonicity](../../ConjectureLab/CollatzDescentMesh.lean) · [Certificate](../../ConjectureLab/CollatzDescentScore.lean) · [Diagonal](../../ConjectureLab/CollatzDescentDiagonal.lean) · [Integer test](../../ConjectureLab/CollatzDescentInteger.lean) · [Time constraint](../../ConjectureLab/CollatzDescentObstacles.lean)

## Exact exponential threshold

Put $u_k=H_k/4^k$ and $P(k,t)=\sum_{j<k}A(j,t)/4^j$. The following bounds hold for every $t$.

$$
 u_k\le Q(k,N,t),\qquad Q(k,3k,t)\le P(k,t)+4u_k.
$$

Indeed $2u_{j+1}\le u_j$ by dropping the last letter, and $2(31/64)^{3k}\le 2/4^k\le 2u_k$. For each real $0<r<1$ this gives

$$
 \begin{split}
 &\text{for arbitrarily large } k\text{ there are }N\ge k,\ t\ge0
       \text{ with } Q(k,N,t)<r^k\\
 &\hspace{2em}\Longleftrightarrow\
 \text{Collatz holds and }\ r\ge\rho/4.
 \end{split}
 \tag{2}
$$

Necessity follows from the certificate and $H_k^{1/k}\to\rho$. For sufficiency, $\sum H_k/\rho^k$ converges. Hence $4u_k<(\rho/4)^k$ for all sufficiently large $k$. Under Collatz, for each such $k$, $P(k,t)=0$ at all sufficiently large times, with a threshold that may depend on $k$. This proves the endpoint with $N=3k$. In Lean the necessity proof even permits $N<k$ by truncating the tested sum at $N$.

[Finite inequalities](../../ConjectureLab/CollatzDescentCost.lean) · [Exponential threshold](../../ConjectureLab/CollatzDescentSpeed.lean)

## Integer examples

At length $i$, store one entry for each possible odd count $d\le i$. The number of admissible completions is zero if $3^d<2^i$. Otherwise it is one at the final level, and at all earlier levels it is the sum of the next entries for $d,d+1$. The initial entry is $H_j$ when the final level is $j$. Lean identifies this recursion with the actual count of surviving starts on the block starting at $2^j$, including the single start 1 for $j=0$.

[Completions](../../ConjectureLab/CollatzDescentSuffix.lean) · [Rows](../../ConjectureLab/CollatzDescentRows.lean) · [Kernel examples](../../ConjectureLab/CollatzDescentChecks.lean)

Lean checks $U(5,12,7)=72\,371\,911\,709\,841\,296\,642$. This certifies starts through 15 even though 27 still satisfies $S_7(27)$. Lean also proves the following limitations of this specific test.

* For $b=9$ it requires $t\ge81$, since 703 is still waiting at time 80.
* For $b=19$ it requires $t\ge183$, since $1\,027\,431$ is still waiting at time 182. It also requires $k\ge33$, regardless of $t$ and $N$. Indeed $H_{32}=41\,347\,483$, $H_{33}=82\,694\,966$ and $H_{34}=151\,917\,636$, so $16H_{32}+4H_{33}+H_{34}=1\,144\,257\,228>4^{15}$. Leaving all three blocks untested costs more than $4^{-19}$ even if some are covered by the last term in (1).

[Lower bounds on the cutoffs](../../ConjectureLab/CollatzDescentCutoffTest.lean)

The following larger examples are separate integer computations. The last column is the largest $b$ satisfying (1) with the strict threshold $4^{-b}$.

| $k$ | $N$ | $t$ | $b$ |
| ---: | ---: | ---: | ---: |
| 10 | 22 | 58 | 3 |
| 10 | 22 | 59 | 6 |
| 15 | 64 | 81 | 9 |
| 32 | 64 | 224 | 18 |
| 33 | 64 | 221 | 18 |
| 33 | 64 | 222 | 19 |

The last two rows locate the first successful time for $b=19$ at those fixed cutoffs by monotonicity. These examples illustrate the cost of the certificate. Direct checks of descent already cover far larger intervals.

The [Python implementation](verify_descent.py) counts words forwards. For $j<t$ it keeps only safe residues $r\bmod 2^j$ and tracks $y=T^j(r)$ and $3^{d_j}$. Adding $2^j$ to $r$ adds $3^{d_j}$ to $y$. This gives the two extensions as well as the starting state for the remaining $t-j$ steps on the actual block. When $j\ge t$ and $j>0$, the block contains $2^{j-t}$ complete periods. The [tests](test_descent.py) compare with backwards counts and direct iteration. Large $k$ can still require exponential work.

~~~sh
python3 -B results/collatz-3x-plus-1/test_descent.py
python3 -B results/collatz-3x-plus-1/verify_descent.py 5 12 7
python3 -B results/collatz-3x-plus-1/verify_descent.py 15 64 81
~~~

## The tail at the critical exponent

Use $h,\theta,\rho,w_k,m_k$ and the potential $P$ from [the moment calculation](descent.md). With $q=2$ and $s=\theta$ put $\gamma=\gamma(2,\theta)>0$ and define

$$
 R_M=\sum_{\substack{x\ge M,\ x>0\\ V(x)=1}}x^{-h},\quad
 L_k=\frac{\sum P(w_k,m_k)}{\gamma\rho^k},\quad
 U_k^*=\frac{\sum w_k^\theta m_k^{2-\theta}}{\rho^k}.
$$

Both finite sums run over words of length $k$. The result holds for every $k\ge0$.

$$
 \frac1{500\sqrt{k+1}}\le R_{2^k}\le L_k
 \le \frac8{\gamma\sqrt{k+1}}.
 \tag{3}
$$

The factor $1/\gamma$ belongs in the bound on $L_k$. The first inequality rules out an exponential bound even for the actual tail of this particular series.

Give each word probability $w_k^\theta/\rho^k$. Put $D=-\log m_k$, $a=\log 2$ and $b=\log(3/2)$. Prepending a letter sends $D$ to $D+a$ or $\max(0,D-b)$ with probabilities $p=2^{-\theta}/\rho$ and $1-p$. The untruncated increment has mean zero since $pa=(1-p)b$, and second moment $ab$.

Write $d_k,e_k,f_k$ for the first three raw moments of $D$ and $o(v)=(1-p)\max(0,b-v)$. Expansion gives

$$
 d_{k+1}-d_k=\mathbb E o(D),\qquad
 e_k\le kab\le e_k+b d_k,\qquad f_k\le 2k d_k.
$$

For the third estimate, the increment is at most $3ab d_k+pa^3$ and $d_{k+1}\ge d_1=pa$. The inequalities $d_k^2\le e_k$ and $4\sqrt{k}e_k\le4k d_k+f_k$, the latter from $v(v-2\sqrt{k})^2\ge0$, give

$$
 \frac{\sqrt k}9\le d_k\le\frac35\sqrt k .
$$

[Centered law](../../ConjectureLab/CollatzDescentLaw.lean) · [Reflection](../../ConjectureLab/CollatzDescentReflection.lean) · [Moment recursion](../../ConjectureLab/CollatzDescentDepth.lean) · [Bounds](../../ConjectureLab/CollatzDescentDepthBounds.lean)

The quantity $U_k^*=\mathbb E e^{-(2-\theta)D}$ decreases by appending a letter. The untruncated update by prepending a letter multiplies this exponential by $5/(2\rho)>40/31$ in expectation. Clipping at zero costs at most $(15/4)o(v)$ at depth $v$. Consequently

$$
 \frac9{31}U_k^*\le\frac{15}4(d_{k+1}-d_k),\qquad
 d_{k+1}-d_k\le U_k^*/2.
$$

Sum the first bound from 0 through $k$, and the second over $100(k+1)$ steps starting at $k$. Monotonicity and the bounds on $d_k$ give

$$
 \frac1{100\sqrt{k+1}}\le U_k^*\le\frac8{\sqrt{k+1}}.
$$

Finally $\gamma L_k\le U_k^*$ and the potential inequality gives $R_{2^k}-R_{2^{k+1}}\le L_k-L_{k+1}$. For the opposite direction, the loss of the mixed moment on appending a letter occurs only at a new minimum and is bounded before normalization by $m_k^2$ per parent. Using $A_k(2)\le5H_k$ gives $U_k^*-U_{k+1}^*\le5(R_{2^k}-R_{2^{k+1}})$. Telescoping proves (3).

[Exponential test](../../ConjectureLab/CollatzDescentProfile.lean) · [Moment comparison](../../ConjectureLab/CollatzDescentTransfers.lean) · [Square roots](../../ConjectureLab/CollatzDescentSquareRoot.lean) · [Tail loss](../../ConjectureLab/CollatzDescentTailLoss.lean) · [Two-sided estimate](../../ConjectureLab/CollatzDescentTailOrder.lean)

## A decreasing bound on permanent minima

Define

$$
 D_n=\sum_{\substack{1<x<2^n\\ S_n(x)}}x^{-h}+L_n.
$$

The next block costs at most $L_n-L_{n+1}$, and previous terms can only disappear. By dominated convergence with the summable weights $\mathbf1_{\{V(x)=1\}}x^{-h}$,

$$
 D_n\downarrow \sum_{\substack{x>1\\ \forall t,\ S_t(x)}}x^{-h}.
$$

In particular $D_n<M^{-h}$ with $M\ge1$ certifies all starts through $M$. Tending to zero is equivalent to Collatz. Equation (3) controls the omitted part but gives no vanishing estimate on the first sum in $D_n$.

[Monotonicity](../../ConjectureLab/CollatzDescentSieve.lean) · [Limit](../../ConjectureLab/CollatzDescentPersistent.lean) · [Criterion](../../ConjectureLab/CollatzDescentCriterion.lean)

## Application to the escape sum

Write $K_B$ for the [first-exit optimum](flux.md) and $m_B$ for the least positive start that ever exceeds $B$, allowing time zero. For $1\le M\le m_B$ we obtain

$$
 K_B\le\frac{1+(8/3)(1+\lfloor\log_2 B\rfloor)}{B+1}
       +\frac{R_M}{M^{2-h}}\qquad(B\ge1).
$$

For each outgoing vertex, follow a maximizing path and take a minimum along the path before its exit. These starts are distinct, since each determines a unique first exit. For a start $x$ in block $j$, if the remaining time to exit exceeds $j$, then $V(x)=1$ and its contribution is at most $x^{-h}/M^{2-h}$. For an earlier exit the slope must hit $(B+1)/((8/3)2^j)$ by time $j$. Replacing a slope by the threshold as soon as it hits or exceeds it gives an average at most one over a full block. This bounds the contribution per block by $(8/3)/(B+1)$.

The explicit Mersenne climbs give $m_B<2^{1+\lfloor\log_3(B+1)\rfloor}$, and $2^{2-h}=4/\rho<3$. The first term therefore vanishes even after multiplication by $m_B^{2-h}$. Since $m_B$ tends to infinity in the absence of escape, and $m_B^{2-h}\ge1$, we get

$$
 \text{no positive orbit escapes}\quad\Longleftrightarrow\quad
 m_B^{2-h}K_B\longrightarrow0 .
$$

This equivalence alone permits extra cycles.

[Stopped slopes](../../ConjectureLab/CollatzDescentStopped.lean) · [Fast exits](../../ConjectureLab/CollatzDescentFast.lean) · [Distinct sources](../../ConjectureLab/CollatzDescentPacking.lean) · [Finite estimate](../../ConjectureLab/CollatzDescentExitEstimate.lean) · [Scaling](../../ConjectureLab/CollatzDescentExitLimit.lean)

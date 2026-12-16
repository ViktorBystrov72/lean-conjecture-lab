# Local dimensions and higher moments of the Syracuse stationary law

[Everywhere trace](ternary-envelope.md) ·
[The critical window](ternary-transition.md)

## 1. Local dimensions

Let $\mu$ be the ternary law of the series with independent gaps
$\Pr(g=j)=2^{-j}$ for $j\ge1$. Write $\lambda$ for Haar probability
on $\mathbb Z_3$, $U=\mathbb Z_3^\times$,
$\gamma=\log_2 3$ and
$$
 S_i=g_1+\cdots+g_i,\quad W_i=3^i2^{-S_i},\quad
 B_i=\tfrac13\sum_{a=1}^i W_a,\quad
 \rho_n(x)=3^n\mu(x+3^n\mathbb Z_3).
$$
Take $S_0=B_0=0$, $W_0=1$. All dimensions refer to the usual
metric on $\mathbb Z_3$, with depth-$n$ balls of diameter $3^{-n}$.
Use the binary entropy $H_2$ in bits, and put
$$
    d(t)=t H_2(1/t)/\gamma,\quad 1\le t\le\gamma,\qquad
    a_* = 1-1/\gamma .
$$
Write $E(x)=\lim_n\rho_n(x)$, including $+\infty$, by
[Everywhere trace](ternary-envelope.md), abbreviated ET.

**Theorem 1.** For every $0<a\le a_*$,
$$
\begin{aligned}
 \dim_H\{x\in U:\lim_n n^{-1}\log_3\rho_n(x)=a\}
 &=\dim_H\{x\in U:\limsup_n n^{-1}\log_3\rho_n(x)\ge a\}\\
 &=d((1-a)\gamma).                                               \tag{1}
\end{aligned}
$$
There are no larger upper rates. The zero rate has full Haar
measure in $U$. At that rate the set of points with infinite
density still has dimension $d(\gamma)=H_2(\log_3 2)$.
The whole infinite set has this same dimension. In particular
the exact local dimension $\lim_n-\log_3\mu(x+3^n\mathbb Z_3)/n$
takes all values in $[1/\gamma,1]$ on units. The dimensions in
(1) concern the original stationary law at exceptional points.

**Prior work.** [rStation 184, Theorem 4](https://rstation.ai/problems/collatz/papers/184)
already determines the critical dimension $d(\gamma)$ of
$\{\liminf L_n(x)/n\le\gamma\}$ for the shortest legal length
$L_n$. It also treats the finite and infinite maximal gains
at speed $\gamma$, and the independent critical coding.
[Leen, Theorem C](https://doi.org/10.5281/zenodo.23268832)
treats entropy dimensions for the family of geometric gap laws,
as discussed in [rStation 135](https://rstation.ai/problems/collatz/papers/135).
That paper studies criticality for gap entropy equal to $\ln3$.
The critical mean in §3 below is $\gamma$, set by the multiplier.
[rStation 9, Theorems 5 and 9](https://rstation.ai/problems/collatz/papers/9)
gives sharp coding information for the tilt $\Pr(g=j)=3/4^j$,
the exponential moment rates for the original law and a polynomial
prefactor bound. The estimates below compare the original cylinder
density with the growth of a single inverse word, extend this
comparison to a random code and give a limiting prefactor for every
moment of order above two. All recent works cited here are research
manuscripts. The contribution at the critical *dimension* is the
passage to the level set of $E$, with a proof of the dimension of
the zero-rate infinite subset. We include the elementary counting
arguments so the prior dimension theorems are not prerequisites.

## 2. Maximum gain and a bound with a time weight

Call a word of length $i$ legal at $x$ if
$B_i\equiv x\bmod3^i$. Write
$$
 M_n(x)=\max_{0\le i\le n,\ {\rm legal}} W_i,\qquad
 M_{n,\epsilon}(x)=\max_{0\le i\le n,\ {\rm legal}}
                          2^{\epsilon(n-i)} W_i .
$$
For all $x\in U$ and $\epsilon>0$,
$$
    M_n(x)\ll \rho_n(x)\ll(n+1)^2 M_n(x),\qquad
    \rho_n(x)\ll_\epsilon M_{n,\epsilon}(x).                     \tag{2}
$$

For the lower bound, a legal prefix ending at a ternary unit
extends to any positive remaining length with total weight at
least an absolute constant times its own weight, by ET (7) or
the uniform cylinder floor. At a nonunit end one may remove the
last letter, losing a factor at most $3/2$, to obtain a unit end.
This includes the empty prefix at a unit root. This floor is the
only analytic input to (2). Both upper bounds are elementary.

At fixed total $s=S_n$ each numerator $2^sB_n$ determines its word.
Subtract $3^{n-1}$ and read the binary valuation to recover the
last gap if $n>1$, then divide out the power of two and repeat.
The initial gap follows from the total. This is the offset
injectivity used in [Tao, Lemma 6.2](https://doi.org/10.1017/fmp.2022.8).
In one residue all numerators are in the same class modulo $3^n$.
Consequently the weight of words with this total in a real interval
of length $L$ for $B_n$ is at most $L+3^n2^{-s}$.
Use $B_n\le n M_n/3$ and $s\le20n$ for the first upper bound.
The remaining total weight is at most $6^n(3/4)^{20n}$ by
$\mathbb E(4/3)^g=2$.

For the last inequality in (2) put $R=M_{n,\epsilon}(x)$, so that
every legal prefix obeys $W_i\le R2^{-\epsilon(n-i)}$.
Group the full words by
$$
                   R2^{-j-1}< W_n\le R2^{-j},\qquad j\ge0 .
$$
Each group fixes a single total when nonempty. Every prefix mark
is at most $C_\epsilon R$ by geometric summation. For a group with
large $j$ put $l=\lfloor j/32\rfloor$. First take the words with
$W_i\le R2^{-j/4}$ whenever $0\le n-i\le l$. Then
$$
 B_n\ll_\epsilon R\left((1+j)2^{-j/4}+2^{-\epsilon l}\right).
$$
Their contribution is summable in $j$ by the fixed-total bound.
For every remaining word some $i$ in this range satisfies
$W_i>R2^{-j/4}$. The number of possible prefix totals there is
at most $2+j$, and at any one of them the total prefix weight is
$O_\epsilon(R)$ by the same spacing bound. The last $k=n-i\le l$
letters must have total greater than $3j/4-1$ or equal to that
boundary, since $W_n/W_i=3^k 2^{-(S_n-S_i)}$. Dropping all
legality restrictions, their weight is bounded by
$$
                6^k(3/4)^{3j/4-1}\ll e^{-c j}
$$
for some absolute $c>0$ since $6(3/4)^{24}<1$. Summing over the
$O((1+j)^2)$ choices proves the estimate. The bounded initial
groups cost $O_\epsilon(R)$ by spacing alone.

## 3. Comparing a sampled path with all representations

Sample $x$ by *another* product law
$\Pr_p(g=j)=p q^{j-1}$, with $1/2<p<1$ and $q=1-p$.
The cylinder density $\rho_n$ continues to use the original law.
On the sampled sequence put
$$
       J_k=\gamma k-S_k,\qquad A_k=\max_{0\le i\le k}J_i.
$$
Uniformly in $u\ge0$,
$$
 \Pr_p\{\exists k\le n:\log_2 M_k(x)> A_k+u\}
                     \ll_p (n+1)^2 q^u.                          \tag{3}
$$
Indeed if this occurs, at some $1\le i\le n$ a competing legal
word $w$ of length $i$ and total $s$ has
$\gamma i-s>A_i+u$. Fix this word. The sampled total $v$ at $i$
is at least $s+u$ and $B_i\le (i/3)2^{\gamma i-s-u}$ on the
sampled prefix. By spacing there are at most
$1+(i/3)2^{v-s-u}$ sampled words of total $v$ in its residue.
Each has probability $(p/q)^i q^v$. Summing over $v\ge s+u$
gives $O_p((i+1)q^u\Pr_p(w))$ since $2q<1$. Sum over $w$ and
then $i$. This proves (3).

The sampled prefixes are legal. Thus by (2), (3) and
Borel–Cantelli, almost surely
$$
       \max_{0\le k\le n}|\log_2\rho_k(x)-A_k|=O_p(\log(n+2))     \tag{4}
$$
eventually, where the implied constant may be chosen deterministically
for a fixed $p$. Here and below almost sure assertions concern the
product law in use. The conclusion concerns the observed residue
and does not require uniqueness of its representation.

In particular, when $p=1/\gamma$ the rescaled process
$\log_2\rho_{\lfloor ns\rfloor}/\sqrt{n\gamma(\gamma-1)}$,
$0\le s\le1$, with linear interpolation, converges in distribution
to the running maximum of a standard Brownian motion. This follows
from the functional central limit theorem for the centered iid
increments and continuity of the running maximum. The classical
law of the iterated logarithm gives
$$
 \limsup_{n\to\infty}
 \frac{\log_2\rho_n(x)}
      {\sqrt{2\gamma(\gamma-1)n\ln\ln n}}=1\quad\text{almost surely}.
$$
Indeed the same limsup holds for $A_n$ by monotonicity of the
normalizer for large $n$. For $p>1/\gamma$ the process
$(\log_2\rho_{\lfloor ns\rfloor}-(\gamma-1/p)\lfloor ns\rfloor)/
\sqrt{nq/p^2}$ instead converges to standard Brownian motion in
the same convention. The drawdown $A_k-J_k$ has a uniform
exponential tail by reversal and a small negative exponential
moment of the increments. A union bound makes its maximum through
$n$ logarithmic almost surely. For the probability results one can
use Donsker's theorem and the law of the iterated logarithm in
[Durrett, *Probability: Theory and Examples*, fifth edition](https://doi.org/10.1017/9781108591034).

## 4. Proof of Theorem 1

For $b>1$ the set of points with a legal word of length $k$ and
total $\le bk$ is covered by at most $\binom{\lfloor bk\rfloor}{k}$
balls of depth $k$, by counting compositions. The exponential
rate in base three is $bH_2(1/b)/\gamma$. This is increasing in
$b$. If the upper rate in (1) is at least $a>0$, then by (2),
for every small $\epsilon>0$ there are infinitely many distinct
depths $i\le n$ with legal words satisfying
$$
       \gamma i-S_i\ge(a-\epsilon)\gamma n
                         \ge(a-\epsilon)\gamma i.
$$
Indeed the maximizing depths tend to infinity along such a
subsequence. The limsup cover and $\epsilon\downarrow0$ prove
the upper bound. Since $W_i\le(3/2)^i$ the endpoint is maximal.
For $E(x)=\infty$, ET (10)–(11) requires infinitely many legal
words with $S_i<\beta i$ at unbounded depths for every allowed
$\beta>\gamma$. Let $\beta\downarrow\gamma$ for the critical
upper bound. This also follows by the cover in rStation 184.

For $1<t\le\gamma$ use the sampled law with $p=1/t$.
By (4) and the strong law the rate exists and equals $1-t/\gamma$.
At $t=\gamma$ we have $E(x)=\infty$ almost surely by the preceding
limsup and ET. For the lower dimension bound restrict the sampled
paths to
$$
         |S_i-ti|\le K+\epsilon i\quad\text{for every }i .
$$
For each $\epsilon>0$ a fixed $K$ gives positive probability
by the strong law. A restricted word at depth $n$ has
$B_n\le C_K n\,2^{(\gamma-t+\epsilon)n}$. At a fixed attainable
total $v\le (t+\epsilon)n+K$ the spacing bound leaves at most
$1+C'_K n 2^{2\epsilon n}$ words per residue. The probability of
one such word is at most
$(p/q)^n q^{(t-\epsilon)n-K}=O_{K,p}(3^{-n d(t)}q^{-\epsilon n})$.
Summing over the $O_K(n+1)$ totals and using the mass distribution
principle gives dimension at least $d(t)-O_p(\epsilon)$ on every
full sampled-measure set. Send $\epsilon$ to zero. At $t=1$ the
all-one path gives $x=-1$ and $\rho_n(-1)\ge(3/2)^n$.
Finally $0<E(x)<\infty$ for Haar almost every unit by ET.

For $1/2<p<1/\gamma$ the original density $E$ is finite at
almost every point of the sampled law, even when that law is
singular. Indeed $A_\infty<\infty$ almost surely. On the
restriction $A_\infty\le K$, the same spacing argument gives
mass at most
$$
          C_{K,p}(1+n)(p q^{\gamma-1})^n
$$
per cell, since the total is at least $\gamma n-K$ and $2q<1$.
The exponent $-\log_3(p q^{\gamma-1})$ is strictly bigger than
$d(\gamma)$ by strict maximization at $p=1/\gamma$. Exhaust in
$K$ and apply the dimension upper bound on the infinite set.


## 5. Higher moments with a limiting prefactor

For every real $p>2$ put
$$
       \Lambda_p=\frac{3^{p-1}}{2^p-1},\qquad
       H_p(n)=\int \rho_n^p\,d\lambda .
$$
Then
$$
 \boxed{\displaystyle
       \frac{H_p(n)}{\Lambda_p^n}\uparrow C_p,\quad
       1\le C_p<\infty,\qquad
       \frac{\rho_n^p}{H_p(n)}\,d\lambda
          \ \Longrightarrow\ \mu_{1-2^{-p}} .}                 \tag{5}
$$
On the right $\mu_\theta$ is the ternary law of independent gaps
$\theta(1-\theta)^{g-1}$. These conclusions are elementary.
[rStation 9, Theorem 9](https://rstation.ai/problems/collatz/papers/9)
already gives monotonicity in this normalization and an upper
bound $O_p(n^{p-1})$ for the ratio.

Indeed $\Lambda_p>1$ since $\Lambda_2=1$ and $\ln\Lambda_p$ is
strictly convex with positive derivative at two. For $\epsilon>0$
small enough that $2^{\epsilon p}<\Lambda_p$, the last bound
in (2) gives
$$
 H_p(n)\ll_{\epsilon,p}
   \sum_{i=0}^n 2^{\epsilon p(n-i)}
           \sum_{|w|=i}3^{-i} W_i(w)^p
   =\sum_{i=0}^n 2^{\epsilon p(n-i)}\Lambda_p^i
   \ll_p\Lambda_p^n.
$$
For each fixed prefix length $k\le n$,
$$
 \rho_n(x)^p
   \ge\sum_{\substack{|w|=k\\\text{legal at }x}}
       W_k(w)^p\rho_{n-k}(z_k)^p .                               \tag{6}
$$
The summand has integral $3^{-k}W_k(w)^pH_p(n-k)$ and is supported
on its depth-$k$ cylinder. For $k=1$ this proves monotonicity.
For any $k$, after division by $H_p(n)$ the sum has mass
$\Lambda_p^kH_p(n-k)/H_p(n)\to1$. The relative contributions are
exactly the prefix probabilities for $\mu_{1-2^{-p}}$. Consequently
the convergence holds on each fixed quotient, proving (5). In fact
the total variation distance on the quotient of depth $k=k(n)$
tends to zero whenever $n-k\to\infty$, since the mass ratio still
tends to one.

At $p=2$ the same argument works for $k=o(n)$ by the linear
asymptotic in [The critical window](ternary-transition.md).
At $p>2$ the shift in (2) is essential to the proof of the
finite prefactor. With $0<\epsilon<\log_2(3/2)$ it also gives
$\|\rho_n\|_\infty\ll(3/2)^n$. The endpoint with a fixed or moving
residue is examined in [Rational traces](ternary-rationals.md).

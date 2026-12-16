# An arithmetic restriction on translations of Collatz measures

16 December 2026 · Research manuscript

Let $T(2x)=x,\ T(2x+1)=3x+2$ and let $u_k$ count the odd inputs through $k$ shortcuts. For $T^k x=a,\ u_k(x)=d$ use the real coordinate $y=x3^d2^{-k}$. Write $M_a$ for the full visit measure in this coordinate as in [Integer clocks](integer-clocks.md), IC. Put
$$
    \Gamma=2^{\mathbb Z}3^{\mathbb Z},\qquad
    \lambda=4/3,\qquad \gamma=\log_2 3,\qquad
    s_0=1-\frac{3(\gamma-1)}{2+4(\gamma-1)}<3/5.
$$
For any $t\in\mathbb R$ choose $b_m(t)$ nearest to $t\lambda^m$, resolving ties upward, and put
$$
     c_m(t)=3b_{m+1}(t)-4b_m(t),\qquad
     \mathcal D(t)=\{m\ge0:c_m(t)\ne0\}.                          \tag{1}
$$
Indices are integers. For $0<s\le1$ and $N\ge1$ let
$$
 \mathcal C_s(E,N)=\inf\left\{\sum_I(|I|/N)^s:
 E\cap[N,2N)\subseteq\bigcup I,\quad \sqrt N\le |I|\le N\right\}
                                                                    \tag{2}
$$
using finite covers by real intervals. Write $\mathcal C_s(\varnothing,N)=0$ and define
$$
 \mathcal G=\{t:\ \mathcal C_s(\mathcal D(t),N)\longrightarrow0
                         \text{ for every }s_0<s\le1\}.
$$

**Theorem 1.** If $a,b$ are positive integers and $(y\mapsto wy+t)_*M_a$ and $M_b$ have a nonzero common part, with $w\ne0$, then
$$
                         w\in\Gamma,\qquad t\in\mathcal G.        \tag{3}
$$
The same restriction holds for arbitrary submeasures, including first entries. The set $\mathcal G$ is a Borel additive group of packing dimension zero, closed under multiplication by every element of $\mathbb Z[1/6]$.

In particular, for every fixed $K>0$, partition $[N,2N)$ into intervals of length $\sqrt N$, allowing a shorter final interval. Except for $o(\sqrt N)$ of these intervals, **every** integer $m$ in them satisfies
$$
     \boxed{\displaystyle
       \operatorname{dist}\big(t(4/3)^m,\ 6^{\lfloor K\sqrt N\rfloor}
                                            \mathbb Z\big)
                           \le 2^{-K\sqrt N}.}                    \tag{4}
$$
For each fixed $K$ the exceptional intervals together have vanishing content (2) at every $s>s_0$ up to one. Equivalently, at any such $s$ one may test vanishing content for the single set $\{m:\|t\lambda^m\|>2/15\}$, where $\|\cdot\|$ denotes distance to the nearest integer.

The slope restriction and the packing dimension bound for the set of actual overlaps are already in [Affine intersections](terminal-affine.md), TA. The new conclusion here places **all** their intercepts in a single arithmetically specified group, with simultaneous real and divisibility estimates. We do not know whether this group contains a nonzero real number. Section 4 relates this question to Fourier decay. No converse from (3) to overlap is asserted.

**Inputs.** We use TA (1), (25) and the finite-horizon form of the lower bound of [A one-dimensional covering test](shift-digits.md), ED, including the geometric and excursion estimates specified there. TA uses the mixed-modulus extension of IC. The arguments in these project manuscripts and here are paper proofs without external review or formal verification. We assume no convergence conjecture for positive integer trajectories.

## 1. The finite-horizon estimate

For $q\ge1$ and any integer $A$ put
$$
 g_q(A)=\mathbb E|u_q(X+A)-u_q(X)|,\qquad X\text{ uniform modulo }2^q .
$$
Finite words depend only on the residue. In particular $g_q(-A)=g_q(A)$ by translation. For dyadic $T$ let $E(A)=\{j\ge1:\|A\lambda^{-j}\|>1/8\}$. We claim for each $s_0<s<1$ that
$$
      \mathcal C_s(E(A),T)
          \ll_s \frac{g_q(A)}{\sqrt T}+T^{-s/2},
                    \qquad q\ge 6T .                             \tag{5}
$$

For $A=0$ this is immediate. Use ED §§2–4 with $|A|$ and $\alpha=1-s$. Here are the details of the truncation. Before the local construction, ED discards $0<2j-v_2(A)\le10\sqrt T$. This lies in one interval of length $O(\sqrt T)$, costing $O_s(T^{-s/2})$ in (2). The case of bounded $T$ is absorbed by this error. The remaining cost, multiplied by $\sqrt T$, is bounded by a constant times the expectation of the weight in ED (10). Every site of this weight has $|i-2j|\le\sqrt T+2$ for some $T\le j<2T$, by ED (8). Thus all contributing times satisfy $0\le i<q$ for large $T$.

At a tie of the two counts, the pointwise weight bound and [Shift capacity](shift-capacity.md), CA (20), cost $O_s(g_q(A))$ at this horizon. Indeed a nonzero weight requires the absolute correction difference to exceed $2^{-8}$. At positive count gap, ED §4 bounds the expected weight over one excursion, conditional immediately after departure, by $O_s(1)$. Restricting it to times before $q$ only decreases it. The expected number of departures through $q$ steps is exactly $g_q(A)$, since the absolute count gap has conditional mean increment one on a departure and zero otherwise. This proves (5) without extending the departure count to infinity.

## 2. From count gaps to real powers

First suppose $w=3^e$ with integer $e\ge0$ and set $z=3^{-e}t$. TA (25) gives a constant $\rho>0$ such that for
$$
 A_n=\lfloor z\lambda^n\rfloor,\qquad q_n=\lfloor2\rho n\rfloor
$$
one has $g_{q_n}(A_n)=o(\sqrt n)$ along **all** positive integers $n\to\infty$. In fact (25) bounds the expected number of mismatched parity letters by $o(n)$. This is also the second moment of the signed count gap, by the fair sign on each mismatched step. Cauchy–Schwarz suffices.

Set $E_*(z)=\{m\ge0:\|z\lambda^m\|>2/15\}$. For each large $N$ choose a dyadic $T$ with
$$
             cN\le T<2cN,\qquad 0<c<\min(\rho/12,1/16)
$$
fixed. Cover the integers in $[N,2N)$ by consecutive blocks of $T$ integers, extending the last if necessary. For a block starting at $a_0$ take $n=a_0+2T-1$. As $m$ runs through the block, $j=n-m$ runs through the integers in $[T,2T)$, and
$$
       |A_n\lambda^{-j}-z\lambda^m|\le\lambda^{-T}.
$$
For large $N$ this is less than $2/15-1/8$. Thus a member of $E_*(z)$ in this block maps to $E(A_n)$ at scale $T$. Also $n\asymp N$ and $q_n\ge6T$.

By (5), $\mathcal C_s(E(A_n),T)=o(1)$. Reflect the covering intervals, increasing any length below $\sqrt N$ to $\sqrt N$. The change in normalized cost is bounded by a constant depending on $c,s$, since $T\asymp N$. There are only $O_c(1)$ blocks. Consequently
$$
              \mathcal C_s(E_*(z),N)\longrightarrow0
                         \quad(s_0<s\le1).                       \tag{6}
$$
Here and below $s=1$ follows by monotonicity from any smaller allowed exponent.

## 3. Propagation, algebra and size

If a set of indices has vanishing content at a fixed $s$, the same holds after replacing it on $[N,2N)$ by its $C\sqrt N$-neighborhood, for every fixed $C$. Use covers also at $N/2$ and $2N$, enlarge each interval on both sides by $C\sqrt N$, then clip or split to lengths in $[\sqrt N,N]$. This changes the cost by a bounded factor, since each initial length is at least $\sqrt{N/2}$. It follows also that the number of occupied grid intervals of length $\sqrt N$ is $o(\sqrt N)$. Indeed a covering interval of length $h\ge\sqrt N$ meets $O(h/\sqrt N)$ of them, and $h/N\le(h/N)^s$. These arguments work for real or integer $N$ by bounded endpoint enlargement.

Write $b_m=b_m(z)$ and $\epsilon_m=z\lambda^m-b_m$. Then $|c_m|\le3$ and
$$
                  c_m=4\epsilon_m-3\epsilon_{m+1}.
$$
When both $m,m+1$ lie outside $E_*(z)$, $|c_m|\le14/15<1$ and hence $c_m=0$. This proves that (6) implies $z\in\mathcal G$.

Conversely suppose $c_i=0$ for $m-L\le i<m+L$, where $m\ge L$. Along this segment both the integers and the errors propagate with multiplier $4/3$. In particular
$$
       4^L\mid b_m,\qquad 3^L\mid b_m,\qquad
                        |\epsilon_m|\le\tfrac12(3/4)^L .           \tag{7}
$$
The two divisibilities use the left and right halves respectively. Thus if $z\in\mathcal G$, take $L=\lceil C_K\sqrt N\rceil$ with $C_K>K$ and $C_K\log_2(4/3)>K$. Outside the $L$-neighborhood of $\mathcal D(z)$, (7) proves (4) for $z$. Enlarge by another $2\sqrt N$ to discard whole grid intervals. Both enlargements preserve vanishing content and give the asserted $o(\sqrt N)$ interval count. This also proves (6) from membership in $\mathcal G$. In this reasoning the equivalence holds separately at each $s$.

The triangle inequality shows that (4) with vanishing exceptional content is stable under addition, by using $K+1$ first and taking the union of the exceptional sets. For multiplication by $r/6^j$ with $r\in\mathbb Z,\ j\ge0$, use the same margin $K+1$ to absorb the fixed denominator in the divisibility and the fixed multiplier in the real error. This proves the group and module assertions. In particular $t=3^e z\in\mathcal G$. The reductions of TA §1 at other permitted slopes change the intercept only by a fixed factor in $\pm\Gamma$, whose inverse acts in the same module. This proves (3) for all slopes.

For Borel measurability, use a countable sequence of $s$ decreasing to $s_0$ and integer $N$. For each $N$ the content depends on finitely many Borel functions of $t$. For size, the case $s=1$ implies
$$
              \#(\mathcal D(t)\cap[0,n))=o(n).
$$
Indeed each interval of length $h\ge1$ contains at most $2h$ integers, and summing over dyadic ranges preserves the estimate. On a fixed bounded interval of $t$ there are finitely many possibilities for $b_0$. Given $b_0$ and $c_0,\ldots,c_{n-1}$, the recursion (1) determines $b_n$, placing $t$ in an interval of length $\lambda^{-n}$. If at most $\delta n$ of these coefficients are nonzero, with $0<\delta<1/2$, there are at most
$$
           O(1)\,2^{(H_2(\delta)+\delta\log_2 6)n}
$$
such intervals, where $H_2$ is binary entropy. For a fixed starting threshold from which the count bound holds at every $n$, this bounds upper box dimension by $(H_2(\delta)+\delta\log_2 6)/\log_2\lambda$. Take countable unions over the threshold and bounded intervals and then let $\delta$ tend to zero. Countable stability of packing dimension proves the remaining assertion of Theorem 1. $\square$

## 4. Two arithmetic formulations

### 4.1. A simultaneous real and 3-adic sum

There is a description of $\mathcal G$ using just one sparse power series. Take bounded integer coefficients $d_m$ with $\mathcal C_s(\{m:d_m\ne0\},N)\to0$ for every $s_0<s\le1$. Put $r=3/4$. Then $t\in\mathcal G$ if and only if for some such coefficients and some integer $b$ one has
$$
   \sum_{m\ge0}d_m r^m=
       \begin{cases}
             4(t-b)& \text{in }\mathbb R,\\
             -4b& \text{in }\mathbb Q_3.
       \end{cases}                                                \tag{8}
$$
For necessity use $d_m=c_m(t)$ and $b=b_0(t)$. The partial sum through $n-1$ equals $4(r^n b_n(t)-b)$, and $r^n b_n(t)$ tends to zero 3-adically.

Conversely set $B_n=r^{-n}(b+\frac14\sum_{m<n}d_m r^m)$. This rational number has denominator dividing $3^n$. The 3-adic identity gives $B_n=-\frac14\sum_{m\ge n}d_m r^{m-n}$ in $\mathbb Q_3$, which is 3-adically integral. Thus $B_n\in\mathbb Z$. The real identity gives $|t\lambda^n-B_n|\le\sup_m|d_m|$. If $d_n,\ldots,d_{n+L-1}=0$, this error is at most $r^L\sup_m|d_m|$. Take a fixed $L$ large enough to put it below $2/15$. Vanishing content for $E_*(t)$ follows by a fixed enlargement, proving the converse.

A polynomial in (8) gives $t=0$, since finite rational sums agree in both completions. More generally if $t\ne0$, every zero run $c_m=\cdots=c_{m+L-1}=0$ at large $m$ has
$$
                 L\le m\log_3\lambda+O_t(1).                    \tag{9}
$$
Indeed $3^L$ divides $b_m$, which has size asymptotic to $|t|\lambda^m$. This elementary limit on individual runs does not exclude the sparsity in (2).

### 4.2. A Fourier consequence

Let $\eta_p$ be the law of $\sum_{j\ge0}r^j X_j$ for independent Bernoulli variables with $\Pr(X_j=1)=p$, where $0<p<1$ and $p\ne1/2$. Use $\widehat\eta_p(x)=\int e^{2\pi ixy}\eta_p(dy)$. For any $t\in\mathcal G$,
$$
           -\log|\widehat\eta_p(t\lambda^n)|=o(n).               \tag{10}
$$
In fact for each $C>0$ the stronger bound
$$
  \sup_{\substack{a\in\mathbb Z,\ |a|\le e^{C\sqrt n}\\
                  0\le j\le C\sqrt n,\ j\ \mathrm{integer}}}
            -\log|\widehat\eta_p(6^{-j}a\,t\lambda^n)|=o(n)       \tag{11}
$$
holds. The index $j$ here is a denominator exponent.

To prove it use
$$
       -\log|\widehat\eta_p(x)|
       =-\tfrac12\sum_{k\ge0}
               \log(1-4p(1-p)\sin^2(\pi r^k x))
       \asymp_p\sum_{k\ge0}\|r^k x\|^2 .
$$
The comparison uses $4p(1-p)<1$. Take $x=6^{-j}a\,t\lambda^n$. For $k>n$ the sum is $O_{C,t}(1+\sqrt n)$ by bounding the first $O_{C,t}(1+\sqrt n)$ terms trivially and then using a geometric tail. For $0\le k\le n$ put $m=n-k$. The indices $m<\epsilon n$ contribute at most $(\epsilon n+1)/4$. Cover $\epsilon n\le m\le n$ by finitely many dyadic ranges $[N,2N)$ with $N\ge\epsilon n/2$. In (4) choose $K$ so that
$$
    K\sqrt{\epsilon/2}> C+1,\qquad
    K\log(2)\sqrt{\epsilon/2}>C+1.
$$
Outside $o(n)$ indices this bounds $\|6^{-j}a\,t\lambda^m\|$ by $e^{-\sqrt n}$ uniformly in all the multipliers. Divide by $n$, take a limsup and let $\epsilon\downarrow0$ to prove (11).

In particular a power upper bound for the Fourier transform of even **one** such biased convolution, at all sufficiently large frequencies, would imply $\mathcal G=\{0\}$. Equation (11) gives a weaker sufficient target for this implication. It would suffice that for every nonzero $t$ some fixed $C$ permits a bound $e^{-c_t n}$ at one of its displayed frequencies for infinitely many $n$. We do not use a power-decay estimate as a known result. The restriction on $p$ in this argument is important, since for $p=1/2$ a single factor near a zero may make the logarithmic loss large.

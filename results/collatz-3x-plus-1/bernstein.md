# Real limits and binary residues of Bernstein's series

12 December 2026 · [Lean audit](Audit.lean) · [Positive orbit bounds](meetings.md) · [Original problem](README.md)

**The Collatz conjecture remains open in this work.** We can determine exactly when two evaluations of the same series agree on a rational value. For aperiodic words we can also prescribe one real limit and any finite number of initial binary digits, subject to a sharp inequality. For a positive integer the remaining obstruction is a different pair of limits.

## Definitions

Let $w_0,w_1,\ldots$ be a binary word. Write $a_t=\sum_{i<t} w_i$ and put $C_0=0$ and $C_{t+1}=3^{w_t}C_t+w_t2^t$. The rational partial sums and the real branch compositions are

$$
P_t(w)=-\frac{C_t}{3^{a_t}}
      =-\sum_{i<t}\frac{w_i 2^i}{3^{a_{i+1}}},\qquad
U_t(w,x)=\frac{3^{a_t}x+C_t}{2^t}.
$$

Thus $U_0=x$ and $U_{t+1}=(3^{w_t}U_t+w_t)/2$. The word chooses the branch. Write $\Phi_{\mathbb R}(w)=x$ if $P_t(w)\to x$ in the reals. The value of the tail starting at $t$ is then $U_t(w,x)$. An aperiodic word here is one with no equal tails, so even eventual periodicity is excluded.

For each $m$ there is exactly one $0\le r_m<2^m$ for which

$$
2^m\mid 3^{a_t}r_m+C_t\qquad(t\ge m).
$$

The $r_m$ are compatible under reduction. This is the inverse-limit definition of $\Phi_2(w)$, valid for **every** word. Lean uses the congruences directly. In particular, $r_m\equiv n\bmod 2^m$ holds exactly when $w$ starts with the first $m$ parities of the shortcut orbit of $n$. Denote the full itinerary by $w(n)$.

[Partial sums, residues and itineraries](../../ConjectureLab/CollatzBernstein.lean) · [Finite-prefix equivalence](../../ConjectureLab/CollatzCylinders.lean)

## Two explicit examples

These address two intermediate assertions in López and Stoll, [*The 3x+1 Periodicity Conjecture in R*, arXiv:2101.12747v1](https://arxiv.org/abs/2101.12747v1). We use the series in (1) and the real dynamics in Scheme 2. The distinction between the two completions in the proof of Theorem 1 was also discussed in [*Automatic, primitive, and nonprimitive parity in rational Collatz dynamics*, §2](https://rstation.ai/problems/collatz/papers/16).

For $d=3$ or $5$, define the word $v(d)$ starting at $s_0=d/2$ by the rule

$$
(w_i,s_{i+1})=
\begin{cases}
(1,(3s_i-1)/2)& s_i<2,\\
(0,s_i/2)&s_i\ge 2.
\end{cases}
$$

Each $s_i=b_i/2^{i+1}$ has odd numerator and $1<s_i\le5/2$. In particular $s_i$ never equals 2. A zero is followed by at least two ones, so $a_t\ge2\lfloor t/3\rfloor$. The affine identity gives $3^{a_t}d=b_t+2C_t$ and

$$
0<P_t(v(d))+d/2=\frac{b_t}{2\cdot3^{a_t}}
\le 10(8/9)^{\lfloor t/3\rfloor}.
$$

The real limit is $-d/2$. Its successive tail values $-s_i$ are distinct by their reduced denominators, proving aperiodicity.

* **Even denominator.** The value of $v(3)$ is $-3/2$. This contradicts the inference immediately after (16) on [page 8](https://arxiv.org/pdf/2101.12747v1#page=8). The rational partial sums still stabilize modulo every power of two. No residue of $-3/2$ exists even modulo two.
* **Repeated states.** The word $0v(5)$ has value $-5$ and binary residue 0 modulo two. Prepending two copies of $110$ preserves that real value. The word $1101100v(5)$ is aperiodic and follows the real path

$$
-5\to-7\to-10\to-5\to-7\to-10\to-5\to-5/2.
$$

The equal states at times 3 and 6 contradict the pairwise-distinct assertion of Lemma 24 on [page 28](https://arxiv.org/pdf/2101.12747v1#page=28). The binary residue of the longer word is 59 modulo 128, whereas $-5$ gives 123. Two words with the same real value even give different binary residues modulo two.

The branch at time 6 is prescribed to be zero, although $-5$ is odd. Neither example supplies a positive integer orbit. They do not refute the statement of Theorem 1 of the preprint. That theorem would require a further argument concerning rationality in the 2-adic completion alone.

[Exact construction and error bound](../../ConjectureLab/CollatzDyadic.lean)

## What remains true about the two limits?

**Eventual injectivity.** For every aperiodic word and every real initial $x$, the states $U_i(w,x)$ are pairwise distinct after a finite initial segment. This does not require convergence.

A collision at $i<j$ forces $x$ to have odd denominator. The coefficient after clearing denominators is $3^{a_j}-2^{j-i}3^{a_i}$, an odd integer. Applying this argument to each earlier tail gives the same conclusion for every state through time $i$. If collisions occurred arbitrarily late, all states would have odd denominator. At any state, at most one branch can have such a successor since the two possible outputs satisfy $2(y_1-3y_0)=1$. Any two equal states would therefore have identical infinite decision tails, contradicting aperiodicity.

**Rational agreement.** Suppose $\Phi_{\mathbb R}(w)=x$ exists. The following three conditions are equivalent.

1. The word $w$ is eventually periodic.
2. Every $U_t(w,x)$ is rational with odd denominator.
3. There are integers $a\ge0$ and odd $d>0$ with $x=-a/d$ and $3^{a_t}a\equiv dC_t\bmod 2^t$ for every $t$. Equivalently, the two evaluations agree on a single rational number.

To see that 1 implies 2, use a pair of equal tails arbitrarily far out and apply the collision calculation. For 2 implies 3, write $x=-a/d$ and clear the odd denominator of each state $U_t$. The factor $2^t$ must divide $3^{a_t}a-dC_t$.

For 3 implies 1, assume an aperiodic word. All the numbers $Y_t=-dU_t(w,x)$ are nonnegative integers because $P_t\ge x$. They are distinct on a sufficiently late tail. They obey

$$
3^{a_{i+k}-a_i}Y_i=2^kY_{i+k}+dC_k(\operatorname{drop}_i w).
$$

By the argument below, $\sum 1/(Y_i+1)$ converges on this tail. Put $\Delta_i=P_i-x=2^iY_i/(d3^{a_i})$. Once $Y_i\ge1$,

$$
0\le \Delta_i-\Delta_{i+1}
\le \frac{d\Delta_i}{Y_i+1}.
$$

Choose $N$ late enough that $d\sum_{i\ge N}1/(Y_i+1)<1/2$. Monotonicity bounds the remaining total drop by $\Delta_N/2$, contradicting $\Delta_i\to0$ since $\Delta_N>0$. The Lean proof uses finite sums with a uniform tail bound.

For the reciprocal estimate, consider any finite selection of distinct numerators below $2^k B$. A fixed length-$k$ decision block forces the numerator into one residue class modulo $2^k$, hence occurs at most $B$ times. The sum of $2^{\#\mathrm{ones}}$ over the selected blocks is at most $B3^k$. For the blocks with at most $h$ ones, the states $k$ steps later are distinct integers below $3^h B$. Together these bounds give at most $(3^h+3^k2^{-h})B$ visits. Taking $k=5r$, $h=3r$, $B=32$ and summing on the shells $[32^r,32^{r+1})$ gives a geometric bound with ratio $243/256$.

[Eventual injectivity](../../ConjectureLab/CollatzRealTails.lean) · [Counting and the remainder](../../ConjectureLab/CollatzNegativeTrace.lean) · [Agreement theorem](../../ConjectureLab/CollatzCommonLimit.lean)

## What does one finite residue decide?

On aperiodic words the range of $\Phi_{\mathbb R}$ is exactly $(-\infty,-1)$. To see the upper bound, every tail value is nonpositive. If a tail started at a value at least $-1$, subsequent states would be nondecreasing. A zero and two later ones would force a positive state.

For the converse begin at $x<-1$ and use ones until the state is below $-2$. This works because a one multiplies $U_t+1$ by $3/2$. Both branches now have successors below $-1$, and at least one successor is outside the rationals with odd denominator. Choose such a branch. For the remaining magnitude $s>1$, use a one at $s\le2$ and a zero above 2. This keeps the magnitude between 1 and $\max(s,5/2)$. For a trapped orbit, $P_t$ decreases to a limit $z\ge x$. A strict gap $z>x$ would bound $2^t/3^{a_t}$ away from zero by the remainder identity. Every later one would decrease $P_t$ by a fixed positive amount. An all-zero tail would leave the trapping interval. Hence $z=x$. The chosen successor rules out eventual periodicity by the agreement theorem.

A prescribed prefix of length $k$ can therefore be extended to the real value $x$ by an aperiodic word exactly when $U_k(w,x)<-1$. Write $T$ for the shortcut map and $a_k(n)$ for the odd count at start $n$. Substituting the itinerary gives the sharp criterion

$$
\begin{aligned}
&\exists\ \text{aperiodic }w:\quad
  \Phi_{\mathbb R}(w)=x,\quad \Phi_2(w)\equiv n\pmod {2^k}\\
&\hspace{25mm}\Longleftrightarrow\quad
  x<n-F_k(n),\qquad
  F_k(n)=\frac{2^k(T^k(n)+1)}{3^{a_k(n)}}.
\end{aligned}
$$

All classes modulo $2^k$ are attainable by aperiodic words at one and the same real value $x$ exactly when $x<-2^k$, with a separate word for each class. The zero class gives the sharp boundary. At equality, $k$ zeros followed by an infinite string of ones realize the zero class and the value $-2^k$, but this word is eventually periodic. Also, **every finite prefix** of $v(3)$ can be kept while changing its real limit to $-5$. Keeping every digit at once forces the real limit to stay $-3/2$.

[Construction](../../ConjectureLab/CollatzRealCoding.lean) · [Sharp finite and infinite criteria](../../ConjectureLab/CollatzCylinders.lean)

## What would solve the escape problem?

For a single fixed $n>0$, agreement at all binary precisions forces $w=w(n)$. The exact identity

$$
n-P_t(w(n))=\frac{2^tT^t(n)}{3^{a_t(n)}}
$$

places $F_t(n)$ between $n-P_t$ and $2(n-P_t)$. By the [positive orbit bounds](meetings.md#a-criterion-for-escape), $P_t(w(n))$ has a finite real limit exactly when the orbit escapes to infinity.

Consequently, intersecting the open rays of the finite criterion over **all** $k$ gives the empty set if the orbit eventually cycles. For a hypothetical escaping orbit it gives the closed ray $(-\infty,z]$ where $z=\Phi_{\mathbb R}(w(n))$. Only $z$ would be attained by one word at all precisions. The words realizing smaller real targets would have to vary with $k$.

An elementary integer-only form of the remaining escape problem is

$$
\forall w,\ n>0,\qquad
\left(\forall t,\ 2^t\mid3^{a_t}n+C_t\right)
\ \Longrightarrow\
\left(\forall M\in\mathbb N,\ \exists t,\ C_t>M3^{a_t}\right).
$$

Lean proves equivalence with absence of escape. A convergent real value is negative in the escaping case, while the 2-adic value would be the positive integer $n$. The agreement theorem does not rule out **different** values. Even a proof of absence of escape would leave the exclusion of additional positive cycles.

## Reproduction

From the repository root with the pinned toolchain run

~~~sh
lake build
lake env lean --trust=0 -DwarningAsError=true results/collatz-3x-plus-1/Audit.lean
lake env leanchecker --fresh ConjectureLab
~~~

The audit checks the two examples and prints the axiom dependencies of the general theorems. No external verification range is an input. No priority claim is intended.

# The largest ternary Syracuse cylinder at every depth

[Rational traces](ternary-rationals.md) ·
[Exact finite check](verify_ternary_maximum_refined.py)

Let $0<q\le1/2$ and let $\mu^{(q)}$ be the ternary law of
$\sum_{i\ge1}3^{i-1}2^{-S_i}$ with independent gaps of probabilities
$(1-q)q^{g-1}$, $g\ge1$, and partial sums $S_i$. Put
$$
 Q_n^{(q)}(x)=(1-q)^{-n}\mu^{(q)}(x+3^n\mathbb Z_3),
 \qquad Q_n=Q_n^{(1/2)},\quad Q_0^{(q)}=1 .
$$

**Theorem.** At every depth $n\ge1$ the unique maximizing
residue is $-1\bmod3^n$. More precisely,
$$
 \begin{aligned}
  L=\lim_{n\to\infty}Q_n(-1)&<917/625=1.4672,\\
  Q_n^{(q)}(x)&\le 0.9672\,Q_n^{(q)}(-1)
                    \qquad(x\not\equiv-1\bmod3^n).
 \end{aligned}
$$
This is an elementary argument with one finite integer check.
[Pratiher, Remark 5.5](https://arxiv.org/abs/1608.03600v8)
reports the maximizing residue through depth 12 and
[gaylord, rStation 336, §5.4](https://rstation.ai/problems/collatz/papers/336)
through depth 18. [rStation 354, Theorems 1–2](https://rstation.ai/problems/collatz/papers/354)
gives $1.450928<L<1.494950$ and monotonicity in $q$.
The previous upper bound alone suffices for uniqueness by §1.
Sections 2–3 give an independent upper bound. These prior works
are online manuscripts.

## 1. Separating the maximum

A word of length $n$ contributes $q^{S_n-n}$ to its own residue.
Thus $Q_n^{(q)}\le Q_n$ and $Q_n^{(q)}(-1)$ is nondecreasing in
$n$ by prepending a one. Write $K_n^{(q)}=\max_x Q_n^{(q)}(x)$.
At positive depths a multiple of three has zero mass. On
$x\equiv1\bmod3$ the first gap must be even. Reducing it by
one gives a bijection to all words for $2x$, whence
$$
       Q_n^{(q)}(x)=q Q_n^{(q)}(2x)\le q K_n^{(q)}.             \tag{1}
$$
If $h=v_3(x+1)$ satisfies $1\le h<n$, all length-$h$ prefixes
are accepted exactly as at $-1$. The all-one prefix has weight
one and leaves the argument $-1+(2/3)^h(x+1)$, which differs
from $-1$ modulo 3. By (1) and the mass of the other prefixes,
$$
     Q_n^{(q)}(x)\le
       (q+Q_h^{(q)}(-1)-1)K_{n-h}^{(q)}.                        \tag{2}
$$
Consequently if $Q_i(-1)<3/2$ through depth $n$, induction gives
$K_i^{(q)}=Q_i^{(q)}(-1)$ at all those depths, with strict
inequality elsewhere. The stronger ceiling $917/625$ then
gives the stated uniform separation by (1)–(2).

## 2. An elementary tail independent of the finite check

The difference $Q_n(-1)-Q_{n-1}(-1)$ counts precisely the
words whose first letter differs from one. For each such word
let $m_0=1$ and $3m_i=2^{g_i}m_{i-1}+1$.
Legality gives positive integers $m_i$, and $-m_i$ are the
successive odd backward states for the shortcut map. None can
equal $-1$ as a signed state: the first departure is nontrivial
and a forward orbit from $-1$ stays there. The $m_i$ are distinct
since a repetition would put the terminal fixed point and that
repeated state on a common cycle.

With $W_i=3^i2^{-S_i}$ and $B_i=\tfrac13\sum_{j=1}^i W_j$,
$$
      1+B_n=W_n m_n
        =\prod_{i=1}^n\frac{3m_i}{3m_i-1}\le n+1 .
$$
Order the distinct positive integers increasingly and bound the
$i$th factor by $1+1/i$. Thus $B_n\le n$ and $W_n\le n+1$.
At each fixed $S_n=s$ the distinct numerators $2^s B_n$ are
in one class modulo $3^n$. For injectivity, subtract $3^{n-1}$
and read the binary valuation to recover the last letter when
$n>1$, divide by its power of two and continue. The total fixes
the first letter. Hence the weight in units of $W_n$ at one
total is bounded by $n+W_n\le 2(n+1)$. Use at most $8n$ totals
through $8n$. Beyond that cutoff even the unrestricted weight
is at most $6^n(3/4)^{8n}<1$ by the geometric moment at $4/3$.
Since $2^{n-s}=(2/3)^n W_n$, this proves
$$
 0\le Q_n(-1)-Q_{n-1}(-1)
        \le (16n(n+1)+1)(2/3)^n .                               \tag{3}
$$

## 3. Finite rational upper bounds

The attached [verifier](verify_ternary_maximum_refined.py) uses
integer ceilings and rational comparisons. Its recursion is
$$
 Q_k(-m)=\sum_{\substack{g\ge1\\3\mid 2^g m+1}}
         2^{1-g}Q_{k-1}(-(2^g m+1)/3).
$$
We detail the induction to avoid a circular use of a uniform
bound. Suppose $Q_i(-1)<3/2$ for all $i<k$. Section 1 gives
$K_i^{(1/2)}<3/2$ for those levels, including depth zero.
At $j=k-1$ and every $1\le i\le j$, splitting a prefix gives
$$
               Q_j(-a)\le (3/2)Q_i(-a).
$$
This holds separately for every $i$, so their minimum is
valid. No monotonicity in depth at $-a$ is needed.

The verifier first computes upper tables at depths $i\le7$ on
all $a\bmod3^i$, rounded up in units of $2^{-60}$. Terms with
$g\ge50$ use the unconditional bound $2^7$ for the remaining
density in this normalization. Their geometric weight is
$(4/3)2^{1-g_0}$ starting at the first admissible $g_0\ge50$.
The main recursion keeps $1\le m\le10000$, rounding upward
in units of $2^{-61}$. For a child $a>10000$ it takes the
table at $j$ when $j\le7$ and $3/2$ times the minimum over
$1\le i\le7$ otherwise. The geometric remainder in this
recursion uses the induction bound $3/2$. Thus the upper
estimates at all retained states are justified by induction
on $k$. At each successive depth through 50 the computed upper
value at $m=1$ is below $3/2$, as verified by the maximum over
these depths. This closes the induction.

The maximum upper value is attained at depth 50. The check gives
$$
 Q_{50}(-1)\le\frac{3382593571656444815}{2305843009213693952},
 \qquad
 \sum_{n\ge51}(16n(n+1)+1)(2/3)^n
       =\frac{103332841650202345472}{717897987691852588770249}.
$$
The second formula is the differentiated geometric series.
Their sum is strictly less than $917/625$. Apply (3) and then
§1 at arbitrary depths. This proves the theorem.

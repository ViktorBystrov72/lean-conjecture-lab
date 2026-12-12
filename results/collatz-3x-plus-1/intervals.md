# Counting labelled Collatz images of a translated interval

12 December 2026 · [Parity weights](../../ConjectureLab/CollatzIntervalWeights.lean) · [Recursion and bounds](../../ConjectureLab/CollatzIntervals.lean) · [Audit](Audit.lean)

Let $T(2x)=x$ and $T(2x+1)=3x+2$. Label a start $x$ by the pair $(T^H x,a_H(x))$, where $a_H(x)$ counts the odd inputs before time $H$. All starts use the same $H$.

Consider any $D\ge1$ consecutive nonnegative integers and write $k=1+\lfloor\log_2 D\rfloor$. If

$$
H\ge\min\left(\left\lceil k(k+3)/6\right\rceil,11400k\right),
$$

there are at most $12D^{19/20}$ distinct labels. In particular, for any subset $S$ of the nonnegative integers on which $T$ is injective and maps $S$ into itself, every such interval contains at most $12D^{19/20}$ points of $S$. The set of all periodic points is one example.

For width $2^k$ use that $k$ itself in the time condition. The sharper label bound is $6L^k$, with $L=772749/400000=1.9318725$. The numerical estimates are asymptotic in effect. For example $12D^{19/20}<D$ only when $D>12^{20}$. No decrease in the size of a particular orbit follows from a bound on the number of labels.

## Weighting the large odd counts

Put $w=41/24$. On a block of $2^k$ consecutive integers,

$$
\sum_x w^{a_k(x)}=(1+w)^k .
$$

For a block starting at zero the two extensions of each input by one bit agree for the first $k$ parity decisions and have opposite parities at the next step. This gives the identity by induction. Translation permutes the input residues modulo $2^k$. A partial block only decreases the sum.

For $k=b+4$ put

$$
j=\lfloor94b/149\rfloor,\qquad A=\lceil485j/306\rceil .
$$

The inequalities

$$
3^{306}\le2^{485},\qquad
(1+w)^{149}\le L^{149}w^{94},\qquad L^{20}\le2^{19}
$$

are exact rational comparisons. In particular $3^j\le2^A$. There are at most

$$
\frac{(1+w)^{b+4}}{w^{j+1}}\le (1+w)^4 L^b
$$

starts with more than $j$ odd inputs in the first $k$ steps.

## Recursing on the remaining starts

Select one representative of every final label. At a fixed early odd count $a\le j$, distinct representatives have distinct images after $k$ steps. A common image would give both a common final state and a common final count. The remaining labels at time $H-k$ are also distinct on these images, since the early count is fixed.

The [quotient identity](../../ConjectureLab/CollatzArrival.lean) gives

$$
\left\lfloor T^k x/3^a\right\rfloor=\left\lfloor x/2^k\right\rfloor .
$$

The right side takes at most two consecutive values. Thus at fixed $a$ the images lie in an interval of length $2\cdot3^a$. At $a=j$ this is at most $2^{A+1}$. Reducing $a$ by one saves at least one bit in the bound on the width.

Both time budgets permit this recursion. We have $A\le b$ and
$11400(A+1)+(b+4)\le11400(b+4)$ by the definitions of $A,j$. For the quadratic budget use
$(b+4)(b+7)-6(b+4)=(b+1)(b+4)$. Thus after $k$ steps every smaller interval has sufficient time left for the same estimate. The base cases $k<4$ use the full input count.

Induct on $k$ with the bound $6L^k$. Summing the costs at all early counts at most $j$ gives at most $13 L^{A+1}$, since $6L+13\le13L$. Adding the large-count contribution now gives

$$
13 L^{A+1}+(1+w)^4L^b
\le \big(13L+(1+w)^4\big)L^b
\le 6 L^{b+4}.
$$

For a general width $D$ enlarge to $2^k$. Since $2^{k-1}\le D$, the twentieth power of $6L^k$ is at most $12^{20}D^{19}$. This is the form used in the Lean theorem `Intervals.power`.

## Context

[Paper 28](https://rstation.ai/problems/collatz/papers/28) develops labelled compression, cites the earlier interval results of Garcia and Tal and Leen, and gives stronger asymptotic exponents at a quadratic clock. The bound here keeps explicit small constants, includes a linear time option and uses an elementary weight recursion in Lean. The exponent $19/20$ is slightly above the critical binary entropy $H_2(\log_3 2)$. We use this estimate in the [joint bound for common divisors of cycle counts](phases.md).

[Reproduction commands](choices.md#reproduction)

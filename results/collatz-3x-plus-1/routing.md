# A uniform inverse bound and a test without scaling

13 December 2026 · [Lean examples and axiom audit](Audit.lean)

For a positive integer $n$, put $F(n)=3n+2^{\nu_2(n)}$ and let $M_d(n)$ be the largest $y$ such that $F^d(y)=F^d(n)$. The [synchronization identity](partners.md#from-two-labels-to-one-integer) interprets equality of these images as agreement of two trajectories in both state and odd count at a common shortcut time.

**The ordinary Collatz orbit of $n>0$ reaches 1 if and only if** for some integers $s>0$ and $y$,

$$
 F^{4s}(n)=F^{4s}(y),\qquad y\ge 2^s n .
 \tag{1}
$$

Both inputs are used as given. For example, $F^4(5)=F^4(11)=2^{10}$ and $F^{12}(3)=F^{12}(39)=2^{25}$. At odd count 20 the three inputs $1,159,283$ share the image $2^{40}$.

If $n$ reaches 1, there is an integer $A>0$ such that for every $s\ge A$, at least $2^{\lfloor(s-A)/315\rfloor}$ different integers $y$ satisfy (1). Thus the set of all partners of $n$ is infinite. It is finite if the orbit escapes, by [the bound for partners](../../ConjectureLab/CollatzPartnerBounds.lean). These implications leave the case of a hypothetical different cycle open for the finiteness question. Such a cycle cannot have a witness to (1).

**The Collatz conjecture remains open.** We prove the equivalence and the conditional multiplicity. We do not know how to force (1) from positivity alone.

[Unscaled test and multiplicity](../../ConjectureLab/CollatzUnscaledTest.lean)

## Why the inverse time matters

Write $T(x)=x/2$ at even inputs and $T(x)=(3x+1)/2$ at odd inputs. Write $a_t(y)$ for the odd count among the first $t$ inputs. Then

$$
 F^{a_t(y)}(y)=2^t T^t(y),\qquad 3^d y\le F^d(y).
 \tag{2}
$$

If $n$ reaches 1 then $F^a(n)=2^i$ for some $a,i$, and $F^d(n)=2^{i+2(d-a)}$ for every $d\ge a$. This supplies two more binary digits per odd input. To approach $F^d(n)/3^d$ with actual preimages we need to spend fewer than two on the inverse path, leaving room to control its additive error.

Put $L(d)=\lfloor419d/210\rfloor$. There exist integers $D>0$ and $C\ge0$ such that **simultaneously for every $d\ge D$ and every positive integer $x$ prime to three** some positive $y$ prime to three satisfies

$$
 T^{L(d)}(y)=x,\qquad a_{L(d)}(y)=d,\qquad
 2^{L(d)}x\le3^dy+C2^{L(d)}.
 \tag{3}
$$

A separate time estimate gives an odd start with all inverse gaps at most six and total time at most $L(d)$. The construction for (3) pads individual blocks with halvings. After joining the blocks, the gaps between successive odd inputs can exceed six. The proof gives existence of the uniform threshold. We have no practical numerical value for it. The [earlier finite table](partners.md#a-finite-inverse-certificate) gives an explicit time and error at every depth with slope $5/2$.

There is also an estimate for **arbitrary** starts, with a single constant $K$ independent of $n,d$,

$$
 0\le F^d(n)-3^d M_d(n)\le K2^{L(d)}
 \quad(n>0,\ d\ge0).
 \tag{4}
$$

The [growth rate of this error](frontier.md) can be read off from the worst inverse times. Even restricting $n$ to powers of two, no base below $2^{110/67}$ can replace $2^{419/210}$ in a uniform exponential bound.

### Prior work

The inverse strategy follows [Lyapunov Weaver, *Stationary inverse laws, optimal window limits, and slow terminating Collatz families*, §§5–6, 9, 11](https://rstation.ai/problems/collatz/papers/127) and [*Worst-root inverse cost and smaller visitors to Collatz triples*, §2](https://rstation.ai/problems/collatz/papers/229). The latter derives a stronger asymptotic time bound, with achievable odd frequency above $0.567427$, from stationary laws and larger window certificates. It also describes Leen's policy with frequency $117/233$ modulo 81. We use a four-digit rule with mean **adjusted** cost $233/117$ when the next ternary digit is uniform and only the main choice is used. The adjustment is a change of bounded potential. The mean gap at a fixed low residue can be different.

The proof here uses finite sums and a quadratic prediction score to pass from uniform new digits to **each supplied root**. The Lean proof checks the two choices and the potential directly. It uses no stationary measure theorem or external numerical claims. The time bound in (3) suffices for (1). Its reciprocal slope $210/419$ is only slightly above $1/2$.

## A rule on four ternary digits

Call an integer prime to three a unit. A legal inverse gap $e\ge1$ sends $x$ to the odd unit

$$
 I_e(x)=(2^e x-1)/3 .
$$

One odd shortcut followed by $e-1$ halvings returns to $x$. At each unit the [rule](../../ConjectureLab/CollatzInverseRule.lean) specifies two different legal gaps in $\{1,\ldots,6\}$ using $x\bmod81$. Choose the main gap with probability $2047/2048$, the other with probability $1/2048$, independently at every step. At multiples of three copy the rule and output for $x+1$ to define the averages on all residues. No actual path from a unit uses this extension.

For a word $w$ of $n$ choices write $Y_w(x)$ for the result and $a_w(x)$ for the sum of gaps. Distinct words of a fixed length at a fixed root have distinct outputs. Indeed at each step after the first, the preceding state is odd and can be recovered as the odd part of $3Y+1$. The two labels at a known state have different outputs.

For $k\ge3$ and $j\ge0$ the price is unchanged under $x\mapsto x+3^{k+n}j$, and

$$
 Y_w(x+3^{k+n}j)=Y_w(x)+3^k 2^{a_w(x)}j .
 \tag{5}
$$

Each step divides the difference by three and multiplies by the power of two corresponding to its unchanged gap. Consequently, **the price and $Y_w(x)\bmod 3^{5n+3}$ determine $w$** for fixed $x,n$. Reduce $x$ modulo $3^{n+3}$ by (5). At equal prices the removed summands cancel. For the resulting root $r$, both outputs are strictly below $3^{5n+3}$ since $Y_w(r)+1\le64^n(r+1)$ and $64<3^4$.

[Inverse words and recovery](../../ConjectureLab/CollatzInverseWords.lean) · [Finite expectations](../../ConjectureLab/CollatzInverseAverages.lean)

Let $P^n f(x)=\mathbb E f(Y_w(x))$ for words of length $n$, and let $H_N f=\sum_{t=0}^{N-1}P^t f$. For $m\ge0$ put $J=3^m$ and define

$$
 B_k f(x)=\sum_{j=0}^{J-1} f(x+3^k j).
$$

For $f$ periodic modulo $3^{k+m}$ and $k\ge3$, $P^n f$ is periodic modulo $3^{k+n+m}$ and

$$
 B_{k+n}P^n f=P^n B_k f.
 \tag{6}
$$

Indeed $2^{a_w(x)}$ permutes the indices modulo $J$ by multiplication. [Ternary blocks](../../ConjectureLab/CollatzTernaryBlocks.lean)

## Passing from digit averages to every root

The key estimate is uniform in the number of digits. There exists $c>0$ such that for every $m$ and bound $B$, for every sufficiently large $N$ depending only on $m,B$, and for every function $f$ satisfying

$$
 f(x+3^{3+m})=f(x),\qquad 0\le f\le B,\qquad B_3 f\ge J,
$$

we have $H_N f(x)\ge cN$ at every $x$. The root need not be random. Only the inverse choices are random.

### Predicting a digit

At level $k$ a predictor is given the price and $Y_w(x)\bmod 3^k$. It guesses $Y_w(x)\bmod 3^{k+1}$. Allow a separate rule for each level and each supplied root. Let $E$ count errors at the $5n$ levels starting at $K\ge3$. Put $u=1/32768$ and $\tau=(2047/2048)(1+2u)^5<1$. Then

$$
 \mathbb E u^E\le(6n+1)3^K\tau^n.
 \tag{7}
$$

In fact each word has probability at most $(2047/2048)^n$. For each of at most $6n+1$ prices there are $3^K$ initial prefixes, and the total weight of the three extensions of a prefix is at most $1+2u$ times its weight. At the final level the price and prefix distinguish the words by (5) and recovery.

Fix $R>0$ with $\tau^R<u$. For each $K$ take $n=Rj$ with $j$ large enough that the right side of (7) is at most $u^j/2$. This is possible since $j(\tau^R/u)^j\to0$. At least half the probability has $E\ge j$. Thus every predictor incurs at least $\varepsilon n$ errors in expectation for $\varepsilon=1/(2R)$, with the same choice of $n$ for all predictors and roots.

[Weighted count](../../ConjectureLab/CollatzTernaryPrediction.lean) · [Error lower bound](../../ConjectureLab/CollatzPredictionFloor.lean)

### A score that improves under averaging

Throughout the score argument take $k\ge3$. For a real function $p$ periodic modulo $3^{k+m}$ define

$$
 S_k(p)=2p-B_k(p^2)\le1 .
$$

The term at index zero gives the upper bound. Write $q=P^np$. For each word let

$$
 U_w(x)=\sum_{j=0}^{J-1}
 \left(p(Y_w(x+3^{k+n}j))-q(x+3^{k+n}j)\right)^2,
 \qquad V(x)=\mathbb E U_w(x).
$$

Expanding squares and applying (6) gives the identity

$$
 S_{k+n}(q)=P^n S_k(p)+V .
 \tag{8}
$$

Fix $r>0$. Let $I(x)=1$ if the values of $q$ on $x+3^{k+n}j$ differ pairwise by at most $4Jr$, and $I(x)=0$ otherwise. The indicator is constant on that block.

Suppose two words have the same price, agree on the low $k$ digits, differ at the next digit, and both have $U_w(x)<r^2$. By (5) their $p$-values at corresponding indices differ by less than $2r$. Their output blocks use the same multiplier $2^{a_w(x)}$ and differ by a translation by a unit in the indices modulo $J$. That translation generates the cyclic group. Following it through at most $J$ positions bounds the variation of $p$ there by $2Jr$. At each end the error in passing to $q$ is at most $r$, so $I(x)=1$.

For each price and prefix, predict the extension from any compatible word of loss below $r^2$ if one exists. A wrong guess implies either $U_w(x)\ge r^2$ or $I(x)=1$. The quantity $G_{k,n}(p)=r^2 I+V$ therefore bounds $r^2$ times the probability of error. Start at any $K\ge3$ with $p$ periodic modulo $3^{K+m}$ and use $P^i p$ at $k=K+i$. For the $n$ chosen after (7),

$$
 \sum_{i=0}^{5n-1} G_{K+i,n}(P^i p)(x)\ge r^2\varepsilon n
 \quad\text{for every }x .
 \tag{9}
$$

[Variance identity](../../ConjectureLab/CollatzPredictionScore.lean) · [Translation argument](../../ConjectureLab/CollatzPredictionShift.lean) · [Predictor from low loss](../../ConjectureLab/CollatzPredictionDecoder.lean)

### Using the nearly constant blocks

Choose $r>0$ small enough that

$$
 J(8JrB+r^2B^2)\le1 .
$$

It stays fixed for this $m,B$. At level $\ell=k+n$ put $g=P^{\ell-3}f$. By (6), $B_\ell g\ge J$ and $0\le g\le B$. Write $h=B_\ell g/J-g$. Its sum on every block is zero, $|h|\le B$ and $h\ge1-g$. Replace $q$ by $q'=q+r^2 I h$.

On a block with $I=1$, subtracting the constant $q(x)$ from $q$ in the cross term shows that the increase in $B_\ell(q^2)$ is at most

$$
 r^2 J(8JrB+r^2 B^2)\le r^2.
$$

On other blocks the function stays unchanged. Including the linear term of the score and (8) gives

$$
 S_\ell(q')\ge P^n S_k(p)+G_{k,n}(p)-2r^2g .
 \tag{10}
$$

[Score improvement](../../ConjectureLab/CollatzPredictionGain.lean)

### Finite iteration

For a fixed root $x$ and time $N$ track

$$
 D_k(p)=k+H_{N-k} S_k(p)(x)\le N,\qquad k\le N .
$$

By (8), moving from $k$ to $k+n$ and from $p$ to $P^n p$ cannot decrease $D$. The $n$ discarded terms were at most one each. With the change in (10) the gain is at least

$$
 H_{N-k-n} G_{k,n}(p)(x)-2r^2 H_N f(x).
$$

Here the sum for $g$ is a shifted subsum for $f$.

Suppose $H_N f(x)\le\varepsilon N/40$. For $N\ge2(K+6n)$, sum (9) along the first $N-(K+6n)$ times using $P^t$. Some $i<5n$ contributes at least $r^2\varepsilon N/10$. All the $G$ are nonnegative. Advance from $K$ to $k=K+i$ by averaging, use (10) once, then advance by averaging to $K+6n$. The total gain is at least $r^2\varepsilon N/20$.

Start with $p=0$ and $K=3$. Repeat more than $20/(r^2\varepsilon)$ times. The successive block boundaries $K$ are fixed before $N$, using the uniform choice of $n$ for each $K$. The intermediate position $i$ can depend on $N,f,x,p$. For $N$ at least twice the last boundary, the resulting $D_K$ exceeds $N$, a contradiction. This proves the key estimate with $c=\varepsilon/40$.

[Time sums](../../ConjectureLab/CollatzPredictionHorizon.lean) · [Uniform transfer](../../ConjectureLab/CollatzInverseTransfer.lean)

## From the transfer estimate to the inverse time

Let $f$ be bounded and periodic modulo $3^{3+m}$ with $B_3 f\le JA$. Then for some $C_0$,

$$
 H_N f(x)\le (A+1)N+C_0 \quad\text{for all } N,x .
 \tag{11}
$$

To see this choose a pointwise upper bound $M=A+1+jc$ with $j$ a nonnegative integer and a lower bound $b$. Apply the transfer estimate to $M-f$. At some fixed $T>0$, the function $H_T f/T$ has upper bound $M-c$ and lower bound $b$. It still has mean at most $A$ over the digits above the first three, allowing a larger finite block. Indeed (6) gives this bound for $P^t f$ over the $m$ digits above position $3+t$. Averaging also over the intervening $t$ digits preserves the bound, and adding higher digits repeats it. Moreover,

$$
 H_N f(x) \le H_N(H_T f/T)(x) + T(M-b)
$$

by comparing shifted sums. Repeat $j$ times to reach (11). Independence of $c$ from the number of digits is essential here.

[Smoothing](../../ConjectureLab/CollatzBlockSmoothing.lean) · [Uniform cost reduction](../../ConjectureLab/CollatzCostReduction.lean)

For the actual rule let $b(x)$ now denote the table of 27 nonnegative integers in the [rule file](../../ConjectureLab/CollatzInverseRule.lean). For a gap $e$ with result $Y$ use the adjusted cost $39e+b(Y)-b(x)$. With only the main choice, its sum over the three lifts $x,x+27,x+54$ is exactly 233 at each residue modulo 27, as checked in the [audit](Audit.lean).

With both choices let $f(x)=2048\,\mathbb E[39e+b(Y)-b(x)]$. The kernel checks that the sum over the three lifts is at most $478060<3\cdot159360$. The table and (5) give periodicity modulo 81. Apply (11) with $m=1$ and $A=159360$ and telescope the potential. Since $0\le b\le206$, for some common constant $C_1$ we get

$$
 79872\,\mathbb E a_w(x)\le159361d+C_1
 \tag{12}
$$

for words of length $d$. As $419\cdot79872-210\cdot159361=558>0$, at every sufficiently large $d$ some word has price at most $L(d)$. Its output follows the shortcut path back to $x$ with exactly $d$ odd inputs when $x$ is a unit.

[Price certificate](../../ConjectureLab/CollatzInversePrice.lean) · [Uniform inverse time](../../ConjectureLab/CollatzInverseSpeed.lean)

## The offset and the largest preimage

Take $B$ a sufficiently large positive multiple of 210. At every length $B\le d<2B$ use (12) and pad the selected path with initial halvings to time $L(d)$. The [shortcut envelope](../../ConjectureLab/CollatzMeetings.lean) bounds the error $2^{L(d)}x-3^d y$ by $3^{L(d)}$, so the error divided by $2^{L(d)}$ is at most $E=3^{4B}$. For $d\ge 2B$ first take $B$ inverse gaps and then recurse on $d-B$. We have $L(B)+L(d-B)=L(d)$ and $3^B/2^{L(B)}\le1/2$. Thus the normalized error is at most $E+(1/2)\cdot2E=2E$. This proves (3).

For (4) use induction and put $h_d=2^{L(d)}$. When $h_d\mid F^d(n)$ and $d$ is large, the quotient is a unit. Apply (3) to it and then (2). Otherwise, if $h_d\nmid F^d(n)$, put $z=F^{d-1}(n)$. Its largest dividing power of two divides $F(z)$ and is at most $h_d/2$. Since $M_d(n)\ge M_{d-1}(n)$, the error at $d$ is at most three times the previous error plus $h_d/2$.

To handle the occasional increment of one in $L$, use the weight $W_d=h_d+3h_{d-1}+9h_{d-2}$ with negative indices replaced by zero indices. For $d\ge3$ we have $h_d\ge32h_{d-3}$, so $W_d-3W_{d-1}=h_d-27h_{d-3}\ge5h_d/32$. A large enough fixed multiple of $W_d$ works in both cases and covers all smaller $d$ by the [earlier uniform estimate](partners.md#uniform-error-at-every-target-in-the-image). Since $W_d\le13h_d$, this proves (4).

[Uniform offset](../../ConjectureLab/CollatzInverseOffset.lean) · [Preimage estimate](../../ConjectureLab/CollatzPreimageRate.lean)

## Obtaining many witnesses without scaling

Suppose $F^a(n)=2^i$. There exists $A_0$ depending only on $n$ such that for all nonnegative integers $d,b,j$ with

$$
 A_0+1260b+210j\le d,
$$

at least $2^b$ distinct positive integers $z$ satisfy

$$
 F^d(z)=F^d(n),\qquad 0\le F^d(n)-3^d z\le 2^{-j} F^d(n).
 \tag{13}
$$

Indeed take $A_0=D+210(2a+C)$ from (3). The exponent $i+2(d-a)$ has the form $6b+L(d)+t$ with $t\ge j+C$. Apply (3) to $2^t$ and call the resulting start $y$. Its image is $2^{L(d)+t}$. The [multiplicity argument](partners.md#multiplicity) at scale $6b$ produces $2^b$ starts $z\ge2^{6b}y$ with image $2^{6b} F^d(y)=F^d(n)$. Their relative error is at most $C/2^t\le2^{-j}$.

For (1) take $A=A_0+210+a+5$, $s\ge A$, $d=4s$, $b=\lfloor(s-A)/315\rfloor$ and $j=1$. Since $F^s(n)\ge 3^s n$ and every subsequent step multiplies by four, we have

$$
 F^{4s}(n)\ge192^s n\ge2\cdot162^s n=2\cdot3^{4s}\,2^s n .
$$

Here $s\ge5$ suffices for the second inequality. By (13) every listed $z$ is at least $2^s n$. Conversely, if the orbit misses 1, the odd part of every $F$-iterate is at least three. Thus $F^{4s}(n)\le (10/3)^{4s}n<162^s n$ for $s>0$, which rules out (1) by (2).

[Unscaled accuracy](../../ConjectureLab/CollatzUnscaled.lean) · [Crossing theorem](../../ConjectureLab/CollatzUnscaledTest.lean) · [Reproduction commands](choices.md#reproduction)

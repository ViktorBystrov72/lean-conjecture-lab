# Saving an initial halving in a Collatz path

13 December 2026 · [Lean audit and examples](Audit.lean) · [Primitive classes](primitive.md) · [Fixed binary blocks](binary-ends.md)

**The conjecture is open.** We give an equivalent test that only asks for divisibility of one synchronized start. A least counterexample would fail every test. There are also starts reaching 1 that fail any prescribed finite number of tests.

Use the shortcut $T(2n)=n$, $T(2n+1)=3n+2$. Let $a_t(n)$ count the odd inputs in the first $t$ steps, excluding the endpoint. Write $F(n)=3n+2^{\nu_2(n)}$ for $n>0$ and $F(0)=0$. Two [partners](partners.md) have the same image under some common iterate of $F$. All starts in the tests below are positive. Exponents are nonnegative integers.

## The test

At odd depth $d$, a saving of $k$ means that there exists an integer $y>0$ with

$$
 F^d(n)=2^k F^d(y).
 \tag{1}
$$

Equivalently, $2^k y$ is a partner of $n$ by depth $d$. Its first $k$ shortcut steps can be removed. A saving persists at every greater depth, since $F$ commutes with doubling. For $s>0$ write $P_s(n)$ for (1) at $d=420s$, $k=s$.

1. **Universal criterion.** Collatz holds if and only if each $n>0$ passes $P_s$ at some $s>0$.
2. **Individual criterion.** An orbit reaches 1 if and only if it passes $P_s$ for some $s>0$ with $2^s\ge n^5$. At every fixed input the answer eventually stabilizes to the truth value of reaching 1.
3. **Frequency.** For all sufficiently large $s$, in every interval of $2^{839s}$ consecutive positive integers the fraction failing $P_s$ is at most $(1679/1680)^s$.

The third statement concerns a growing test on a growing interval. Its threshold is independent of the position of the interval. It gives no conclusion at a fixed input and by itself gives no density statement for the set reaching 1.

[Lean criteria](../../ConjectureLab/CollatzSavingTest.lean) · [Frequency](../../ConjectureLab/CollatzSavingFrequency.lean)

## Exact cost and least period

For $d>0$ factor $F^d(n)=2^t x$ with $x$ odd. Then $T^t n=x$, $a_t(n)=d$ and $3\nmid x$. Indeed [restoring the divisions](partners.md#from-two-labels-to-one-integer) gives $F^{a_i(n)}(n)=2^i T^i n$. Once $d$ odd inputs have occurred, $t$ is the time just before the next odd input.

For $3\nmid x$ let $C_d(x)$ be the least shortcut time from any start to $x$ with $d$ odd inputs. Put $W_d=\max_{3\nmid x} C_d(x)$. The [inverse time bound](routing.md) gives $210W_d\le419d$ for all sufficiently large $d$. Then

$$
 \text{(1) holds}\quad\Longleftrightarrow\quad k+C_d(x)\le t.
 \tag{2}
$$

A witness gives a path of time $t-k$ to $x$. Conversely, pad a shortest path with initial halvings. The cost only depends on $x\bmod 3^d$ by transferring the same path to another target with that residue.

For $d,k>0$ the **least period** of (1) as a predicate of the positive integer $n$ is exactly $2^{W_d+k}$. First, if $t\ge W_d+k$ then divisibility by $2^{W_d+k}$ suffices. It persists under adding a multiple of that power to $n$, since the first $W_d+k$ decisions agree and include at most $d$ odd inputs. When $t<W_d+k$, such an addition preserves $t$ and changes $x$ by an even multiple of $3^d$. Every positive multiple of $2^{W_d+k}$ passes by taking $y=n/2^k$. For reducing a positive input to its residue, Lean also defines the test at zero and allows the witness zero there. A witness at a positive input is automatically positive.

For sharpness choose an odd unit $x$ with $C_d(x)=W_d$, changing the representative modulo $3^d$ if needed. Let $z$ realize the minimum. The input $n=2^{k-1}z$ fails (2). Adding $2^{W_d+k-1}$ changes the factor $x$ to $x+3^d$ before extracting any new powers of two. The extra even factor gives success. A period of smaller binary valuation would have a multiple equal to half the displayed period modulo that period, contradicting this change of answer.

For example, $F(5)=16=4F(1)$ whereas $F(3)=10$ admits no saving of one at depth one. At $d=1,k=2$ the period is 16.

[Exact cost](../../ConjectureLab/CollatzInverseSavings.lean) · [Least period](../../ConjectureLab/CollatzSavingBlocks.lean)

## Descent and the role of the constants

If $F^a(n)=2^i$ then $F^d(n)=2^{i+2(d-a)}$ for $d\ge a$. This power of two occurs exactly for starts reaching 1. By (2), the maximum saving is $i+2(d-a)-C_d(1)$ at such depths $d>0$. It exceeds or equals $s$ at $d=420s$ for all large $s$.

For the other direction a kernel computation checks that at shortcut time 82 the starts 1 through 256 are at 1 or 2. Hence if $n$ misses 1, so does every odd part of $F^j(n)$ and each of those odd parts exceeds 256. Thus

$$
 3^d n\le F^d(n)\le (769/256)^d n,\qquad
 2^k y\le(769/768)^d n\quad\text{in (1)}.
$$

The exact inequality $769^{2100}<16\cdot768^{2100}$ gives $2^s y^5<n^5$ for $P_s(n)$ with $s>0$. The witness $y$ also misses 1, since a later power of two from $y$ would give one from $n$. This proves both criteria by descent and by $y\ge1$, respectively. The same argument covers a hypothetical additional cycle.

[Growth estimate and exact comparison](../../ConjectureLab/CollatzSavingLimit.lean)

## Counting failures

For large $s$ we have $W_{420s}\le838s$. If $a_{839s}(n)\le420s$, restoring the divisions shows $2^{839s}\mid F^{420s}(n)$, enough to pass. Thus a failure has more than $420s$ odd inputs. In a complete binary block of width $2^t$ exactly $\binom tj$ starts have $j$ odd inputs. Weighting each by $420^j419^{t-j}$ gives total weight $839^t$. The weight increases in $j$. At $t=839s$ the claimed bound follows by taking the $s$-th power of the kernel comparison

$$
 1680\cdot839^{839}\le1679\cdot2^{839}\cdot420^{420}\cdot419^{419}.
$$

The [binary block construction](binary-ends.md) shows that the test can be restricted to one prescribed pair of leading and trailing blocks, with a constant delay depending on those blocks. It also explains why a finite search for failed tests cannot identify a counterexample.

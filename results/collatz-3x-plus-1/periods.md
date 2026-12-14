# How sparse can the cycle lengths be?

12 December 2026 · [Lean examples and axiom audit](Audit.lean)

The [stronger estimates](windows.md) give $203H^{95/108}$ for all lengths and $203H^{19/39}$ for $H\le2^{4000}$ and on arbitrarily long finite intervals of lengths. This page gives the original bounds and the rotation argument used in both versions.

**The least periods of positive Collatz cycles have zero upper Banach density.** This holds for the ordinary map and for the shortcut. We prove an effective bound of $6265H^{73/75}$ distinct least periods in every interval of $H$ consecutive integers. There are also arbitrarily large integers $Q$ such that **every** interval of $Q$ consecutive integers contains at most

$$
288\,Q^{22/45}
$$

distinct least periods. The exponent is strictly below $1/2$. We do not prove this power bound at every length $Q$.

A [separate bound on odd frequencies](frequencies.md) holds for every cutoff $H\ge1$. At most $188H^{19/39}$ different fractions $u/p$ have reduced denominator at most $H$. Many periods could in principle give a single frequency.

The statements allow other cycles and say nothing about an orbit that never repeats. No numerical verification of an initial range of starting values is assumed.

## Which lengths are counted?

Write $T(2r)=r$ and $T(2r+1)=3r+2$. A lap visits distinct positive integers and returns to its start after $p$ shortcut steps, of which $u$ have odd inputs. For any fixed nonnegative integers $a,b$ with $a+b>0$, form the set

$$
L_{a,b}=\{a p + b u \mid (p,u)\text{ occurs on a lap}\}.
$$

Both period-count bounds above hold for $L_{a,b}$. In particular they hold for $p$, $u$ and $p+u$. The ordinary period is exactly $p+u$. To see minimality, rotate a lap to an odd start. The intermediate value omitted by a shortcut is even, so every return to the odd start occurs at the end of a shortcut step. Expanding a strictly shorter shortcut prefix takes strictly fewer ordinary steps. Every positive cycle admits an odd start, since a run of even steps strictly decreases the current value.

Zero upper Banach density here means that for each integer $d>0$, all sufficiently long intervals $[A,A+N)$ contain at most $N/d$ elements of $L_{a,b}$, uniformly for $A\ge0$. This counts distinct readings. The large-gap bound below counts distinct cycles even when their readings agree.

[Lengths and first returns](../../ConjectureLab/CollatzOrdinaryPeriods.lean) · [General clocks](../../ConjectureLab/CollatzPeriodClocks.lean) · [Density and window estimates](../../ConjectureLab/CollatzPeriodSparsity.lean)

## 1. Counting vertices on disjoint trajectories

Suppose $S$ is a set of nonnegative integers with $T(S)\subseteq S$ and $T$ injective on $S$. All periodic points together form such a set. Indeed two periodic points with the same successor agree by iterating to a common multiple of their periods.

Let $M_k=|S\cap[0,2^k)|$. We prove

$$
M_k\le 4(97/50)^k,\qquad
\sum_{\substack{x\in S\\ x\ge2^k}}\frac1{x+1}\le 267(97/100)^k.
$$

The second assertion is formalized for every finite subsum. For $x<2^{k+1}$ let $h$ count the odd inputs in its first $k+1$ steps. The endpoint lies below $3^h$ by the [binary and ternary quotient identity](../../ConjectureLab/CollatzArrival.lean). Set $j=\lfloor63k/100\rfloor$. When $h\le j$, all such endpoints lie below $2^k$ because $3^{63}\le2^{100}$. They are distinct for inputs in $S$ and belong to $S$, so there are at most $M_k$ such inputs.

All other inputs have weight $2^h\ge2^{j+1}$. The sum of these weights over the entire binary block, including the low-count inputs, is $3^{k+1}$ by the parity recursion. Since $50^{100}3^{100}\le97^{100}2^{63}$, this gives

$$
M_{k+1}\le M_k+3(97/50)^k.
$$

Induction gives the first estimate. The shell $[2^k,2^{k+1})$ contributes at most $8(97/100)^k$ to the reciprocal sum. Sum the geometric series for the second estimate.

[Recursive counting proof](../../ConjectureLab/CollatzTrack.lean) · [Parity weights](../../ConjectureLab/CollatzCompression.lean)

## 2. How many cycles have a large logarithmic gap?

For one lap $C$ put $g(C)=p\log2-u\log3$. It is positive by the cycle identity. In the coordinate $x+1$ every odd step scales exactly by $3/2$ and an even step has an extra factor $1+1/(x+1)$ after halving. Thus

$$
0<g(C)\le\sum_{x\in C}\frac1{x+1}.
$$

It follows that the sum of gaps over any collection of disjoint laps whose vertices are all at least $2^k$ is at most $267(97/100)^k$. For a different estimate, charge every periodic vertex below $2^k$ one unit, and every higher one $2^k/(x+1)$. Every lap with $g(C)\ge2^{-k}$ receives at least one unit. Summing the two bounds in Section 1 yields

$$
\#\{C:g(C)\ge2^{-k}\}\le271(97/50)^k .
$$

These counts include the known positive cycle. A cycle is counted once up to rotation.

[Sum of gaps](../../ConjectureLab/CollatzLaps.lean) · [Capped charges](../../ConjectureLab/CollatzPeriodCount.lean)

## 3. Small gaps give separated rotation errors

For $a>0$ take $\alpha=\log2/(a\log3+b\log2)$ and $w=ap+bu$. Then

$$
w\alpha-u=\frac{a\,g(C)}{a\log3+b\log2}.
$$

If $a=0$ use $\alpha=\log3/(b\log2)$ and $w\alpha-p=-g(C)/\log2$. Either way $\alpha$ is irrational by unique factorization, and there is an integer $m$ with $|w\alpha-m|\le2g(C)$.

There are arbitrarily large $Q$ with $\lvert d\alpha-r\rvert\ge1/(2Q)$ for $0<d<Q$ and every integer $r$. Take $Q$ to be the first denominator giving $\lvert Q\alpha-B\rvert$ below a prescribed small threshold. Such denominators exist by pigeonholing fractional parts and tend to infinity as the threshold decreases. For $0<d<Q$ the determinant $Qr-dB$ cannot vanish because the error at $d$ would then be smaller than at $Q$. Hence

$$
1\le|Qr-dB|\le Q|d\alpha-r|+d|Q\alpha-B|<2Q|d\alpha-r|.
$$

Within any interval of length $Q$, take one lap for each distinct reading $w$. These laps are disjoint, since a common vertex would give the same least period and the same odd count. For the ones with $g(C)<2^{-k}$, the signed errors belong to an interval of length $4/2^k$ and distinct readings give separation at least $1/(2Q)$. Adding the large-gap estimate gives

$$
|L_{a,b}\cap[A,A+Q)|\le271(97/50)^k+8Q/2^k+1 .
$$

Choose $k$ by $2^{45k}\le Q^{23}<2^{45(k+1)}$. Then $(97/50)^{23}\le2^{22}$ gives $(97/50)^k\le Q^{22/45}$ and $Q/2^{k+1}\le Q^{22/45}$. This proves the stated power estimate. For zero upper Banach density choose one such $Q$ so large that the right side is at most $Q/(2d)$ after optimization. Cover any longer interval by consecutive blocks of length $Q$, extending the last block if needed.

[Record denominators](../../ConjectureLab/CollatzPeriodWindows.lean) · [Uniform interval count](../../ConjectureLab/CollatzPeriodCount.lean) · [Optimization](../../ConjectureLab/CollatzPeriodSparsity.lean)

## 4. A power bound at every length

Fix a window of integer length $H>0$. Put $Q=H^{1/75}$ and take $k$ with $4H<2^k\le8H$. The number of discarded readings with gap at least $2^{-k}$ is at most $2168Q^{73}$ by Section 2 and $(97/50)^{75}\le2^{73}$.

For each remaining reading choose a lap. Its gap is in $(0,1/(4H))$. As the reading increases, **both** integer clocks $p,u$ strictly increase. Otherwise the gap would change by at least $\min(\log 2,\log 3)>1/2$. For any increment define

$$
P=\Delta p,\qquad U=\Delta u,\qquad
d=aP+bU,\qquad e=P\log2-U\log3.
$$

Then $1\le d\le H$, $|e|<1/(4H)$ and $P\le 2d$. For the last inequality only $a=0$ needs an argument. If $P\ge2U+1$ then $e\ge\log2$.

For any two increments the determinant $d e'-d'e$ has magnitude below $1/2$. It equals $(a\log 3+b\log 2)(P'U-PU')$, an integer multiple of a number greater than $1/2$. Thus it vanishes. All the chosen points $(p,u)$ in this strip are collinear.

* If all $d\ge Q^2/4096$, horizontal spacing bounds the number of readings by $4096H/Q^2+1=4096Q^{73}+1$.
* Otherwise fix an increment with $4096d\le Q^2$. The [two-logarithm estimate](logarithms.md) gives $1\le(2048P)^{74}|e|\le Q^{148}|e|$. Every other increment has $|e'|\ge Q^{-148}$ as well. For $d'\le d$ apply the same estimate directly. For $d'>d$ use collinearity. Vertical spacing in the gap interval bounds the number of readings by $Q^{148}/(4H)+1$, within the preceding bound.

Adding back the discarded readings and using $Q\ge1$ gives

$$
|L_{a,b}\cap[A,A+H)|\le6265\,H^{73/75}.
$$

The result is uniform over all translates, all lengths and all the stated coefficients. It is a weak asymptotic bound. In particular it only beats the trivial count $H$ for $H>6265^{75/2}$. Lean states the equivalent integer inequality after raising to the 75th power.

[Determinant and separation](../../ConjectureLab/CollatzPeriodLine.lean) · [Power count for all windows](../../ConjectureLab/CollatzPeriodPower.lean)

## Related work and scope

The cycle product and the use of reciprocal sums are classical. See [Nikzad, Frinkle and Bagherzadeh](https://hexagonmath.org/pdf/2611.00033v1) for individual orbits. [rStation paper 217](https://rstation.ai/problems/collatz/papers/217) gives an explicit joint gap bound for additional cycles using a computational verification floor. Its summability result already implies a qualitative density-zero conclusion via irrational rotations. Our elementary estimates retain a variable lower cutoff and count large gaps at each scale. They give power bounds at all window lengths and a stronger bound at selected lengths in Lean. For sharper exponents for general interval compression see [rStation paper 28](https://rstation.ai/problems/collatz/papers/28). These sources are context only. None is imported as a mathematical assumption.

[Reproduction commands](choices.md#reproduction)

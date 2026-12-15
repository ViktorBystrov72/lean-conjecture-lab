# First mismatches and a sequence of palindrome lengths

15 December 2026 · [Lean audit](Audit.lean) · [Integer implementation](verify_mismatch.py) · [Reproduction](#reproduction)

**Partial result.** Every positive input admits a prescribed comparison of leading ternary digits that must fail within a polynomial number of shortcut steps. The failure specifies a unique [minimal palindrome](palindromes.md). Restart at the exit of that palindrome and repeat. The sequence of lengths alone distinguishes three outcomes.

| Ordinary orbit | Equivalent condition on the lengths $k_0,k_1,\ldots$ |
| --- | --- |
| Reaches 1 | A 5 occurs. All subsequent terms are 5. |
| Enters a nontrivial cycle | For some positive record $p>1$, the first $\lceil p/2\rceil$ terms are all strictly between 5 and $p$. |
| Tends to infinity | The lengths are unbounded. In this case $k_i\to\infty$. |

The finite test in the middle row certifies a cycle if it ever succeeds. No such example is known here. A finite prefix with very large lengths does not establish escape. In particular, proving a bound for each individual comparison leaves the number of comparisons before a 5 open.

[Recognition of 1](../../ConjectureLab/CollatzMismatchHit.lean) · [Unboundedness and limit](../../ConjectureLab/CollatzMismatchLimit.lean) · [Cycle test and reduction](../../ConjectureLab/CollatzMismatchTest.lean)

## The comparison

Write $T(2m)=m$, $T(2m+1)=3m+2$, $v_i=T^i x$, and let $u_i(x)$ count odd inputs before $v_i$. Put

$$
 L=\log 3,\quad h(z)=\lfloor\log_3 z\rfloor,\quad \phi(z)=\log z-h(z)L,
 \quad r_i=h(2^i),\quad g_i=i\log 2-r_iL.
$$

A positive record $p$ has $p>0$ and $g_p<g_i$ for $0<i<p$. Use the fixed word with digit $2+r_i-r_{i+1}$ at index $i$, starting at zero. Its first digits are `21211`. The actual digit is the leading ternary digit of $v_i$.

For a common range $1\le x\le n$, take the first record $q$ for which

$$
 (6n+3)2^q\le(6n+4)3^{r_q}
$$

and its next record $p$. Set $u=r_p$, $v=r_q$. Select the unique $0\le w<p$ maximizing $\phi(2^w x)$. Compare the actual digits from $x$ with the fixed word starting at $w$. If $j$ is the first index of disagreement, then

$$
 \lfloor\log_2 x\rfloor< j,\qquad t=w+j+1\le p.
$$

The fixed word predicts 1 and the actual digit is 2. The selected length is

$$
 k=\min\{i\ge1:g_i\le g_t\}.
$$

On the orbit from $2^w x$ the word of length $t$ contains exactly one minimal obstruction. It begins at $t-k$ and ends at the changed digit. Its exit is **on the original orbit**, at $y=T^{j+1}x$. The original orbit also contains its minimum $m$ over the $k$ inputs, even if the word begins before the original start. We have $3m<kp$.

For the sequence in the table use $n=x$ at each comparison, starting afresh at $y$. A different common bound can change the exit. For $x=71$ the choices $n=71$ and $n=10000$ give $y=244$ and $y=251$, respectively. The comparison always includes the first disagreement. A length counts the entire palindrome, including any part before $x$. The number of actual shortcuts is $j+1$.

[Schedule](../../ConjectureLab/CollatzMismatchNext.lean) · [First change](../../ConjectureLab/CollatzMismatchDigit.lean) · [Original orbit](../../ConjectureLab/CollatzMismatchFrame.lean) · [Existence and uniqueness](../../ConjectureLab/CollatzMismatchScan.lean) · [Iteration](../../ConjectureLab/CollatzMismatchSequence.lean)

## Why the comparison terminates

Neighbouring records satisfy $uq=pv+1$ and $p g_q-q g_p=L$. In particular

$$
 0<g_p<g_q\le1/(6n+3),\qquad p>6n+3.
$$

First suppose $x$ is odd. Moving from $w$ to $w+q\bmod p$ increases the phase modulo $L$ by $g_q$ or $g_q-g_p$. Maximality therefore forces $\phi(2^w x)+g_q\ge L$. In fact with $B=3^{h(x)+r_w+1}$ we get

$$
 x < B/2^w < x+1/6.
$$

Indeed the maximizing shift has $\phi(2^w x)=\phi(x)+g_w$ since wrapping would give less than $\phi(x)$. Then $B\le 2^w x\cdot 2^q/3^v\le 2^w x(1+1/(6n+3))$. Thus the shift and the initial ternary scale determine the exact input.

Write $G_i=i\log2-a_iL$, where $a_i$ counts leading ones on the first $i$ inputs. The [digit identity](trits.md#a-cycle-certificate) gives

$$
 G_i(z)=E_i(z)+\phi(z)-\phi(T^i z),\qquad
 E_i(z)=\log\frac{2^i T^i z}{z3^{u_i(z)}}.
$$

For $z=2^w x$ the error vanishes for $i\le w$. Maximality of the initial phase gives $0\le G_i(z)<L$ there. For $i>w$ the first odd input has already contributed

$$
 E_1(x)=\log(1+1/(3x))\ge 1/(3x+1)>g_q+g_p.
$$

Indeed $g_q+g_p<2g_q\le 2/(6n+3)<1/(3x+1)$. Consequently $G_i(z)>g_p$ for all $i>w$. At $i=p$ a drift in $[0,L)$ would equal $g_p$, so a crossing of $L$ must have occurred. At the first such $t$ the leading-one counts are $r_i$ for $i<t$ and $r_t-1$ at $t$, giving exactly the stated change.

For $x=2^s x'$ with $x'$ odd, the maximizing shift for $x'$ is $w+s$. To see this, its chosen multiple is at least $6n+3$ by the strict lower bound on $B/2^w-x$ coming from integrality of $B-2^w x$. Thus its exponent is at least $s+3$. Dropping the first $s$ candidates cannot remove the maximum. The new candidates at indices $p,\ldots,p+s-1$ for $x'$ each come from a number $b\le n$ with phase increased by at most $g_p$. The bound $\phi(b)+g_p+g_q<L$ follows from $L-\phi(b)\ge\log(1+1/b)$. This proves the shift assertion and extends the comparison to every positive input.

[Maximizing phase](../../ConjectureLab/CollatzMismatchPhase.lean) · [First odd input](../../ConjectureLab/CollatzMismatchCharge.lean) · [Crossing](../../ConjectureLab/CollatzMismatchCross.lean) · [First threshold](../../ConjectureLab/CollatzMismatchBreak.lean) · [Size](../../ConjectureLab/CollatzMismatchLift.lean) · [Doubling](../../ConjectureLab/CollatzMismatchShift.lean) · [Decoding](../../ConjectureLab/CollatzMismatchDecode.lean)

## The suffix and its minimum

All proper prefixes have drifts in $[0,L)$, so every subword ending before the last letter has drift below $L$. The full drift is $L+g_t$. A suffix of length $i>0$ has drift $L+g_t-g_{t-i}$, which is positive and below $2L$. It equals $g_i$ or $L+g_i$. The second case holds precisely for $g_i\le g_t$. Taking the shortest such suffix gives the unique minimal palindrome. The [small-source bound](trits.md) for a word that cannot occur at arbitrarily large starts gives $2^w x<2^{t-1}$ and hence the strict lower bound on $j$.

An input strictly before position $w$ cannot be the minimum because the next input is half as large and is still in the word. At position $i<k$ of the minimum we therefore have $k\le j+1+i$ and $m=T^{j+1+i-k}x$. The [candidate list](palindromes.md#locating-the-minimum) for length $k$ applies. When $k<p$, the preceding record gives $g_k\ge g_q>1/p$, so the bound $3m g_k<k$ implies $3m<kp$. When $k=p$ we have $t=p$, and the full word contains $x$, giving $m\le x\le n$.

[Suffix criterion](../../ConjectureLab/CollatzMismatchSuffix.lean) · [Uniqueness](../../ConjectureLab/CollatzMismatchLocate.lean) · [Minimum](../../ConjectureLab/CollatzMismatchMinimum.lean) · [Quadratic bound](../../ConjectureLab/CollatzMismatchSize.lean)

## Computing the indices

The interval of indices $0,\ldots,p-1$ can be searched in $\lfloor\log_2 p\rfloor+1$ comparisons. The permutation $b_i=iq\bmod p$ lists the residues $g_{b_i}$ in strict increasing order. Indeed

$$
 i g_q-\lfloor iq/p\rfloor g_p
$$

increases from zero at $i=0$ to $L$ at $i=p$, and equals $g_{b_i}$ for $i<p$. Its inverse permutation is $a\mapsto au\bmod p$. The same calculation gives $r_a=\lfloor au/p\rfloor$ for **every** $0\le a\le p$. Bisect for the last $i<p$ with

$$
 2^{b_i} x < 3^{h(x)+1+\lfloor b_i u/p\rfloor}.
$$

Then $w=b_i$. The first qualifying length $k$ is the least positive index with $ku\bmod p\le tu\bmod p$. This also works for $t=p$, where $k=p$. It suffices to inspect positive records because the first qualifying index is one.

The polynomial bounds on the common budget are

$$
 p<64(24n+16)^{15},\qquad p^2<4096(24n+16)^3\quad\text{if }24n+16\le2^{2049}.
$$

For the proof, let $M=2n+1$. If $2(3M+1)g_q<1$, the failure of the preceding record to be near implies $q<4(3M+1)$ and the determinant gives $p g_q<4$. Otherwise $p-q<4(3M+1)$ and $p|g_p-g_q|<2$. In either case apply the [two-logarithm bounds](approximations.md) to the shorter index. These estimates count steps and comparisons. They give no logarithmic bit complexity claim.

[Budget](../../ConjectureLab/CollatzMismatchBound.lean) · [Order](../../ConjectureLab/CollatzMismatchOrder.lean) · [Ranks](../../ConjectureLab/CollatzMismatchArc.lean) · [Phase comparison](../../ConjectureLab/CollatzMismatchCompare.lean) · [Bisection](../../ConjectureLab/CollatzMismatchSearch.lean) · [Maximum](../../ConjectureLab/CollatzMismatchChoose.lean) · [Modular formulas](../../ConjectureLab/CollatzMismatchModular.lean)

## First visits and the symbol 5

A power $x=2^s$ has $j=s+1$ and $k=5$. The word `21212` from 8 already ends there, and no shorter prefix contains a minimal word. The exit is 1, two shortcuts after the first visit. This includes $x=1$.

For every other input the exit cannot be after the first visit. The initial halvings end at an odd integer above 1. Once this odd input has been used, all positions before the exit have phase strictly greater than $g_p$ by the error bound from the first odd step and $G_i(2^w x)<L$. In particular none is 1. A length 5 would put 1 at index $j-1$ since both possible starts of that palindrome, 2 and 8, reach 1 in three shortcuts. This proves $k=5$ exactly for powers of two.

Write $D_z$ for the first ordinary visit time from $z$ when it exists. For a nonpower start $x$, existence at either end implies existence at both ends, and

$$
 D_x+h(x)+r_w=j+r_t+h(y)+D_y.
$$

Indeed $u_{j+1}(x)+h(x)+r_w+1=r_t+h(y)$ from the leading-one count, and the actual segment takes $j+1+u_{j+1}(x)$ ordinary steps. No decrease of the input value is assumed. For example the first exit from 27 is 251.

By iterating, any first visit forces a length 5 since each comparison advances by at least two shortcuts. After a 5 the new start is 1. Also **any** selected length below 12079 guarantees that a 5 will eventually occur by the [unconditional finite horizon](palindromes.md#a-reduction-covering-every-positive-orbit).

[No early visit](../../ConjectureLab/CollatzMismatchBefore.lean) · [Exact recursion](../../ConjectureLab/CollatzMismatchArrival.lean) · [Five](../../ConjectureLab/CollatzMismatchFive.lean) · [Prefix with no five](../../ConjectureLab/CollatzMismatchHit.lean)

## A finite cycle certificate

Let $x_0=x$ and $x_{i+1}$ be the successive exits. Write $t_n$ for the cumulative number of actual shortcuts through $n$ comparisons and $k_i$ for the length at $x_i$. Although the chosen palindrome can start before $x_i$, the initial halvings carry no error. The identity $G_t(2^w x_i)=L+g_t$ and $g_{k_i}\le g_t$ therefore imply

$$
 \phi(x_{i+1})+g_{k_i}<E_{j+1}(x_i),\qquad
 \sum_{i<n}\big(\phi(x_{i+1})+g_{k_i}\big)\le E_{t_n}(x).
$$

Here $j,w,t$ are local to the comparison at $x_i$. The errors add over adjacent actual paths.

On escape all inputs are distinct and [at least 16384](../../ConjectureLab/CollatzResidueThreshold.lean), which suffices here. The [high-input estimate](../../ConjectureLab/CollatzRoundBound.lean) gives

$$
 E_{t_n}(x)\le 0.31122 + 91/16382 + 2/8190 < 1/3.
$$

Thus both series converge, $\phi(x_{i+1})\to 0$ and $k_i\to\infty$, since every nonempty finite set of positive lengths has a strictly positive minimum residue. Conversely if a state repeats, the whole orbit is bounded. The polynomial budget applied at each current state bounds all the lengths at once.

For a finite prefix set $A=\sum_{i<n} k_i$ and $B=\sum_{i<n}r_{k_i}$. The integer test

$$
 2^{2A}\ge 3^{2B+1} \tag{1}
$$

is exactly $2\sum_{i<n}g_{k_i}\ge L$. If (1) fails for every prefix, the positive series of residues has bounded partial sums, hence $k_i\to\infty$. This is equivalent to escape.

If (1) holds and no 5 has occurred among those $n$ terms, all the inputs before $t_n$ exceed 1. The [simple-segment theorem](rounding.md) gives $2E_{t_n}<L$ if all those inputs are distinct. Thus two inputs already agree, certifying a nontrivial cycle. Conversely every orbit entering a nontrivial cycle has no 5 and must eventually pass (1).

One can also just count terms. For any positive record $p>1$, let $C$ be the number of $i<n$ with $k_i<p$. Each contributes at least the previous record gap, greater than $L/p$. On escape $3C<p$ for every prefix. If $2C\ge p$ then (1) holds. For a nontrivial cycle the lengths are bounded, so take a record above the bound and $n=\lceil p/2\rceil$. This proves the middle row of the table.

The universal problem now requires **both** a finite bound on the lengths for each start and exclusion of every positive cycle certificate. Neither has been established.

[Single comparison](../../ConjectureLab/CollatzMismatchJump.lean) · [Summation](../../ConjectureLab/CollatzMismatchSum.lean) · [Limits](../../ConjectureLab/CollatzMismatchLimit.lean) · [Integer threshold](../../ConjectureLab/CollatzMismatchCarry.lean) · [Counting](../../ConjectureLab/CollatzMismatchCount.lean) · [Classification](../../ConjectureLab/CollatzMismatchTest.lean)

## Computed examples

The first four numeric columns describe the first comparison with $n=x$. The lengths and exits give the trace through the first 5, which accounts for the two 1s at the end of several rows.

| $x$ | $p$ | $w$ | $j$ | Lengths | Exits | Ordinary first visit |
| ---: | ---: | ---: | ---: | --- | --- | ---: |
| 1 | 27 | 19 | 1 | 5 | 1 | 0 |
| 7 | 149 | 59 | 5 | 65, 8, 5 | 10, 1, 1 | 16 |
| 27 | 401 | 84 | 26 | 46, 317, 8, 5 | 251, 244, 1, 1 | 111 |
| 993 | 22619 | 13486 | 47 | 401, 65, 8, 5 | 28, 10, 1, 1 | 93 |
| 1455 | 23673 | 969 | 46 | 46, 317, 8, 5 | 251, 244, 1, 1 | 140 |
| 1456 | 23673 | 17833 | 46 | 46, 8, 5 | 244, 1, 1 | 96 |
| 2838 | 75235 | 75195 | 39 | 75235, 317, 8, 5 | 251, 244, 1, 1 | 128 |
| 1723519 | 17087915 | 1705139 | 332 | 46, 8, 5 | 244, 1, 1 | 556 |

At $x=2838$ the first palindrome fills the entire budget $p$ while only 40 actual steps are taken. In particular a long palindrome can occur in a quickly terminating orbit.

## Reproduction

Run in `results/collatz-3x-plus-1` with Python 3.9 or later. The budget counts actual shortcut steps including the detecting comparison. With `--range` the program performs one comparison at the specified common bound. Otherwise it iterates with the current state as the bound. A pending result leaves all outcomes open.

```sh
python3 -B verify_mismatch.py --budget 1000 1 7 27 993 1455 1456 2838 1723519
python3 -B verify_mismatch.py --range 4096 27 993 1455 1456
python3 -B verify_mismatch.py --range 71 71
python3 -B verify_mismatch.py --range 10000 71
python3 -B verify_mismatch.py --budget 71 27
python3 -B -m unittest test_mismatch
```

The [Python verifier](verify_mismatch.py) generates successive record pairs using the fractions $0/1$ and $1/1$ bracketing $\log_3 2$. At each step it replaces one side by the mediant. With determinant one, any strictly intermediate fraction has an integer vector that is a positive integer combination of the two bounding vectors. A longer denominator with a smaller positive gap must be strictly between the current lower fraction and the limit. The first possible such denominator is therefore the sum of the two denominators. This gives the positive records as the successive lower updates, including the initial $0/1$.

For very large exponents the program bounds $3^d$ between two integer multiples of the same power of two. Each squaring and multiplication rounds the lower endpoint down and the upper one up. If the comparison is undecided it doubles the retained precision and starts again. At sufficient precision the endpoints are exact. The program and its example outputs are separate from the universal Lean proofs. The [tests](test_mismatch.py) compare the computations with explicit paths, exact powers, direct record enumeration and independently counted first visits.

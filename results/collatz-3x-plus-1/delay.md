# First visits and the limits of predicting their time

14 December 2026 · [Lean audit](Audit.lean) · [Integer calculation](verify_delay.py) · [Tests](test_delay.py)

Use the ordinary map $C(2n)=n$, $C(2n+1)=6n+4$ and the shortcut map $T(2n)=n$, $T(2n+1)=3n+2$. A time always starts at zero. Write $u_s$ for the number of odd inputs among $x,Tx,\ldots,T^{s-1}x$.

* A single integer equation certifies the first visit. Its unknowns include the odd positions.
* A test using just $x,s,u_s$ gives a rigorous interval for the first ordinary time when it triggers. A start that never triggers would be a counterexample.
* There is a constant $K$ such that for all $s\ge1$, $m\ge0$ and $k\ge s+K+m$, two starts in $[2^k,2^{k+1})$ have the same low $s$ bits and first ordinary times at least $28770m/4567$ apart. Both reach 1.

**Whether the test eventually triggers for every positive start remains open.** All proofs below are independent of external computational records.

## An equation that excludes later visits

Let $x$ be a positive integer. Its first visit to 1 is at ordinary time $D$ if and only if there are nonnegative integers $t,d$ and positions

$$
 0\le p_1<\cdots<p_d<\max(0,t-2)
$$

such that

$$
 2^t=3^d x+\sum_{j=1}^d 3^{d-j}2^{p_j},\qquad D=t+d. \tag{1}
$$

An empty list is allowed. The same pair $(t,d)$ is determined by the **first** power of two in the sequence $F^d(x)$, where $F(z)=3z+2^{\nu_2(z)}$. Its exponent is $t$. For 27 the first such image is $2^{70}$ at depth 41, so $D=111$.

To see why, restoring all divisions after $s$ shortcuts gives $F^{u_s}(x)=2^sT^s(x)$. At each additional odd input at position $p$, the offset on the right of (1) changes from $b$ to $3b+2^p$. Conversely, the [position sum theorem](../../ConjectureLab/CollatzPositionSums.lean) realizes any such offset satisfying the endpoint equation. Equality fixes the start by cancellation of $3^d$.

For $t\ge2$ a first visit ends with $4\to2\to1$ under $T$. Thus its last two positions are even. Conversely, the shortened pattern in (1) takes $x$ to 4 in $t-2$ shortcuts with all $d$ odd inputs already used. An earlier visit to 1 would keep the trajectory in $\{1,2\}$, which excludes 4. For $t=0,1$ the starts are 1 and 2. The ordinary time adds the $d$ omitted divisions.

With the full range $0\le p_j<t$, replacing $2^t$ on the left of (1) by $2^t x$ tests for a return to $x$. A solution with $t>0$ and $x>2$ would prove a nontrivial cycle, of period dividing $t+d$. The function `from_positions` implements both equations. The Lean proofs are [Clock](../../ConjectureLab/CollatzDelayClock.lean) and [Positions](../../ConjectureLab/CollatzDelayPositions.lean).

## A certified interval from a prefix

Take the first $s\ge0$ for which

$$
 2^{233u_s} x^{147} < 2^{147(s+13)}. \tag{2}
$$

Continue counting shortcuts through $1\to2\to1$ if needed. There is such an $s$ **if and only if** $x$ reaches 1. At the first crossing let $A=s+u_s$. Then

$$
 \left\lceil\frac{8357A}{8360}\right\rceil\le D\le A+261. \tag{3}
$$

For $d<101283$ the lower bound improves to $A$. The upper bound works at any crossing. The constant 261 is attained at $x=6171$, where $s=0$.

For the upper bound, as long as the input $y$ is at least $8192$, an odd step satisfies

$$
 (2Ty)^{147}\le (3+1/8192)^{147}y^{147}\le 2^{233}y^{147}.
$$

An even step gives $2Ty=y$. If all states through time $s$ were at least $8192$, multiplication would contradict (2). At some $i\le s$ the state is below $8192$. Lean checks a uniform bound of 261 more ordinary steps for every positive integer below this cutoff. Since $i+u_i\le A$, this proves the deadline.

For the converse, a first visit with labels $(t,d)$ gives $3^dx\le2^t$. Using $3^{53}\ge 2^{84}$,

$$
 2^{84d}x^{53}\le 2^{53t}.
$$

At time $t+2j$ we have $u_{t+2j}=d+j$. Raise (2) to the power 53 and use the last inequality. Since $233\cdot53-147\cdot84=1$, a sufficient condition is

$$
 d < 3233j + 101283 .
$$

This holds at $j=\lfloor d/3233\rfloor$, and already at $j=0$ for $d<101283$. The first crossing therefore gives $A\le D+3\lfloor d/3233\rfloor$. The inequality $84d\le53t$ gives $137d\le53D$, proving (3).

For example $x=1723519$ first crosses at $(s,u_s)=(279,171)$. The interval is $[450,711]$. The actual clock is $(349,207)$ and $D=556$. Lean checks both statements independently.

A start $x\le 2^k$ missing 1 would have to satisfy, at **every** $s$,

$$
 233(2u_s-s) + 294k \ge 61s+3822. \tag{4}
$$

Indeed noncrossing implies $147(s+13)\le233u_s+147k$. In particular the signed imbalance $2u_s-s$ would tend to $+\infty$. On a successful orbit it eventually alternates between $2d-t$ and $2d-t+1$. This dichotomy covers both escape and a hypothetical nontrivial cycle.

Lean files · [Barrier](../../ConjectureLab/CollatzDelayBarrier.lean) · [Crossing](../../ConjectureLab/CollatzDelayCrossing.lean) · [Miss](../../ConjectureLab/CollatzDelayMiss.lean) · [Short](../../ConjectureLab/CollatzDelayShort.lean) · [Deadline](../../ConjectureLab/CollatzDelayDeadline.lean) · [Examples](../../ConjectureLab/CollatzDelayExamples.lean)

## How much does a parity forecast miss?

For a completed first visit define $\Delta=2d-t$ and $R=2^t/(3^dx)$. Put $\Delta_s=2u_s-s$. With natural logarithms define

$$
 P_s(x)=\frac{3\log x+\Delta_s\log6}{\log(4/3)}.
$$

The exact error is

$$
 (D-P_s(x))\log(4/3)=(\Delta-\Delta_s)\log6+3\log R. \tag{5}
$$

The first term uses the unseen change in imbalance. The second term is nonnegative and bounded by an absolute constant. Indeed, the input states of a first visit are distinct, so the [occupation bound](occupancy.md) at floor 1 gives

$$
 \log R\le \log\left(\frac{2^{t+1}}{3^d(x+1)}\right)
 \le \frac{\mathrm{envelope}(0)}{\mathrm{scale}(0)} .
$$

The middle expression uses the adjusted trajectory at time $t$. This estimate gives no claim that $R<2$ or $R<4/3$. The two rounding formulas below hold **exactly under the corresponding inequalities**.

$$
 \begin{aligned}
 D&=\left\lceil\frac{\log x+d\log6}{\log2}\right\rceil
       &&\Longleftrightarrow R<2,\\
 d&=\left\lceil\frac{\log x+\Delta\log2}{\log(4/3)}\right\rceil
       &&\Longleftrightarrow R<4/3.
 \end{aligned}
$$

These follow by retaining $\log R$ in the two identities before rounding. The [backward offset proof](residue.md) establishes $R<2$ for every first visit. The first rule needs $d$ and the second needs $\Delta$. Neither quantity is assumed known from the starting size. For related residue estimates and the prior clock formulas see [Sharp residue extrema for simple signed Collatz segments](https://rstation.ai/problems/collatz/papers/196). This development uses no result from that manuscript.

Lean files · [Forecast](../../ConjectureLab/CollatzDelayForecast.lean) · [Correction](../../ConjectureLab/CollatzDelayCorrection.lean) · [Rounding](../../ConjectureLab/CollatzDelayRounding.lean)

## How much can the time vary with the same observed bits?

Fix $k\ge0$ and $s>0$. Work inside one cell

$$
 2^k\le x<2^{k+1},\qquad 2^s\mid 3x+1.
$$

All its members agree modulo $2^s$ since 3 is invertible there. The first $s$ shortcut inputs are odd once, at position zero, and then even. We give two constructions.

### An explicit chain

For any $m\ge0$ with $k\ge s+3m+4$, this cell contains $m+1$ distinct starts. Their first ordinary times begin at $k+6$ and increase by 2 or 3 at every step. For example the following starts have $k=24$ and $s=8$.

| Start | Shortcuts $t$ | Odd inputs $d$ | Time $D$ |
|---:|---:|---:|---:|
| 29709653 | 28 | 2 | 30 |
| 18175317 | 29 | 3 | 32 |
| 24204629 | 31 | 4 | 35 |
| 30758229 | 33 | 5 | 38 |
| 20272469 | 34 | 6 | 40 |

Start from $y=5$ with clock $(4,1)$. At stage $i$ the seed $y\ge5$ is odd, prime to three, and has clock $(b+h,i+1)$ in the band $3\cdot2^b\le y<3\cdot2^{b+1}$. Initially $b=0,h=4$. Choose a predecessor $z$ by $3z+1=2^g y$, taking $g=1$ or $2$ to get an integer. If $3\mid z$, replace $z$ by $4z+1$ and add two to $g$. This gives another odd unit at least 5 with $g\le4$. If its band is $a$, comparison at the two band endpoints gives $a+1\le b+g\le a+2$. Thus $h$ grows by 1 or 2 and $b$ grows by at most 3 per step.

To move any one seed into the prescribed cell, use $y\mapsto4y+1$ zero, one or two times. Each use increases both $b$ and the shortcut time by 2 and leaves $h$ unchanged. Among these three choices at least one has $2^{k-b}y\equiv1\pmod3$, since $4y+1\equiv y+1\pmod3$ and the multiplier is unchanged modulo three. The width condition ensures $k-b\ge s$. Then

$$
 x=\frac{2^{k-b}y-1}{3}
$$

has the required width, the required low bits and clock $(k+h,i+2)$. The shifts preserve first visits because every prepended odd state is greater than 1.

### A longer chain from short inverse paths

Instead of choosing the smallest local predecessor, concatenate blocks from the [uniform inverse estimate](routing.md). There is a fixed positive $B$ such that every odd unit admits a block of $B$ inverse odd steps through units with total shortcut price at most $419B/210$. Each intermediate predecessor of a seed at least 5 remains at least 5.

The band condition gives $3^{i+2}2^b\le2^{b+h}$ and hence $84(i+2)\le53h$. At block boundaries $210(b+h)\le419i+840$. Combining,

$$
 11130b\le4567i+9240 .
$$

Within a block the band can rise by at most $2B$. Allowing an extra block and the width adjustment, every $n$ with

$$
 11130(s+3B+5)+4567n\le11130k
$$

admits the whole chain through index $n$. Its ordinary times $D_i$ obey $53D_i\ge53k+137(i+2)$. Taking $K=3B+6$ and $n=\lfloor11130(m+1)/4567\rfloor$ proves

$$
 4567(D_n-D_0)\ge28770m
 \quad\text{if}\quad k\ge s+K+m.
$$

The proof gives an existential overhead. The first construction works with explicit small parameters.

At least one of the two starts therefore gives absolute error at least $14385m/4567$ for **any** prediction based only on $k$ and $x\bmod 2^s$. The value of $P_s$ itself uses the full $x$. Its variation inside the cell is less than $3\log 2/\log(4/3)<8$, so its worst error there is at least $14385m/4567-4$. These are worst-case statements. They impose no average error bound and leave unrestricted algorithms using all the digits outside their scope.

For related work on large delays in intervals, see [window certificates at widths 18 and 20](https://rstation.ai/problems/collatz/papers/109) and [the width 22 certificate](https://rstation.ai/problems/collatz/papers/154). The arguments here use the inverse bound proved in this repository.

Lean files · [Inverse](../../ConjectureLab/CollatzDelayInverse.lean) · [Bands](../../ConjectureLab/CollatzDelayBands.lean) · [Seeds](../../ConjectureLab/CollatzDelaySeeds.lean) · [Width](../../ConjectureLab/CollatzDelayWidth.lean) · [Chain](../../ConjectureLab/CollatzDelayChain.lean) · [Series](../../ConjectureLab/CollatzDelaySeries.lean) · [Blocks](../../ConjectureLab/CollatzDelayBlocks.lean) · [Spread](../../ConjectureLab/CollatzDelaySpread.lean)

## Reproducing the finite experiment

From this directory run

```sh
python3 -B verify_delay.py --start 1723519 --prefix 40
python3 -B verify_delay.py --chain 24 8 4
python3 -B verify_delay.py --profile 20
python3 -B -m unittest test_delay
```

The forecast used for these measurements returns the exact ordinary time if 1 has already been seen. Otherwise it uses (5)'s raw $P_s$. Here are all $2^{20}$ starts in $[2^{20},2^{21})$. The largest first time was 556 at 1723519. At $s=40$ that start had a forecast of about 249.40.

| Shortcuts observed | Already hit | Mean absolute error | Root mean squared error | Largest underestimate |
|---:|---:|---:|---:|---:|
| 0 | 0 | 48.331 | 58.975 | 406.253 |
| 10 | 0 | 46.142 | 55.659 | 368.883 |
| 20 | 1 | 43.971 | 52.308 | 343.895 |
| 40 | 18469 | 37.566 | 44.543 | 306.600 |

The same procedure on $k=10,14,18,20$ covers 1,328,128 starts in four disjoint blocks. In each block the largest $R$ occurred at $993\cdot2^{k-9}$ and equaled $2^{61}/(993\cdot3^{32})$. This finite comparison gives no global upper bound. The program reports exhaustion of the odd step budget as unresolved. It reports a cycle only on an actual repetition away from 1.

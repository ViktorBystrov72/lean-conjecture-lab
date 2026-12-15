# Sharp bounds for synchronization of growing Collatz blocks

15 December 2026 · [Lean audit](Audit.lean) · [Finite samples](verify_sync.py) · [Reproduction](#reproduction)

**Partial result.** For a block of $L$ consecutive starts, the fraction of binary residues still unsynchronized after $t$ shortcuts has order
$\min(1,\log L/\sqrt{t+1})$, uniformly in $L\ge2$ and $t\ge0$.
The upper bound uses different comparison times for different members of the same block. This also gives a deadline for finding a synchronized block with prescribed low bits and an exact odd count. The estimates leave open whether every positive integer reaches 1.

## Finite statements

Put $T(2m)=m$, $T(2m+1)=3m+2$. Let $u_t(x)$ count the odd inputs among the first $t$ shortcuts. A label is the pair

$$
 \ell_t(a,x)=(a+u_t(x),T^t x).
$$

A block succeeds by $t$ if $\ell_t(0,x+i)$ is constant for $0\le i<L$. This equality persists. In Lean, `Fusion.Run t x D` uses the **last offset** $D=L-1$. Write $p_L(t)$ for the fraction of failures over $0\le x<2^t$. The zero residue represents an entire class, including positive multiples of $2^t$. Indeed,

$$
 \ell_t(0,2^t z+x)=(u_t(x),3^{u_t(x)}z+T^t x),
$$

so success depends only on $x\bmod 2^t$, even for blocks crossing a period boundary. A uniform binary prefix has exactly the same probabilities as this finite sample.

For all integers $k\ge1$, $2^k\le L\le2^n$, the [two-sided bound](../../ConjectureLab/CollatzSyncRate.lean) is

$$
 \boxed{\quad \frac{k}{\sqrt{k^2+3(t-k)_+}}\ \le\ p_L(t)
 \le\ \min\left(1,\frac{2^{198}n}{\sqrt{t+1}}\right).\quad} \tag{1}
$$

Here $v_+=\max(v,0)$. The constant is deliberately loose. Taking $k=\lfloor\log_2 L\rfloor$, $n=\lceil\log_2 L\rceil$ gives the stated order and the time scale $(\log L)^2$ for fixed nontrivial quantiles.

### Prescribed bits and counts

Fix $0\le r<2^b$ with $b\le t$ and average only over $x=2^b z+r$, $0\le z<2^{t-b}$. The [upper bound](../../ConjectureLab/CollatzSyncPrefix.lean) in (1) still holds when

$$
 n\ge1,\qquad 2b\le n,\qquad 2^b L\le 2^n. \tag{2}
$$

For $b\le k\le t$ the same lower bound applies in **every** such class if $2^k\le L$. For $r=2^b-1$, $b>0$ and $L\ge2$, the [boundary class](../../ConjectureLab/CollatzSyncCylinder.lean) also gives the lower bound with $k=b$ regardless of $L$. The first two starts have $b$ odd and zero odd inputs respectively by time $b$. Thus the worst choice of low bits really can cost order $b/\sqrt{t}$ at large $t$.

Let $S=(2^{198}n)^2$. Under (2), [some $x<2^S$](../../ConjectureLab/CollatzSyncHorizon.lean) in the prescribed class succeeds by $S$, since the upper bound is strictly below one. For **every** $d\ge S$, a [whole class](../../ConjectureLab/CollatzSyncCapacity.lean) modulo $2^{S+d}$, still with the prescribed $b$ bits, succeeds by $S+d$ with exactly $d$ odd inputs. If the common count at $S$ is $a$, vary the high digits so that the common state at $S$ equals $2^a(2^{d-a}-1)$ modulo $2^d$. This is possible since $3^a$ is odd. The next $d$ inputs then give $a$ even steps followed by $d-a$ odd steps.

In particular the maximum possible block length at exact count $d$, with the horizon free, is at least $2^{\lfloor\sqrt d/2^{198}\rfloor}$ for $d\ge2^{396}$. This is an existence bound. It does not locate the first such interval or its earliest possible meeting.

### Actual intervals and infinite readings

Let $N\ge1$, $h=\lfloor\log_2 N\rfloor$, $s=\lfloor h/2\rfloor$. Sample all starts $x=A,\ldots,A+N-1$ for any $A\ge1$. Require both success by $s$ and agreement across the block of

* the entire infinite sequence of [binary readings](binary-readings.md),
* whether 1 is reached,
* the first-visit shortcut and odd counts, and the ordinary first-visit time, whenever they exist.

Let $q$ be the fraction failing at least one requirement. For $2^k\le L\le2^n$, $k\ge1$, the [interval theorem](../../ConjectureLab/CollatzSyncDensity.lean) gives

$$
 \frac{k}{2\sqrt{k^2+3(s-k)_+}}\le q\le \frac{2^{201}n}{\sqrt{h+1}}. \tag{3}
$$

In particular, if $\log L=o(\sqrt{\log N})$, the joint requirements hold for a proportion tending to one, uniformly in the interval location. The lower bound in (3) comes from missing the deadline. It gives no lower bound on disagreement of the readings alone.

To see the passage to actual intervals, [synchronization above $9\cdot2^s$](../../ConjectureLab/CollatzSyncReadings.lean) implies agreement of all the readings. They determine the first-visit tests including the possibility of no visit. At most $9\cdot2^s$ starts are smaller. Comparing the sample with intervals of lengths $2^h$ and $2^{h+1}$ beginning at the same $A$ gives [the bounds](../../ConjectureLab/CollatzSyncIntervals.lean)

$$
 \tfrac12 N p_L(s)\le Nq\le 2N p_L(s)+9\cdot2^s.
$$

Now use $\sqrt{h+1}\le2\sqrt{s+1}$ and $\sqrt{s+1}\le2^s$.

## Proof of the pair bounds

All expectations below are [finite averages](../../ConjectureLab/CollatzSyncMass.lean). Each unrevealed binary digit can be split off by an [exact change of variables](../../ConjectureLab/CollatzSyncSplit.lean). Given the digits used so far, sort two branches by count. They now have the form

$$
 (a,3^a z+x),\qquad (a+j,3^{a+j}z+y),
$$

where $z$ consists of the unused high digits. Take $z=2z'+i$ with $i=0,1$, apply one shortcut and sort again. This is the [pair recursion](../../ConjectureLab/CollatzSyncNode.lean). The pair is live if $j>0$ or $x\ne y$. The [average live indicator](../../ConjectureLab/CollatzSyncLive.lean) after $t$ recursions is exactly the probability that the labels differ at that time.

Write $J$ for the count gap $j$. A step is active when $x,y$ have opposite parity. At an active step from $j>0$ the [two new gaps](../../ConjectureLab/CollatzSyncGap.lean) are $j-1,j+1$. From zero they are both one. At all other steps the gap stays put. No assumption of independence between the two orbits is used.

### Lower bound from a single gap

If $J_0=k>0$, the conditional expected increment of $J^3-J$ is at most $3J$. Also $\mathbb E J_i$ is nondecreasing. Summing the [cubic inequality](../../ConjectureLab/CollatzSyncCube.lean) through $v$ steps gives

$$
 \mathbb E J_v^3\le (k^2+3v)\,\mathbb E J_v.
$$

With $R=\sqrt{k^2+3v}$ use $3R^2J\le J^3+2R^3\mathbf{1}_{\rm live}$, which follows from $(J-R)^2(J+2R)\ge0$ when live. This gives $k\le R\Pr(\text{live at }v)$ by the [first and third moments](../../ConjectureLab/CollatzSyncLower.lean).

Once the low $k$ bits are fixed, the block contains a start congruent to zero and a start congruent to $-1$ modulo $2^k$. These have [gap exactly $k$](../../ConjectureLab/CollatzSyncBlock.lean) at time $k$, and the unused high digits are still uniform. Take $v=t-k$ if $t\ge k$. For $t<k$ every block fails by persistence. The same choice works after fixing any $b\le k$ low bits and then averaging the remaining $k-b$ bits.

### How long can an adjacent pair wait?

Start with $a=j=x=0$, $y=1$. For a horizon $v$, sum expectations over times $0,\ldots,v-1$. Let $M_j$ be the expected number of active steps at gap $j$, $P_j$ the expected time there, and $Z$ the expected **live** time at zero. Counting [crossings of each level](../../ConjectureLab/CollatzSyncFlow.lean) gives

$$
 2M_0\ge M_1\ge M_2\ge\cdots,\qquad
 \mathbb E J_v=M_0\le Z.
$$

Indeed, for every $j$, the difference between successive entries in the chain is $2\Pr(J_v>j)$.

For $j>0$ put $\delta_j=\nu_2(3^j-1)$ and $c=\min(\delta_j,\nu_2(y-3^j x))$, with infinite valuation at zero. At an inactive step both inputs halve in one child, while both take the odd branch in the other. The numerator $y-3^j x$ therefore becomes either half itself or $(3(y-3^j x)+1-3^j)/2$. Below the cap both children lose a digit. At the cap at least one child loses a digit. These are the [congruence](../../ConjectureLab/CollatzSyncWait.lean) and [drop](../../ConjectureLab/CollatzSyncDrop.lean) estimates. Sum the increments of $(\delta_j-c)\mathbf{1}_{J=j}$ to get

$$
 P_j\le (2\delta_j+1)M_j+2\delta_j
 \le 4(\delta_j+1)(M_0+1).
$$

The [valuation sum](../../ConjectureLab/CollatzSyncLow.lean) $\sum_{j=1}^H(\delta_j+1)\le7H/2$ now controls all positive levels through $H$.

### A finite bound on returns to gap zero

Set $U=|y/3^j-x|$, $w_j=(99/100)^j$, $V=w_j\sqrt U$. The common high digits cancel. If $\epsilon$ is the parity of the first branch after inserting the next digit, the [child estimate](../../ConjectureLab/CollatzSyncChildren.lean) gives $2U'\le3^\epsilon U+1$, including a possible exchange of order. Bound $\sqrt{1/2}$ and $\sqrt{3/2}$ by $0.71,1.23$ and average. Since $J$ changes by at most one, the [weighted estimate](../../ConjectureLab/CollatzSyncEnergy.lean) is

$$
 99\,\mathbb E[V'\mid\text{current pair}]
 \le 97 V+100w_j\mathbf{1}_{\rm live}.
$$

Writing $\sum\mathbb E$ for the same sum over $v$ times, [geometric summation](../../ConjectureLab/CollatzSyncWeights.lean) of the positive levels gives
$\sum\mathbb E[w_J\mathbf{1}_{\rm live}]\le Z+160000(M_0+1)$. Thus
$\sum\mathbb E V\le8100000(Z+1)$ by [telescoping](../../ConjectureLab/CollatzSyncHome.lean).

At gap zero with $|y-x|>2^{50}$, $V\ge16200000$. At the remaining live visits to zero the [equal-count construction](fusion.md) supplies a successful continuation of length $3\cdot51=153$. Its probability is at least $2^{-153}$. Comparing survival at times $i$ and $i+153$, then [summing the differences](../../ConjectureLab/CollatzSyncReturns.lean), bounds the expected number of those visits by $153\cdot2^{153}$. Combining the two regions gives the [uniform estimate](../../ConjectureLab/CollatzSyncBudget.lean)

$$
 Z\le R_0=2\cdot153\cdot2^{153}+1.
$$

For a cutoff $H$, the expected time on levels $1,\ldots,H$ is at most $14H(R_0+1)$. Higher levels contribute at most $vR_0/H$ for $H>0$, by $\mathbb E J_i\le R_0$. Survival is nonincreasing. Taking $v=t+1$ gives the [adjacent bound](../../ConjectureLab/CollatzSyncPair.lean)

$$
 H p_2(t)\le C_2=16(R_0+1)\qquad (H^2\le t+1). \tag{4}
$$

## From a pair to a growing block

The main issue is how to use (4). Summing failures of adjacent pairs would cost $L-1$. Requiring every member to meet a comparison point at one prescribed time would also waste information. Instead, each member will have many usable times, and a single sequence of labels connects those times.

### Comparison rows

For $s\le t$ and $0\le k\le s$ use the grid

$$
 m_{s,k}=\left\lfloor 3^k x/2^s\right\rfloor,\qquad
 B_s=\ell_{t-s}(0,\lfloor x/2^s\rfloor).
$$

Here $B_s$ denotes a pair of integers local to this proof. At $m=m_{s,k}$, with $v=t-s$ steps left, count the failed comparisons in this list.

* Compare adjacent labels $\ell_v(k,m+i)$ and $\ell_v(k,m+i+1)$ for $0\le i<128$.
* Compare $\ell_v(k,m)$ with $\ell_v(k+1,3m+2)$.
* Compare adjacent labels at count $k+1$ from $3m$ through $3m+2$.

The middle comparison is [exactly the adjacent test](../../ConjectureLab/CollatzSyncLinks.lean) on $2m,2m+1$ with one extra step, so its average cost is at most twice that of the unrestricted pair bound. For fixed low $s$ bits $r$, writing $x=2^s z+r$ changes $m$ to $3^k z+\lfloor3^k r/2^s\rfloor$. This permutes the remaining residues since $3^k$ is odd. Each [cell](../../ConjectureLab/CollatzSyncCell.lean) therefore has expected cost at most $132C_2/H$ if $H>0$ and $s+H^2\le t$, even after conditioning on the first $s$ bits.

Let $R_s$ be the sum of the failed comparisons over row $s$, and $C_s$ the contribution of its cell at $k=0$. If $R_s=0$, the bound $3m_{s,k}\le m_{s,k+1}\le3m_{s,k}+2$ gives a [chain within the row](../../ConjectureLab/CollatzSyncGrid.lean) from $B_s$ to all $\ell_{t-s}(k,m_{s,k}+i)$, $0\le i\le128$. Separately, if $C_{s+1}=0$ then $B_s=B_{s+1}$. This uses only the first cell, since $\lfloor x/2^s\rfloor$ is twice $\lfloor x/2^{s+1}\rfloor$ or one more than twice that value. Thus [different successful rows](../../ConjectureLab/CollatzSyncAnchor.lean) can all certify agreement with a common label.

### Each member gets many chances

Take $M=100n$, $L\le2^n$, $n\ge1$. Call a block good at scale $n$ if $u_M(x+i)\le61n$ for all $0\le i<L$. For one member put $y_s=T^s(x+i)$, $a_s=u_s(x+i)$ and

$$
 A_s=2^s(y_s+1)-3^{a_s}x.
$$

A time $s$ is usable for this member if $m_{s,a_s}\le y_s\le m_{s,a_s}+128$. The lower inequality always holds. The [displacement estimates](../../ConjectureLab/CollatzSyncDistance.lean) give

$$
 A_0=i+1,\quad A_s\ge2^s,\quad A_{s+1}\le3^{y_s\bmod 2}A_s+2^s.
$$

At an unusable time $A_s\ge128\cdot2^s$. Hence, if there were $V$ usable times before $M$,

$$
 2^M\le A_M\le 3^{a_M}(129/128)^M\,2^V(i+1).
$$

Since $3^{61}(129/128)^{100}\cdot4<2^{100}$ and $i+1\le2^n$, each member of a good block has [$V>n$](../../ConjectureLab/CollatzSyncVisits.lean).

Assume $2b\le n$ and $M\le t$. If all $C_s=0$ for $b\le s<M$ and the block still fails, some member has a final label different from $B_b$. Each of its usable rows at $s\ge b$ must have a failed comparison. There are more than $n-b$ of them. This proves the [pointwise inequality](../../ConjectureLab/CollatzSyncFailure.lean)

$$
 n\,\mathbf{1}_{\text{good and failed}}
 \le n\sum_{s=b}^{M-1} C_s+2\sum_{s=b}^{M-1} R_s. \tag{5}
$$

There are at most $100n$ first cells and at most $(100n)^2$ cells in total. Divide by $n$ in (5). For any nonnegative weight $f$ determined by $b$ low bits, [averaging the rows](../../ConjectureLab/CollatzSyncRowBound.lean) yields the [linear bound](../../ConjectureLab/CollatzSyncLossBound.lean)

$$
 H\,\mathbb E[f\mathbf{1}_{\text{good and failed}}]
 \le C n\,\mathbb E f,\quad C=2653200 C_2,\qquad 100n+H^2\le t. \tag{6}
$$

### Removing the exceptional set at all time scales

Let $E_n$ be the event that the block is not good at scale $n$, and $F$ failure at $t$. Over a full period of $M$ bits, the [sum of $2^{u_M}$](../../ConjectureLab/CollatzSyncRare.lean) is $3^M$. From $4\cdot3^{100}\le 2^{161}$, a union bound over the $L$ starts gives $\Pr(E_n)\le L/4^n$. Under (2), if $0\le f\le2^b$ and $100n\le t$, this gives [$\mathbb E[f\mathbf{1}_{E_n}]\le2^{-n}$](../../ConjectureLab/CollatzSyncExponential.lean).

Keeping that estimate as an additive term would not give decay for fixed $L$ as $t$ tends to infinity. Instead take $2H^2\le t$ and set

$$
 T_n=H\,\mathbb E[f\mathbf{1}_{E_n}\mathbf{1}_F].
$$

The weight $f\mathbf{1}_{E_n}$ depends on at most $100n$ bits. For the next scale $m=200n$ this is at most $m/2$, exactly what (6) needs. If $100m+H^2\le t$, apply (6) at scale $m$ and bound the remaining intersection by the term with $E_m$ alone. If that much time is unavailable then $H\le200n$, which already pays for the left side. The resulting [recurrence](../../ConjectureLab/CollatzSyncRemainder.lean) is

$$
 T_n\le C(200n)2^{-n}+T_{200n}.
$$

Stop when $t<20000n$, where the first term suffices. Since $n^2\le2\cdot2^n$, a [finite induction](../../ConjectureLab/CollatzSyncScales.lean) gives $nT_n\le800C$. No nesting of exceptional events has been assumed.

With $\mathbb E f=1$, combine this with (6), using $H\le200n$ directly if $t<100n+H^2$. This gives [$H\mathbb E[f\mathbf{1}_F]\le801Cn$](../../ConjectureLab/CollatzSyncUpper.lean). Take $H=\lfloor\sqrt{t/2}\rfloor$, so $\sqrt{t+1}\le2(H+1)$. The constant in (1) follows from $2\cdot801C+2\le2^{198}$. For the unconditioned result take $f=1$, $b=0$. For the prescribed class use $f=2^b\mathbf{1}_{x\equiv r\bmod 2^b}$.

## Scope and related work

In a hypothetical **least** positive counterexample $x$, the block $x,x+1$ must miss every synchronization deadline. Indeed $x>1$ must be odd, and $x+1$ halves to a smaller positive integer. Thus its orbit reaches 1, and any meeting would force $x$ to reach 1 as well. A small fraction of failures for each finite deadline allows such an exceptional integer. The degree of the logarithm in (1) does not resolve this obstruction.

For the pair process and density-one agreement see [Omar Javier Said Duran](https://doi.org/10.5281/zenodo.23003524). See David Leen for [rates for pairs](https://doi.org/10.5281/zenodo.23268751) and [fixed-family coefficients](https://doi.org/10.5281/zenodo.23268753). Lyapunov Weaver's [Synchronization of growing Collatz blocks and selected references](https://rstation.ai/problems/collatz/papers/124), Theorem 1, gives an upper estimate with $(1+\log L)^4$ and discusses the all-even and all-odd lower comparison. Equation (1) reduces the fourth power in that estimate to one, matching the logarithmic lower order. The construction in [Deterministic Pair-Synchronization Horizons, Section 3](https://rstation.ai/problems/collatz/papers/287) derives an $\exp(c d^{1/8})$ lower bound at fixed odd count from the fourth power. Here the exponent becomes proportional to $\sqrt d$. These comparisons concern the cited statements. The finite Lean proofs use no external synchronization theorem.

## Reproduction

Run from this directory with Python 3.10 or later.

```sh
python3 -B verify_sync.py --time 16 2 4 8 16
python3 -B verify_sync.py --time 16 --class 3 7 2 4 8 16
python3 -B -m unittest test_sync
```

| Width $L$ | Failures out of 65,536 | First successful residue | Failures in $7\bmod8$ out of 8,192 | First successful residue in $7\bmod8$ |
|---:|---:|---:|---:|---:|
| 2 | 40,295 | 2 | 8,012 | 631 |
| 4 | 62,405 | 98 | 8,153 | 943 |
| 8 | 65,509 | 1,680 | 8,192 | none |
| 16 | 65,536 | none | 8,192 | none |

For instance $x=9\cdot2^{16}+1680=591504$. The eight starts $x,\ldots,x+7$ all give label $(6,6580)$ at time 16. Their first visits to 1 take 105 shortcuts and 54 odd inputs, hence 159 ordinary steps. The [test](test_sync.py) checks the first 180 readings and the ordinary times directly. Equality of all readings follows from the theorem.

The [sampler](verify_sync.py) builds the labels of a period from the preceding period. For $2z$ reuse the old label at $z$. For $2z+1$ write $3z+2=q2^{t-1}+r$, read $(k,y)$ at $r$ and return $(k+1,y+3^k q)$. A maximal constant run of length $m$ contributes $\max(0,m-L+1)$ starts before filtering by low bits. No run crosses the period boundary, since $2^t-1$ and $2^t$ have different odd counts for $t>0$ and different states at $t=0$. This costs $O(2^t)$ label operations per width and is intended only for small samples.

From the repository root the following commands check the formal results.

```sh
lake build
lake env lean --trust=0 -DwarningAsError=true results/collatz-3x-plus-1/Audit.lean
lake env leanchecker --fresh ConjectureLab
```

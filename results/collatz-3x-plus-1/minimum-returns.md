# Repeated odd parts of the least restored images

14 December 2026 · [Lean audit](Audit.lean) · [Integer calculation](verify_minimum.py) · [Tests](test_minimum.py)

Write $T(2x)=x$, $T(2x+1)=3x+2$. For $x>0$ let $F(x)=3x+2^{\nu_2(x)}$. At each depth $d\ge0$ define

$$
 m_d=\min_{x\ge1}F^d(x)=2^{t_d}y_d,\qquad 2\nmid y_d,\qquad Q_d=m_d/3^d.
$$

The depth counts odd inputs. For any start attaining $m_d$, its shortcut orbit reaches $y_d$ at time $t_d$ after exactly $d$ odd inputs. All minimizing starts give the same pair $(t_d,y_d)$. There is no requirement to keep the same start as the depth changes.

**Results.** For each $r=2,\ldots,10$ the following are equivalent.

* Every positive orbit repeats a state.
* For every $N$ there are $r$ different depths $d\ge N$ with equal $y_d$.

The target can depend on $N$. This criterion allows additional cycles. For the **full Collatz conjecture** it would suffice to show that for arbitrarily large $D$ some target occurs at least $D/163$ times among $y_0,\ldots,y_{D-1}$. We have not established either the recurrence or the required frequency.

We also characterize positive upper frequency by a bound on first-entry times. This explains how much more the frequency hypothesis requests than the existence of individual returns.

## How the minimum changes

Since $F^d(x)\ge3^d x$, a candidate $\le3^d M$ can be certified by checking only $0<x<M$. Applying $F$ to a minimizer provides a candidate at the next depth. Since $F(z)>3z$,

$$
 3m_d<m_{d+1}\le F(m_d)=2^{t_d}(3y_d+1),\qquad
 1<\frac{Q_{d+1}}{Q_d}\le1+\frac1{3y_d}. \tag{1}
$$

We have $Q_0=y_0=1$. Every $y_d$ is prime to three, since the last application of $F$ adds a power of two to a multiple of three. If $t_{d+1}\ge t_d$, dividing the first inequalities by $2^{t_d}$ leaves exactly one integer for the middle term. The minimum follows the old orbit to its next odd state. Conversely, if $m_{d+1}=F(m_d)$, the exponent of two increases. At every strict change $m_{d+1}<F(m_d)$, write $s=t_d-t_{d+1}>0$. Then

$$
 2^s\,3y_d<y_{d+1}<2^s(3y_d+1),\qquad y_{d+1}>6y_d. \tag{2}
$$

[Definition and cutoff](../../ConjectureLab/CollatzMinimumImage.lean) · [Logarithmic cost](../../ConjectureLab/CollatzMinimumLevels.lean) · [Change of image](../../ConjectureLab/CollatzMinimumSwitch.lean)

## Why escape would separate the targets

For $d>0$, $1/Q_d$ is the largest of the weights $3^d/F^d(x)$. By the [harmonic limit theorem](harmonic.md), its limit $g_*$ is the largest [balance weight](balance.md) $g(x)$, and $g_*>0$ exactly when there is an escaping orbit.

Suppose $g_*>0$. Fix $k$ with $2^{-k}\le g_*$. At all sufficiently large depths, a minimizing source can be chosen below $2^k$ with $g(x)=g_*$. Indeed the peak is strictly above its limit at each positive depth, and the set of active sources with weight above $g_*$ eventually consists exactly of primitive heads with $g(x)\ge g_*$. Thus on a whole tail

$$
 g_*=\frac{3^d}{2^{t_d}}g(y_d).
$$

Equal targets on that tail force equal multipliers, hence equal depths by unique factorization. The argument allows multiple maximizing sources.

[Separation and unboundedness](../../ConjectureLab/CollatzMinimumSeparation.lean)

## Why absence of escape forces ten visits

Let $S_D$ be the set of distinct targets before depth $D$, and choose $k$ with $32^k\le Q_D<32^{k+1}$. All sources realizing these targets at the indicated minima are below $32^{k+1}$. For $j\ge k$, we claim

$$
 \#\{y\in S_D:y<32^{j+1}\}\le65(5j+1)(243/8)^j. \tag{3}
$$

Use the late-arrival argument from [rStation paper 229, §5](https://rstation.ai/problems/collatz/papers/229). For a finite set $I$, put $R=T^L(I)$. At most $(L+1)|R|$ points of $I$ can be reached from $I$ in times at least $L$, even with no upper time bound. Each such path has already passed through $R$ and meets $R$ again within $L$ steps of the target. For a target outside $R$, record the last point of $R$ before it and the remaining distance to the next visit to $R$. Determinism recovers the target from these data. For a target in $R$ use the target itself and distance zero.

Take $I=[0,32^{j+1})\cap\mathbb N$ and $L=5j$. The [parity compression bound](../../ConjectureLab/CollatzCompression.lean) gives $8^j|R|\le64\cdot243^j$. To apply it, retain one input per image and split at $3j$ odd steps. The two terms after multiplication by $8^j$ are bounded by $32\cdot216^j$ and $32\cdot243^j$. Since $t_d\ge d$, at most $5j$ earlier depths remain, giving (3).

Summing the contribution of the intervals $[31^j,31^{j+1})$, $j\ge k$, bounds the reciprocal sum of the distinct targets there by the finite constant

$$
 B=\sum_{j\ge0}65(5j+1)(243/248)^j.
$$

Below $31^k$ the targets lie in two residue classes modulo six. Each class contributes at most $1+(1+k\log31)/6$ by isolating its first term and comparing the rest with the harmonic sum. In particular

$$
 3\sum_{y\in S_D}1/y\le 7+k\log31+3B.
$$

For $0\le N\le D$, put $c_y(N,D)=\#\{N\le i<D:y_i=y\}$. Taking logarithms in (1), then charging the first nine occurrences of each distinct target separately, gives

$$
 \begin{aligned}
 3k\log32&\le3\log Q_D\le\sum_{i<D}1/y_i\\
 &\le N+9\sum_{y\in S_D}1/y+\sum_{y\in S_D}\frac{(c_y(N,D)-9)_+}{y}.
 \end{aligned}
$$

Thus the last sum is at least $3k\log(32/31)-N-21-9B$. Without escape, $Q_D\to\infty$, so this sum tends to infinity for every fixed $N$. This proves the tenfold recurrence. If there is escape, the sum is identically zero on every sufficiently late tail by separation.

[Late visits](../../ConjectureLab/CollatzMinimumReturn.lean) · [Counting](../../ConjectureLab/CollatzMinimumCover.lean) · [Tail](../../ConjectureLab/CollatzMinimumTail.lean) · [Residue classes](../../ConjectureLab/CollatzMinimumResidues.lean) · [Excess visits](../../ConjectureLab/CollatzMinimumExcess.lean) · [Equivalence](../../ConjectureLab/CollatzMinimumRecurrence.lean)

## An arithmetic bound on the number of visits

Choose integers $a\ge0$, $b>0$ with $2^a\le3^b$. Put $\delta=b\log3-a\log2$ and
$$
 z_d=b\log Q_d+\delta d=(bt_d-ad)\log2+b\log y_d .
$$
By (1), $z_d$ is strictly increasing. On any fixed target, distinct $z_d$ differ by at least $\log2$. Packing them in $[z_N,z_D]$ proves, for every $N\le D$ and every $y$,

$$
 (c_y(N,D)-1)\log2
 \le b\log(Q_D/Q_N)+\delta(D-N). \tag{4}
$$

Take $a=84$, $b=53$. The comparison $2^{84}<3^{53}$ is exact. The logarithm bounds in Mathlib give

$$
 53\log3-84\log2+\frac{53}{24576}
 \le\frac{\log2}{163}-\frac1{250000}.
$$

Consequently, if $D\le163c_y(0,D)$, then
$$
 \frac{D}{250000}+53\frac{D}{24576}\le\log2+53\log Q_D. \tag{5}
$$

A positive start $x\ge8192$ that never drops below itself has $Q_D\le xe^{D/(3x)}$ by the [image bound](linear-scan.md#a-single-start-with-no-descent). Hence (5) requires $D/250000\le\log2+53\log x$. Success at arbitrarily large depths rules out such a start. Strong induction using the [smaller starts](tally.md) then gives the full conjecture.

A finite version of (5) also gives a deadline. If $10^7(k+1)\le D$ and some $y$ satisfies $D\le163c_y(0,D)$ at that same depth, every positive $x<2^k$ enters $[1,8192)$ in fewer than $2D+k$ shortcuts. Indeed, since $F^d(x)\le4^d x$, the odd endpoint after $d\le D$ odd inputs occurs before that deadline. If no state is below $L>0$ by then, the factor $1+1/(3u)$ at each odd input $u$ gives
$$
 \log Q_D\le\log(F^D(x)/3^D)\le\log x+D/(3L)< k\log2+D/(3L). \tag{6}
$$
For $L=8192$ this contradicts (5) at the stated depth. The constants in this finite version are conservative.

[Spacing](../../ConjectureLab/CollatzMinimumLattice.lean) · [Sufficient frequency](../../ConjectureLab/CollatzMinimumFrequency.lean) · [Odd clock](../../ConjectureLab/CollatzMinimumHeights.lean) · [Deadline](../../ConjectureLab/CollatzMinimumDeadlines.lean)

## What positive frequency entails

The following four conditions are equivalent. The constants need not be the same in different conditions.

1. For some integer $r\ge1$ and arbitrarily large $D$, some $y$ satisfies $D\le r c_y(0,D)$.
2. For some integer $r\ge1$ and **one fixed** $y$, arbitrarily large $D$ satisfy $D\le r c_y(0,D)$.
3. For some $c>0$ and arbitrarily large $D$, $\log Q_D\ge cD$.
4. For some integers $L,s>0$ and arbitrarily large $k$, every positive $x<2^k$ enters $[1,L)$ in fewer than $sk$ shortcuts.

Conditions 1, 3 and 4 remain equivalent with “arbitrarily large” replaced throughout by “all sufficiently large”. Condition 1 still allows $y$ to vary. The equivalences alone provide no constants and leave the assertions open.

**From counts to growth and back.** Let $h=D-N$. Choose $a,b$ as in (4) with $\delta<\log2/(2r)$. Such pairs exist by applying the [smooth prefix theorem](../../ConjectureLab/CollatzSmoothPrefixes.lean) to a large power of three with a prescribed quotient $2^j$ by $2^i3^u$. Cancelling $3^u$ gives $1\le3^b/2^{i+j}<1+2^{-j}$. Now (4) for $h\ge4r$ and $h\le r c_y(N,D)$ implies
$$
 \log(Q_D/Q_N)\ge\frac{\log2}{4rb}\,h.
$$
Conversely, if $\log(Q_D/Q_N)\ge ch$, choose an integer $L>1/c$. By (1),
$$
 3ch\le\sum_{N\le i<D}1/y_i\le\sum_{y<L}c_y(N,D)+h/L.
$$
Thus some $y<L$ satisfies $h\le L^2 c_y(N,D)$. For an unbounded sequence of prefix lengths we can keep one of these finitely many targets on an unbounded subsequence.

**From growth to first entry.** Choose an integer $s>2/c$. For $sk\le D\le 2sk$, growth as in condition 3 contradicts (6) with $L=s$. The deadline $2D+k$ is at most $(4s+1)k$. Take $k=\lfloor D/s\rfloor$ for the subsequence statement, or $D=sk$ for the eventual statement.

**From first entry to growth.** Condition 4 forces every orbit to repeat. An escaping orbit would have a tail above $L$, and applying condition 4 to the start of that tail gives a contradiction. The orbits from the finite interval $[1,L)$ are therefore bounded by one constant $B>0$. So after entry every odd input contributes a factor at least $1+1/(3B)$. A minimizing start at depth $D\ge(s+1)k$ either starts at or above $2^k$ or has at least $k$ such factors after entry. This gives
$$
 \log Q_D\ge k\min\{\log2,\log(1+1/(3B))\}.
$$
Choose $D=(s+1)k$ for an unbounded subsequence, or $k=\lfloor D/(s+1)\rfloor$ for all large depths.

[Approximations](../../ConjectureLab/CollatzMinimumApproximation.lean) · [Arbitrary intervals](../../ConjectureLab/CollatzMinimumWindow.lean) · [Small targets](../../ConjectureLab/CollatzMinimumConcentration.lean) · [Fixed target](../../ConjectureLab/CollatzMinimumFixed.lean) · [After entry](../../ConjectureLab/CollatzMinimumBounded.lean) · [Rounding](../../ConjectureLab/CollatzMinimumScale.lean) · [Equivalences](../../ConjectureLab/CollatzMinimumEquivalence.lean)

## A change away from an odd part of one

The first change is at $d=11$. Lean checks $m_d=4^d$ for $0\le d\le11$ and $m_{12}=2^{16}\cdot233$ from 27. The [finite calculation](verify_minimum.py) with cutoff $2^{22}$ finds 22 strict changes among the first 213 transitions. At the first 21 of them $y_d=1$. At the last one $y_{212}=7$.

| Start | $F^{212}(x)$ | $F^{213}(x)$ |
| ---: | ---: | ---: |
| 3,542,887 | $7\cdot 2^{355}$ | $176\cdot 2^{352}$ |
| 3,732,423 | $7381\cdot 2^{345}$ | $173\cdot 2^{352}$ |

Here $168<173<176$ in (2). Lean checks the two paths and the reversal of order. The global minimality of the two winning entries at these depths comes from the integer calculation. Thus restricting changes to powers of two would miss a case.

For reproduction, the program starts with odd sources only since $F(2x)=2F(x)$. It merges equal images within batches and keeps the smallest start. Once an image reaches $2^{22}3^d$ it can be discarded permanently by (1) applied to the individual trajectory. At every displayed depth the winning value is strictly below the cutoff. The tests also compare the minima with inverse costs through depth 10.

[Lean cutoff check](../../ConjectureLab/CollatzMinimumCheck.lean) · [Examples](../../ConjectureLab/CollatzMinimumExamples.lean)

    python3 results/collatz-3x-plus-1/verify_minimum.py 22 213 --all
    python3 -m unittest discover -s results/collatz-3x-plus-1
    lake build
    lake env lean --trust=0 -DwarningAsError=true results/collatz-3x-plus-1/Audit.lean
    lake env leanchecker --fresh ConjectureLab

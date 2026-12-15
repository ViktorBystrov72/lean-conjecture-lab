# First visits from binary lengths three indices apart

15 December 2026 · [Lean audit](Audit.lean) · [Integer implementation](verify_binary.py) · [Reproduction](#reproduction)

**Partial result.** A local comparison of binary lengths detects the exact odd depth of the first visit to 1. The last reading needed for that decision is optimal at every depth. Arbitrarily long intervals can also have identical *infinite* sequences of readings. Neither statement proves that every positive start reaches 1.

## The two readings

Write $T(2m)=m$, $T(2m+1)=3m+2$, and let $u_t(x)$ count odd inputs in the first $t$ shortcuts. For $x>0$ define

$$
F(x)=3x+2^{\nu_2(x)},\qquad W_a=F^a(x),\qquad P_a=\lfloor\log_2 W_a\rfloor.
$$

All indices start at zero. For $d\ge0$ use the readings

$$
 B_0=\lfloor\log_2(16x/9)\rfloor,\quad
 B_1=\lfloor\log_2(16x/3)\rfloor,\quad B_{a+2}=P_a+4.
$$

Both initial divisions may be rounded down before taking the binary logarithm. Every difference $B_{d+1}-B_d$ is 1 or 2, including the [initial transitions](../../ConjectureLab/CollatzDualStart.lean). At every depth, including zero and one,

$$
 \boxed{\quad B_{d+3}=B_d+6\quad\Longleftrightarrow\quad W_d=2^{B_d}.\quad} \tag{1}
$$

In fact $W_d=2^t$ holds exactly when (1) succeeds and $t=B_d$. From the first success onwards every comparison succeeds. If the **first** success is at $d$, then the first visit takes $B_d$ shortcuts and $B_d+d$ ordinary steps. The unpadded form is

$$
 P_{a+3}=P_a+6\quad\Longleftrightarrow\quad W_{a+2}=2^{P_a+4}.
$$

Thus the whole decision at a proposed odd depth $d$ needs readings only through $d+3$, or restored images through $W_{d+1}$. The optimality statement below concerns algorithms given **only the readings**. With the full integers one can check $W_d$ for a power of two directly.

For example, $x=27$ first succeeds at $d=41$, with $B_{41}=70$. Its ordinary time is 111. A finite prefix with no success gives no verdict on an infinite orbit.

[Position increments](../../ConjectureLab/CollatzDualStride.lean) · [Unpadded form](../../ConjectureLab/CollatzDualTriple.lean) · [Padded form](../../ConjectureLab/CollatzDualSignal.lean) · [First visit](../../ConjectureLab/CollatzDualClock.lean)

## Why a binary length gives a ternary position

Put $h(x)=\lfloor\log_3 x\rfloor$. Read the leading ternary digit of $v_t=T^t x$ and write $A_t$ for the number of ones at indices $0,\ldots,t-1$. The [leading digit identity](trits.md) and the [restoration identity](partners.md) give

$$
 A_t+h(v_t)=h(x)+u_t(x),\qquad W_{u_t(x)}=2^t v_t.
$$

More generally for $0\le a\le u_t(x)$,

$$
 \left\lfloor W_a/2^t\right\rfloor
 =\left\lfloor v_t/3^{u_t(x)-a}\right\rfloor. \tag{2}
$$

Take a cut $s\le t$ with $u_s(x)=a$. Restore the first $s$ steps and use the binary and ternary [prefix identity](prefixes.md) on the remaining $t-s$ steps. For $a>u_t(x)$ we have $W_a\ge 2^t$ and $A_t<h(x)+a$. Hence at **every** cut

$$
 P_a<t \quad\Longleftrightarrow\quad h(x)+a<A_t.
$$

Number the leading ones from zero. The one numbered $h(x)+a$ is exactly at index $P_a$. For $0\le i\le h(x)$ the one numbered $i$ is at $\lfloor\log_2(x/3^{h(x)-i})\rfloor$, by dividing the two sides of (2) with $a=0$ by $3^{h(x)-i}$ and taking floors.

At $t=P_a$ the odd count is $a+h(v_t)$. If $W_a=2^t+z$, then $0\le z<2^t$ and

$$
 v_t=T^t W_a=3^{u_t(z)}+T^t z,\qquad h(v_t)=u_t(z). \tag{3}
$$

The first equality follows by restoring through the cut with $a$ odd inputs and then removing the same powers of two. For the second, $2^t+z$ and $z$ have the same first $t$ parities. Use $T(0)=0$ in (3).

[Grid and comparison](../../ConjectureLab/CollatzDualGrid.lean) · [Positions](../../ConjectureLab/CollatzDualPositions.lean) · [Remainder](../../ConjectureLab/CollatzDualRead.lean)

### The four steps before a visit

Apply the position formulas to $16x$. Its first four steps halve back to $x$. The one numbered $h(16x)-2+d$ is at $B_d$, since $h(16x)\ge2$ and $F$ commutes with doubling. Leading twos cannot be adjacent. If $B_{d+3}=B_d+6$, three gaps of length two give the six digits `121212`. By the [two-observation test](trits.md#two-observations-and-a-clock) the state after the first of these digits is 2 or 8. Four steps from the start of the window therefore give 1.

Conversely the only possible starting states four shortcuts before a visit to 1 are $1,4,5,16$. All four give the six digits `121212` and a one at the next position. In either direction a window starting at $t$ contains two leading ones in its first four inputs. If it starts at $B_d$, the digit count at $t+4$ forces exactly $d$ odd inputs, hence $F^d(16x)=2^{t+4}$.

If instead we start with $W_d=2^t$, the path from $16x$ to 1 at $t+4$ has $d$ odd inputs. Counting the two leading ones in the last four inputs back from that visit places the one numbered $h(16x)-2+d$ at $t$. This proves (1). The [first power of two](../../ConjectureLab/CollatzDelayClock.lean) fixes both first-visit clocks.

[Terminal states](../../ConjectureLab/CollatzDualWindow.lean) · [Two extra positions](../../ConjectureLab/CollatzDualStart.lean)

## Computing the first mismatch

For the [first-mismatch rule](mismatch.md), take its schedule $p,u,q,v$ and maximizing shift $w$. Define

$$
 Q_a=\left\lfloor
 \frac{(h(x)+\lfloor wu/p\rfloor+a+1)p-1}{u}
 \right\rfloor.
$$

Let $j$ be the first different ternary input, and put $a_*=A_j-h(x)>0$. Then

$$
 Q_a=w+P_a\quad (0\le a<a_*),\qquad
 Q_{a_*}=w+j,\qquad P_{a_*}=j+1.
$$

Indeed $r_i=\lfloor iu/p\rfloor$ through $p$ counts reference ones. Up to the first disagreement $r_{w+i}=r_w+A_i$ for $i\le j$. The missing one at $j$ comes one step later because a two forces a one. Inverting the reference count through this place gives $Q_a$. The matching positions before the first difference all lie strictly below $j$ on the original orbit.

This gives an alternative scan using only $F$ and integer division until the first excess $w+P_a>Q_a$. Recover the selected palindrome length at index $w+P_a$ by the modular test in [the original rule](mismatch.md#computing-the-indices). Equation (3) recovers its exit and odd count from the binary remainder. The short program traverses that remainder only after locating the mismatch.

[Reference positions](../../ConjectureLab/CollatzDualReference.lean) · [First discrepancy](../../ConjectureLab/CollatzDualDisagreement.lean) · [Integer formula](../../ConjectureLab/CollatzDualInverse.lean)

## The last reading is necessary

Fix an odd depth $d\ge0$, an interval width $m\ge1$, and a delay $n\ge0$. There are arbitrarily large $t$ and starts $x$ with first-visit clocks $(t,d)$ such that, for **every** $1\le i\le m$,

* $x+i$ has exactly the readings of $x$ through index $d+2$ inclusive.
* At $d+3$ the reading of $x+i$ is one less than that of $x$.
* If $x+i$ ever reaches 1, its first clocks $(s,k)$ satisfy $s>t+n$ and $k>d+n$.

Thus no rule on the prefix through $d+2$ can decide whether the first visit uses exactly $d$ odd inputs. This holds even when the unknown start is promised to be one of two consecutive integers. The unbounded finite delay gives no escaping orbit.

### Construction

Take $b\ge2$ with $3^d\mid 2^b+1$ and put

$$
 t=d+b,\qquad x=2^d\frac{2^b+1}{3^d}-1,\qquad
 R=(3+3^d)^{d+n}3^d(m+1).
$$

A sufficient size condition is

$$
 (3^{d+2}+1)R<2^t. \tag{4}
$$

Every $b=(2w+1)3^d$ satisfies the divisibility requirement. Start with $2^{2w+1}\equiv -1\bmod 3$ and cube repeatedly, using $a^3+1=(a+1)(a^2-a+1)$. The first $d$ inputs from $x$ are odd and lead to $2^b$, followed by $b$ halvings. No earlier power occurs on the restored clock.

For $y=x+i$ to the right, write $3^d F^j(y)=2^t3^j+c_j$. Then

$$
 c_0=2^d+3^d(i-1),\qquad
 c_{j+1}=3c_j+3^d 2^{\nu_2(c_j)}.
$$

In fact $0<c_j\le(3+3^d)^j3^d(m+1)\le R<2^t$ through $d+n$. The recurrence and the bounds follow together by induction. Whenever $0<c_j<2^t$, the power of two dividing $F^j(y)$ is exactly the one dividing $c_j$. The remainder $z_i=c_d/3^d$ is a positive integer independent of $b$. In particular

$$
 F^d(x+i)=2^t+z_i,\qquad 0<z_i<2^t.
$$

For $x$ itself, $3^d F^j(x)$ is below or equal to $2^t3^j$ through $j=d$, by $F^d(x)=2^t$ and $F(v)\ge 3v$. The deficit is at most $3^{d+j}\le R$ by $3^d(x+1)=2^t+2^d$. At index $d+2$ these estimates already give a common reading of $t+4$.

[Odd run](../../ConjectureLab/CollatzDualSeed.lean) · [Error estimate](../../ConjectureLab/CollatzDualTail.lean) · [Both sides](../../ConjectureLab/CollatzDualBounds.lean) · [Exact recurrence](../../ConjectureLab/CollatzDualCarry.lean)

### Earlier readings

At index $a<d+2$, put $j=\max(a-2,0)$ and $h=d+\max(2-a,0)$, so $j<h$. For any start $y$ in the interval, the test $B_a(y)<s$ is precisely

$$
 16\cdot3^d F^j(y)<2^s3^h.
$$

Its left side is within $16R$ of $2^{t+4}3^j$. The centre and threshold are unequal because $j<h$. If $2^s\le16R$, (4) puts the entire interval strictly above the threshold. Otherwise their distance is a positive multiple of $2^{\min(s,t+4)}>16R$. Hence all readings agree through $d+2$.

For $0\le j\le n$,

$$
 2^t3^j < F^{d+j}(x+i) < 2^t(3^j+1).
$$

No power of two lies in this interval. Such powers persist once attained, so the neighbours have not succeeded by depth $d+n$. Strict increase of binary positions and $3^n\ge2^n$ give the shortcut delay. At $d+3$ the two possible readings after $t+4$ are $t+5$ and $t+6$. Only $x$ takes the latter.

[Separation](../../ConjectureLab/CollatzDualSeparate.lean) · [Common readings](../../ConjectureLab/CollatzDualTube.lean) · [Delay](../../ConjectureLab/CollatzDualNeighbors.lean) · [Final difference](../../ConjectureLab/CollatzDualSharp.lean) · [Quantifiers and impossibility](../../ConjectureLab/CollatzDualFamily.lean)

### Ordinary delay

There is also a bound in terms of the actual remainder. Set $B=1+\lfloor\log_2 z_i\rfloor$. Whenever the neighbour has a first visit,

$$
 2(k-d)>t-B,\qquad (s+k)-(t+d)>\frac54(t-B).
$$

Indeed (3) shows $u_t(x+i)=d+u_t(z_i)$. The positive remainder implies that no restored power has been reached by depth $d$. Hence $s>t$ and $k\ge u_t(x+i)$. Restoration on $z_i$ gives $2^t\le4^{u_t(z_i)}z_i$. Finally $2^s\ge3^{k-d}2^t$ and $3^2\ge2^3$ give $2(s-t)\ge3(k-d)$.

[Delay from a remainder](../../ConjectureLab/CollatzDualLength.lean)

For $d=3$, $b=27$, $m=5$ and $n=0$, (4) reads $1067256000<1073741824$. Direct computation gives the following first visits.

| Start | $B_0,\ldots,B_6$ | Remainder | Shortcuts | Odd inputs | Ordinary steps |
| ---: | --- | ---: | ---: | ---: | ---: |
| 39768215 | 26, 27, 29, 30, 32, 34, 36 | 0 | 30 | 3 | 33 |
| 39768216 | 26, 27, 29, 30, 32, 34, 35 | 256 | 119 | 59 | 178 |
| 39768217 | 26, 27, 29, 30, 32, 34, 35 | 64 | 119 | 59 | 178 |
| 39768218 | 26, 27, 29, 30, 32, 34, 35 | 256 | 119 | 59 | 178 |
| 39768219 | 26, 27, 29, 30, 32, 34, 35 | 112 | 119 | 59 | 178 |
| 39768220 | 26, 27, 29, 30, 32, 34, 35 | 192 | 119 | 59 | 178 |

## Equal infinite sequences on intervals

If $x\ge 9\cdot 2^s$, $T^s x=T^s y$ and $u_s(x)=u_s(y)$, then the entire sequences $B(x)$ and $B(y)$ coincide. In (2) the right sides are identical through the common odd count. Beyond that count the restored images themselves agree. The common quotient $x/2^s$ rounded down is at least 9, so the shared binary prefixes determine the leading positions even after the two initial divisions by 9 and 3.

Fix $L\ge0$, $M>0$ and a residue $r$. There exist common shifts $t,d$ and a function $f$ with disjoint intervals $[f(x),f(x)+L]$ for all $x>0$, with

$$
 f(x)\equiv r\bmod M,\qquad x\le f(x),\qquad f(x)+L\le 5\cdot 2^{t-2} x.
$$

Within each interval every start has the same infinite readings. Every first visit has the clocks of $x$ increased by $(t,d)$, and existence of a visit is equivalent in both directions. Apply the [interval construction](layers.md) to $16x$, so the left endpoint of the underlying synchronized interval is at least $16x\cdot2^s$. Its first $s$ shortcuts give the required common quotients.

For adjacent pairs alone the [optimal shift of 13 ordinary steps](pairs.md) still suffices. The pair starts at $f(x)\equiv4\bmod 8$ with $96x\le f(x)$. These residues synchronize at $s=3$. The two identical sequences also satisfy $B_{a+5}(f(x))=B_{a+3}(x)+11$ for every $a\ge0$. The lower bound on the shift already holds without the reading constraint.

[Common quotients](../../ConjectureLab/CollatzDualCommon.lean) · [All intervals](../../ConjectureLab/CollatzDualCopies.lean) · [Optimal pairs](../../ConjectureLab/CollatzDualPair.lean)

## Reproduction

Run in `results/collatz-3x-plus-1` with Python 3.9 or later.

```sh
python3 -B verify_binary.py --family 3 27 5
python3 -B verify_binary.py 1 2 5 27 71 993 1723519
python3 -B verify_binary.py --depth 40 --budget 26 27
python3 -B -m unittest test_binary
```

The two budgets in the third command are independent. The first tests odd depths through 40. The second allows 26 shortcuts for the mismatch. Both return `pending` for 27. The [tests](test_binary.py) use direct ordinary paths, actual ternary digits and the original shortcut mismatch scanner as separate checks. Numerical rows are examples. The universal statements above are in Lean under `ConjectureLab.Collatz.BinaryReadings`.

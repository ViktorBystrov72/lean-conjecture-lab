# The largest slope to each target

13 December 2026 · [Lean audit](Audit.lean) · [Three paths](midpoints.md) · [Intervals](intervals.md) · [Records](record-steps.md)

**Partial results.** For the shortcut $T(2n)=n$, $T(2n+1)=3n+2$, let $d_t(x)$ count the odd inputs before step $t$, excluding the endpoint. Write

$$
 w_t(x)=3^{d_t(x)}/2^t,\qquad
 J(y)=\max_{T^t x=y}w_t(x),\qquad V(y)=J(y)/y\qquad (y\ge1).
$$

The maximum includes the empty path and ranges over every positive start and every time. We prove

$$
 \sum_{B\le y<B+D} V(y)\le 17 D^{19/20}\qquad(B,D\ge1).
 \tag{1}
$$

The pointwise condition $V(y)\to0$ through **all** positive integers is equivalent to the absence of escape. The uniform bound on averages in (1) allows sparse exceptions and leaves this condition open. For cycles with record parameters we also find one source realizing every maximum when the time to enter the cycle is restricted. This does not exclude additional cycles.

## Selecting paths

The affine formula gives $w_t(x)x\le y$. Thus slopes at least 1 can come only from $x\le y$. Only the first visit from any one start can attain the maximum, since every further visit appends a lap of slope strictly below 1. This proves attainment. The argument gives no algorithmic cutoff for deciding whether a particular start ever visits $y$.

All maximizing paths have the same time and odd count by unique factorization. Call this time the **age** $a(y)$. Select the least maximizing source $r(y)$ in case of ties. Every prefix of a selected path is itself selected at its own endpoint. A larger slope at that point or the same slope from a smaller source would persist on appending the remaining steps.

Consequently, for each source $x$ the selected times form an initial interval, possibly empty or infinite. Their vertices form a chain starting at $x$ whenever this interval is nonempty. Different chains are disjoint and cover all positive integers. For example, 3 wins at 4 via $3,5,8,4$ with slope $9/8$. After one more step the transported slope is $9/16$ at 2, where 1 wins with slope $3/2$.

[Arrival slopes](../../ConjectureLab/CollatzPeakSlopes.lean) · [Winners](../../ConjectureLab/CollatzPeakWinners.lean) · [Prefixes](../../ConjectureLab/CollatzPeakPrefixes.lean) · [Selection](../../ConjectureLab/CollatzPeakSelection.lean) · [Examples](../../ConjectureLab/CollatzPeakExamples.lean)

## Intervals of arbitrary location

Put $k=\lfloor\log_2 D\rfloor$. Use any integer $H$ satisfying $(k+1)(k+4)\le6H$ or $11400(k+1)\le H$. At each target in the interval, check whether its selected path stays selected for $H$ further steps.

* For those that do, $T^H$ is injective. Equal endpoints would force the same original source and the same final age, hence the same initial target. The [interval bound](intervals.md) on distinct pairs of endpoint and odd count gives at most $12D^{19/20}$ such targets. Each contributes at most 1.
* Among the others, each source occurs at most $H$ times. Two selected times for it differing by at least $H$ would give a continuation for the earlier one. More precisely the pair $(a(y)\bmod H,r(y))$ distinguishes all these targets. Each contributes at most $1/r(y)$.

In particular, for any integer $N\ge1$ the number of targets with $V(y)\ge1/N$ is at most $12D^{19/20}+HN$. For the sum, the second group with sources up to $D$ contributes at most $H\sum_{i=1}^D 1/i$, and its remaining sources contribute at most 1 in total. Thus

$$
 \sum_{B\le y<B+D} V(y)\le 12D^{19/20}+ H(1+\log D)+1.
$$

For $H=\lceil(k+1)(k+4)/6\rceil$ the last two terms are at most $5(19/10)^k\le5D^{19/20}$. Use $\log D\le k+1$ and $((k+1)(k+4)+5)(k+2)+6\le30(19/10)^k$, verified by induction.

[Chains](../../ConjectureLab/CollatzPeakChains.lean) · [Continuations](../../ConjectureLab/CollatzPeakLength.lean) · [Terminal segments](../../ConjectureLab/CollatzPeakTerminals.lean) · [Sum](../../ConjectureLab/CollatzPeakIntervals.lean) · [Power bound](../../ConjectureLab/CollatzPeakPower.lean)

## Which targets stay above a fixed threshold?

Write $G$ for the function $g$ of [balance weights](balance.md). Two starts belong to the same component if their orbits meet, allowing different times. Call a source a ray root if its chain is infinite. There is exactly one ray root in each escaping component and none on a repeating component.

Indeed, on an escaping component $G$ has a positive maximum. Take its least maximizing start $x$. Since $G(x)=w_t(x)G(T^t x)$ and the last factor is positive, every path from $x$ is selected. Conversely selection at every time implies [optimality and escape](midpoints.md). The same identity shows that a ray root has maximum weight and is least among such starts. Every orbit in that component eventually follows the selected chain, with origin fixed at $x$ and age increasing by one.

For every $c>0$ there is an $M(c)$ such that for every $y\ge M(c)$,

$$
 V(y)\ge c\quad\Longleftrightarrow\quad V(y)>c
 \quad\Longleftrightarrow\quad
 y=T^i x\ \text{for some ray root }x\text{ with }G(x)\ge c,\ i\ge0.
 \tag{2}
$$

Only the finitely many sources $x\le1/c$ can contribute. Each finite chain disappears above a height bound. On an infinite one,

$$
 V(T^i x)=w_i(x)/T^i x>G(x),\qquad V(T^i x)\to G(x)
$$

by the [reciprocal weight formula](harmonic.md). This proves (2), including equality of the limiting weight to the threshold. The whole union of these rays is forward invariant and $T$ is injective on it. Above $M(c)$ each interval of length $D$ contains at most $12D^{19/20}$ targets at or above the threshold. The cutoff may depend on $c$.

In particular $V$ tends to zero on periodic targets as their heights tend to infinity, regardless of the number of cycles. A positive ray weight prevents pointwise decay on all integers. Conversely, without escape (2) gives pointwise decay.

[Ray roots](../../ConjectureLab/CollatzPeakRays.lean) · [Limits](../../ConjectureLab/CollatzPeakLimits.lean) · [Exact thresholds](../../ConjectureLab/CollatzPeakThreshold.lean) · [Decay criterion](../../ConjectureLab/CollatzPeakDecay.lean)

## The time needed to change the maximizing slope on a cycle

Take a positive cycle of least period $p$ with $u$ odd inputs and gap $g=p\log 2-u\log3>0$. Suppose $(p,u)$ is a [record](markers.md), meaning every positive gap at a shorter time is larger. Let $(P,U)$ be the next record in increasing time and $h=P-p$. Every positive gap at a time below $P$ is at least $g$. These comparisons and the existence of the next record are proved in Lean.

Allow any set $S$ of sources containing the cycle, and take the maximum $J_S$ over those sources. Use $a_S$ for the corresponding age. On a cycle edge $x\to Tx$ call it a **break** if

$$
 J_S(Tx)>J_S(x)w_1(x).
$$

A change of source at equal slope does not count. Let $b$ be the number of breaks and $m,M$ the least and greatest ages on the cycle. Then $b\ge1$, the $p$ ages are all different, and

$$
 M-m+1\ \ge\ p+(b-1)h.
 \tag{3}
$$

To prove it, consider an arc from $x$ to $y=T^k x$ with $0<k<p$. Its logarithmic improvement is

$$
 s(x,k)=\log J_S(y)-\log J_S(x)-\log w_k(x).
$$

It is nonnegative by concatenation, adds on successive arcs, and sums to $g$ with the complementary arc. A zero improvement implies $a_S(y)=a_S(x)+k$ by equality of the labels.

Suppose $i=a_S(x)\le j=a_S(y)$. The complementary improvement must be positive since otherwise $i=j+p-k$. It is the gap of the path of time $j+p-k$ obtained by continuing from $y$ to $x$, minus the gap of a maximizing path of time $i$ to $x$. Here the gap of a path is minus the logarithm of its slope. Since $j+p-k>i$ and the difference is at most $g<\log 3$, the difference of the odd counts is nonnegative. We thus have a positive gap at time $j+p-k-i$. If this time is less than $P$, the gap equals $g$, giving zero improvement on the forward arc. In summary,

$$
 \text{either}\quad j=i+k,\quad s(x,k)=0,
 \qquad\text{or}\quad j\ge i+k+h.
 \tag{4}
$$

This proves distinctness. A vertex of maximum age starts a break. For each vertex reserve its age and, if it starts a break, the next $h$ integers as well. By (4) the reserved intervals are disjoint and fit in $[m,M+h]$, giving (3).

[Next record](../../ConjectureLab/CollatzPeakRecords.lean) · [Improvements](../../ConjectureLab/CollatzPeakSlack.lean) · [Two arcs](../../ConjectureLab/CollatzPeakArcs.lean) · [Spacing](../../ConjectureLab/CollatzPeakSpacing.lean) · [Packing](../../ConjectureLab/CollatzPeakPacking.lean)

## One source for all vertices

Immediately after a break, every maximizing path enters the cycle for the first time. Otherwise its final step would be from the unique cycle predecessor, which would already realize the maximum by transport. Moreover the ages immediately after any two distinct breaks differ by **more than** $h$. Apply (4) in increasing order of age. The arc ends in a break and has length at least one.

Let $S_L$ consist of all starts on the cycle by time $L$, equivalently all $z$ with $T^L z$ on it. The allowed paths to the target may have arbitrary lengths. For $L\le h$ there is exactly one break, since all the ages immediately after breaks are at most $L$. A source $z$ attaining the maximum right after this break, on its first entry at time $t\le L$, realizes all the maxima at times

$$
 t,t+1,\ldots,t+p-1.
$$

This follows by transport across the other $p-1$ edges. It asserts simultaneous attainment, allowing other tied sources. Every prefix up to time $t+p-1$ maximizes slope to its own endpoint. The set $S_L$ is forward invariant, so the empty path at each endpoint competes. Consequently $T^i z\ge z$ for all $0\le i<t+p$. In particular $z$ is at most the cycle minimum.

The [successive record bound](record-steps.md) gives $P<32h^{15}$, so $32L^{15}\le p$ is sufficient. For $p>1$, $h>p$ is equivalent to the [sharp record condition](separation.md) that every shorter positive gap exceeds $2g$. To see this, if $P\le 2p$ then the difference of the doubled current record and the next has gap in $(g,2g)$ at a shorter time. For $p>1$ one has $2g<\log3$ by comparison with $(2,1)$, so the odd count in this subtraction is nonnegative. Conversely subtract a shorter record with gap in $(g,2g)$ from the doubled current record to find a positive gap smaller than $g$ before $2p$. Equality of a shorter gap to $2g$ is precluded by unique factorization.

Only the following refinement uses an external hypothesis. Assuming [irrationality exponent two for $\log 2/\log 3$](curve-periods.md), each fixed $\delta>0$ permits $2 L^{1+\delta}\le p$ for every sufficiently large record period. This uses the bound $P<2h^{1+\delta}$ with an unspecified cutoff.

[Entries](../../ConjectureLab/CollatzPeakEntries.lean) · [Entry times](../../ConjectureLab/CollatzPeakDelays.lean) · [Common source](../../ConjectureLab/CollatzPeakCommon.lean) · [All targets](../../ConjectureLab/CollatzPeakCoverage.lean) · [Ranges](../../ConjectureLab/CollatzPeakRange.lean)

## A limitation for a different map

**This example changes the odd rule.** Replace 1 in the odd numerator by $C=5\,077\,565=2^{27}-3^{17}$. Denote the new map by $T_C$ and keep the same definition of slope. The example gives no cycle of the original map. The comparisons leading to (4) use only the path slopes, a zero affine increment on even steps and a positive one on odd steps, determinism and the record condition, which hold for this modified rule too.

The cycle from $m=200\,957\,807$ under $T_C$ has least period 27 with 17 odd inputs. The next record is $(46,29)$, giving $h=19$. At time allowance $20=h+1$, no source realizes the two maxima at $m$ and $T_C m=303\,975\,493$ simultaneously.

* Only $m$ attains the maximum 1 at $m$. To prove this, write $y_j=T_C^{27-j}m$ for $0\le j<27$. For each $j$ check that every path to $y_j$ in at most 20 steps has slope at most $2^j/3^{d_j(y_j)}$, where $d$ now counts odd inputs of $T_C$. Work backwards with the two possible parents $2y$ and $(2y-C)/3$, using the latter only when it is a nonnegative integer. The check covers arrivals by time 20 directly. Later arrivals consist of a path of length 20, at most 26 more steps to $m$ and full laps of slope $3^{17}/2^{27}<1$. Equality to 1 forces time zero.
* The best slope from $m$ to its successor is $3/2$. The start $192\,637\,171$ first enters the cycle at that successor in 20 steps, with 13 odd inputs, and $3^{13}/2^{20}>3/2$.

The finite comparisons and the extension to all times for this example are checked in Lean. Whether the bound on $L$ can be improved for the original shortcut map is left open.

[Modified rule](../../ConjectureLab/CollatzPeakModified.lean) · [Inverse certificate](../../ConjectureLab/CollatzPeakCertificate.lean) · [Failure at 20](../../ConjectureLab/CollatzPeakObstruction.lean)

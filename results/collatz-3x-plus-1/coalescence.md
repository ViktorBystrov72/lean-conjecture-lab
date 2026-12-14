# When neighbours first reach 1 together

The five consecutive integers starting at $77666$ first reach 1 at
ordinary time 24. This is the first member of an exact family. Suppose
the left endpoint $x$ makes three odd steps before reaching 1.
Then all five first reach 1 at the same ordinary time $D$ if and only if

$$
D=24+18j,\qquad 27x+170=2^{21+18j},\qquad j\in\mathbb N.
$$

Here and below $\mathbb N$ includes zero. Three is the minimum possible
number of odd inputs for five such starts. A block with more odd inputs
can arrive earlier. For instance, $3220,\ldots,3224$ take 22 ordinary
steps with four odd inputs. The formulas below do not imply a finite
time for every start.

[Lean schedules](../../ConjectureLab/CollatzCoalescenceSchedules.lean) ·
[Ordinary clocks](../../ConjectureLab/CollatzCoalescenceOrdinary.lean) ·
[Counting all such intervals](window-counts.md)

## The two labels

Use $T(x)=x/2$ for even $x$ and $(3x+1)/2$ for odd $x$. Write
$u_t(x)$ for the number of odd inputs to the first $t$ steps.
The labels are $T^t x$ and $u_t(x)$. If both agree for two starts,
they continue to agree at every later shortcut time. Call this a
meeting. A run of width $L+1$ means that $x,\ldots,x+L$ meet.

If $x>0$ first reaches 1 with labels $(1,d)$ at shortcut time $t$,
its ordinary first-visit time is $D=t+d$. The
[integer window](residue.md) gives

$$
 x6^d\le 2^{D}<2x6^d.
$$

Two starts within a factor of three of one another cannot have the
same $D$ with different $d$. If $x\le3y$ and $d<e$, then
$2x6^d\le y6^e$. Apply this to each adjacent pair in turn. Thus
equal ordinary times throughout an interval force one pair $(t,d)$.

For a positive odd count the last two shortcuts before the first
visit are $4\to2\to1$. Conversely a path ending at 4 cannot have
visited 1 earlier under $T$, since $T$ permutes 1 and 2.
We can therefore count meetings at target 4 and time $k=t-2$.
The ordinary time is $k+2+d$.

[Comparison of clocks](../../ConjectureLab/CollatzCoalescenceVisits.lean) ·
[Window membership](../../ConjectureLab/CollatzCoalescenceWindows.lean)

## A deadline for meeting

Set

$$
 B_d=4^d\prod_{j=0}^{d-1}(1+3^j),\qquad
 H_d=1+\lfloor\log_2 B_d\rfloor\le(d+1)^2.
$$

If both starts have at most $d$ odd inputs through time $t$ and have
yet to meet, then

$$
 2^t \le B_d |x-y|.
$$

In particular, if **every** point of an interval has at most $d$ odd
inputs through $H_d$, the whole interval has met by $H_d$, regardless
of its length. This uses the inequality on adjacent pairs. The first
values of $H_d$ starting with $d=0$ are $1,4,8,13,20,28,38,49$.

To prove the bound, write $X,Y$ for the current states, $a,b$ for
their odd counts and $M=\max(a,b)$, $m=\min(a,b)$. Use the distance

$$
 G=\left|3^{M-a}X-3^{M-b}Y\right|.
$$

It vanishes exactly at a meeting. If $a<b$, equality would force
$3\mid Y$, impossible after a positive number of odd inputs. The
other order gives the same obstruction. Until the meeting $G\ge1$.

Perform each odd update $v\mapsto 3v+1$ before the common halving.
If both inputs are odd, update the one with higher count first, with
either order at a tie. Increasing $M$ raises the distance to at most
$3G+1\le4G$. When the lower count increases from $m$ to $m+1$,
the distance increases by at most $3^{M-m-1}$ and hence is multiplied
by at most $1+3^{d-m-1}$. A zero after an intermediate update with
unequal counts is impossible since the newly leading value is a unit
modulo 3. The common halving divides the distance by two. Consequently

$$
 2^t G\;4^{d-M}\prod_{j=0}^{d-m-1}(1+3^j)\le B_d |x-y|.
$$

The empty product is one. Use $1+3^j\le2^{2j+1}$ for the quadratic
upper bound on $H_d$.

[Distance](../../ConjectureLab/CollatzCoalescenceGap.lean) ·
[Update bounds](../../ConjectureLab/CollatzCoalescenceBudget.lean) ·
[Deadline](../../ConjectureLab/CollatzCoalescenceDeadline.lean) ·
[Unequal odd counts](../../ConjectureLab/CollatzCoalescenceImbalance.lean)

Keeping the unused factors also gives $2^t\le 4^d3^{dm}|x-y|$.
For neighbours $x,x+1$ with **different** ordinary first-visit times
and clocks $(t,d),(s,e)$, put $M=\max(d,e)$, $m=\min(d,e)$.
At $\min(t,s)$ they cannot have met. Each count then is at most its
final count. It follows that

$$
 x\le4^M 3^{Mm},\qquad \min(t,s)\le 2M(m+1).
$$

These are restrictions on two finite first visits. They do not certify
a counterexample when one neighbour has a long delay.

## Computing the minimum odd count

For $h,p\ge0$ define

$$
 S(L,h,p)=\{0\le a<2^h:\ u_h(a+i)\le p\quad(0\le i\le L)\}.
$$

Every condition depends only on the low $h$ bits of $a$, even when
$a+i$ crosses the end of the residue interval. The following two
statements are equivalent.

* A run of width $L+1$ exists at some time with at most $p$ odd inputs.
* $S(L,H_p,p)$ is nonempty.

The reverse direction follows from the deadline. For a run at time
$t\ge H_p$ take the prefix at $H_p$. For an earlier run one can
extend it without spending another odd input. Replacing its start by
$x+2^t b$ preserves the run at $t$ and shifts its common target by
$3^{u_t(x)}b$. Exactly one $b\in\{0,1\}$ makes that target even.
Repeat until $H_p$. The [general run construction](fusion.md)
guarantees that scanning $p=0,1,\ldots$ eventually succeeds.

Call the minimum $p_L$. A shorter cut $h$ works as well whenever
$S(L,h,p)$ is nonempty and all its entries have already met with
exactly $p$ odd inputs. The same extension argument excludes a lower
weight. For any such cut $p=p_L$ and the number $m_L=|S(L,h,p)|$
is independent of the cut, as follows from the
[unique limiting coefficient](window-counts.md).

[Prefix sets](../../ConjectureLab/CollatzCoalescenceSeeds.lean) ·
[Even extension](../../ConjectureLab/CollatzCoalescenceLift.lean) ·
[Finite criterion](../../ConjectureLab/CollatzCoalescenceLeast.lean) ·
[Binary tree](../../ConjectureLab/CollatzCoalescenceTree.lean) ·
[Cached labels](../../ConjectureLab/CollatzCoalescenceScan.lean)

| Width $L+1$ | $p_L$ | $m_L$ | Working cut $h$ |
| ---: | ---: | ---: | ---: |
| 2 | 1 | 1 | 3 |
| 3 | 2 | 1 | 6 |
| 4 | 3 | 2 | 9 |
| 5 | 3 | 1 | 9 |
| 6 | 4 | 1 | 12 |
| 7 | 5 | 1 | 15 |
| 8 | 6 | 9 | 24 |
| 9 | 6 | 5 | 18 |
| 10 | 6 | 2 | 18 |
| 11 | 6 | 1 | 17 |
| 12 | 7 | 2 | 19 |

[Widths 2–7](../../ConjectureLab/CollatzCoalescenceTables.lean) ·
[Widths 8–12](../../ConjectureLab/CollatzCoalescenceLonger.lean) ·
[Minimum and multiplicity](../../ConjectureLab/CollatzCoalescenceExamples.lean)

## A formula valid even before the cut

Fix such a cut, $p=p_L>0$, and $a\in S(L,h,p)$. Let $s_a$ be the
first time all $a+i$ have met with exactly $p$ odd inputs. Define

$$
 C_a=2^h T^h a-3^p a = 2^{s_a}T^{s_a}a-3^p a.
$$

The second equality holds because all the intervening steps halve.
At **any** shortcut time $k$ the starts $x,\ldots,x+L$ end at $y$
with exactly $p$ odd inputs each if and only if, for at least one $a$,

$$
 k\ge s_a,\qquad 3^p x+C_a=2^k y. \tag{1}
$$

For necessity at $k\ge h$ use $a=x\bmod 2^h$. For $k<h$ extend the
run by the even-extension argument and use the resulting residue $a$.
In each case the prefix at $s=\min(k,h)$ has the same low bits as
$x$ and the same offset $C_a$. For sufficiency, reduction of (1)
modulo $2^{s_a}$ gives $x\equiv a\bmod 2^{s_a}$ since $3^p$ is
odd. This copies the meeting and its offset to $x$. The common state
at $s_a$ is $2^{k-s_a}y$, so only halvings remain.

At $y=4$, write $D=k+2+p$. In the six rows below one seed suffices.
Each row describes **all** intervals of that width at the minimum odd
count. For every integer $j\ge0$ there is exactly one left endpoint

$$
 D=D_0+Pj,\qquad x=(2^{D-p}-C_a)/3^p.
$$

| Width | $p$ | $a$ at the cut | $s_a$ | $C_a$ | $D_0$ | $P$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1 | 4 | 3 | 4 | 7 | 2 |
| 3 | 2 | 4 | 5 | 28 | 14 | 6 |
| 5 | 3 | 354 | 8 | 170 | 24 | 18 |
| 6 | 4 | 944 | 11 | 1360 | 64 | 54 |
| 7 | 5 | 28564 | 13 | 5764 | 121 | 162 |
| 11 | 6 | 76176 | 16 | 42224 | 449 | 486 |

The order of 2 modulo $3^p$ is $P=2\cdot3^{p-1}$. Each offset is
a unit modulo 3. The congruence in (1) consequently selects one
residue of $k$ modulo $P$. For width five the first meeting residue
is $98\bmod256$. At cut 9 its even extension is $354\bmod512$.
The two residues give the same $C_a=170$.

[Decoding](../../ConjectureLab/CollatzCoalescenceClock.lean) ·
[Progressions](../../ConjectureLab/CollatzCoalescenceProgressions.lean) ·
[Offset](../../ConjectureLab/CollatzCoalescenceEquation.lean) ·
[All times](../../ConjectureLab/CollatzCoalescenceAllTimes.lean) ·
[Equations](../../ConjectureLab/CollatzCoalescenceSources.lean)

For comparison, [all-horizon block capacity, Theorem 2](https://rstation.ai/problems/collatz/papers/287)
studies the maximum width at fixed weight by modular caps and carries.
[Counting consecutive Collatz blocks with a prescribed first arrival](https://rstation.ai/problems/collatz/papers/307)
gives the five-start merger at $98$ and the first-arrival calculation
at weights three and four. The statements here use the first visit to
1 and count all left endpoints, including overlapping intervals.
Reproduction commands are in the [counting report](window-counts.md).

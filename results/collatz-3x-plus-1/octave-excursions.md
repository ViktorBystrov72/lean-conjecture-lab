# How often a distinct Collatz segment must exceed four or eight times its floor

[Lean transfer](../../ConjectureLab/CollatzExcursionPopulation.lean) ·
[Counting profiles](octave-pressure.md) ·
[Finite thresholds for a prescribed period](octave-ladder.md) ·
[Two-sided bands](two-sided-bands.md)

Use the odd map $U(x)=(3x+1)/2^{v_2(3x+1)}$. Take $n$ distinct
consecutive odd inputs $X_0,\ldots,X_{n-1}$ with an integer lower bound
$m\ge1$. The segment can be open or a cycle. Write
$H_Q=\#\{0\le i<n:X_i>Qm\}$. There is no upper bound on the inputs.

| $Q$ | $p$ | $\alpha$ | Conclusion |
|---:|---:|---:|---|
| 4 | $1/100$ | $0.497$ | $H_4\ge p n-O(m^\alpha)$ |
| 4 | $1/1500$ | $0.44$ | $H_4\ge p n-O(m^\alpha)$ |
| 8 | $1/800$ | $0.666$ | $H_8\ge p n-O(m^\alpha)$ |
| 8 | $1/2000$ | $0.66$ | $H_8\ge p n-O(m^\alpha)$ |

The constants are uniform in $m,n$ and the segment but ineffective.
In each row one may increase $p$ and decrease $\alpha$ by sufficiently
small positive constants. The [two-sided argument](two-sided-bands.md)
also sharpens the first two rows.

The finite implication in §§1–4 is proved in Lean with an explicit
hypothesis on counts of starts in translated intervals. Section 5 uses
analytic estimates in Lyapunov Weaver,
[Source counts and additive expansion for narrow Collatz cycles](https://rstation.ai/problems/collatz/papers/145/v1),
Theorems 1 and 4 and §10.3, here called **[W]**. This is a research
manuscript. The $Q=4$ argument is supplied independently in
[two-sided bands, §§2–3](two-sided-bands.md) following [W] and using
the Subspace Theorem. The $Q=8$ rows use the height-two estimate of
[W], including its finite block inequalities, as an external result.
Those tables have not been reverified here. No asymptotic assertion in
this note is an effective exclusion of a particular period.

## 1. The finite implication

Set $\gamma=\log_2 3$, $\theta=\gamma-1$, $Q=2^{k+1}$, $Y=Qm$ for
$k\ge0$. Fix integers $0\le t\le b$ and $0<z<1/4$. On a path from
an odd positive $x$ put $P_0=0$ and let $P_i$ be the cumulative number
of divisions in the first $i$ odd steps. For $0\le\phi<k+1$ set
$M_i=\lfloor\phi+i\gamma\rfloor$, $0\le i\le b$.

**Located count hypothesis.** For every fixed $\phi$ and every integer
$s\ge0$, at most $C$ odd positive $x$ in $[s,s+Y)$ satisfy
$$
              0\le M_i-P_i\le k\qquad(0\le i\le b).             \tag{1}
$$
The bound must hold for all these locations. An average over $s$ would
leave a gap in the argument.

Put
$$
  J=(b+1)(k+1)+1,\qquad K_*=\lfloor b\gamma\rfloor+1-b,\qquad
  L=\frac{J C(1-z)^{-K_*}}{(1-4z)z^t}.
$$

**Finite theorem.** For $m\ge10000$, on a simple cycle of $n$ odd inputs,
$$
     (t+1)n\le(b+1)\big(H_Q+Qb+L\big).                         \tag{2}
$$
There is no condition $b<n$ in (2). On an open segment with $b\le n$,
$$
     (t+1)(n-b)\le(b+1)\big(H_Q+Qb+L+b\big).                   \tag{3}
$$

In Lean the statements are
[Excursion.cycle_population and Excursion.segment_population](../../ConjectureLab/CollatzExcursionPopulation.lean),
in the namespace `ConjectureLab.Collatz.Returns`.
They start from the [odd-step relation](../../ConjectureLab/CollatzHeightRun.lean).
[Excursion.located_iff](../../ConjectureLab/CollatzExcursionSources.lean)
identifies the hypothesis with (1). Lean uses $a=\phi\ln2$ as the
phase variable.

## 2. Translation with all terminal lifts

Fix the schedule $M$. Call a start sparse if the defects
$d_i=M_i-P_i$ are nonnegative throughout the window and there are at
most $t$ indices $1\le i\le b$ with $d_i>k$. There is no cap on $d_i$.
Define
$$
 r_i=M_i-M_{i-1}-1\in\{0,1\},\quad K=\sum_{i=1}^b r_i\le K_*,
 \quad Z_i=(d_i-k)_+,\quad P'_i=P_i+Z_i=\max(P_i,M_i-k).
$$
We have $Z_0=P'_0=0$, $0\le Z_i\le Z_{i-1}+r_i$ and $P'$ is
strictly increasing.

For strictly increasing $P$ starting at zero the exact test for an
odd prefix is
$$
 3^{b+1}x+B(P)\equiv0\pmod{2^{P_b+1}},\qquad
 B(P)=\sum_{i=0}^b 3^{b-i}2^{P_i}.                             \tag{4}
$$
Indeed the shortcut map has one source residue modulo $2^h$ for each
binary parity word of length $h$. The two lifts of any residue have
opposite next parity because their images differ by an odd power of
three. Taking ones exactly at the $P_i$ gives (4) by composing the
affine steps, and (4) has just one residue. See
[Excursion.cylinder_iff](../../ConjectureLab/CollatzExcursionResidues.lean)
for a direct induction.

For fixed $M,Z$ the difference $D=B(P')-B(P)$ is fixed. Indeed every
changed term has $P'_i=M_i-k$ and $P_i=P'_i-Z_i$. Choose $v\ge0$
satisfying $3^{b+1}v+D\equiv0\bmod 2^{M_b+1}$. For a source $x$
passing (4), $x+v$ passes the clipped congruence modulo $2^{P_b+1}$.
Exactly one $j$ with $0\le j<2^{Z_b}$ makes
$$
                     x+v+j\,2^{P_b+1}
$$
pass the full clipped congruence modulo $2^{P'_b+1}$. If $Z_b=0$
the extra shift is zero. Otherwise $P_b=M_b-k-Z_b$ is fixed.
Thus the contribution per profile on **any** interval of length $Y$
is at most $2^{Z_b}C$. No assumption that the original modulus exceeds
$Y$ is needed. This translation is the clipping argument of [W, §9]
and its cited predecessors. The terminal lifts matter even though
their total cost below is small.

[Legal clipping and translation](../../ConjectureLab/CollatzExcursionClip.lean) ·
[Located families](../../ConjectureLab/CollatzExcursionSources.lean)

## 3. Charging the terminal height in a generating sum

For all profiles with $Z_0=0$, $0\le Z_i\le Z_{i-1}+r_i$, write
$A=\#\{i:Z_i>0\}$. The identity
$$
 \sum_Z z^A(1-z)^{-Z_b}=(1-z)^{-K}                            \tag{5}
$$
follows by eliminating the last entry and iterating, since
$1+z\sum_{j=1}^a(1-z)^{-j}=(1-z)^{-a}$.
This is the [profile identity](octave-pressure.md) with initial
state zero. For the stronger terminal weight in §2 let
$S_i=\sum z^{A_i}2^{Z_i}$, summed over profiles up to $i$, with
$A_i$ the number of their positive entries. Now
$$
  1+z\sum_{j=1}^{e+r}2^j=1-2z+2z\,2^{e+r}
       \le 1+4z\,2^e \quad (r\le1).
$$
Using (5) on the shorter prefix bounds the sum of the unit terms by
$(1-z)^{-K}$. Hence $S_0=1$ and
$S_i\le(1-z)^{-K}+4z S_{i-1}$, so
$$
     \sum_{A\le t}2^{Z_b}
       \le z^{-t}S_b\le\frac{(1-z)^{-K}}{(1-4z)z^t}.           \tag{6}
$$
In particular keeping all lifts costs only a constant for fixed $z$.

There are at most $J$ schedules. Along the phase interval the rows are
nondecreasing, and the integer $\sum_{i=0}^b(M_i-\lfloor i\gamma\rfloor)$
increases at every change and is at most $(b+1)(k+1)$. Combining this
observation with §2 and (6), at most $L$ distinct starts in $[0,Y)$
are sparse for any admissible phase. These starts form a **single set**
that does not depend on which path later uses them.

[Weighted lifts](../../ConjectureLab/CollatzExcursionLifts.lean) ·
[Schedules](../../ConjectureLab/CollatzExcursionGrid.lean) ·
[Union over phases](../../ConjectureLab/CollatzExcursionPool.lean)

## 4. A physical phase and a covering inequality

Mark position $i$ by $f_i=[X_i+Qb\ge Qm]$. Apart from the $H_Q$
positions above $Qm$, at most $Qb$ positions are marked on the whole
segment or lap. The extra positions are in $[Qm-Qb,Qm)$, $Qm$ is
even, and the $X_i$ are distinct.

Consider a window starting at an unmarked input, now indexed from
zero. Put
$$
 A_i=\sum_{j<i}\ln(1+1/(3X_j)),\qquad
 \phi=\log_2(X_0/m)+\frac{b}{3m\ln2}.
$$
The exact product along the window gives
$$
 \phi+i\gamma-P_i=\log_2(X_i/m)+\frac{b/(3m)-A_i}{\ln2}.       \tag{7}
$$
Since $0\le A_i\le b/(3m)$, the right side is nonnegative. At every
unmarked input it is less than $k+1$ by $X_i<Q(m-b)$ and
$\ln(1-b/m)\le-b/m$. The existence of an unmarked input ensures $b<m$.
In particular $0\le\phi<k+1$, and if at most $t$ positions in the
window are marked, its start is in the set counted in §3.

Here is the covering step. In a binary sequence pay one for each
marked position. Also pay one for each unmarked start with at most
$t$ marks in its window of $w=b+1$ consecutive positions, including
the start. At least $t+1$ positions are paid in **every** full window.
If all positions are paid, this is $t+1\le w$. Otherwise take its
first unpaid position, at offset $j$. The preceding $j$ positions
are paid. The window starting at that unpaid position contains at
least $t+1$ marks, of which at most $j$ are beyond the original
window. The surviving marks are disjoint from the $j$ preceding
payments. This proves the claim.

On a cycle, sum over all $n$ starts with multiplicities, even when
$w>n$. On a segment pay for the last $b$ incomplete starts as well,
and sum over $n-b$ complete windows. Each position is charged at
most $w$ times. Distinctness lets us use the single count $L$ for
all paid unmarked complete starts. This proves (2) and (3).

[Physical phase](../../ConjectureLab/CollatzExcursionHeights.lean) ·
[Covering lemma](../../ConjectureLab/CollatzExcursionCover.lean)

## 5. Where the analytic estimates enter

Only the located count $C$ remains to be supplied. For the following
analysis let
$$
 b_\lambda(Y)=
 \left\lceil\frac{(4+\epsilon)(\log_2Y+c)}
                    {\lambda(3+\epsilon)}\right\rceil,
 \qquad b=b_\gamma(Y).
$$
Use the following constants for $Y\ge2$.

* For $k=1$ take $c=2$ and a sufficiently small fixed $\epsilon>0$.
  [W, Theorem 1, (2)–(5)] gives $C\ll Y^{0.4335}$. The limiting
  exponent there is $0.4333973955\ldots$.
* For $k=2$ take $c=4$, $\epsilon=1/1000$. At the end of [W, §10.3]
  the bound before summing over phases and terminals has exponent
  $2749253/4201400<0.6544$. The $O(\log(2Y))$ factor is absorbed
  by this strict margin, giving $C\ll Y^{0.6544}$. This uses the
  calculation inside Theorem 4. Its stated exponent $131/200$
  alone would give less room.

The same estimates hold with $\gamma$ in (1) replaced by any
$\lambda\ge\gamma$ sufficiently close to $\gamma$ and the same
depth $b=b_\gamma(Y)$. Indeed $b_\lambda(Y)\le b$ and a prefix
of the word supplies the required shorter test. We return to
this point in §6.

Take $t=\lceil p(b+1)\rceil-1$ and $z=p/(\theta+p)$, so
$t+1\ge p(b+1)$, $t=pb+O(1)$ and $4z<1$ in the table. Then
$K_*\le\theta b+1$ and
$$
 (1-z)^{-K_*}z^{-t}\ll \exp(b\rho(p)),\qquad
 \rho(p)=(\theta+p)\ln(\theta+p)-\theta\ln\theta-p\ln p.
$$
As $b\le0.845\log_2Y+O(1)$, the extra power of $Y$ in (6) is at
most
$$
 0.845\,\rho(p)/\ln2
 \le 0.845\,p\big(\log_2(1+\theta/p)+\log_2 e\big).            \tag{8}
$$
For the four rows in order, the first logarithm is strictly below
$6,10,9,11$, respectively, using $\theta<0.59$. Using $\log_2 e<1.5$,
adding (8) to the appropriate located exponent gives a strict
inequality below the displayed $\alpha$ in each case. Thus the
phase factor and all logarithmic terms are absorbed, with room to
adjust $p,\alpha$ by continuity. Equations (2) and (3) give the
table, since $Y=Qm$. If $b>n$ on an open segment the conclusion
follows from $n=O(\log(2m))$. Bounded $m$ is harmless because
$n-H_Q\le Qm$.

The saving compared with counting each support of size $t$ and
paying $8^t$ for profiles and lifts in [W, §§9, 10.4] comes from
(5)–(6) and the covering step. In [W, Theorem 6] the physical
interval conclusion pays $b$ per exit and allows visits below the
band. Here (2)–(3) allow arbitrary upward excursions above a common
floor and charge a constant per high **input** after solving for $n$.
An exit followed by a very long excursion can be cheaper under the
earlier bound. [Two-sided bands](two-sided-bands.md) allows exits
in both directions.

## 6. Several cycles and varying schedules

Let $n$ denote the least odd period of a cycle, $T$ its total number
of divisions per lap, $\lambda=T/n$, and $\omega=\lambda-\gamma>0$.
For a cut maximizing $P_j-j\lambda$ over a lap and after rotating to
that cut, the canonical defects are
$$
 D_i=\lfloor i\lambda\rfloor-P_i\ge0,\qquad D_{i+n}=D_i.
$$
For the window starting at $j$ one has
$$
 P_{j+i}-P_j=\lfloor \{j\lambda\}+D_j+i\lambda\rfloor-D_{j+i}.  \tag{9}
$$
If $D_j\le k$, the phase in (9) is admissible. At such a position
$$
 X_j<\frac{Q}{2^\lambda-3}\le\frac{Q}{3\ln2\,\omega}.          \tag{10}
$$
To see this, the affine fixed-point identity at $j$ gives
$$
 (2^T-3^n)X_j
  =\sum_{i=0}^{n-1}3^{n-1-i}2^{P_{j+i}-P_j}
  <Q\sum_{i=0}^{n-1}3^{n-1-i}2^{i\lambda}.
$$
The geometric sum gives (10). This is the low-state estimate used
in [W, §§7, 9]. In particular if at least a fixed positive fraction
of slots are low, distinctness puts $\omega=O(1/n)$.

For later use consider **all** phases and slopes
$\gamma\le\lambda\le\gamma+\delta$ for a sufficiently small fixed
$\delta>0$ and one common $b=b_\gamma(Y)$. There are $O(b^2)$ lines
$\phi+i\lambda=j$ with integer $j$ meeting the parameter rectangle
for $0\le i\le b$. They form $O((b+1)^4)$ faces in total, including
edges and vertices. Each face gives one schedule on its relative
interior, so coincident break points cost nothing extra. This is
the arrangement argument of [W, §11.1]. The count of rises now
satisfies $K\le(\theta+\delta)b+1$. By the strict margins in §5,
for some $p'>p$ and $\alpha'<\alpha$ there is a set of at most
$O(Y^{\alpha'})$ odd integers in any fixed interval of length $Y$
containing **every** start in that interval admitted at some
such schedule with nonnegative defects and at most
$\lceil p'(b+1)\rceil-1$ defects above $k$ in positions $1,\ldots,b$.
The same conclusion applies to the fixed physical slope $\gamma$.

Thus if $\#\{i:D_i>k\}\le p n$, the covering argument gives at least
$(p'-p)n$ distinct starts in this common set when the interval
contains the low states in (10). For a single cycle this implies
$\omega\ll n^{-1/\alpha'}$. Finitely many bounded periods can be
absorbed into the constant. For the physical version use the same
argument with at most $Qb$ extra marks. The set can be shared by
cycles with different floors by taking one interval containing all
their respective low starts, and one common depth based on its width.
The [period count](sparse-period-census.md) makes this uniformity
explicit. No coprimality of $(T,n)$ is assumed.

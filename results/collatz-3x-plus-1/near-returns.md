# What a counterexample would have to do

A counterexample is a positive integer whose ordinary Collatz orbit never
visits 1. It either enters a different cycle or tends to infinity. We found
neither. The [four losses at depth 20](short-classes.md) concern an
optimality test for paths. In all four cases the two starts meet.

Here $C(n)=n/2$ for even $n$ and $C(n)=3n+1$ for odd $n$. A time counts
**ordinary steps**, starting at zero. Throughout this report
$H=2^{71}$. An odd transition consists of one odd operation followed by
all the halvings up to the next odd number. We call their number the gap.

## Main findings

* [Arbitrarily long rises](long-runs.md) can occur on convergent
  trajectories in either of the two residues modulo nine allowed for
  a periodic least counterexample. Even the extra time required for
  any smaller visitor can be prescribed as large as desired. All
  125,829,120 members of the class $-1$ modulo $2^{48}$ in
  $[H,2^{75})$ reached 1 in a separate finite search.
* If the **least** counterexample $x$ lies in $[H,2^{75})$, it must
  reach an odd $y$ with $4x<y<6x$ and $y\equiv5\pmod6$ by step 119.
  By step 120 a value exceeds $12x$. Every 245 consecutive ordinary
  observations contain a value above $12x$. These bounds use the
  [two finite searches at a minimum](four-window-search.md). Lean checks
  the reduction and takes the C++ computation as an explicit hypothesis.
* Independently of those searches, Lean proves that this $x$ must reach
  an odd value above $2.4x$ by step 121. Every 72,057,431,991 consecutive
  odd inputs include at least **480,132,906 distinct values above $4x$**.
  Both statements also apply when $x$ never repeats.
* If $x\ge2^{75}$, every pair of observations at positive time distance
  at most a trillion must differ by more than 842,636,283. In particular
  its orbit cannot enter a cycle of at most a trillion ordinary steps.
* Consider a cycle of **exactly 355,504,839,929** ordinary steps wholly
  at or above $H$. It has 137,528,045,312 odd entries. At least
  **71,285,118,046** distinct odd entries must exceed $12H$ and at least
  **352,361,877** must exceed $31H$. Each of the latter produces an
  ordinary value above $93H$. These are necessary conditions on a
  hypothetical cycle of that specific length.

The condition that all positive starts below $m$ reach 1 is called
[$\mathrm{Verified}(m)$](../../ConjectureLab/CollatzReturnObstruction.lean).
It follows from minimality when $m=x$ is the least counterexample.
For $m=H$ one can instead use [Barina's published verification](https://doi.org/10.1007/s11227-025-07337-0).
The [project's contiguous prefix](README.md#how-far-the-computation-reaches) is
larger. None of the proofs embeds that external prefix in Lean.

## Digits and smaller partners

Let $x$ be the least counterexample. Every later value $y$ satisfies
$y\ge x$, since reaching a smaller positive integer would imply reaching
1. Short forward paths and small inverse images give

$$
x\bmod32\in\{7,15,27,31\},\qquad x\bmod3\ne2,\qquad x\bmod9\ne4.
$$

The last two exclusions use the smaller starts $(2x-1)/3$ and
$(8x-5)/9$, respectively. More generally, for **every** later $y$,
including the start, and every nonnegative $s$,

$$
\begin{aligned}
2\cdot4^s\mid3y+1 &\Longrightarrow 3y+1\ge4^s(3x+1),\\
3^s\mid y+1 &\Longrightarrow 2^s(y+1)\ge3^s(x+1).
\end{aligned}
$$

The first inequality removes two divisions at a time. For $s=1$ we have
$y=4u+1$ with $u$ odd. Then $C^3(y)=3u+1=C(u)$. Thus $u$ cannot be
smaller than $x$. In particular an odd input at most $4x$ must have gap
one or two, and one at most $16x$ has gap at most four. The second
inequality follows by starting an odd run at $2^s(y+1)/3^s-1$.
The same inequalities hold with any verified floor in place of $x$ on
any positive orbit missing 1.

If $3\mid x$, every visit $C^k(z)=x$ forces $z=2^kx$, so the start can
never return. It could still enter a different cycle later. If $x$ itself
is periodic, it must be 1 or 7 modulo 9. Both residues force a final
$4x\to2x\to x$. For residue 7 the only possible odd predecessor of $4x$
is $(4x-1)/3$, a multiple of three. No such vertex is periodic. The
last four steps are therefore

$$
16x\longrightarrow8x\longrightarrow4x\longrightarrow2x\longrightarrow x.
$$

[Local obstructions](../../ConjectureLab/CollatzReturnObstruction.lean) ·
[All exponents and periodic residues](../../ConjectureLab/CollatzReturnDigits.lean)

A single orbit and a set of different starting values behave quite
differently here. If any counterexample exists, [linear inverse
routing](linear-routing.md#main-results) implies arbitrarily long blocks
of consecutive starts missing 1, all eventually meeting the same orbit.
The spacing theorem below concerns two observations **on that orbit**.

## Why the return clocks are so restricted

Write $t$ for the number of halvings, $d$ for the number of odd
operations, $k=t+d$, and $Y_i$ for the odd inputs. For a segment
$x\to y=C^k(x)$, put $g=t\log 2-d\log 3$. Multiplying the step ratios
gives the exact identity

$$
E=\log y-\log x+g
  =\sum_{i<d}\log\left(1+\frac1{3Y_i}\right).
$$

If every state is at least $m>0$, then $0\le mE\le d/3$. When
$|y-x|\le r$, this puts $mg$ in $[-r,r+d/3]$. At $m=H$ use the basis

$$
L=(103768467013,65470613321),\quad R=(10439860591,6586818670).
$$

Its determinant has absolute value one. Rigorous logarithm bounds give

$$
-10890332519<Hg_L<-10890332518,\qquad
23902553858<Hg_R<23902553859.
$$

For $k>0$ and $r\le10890332518$, the strip forces $(t,d)=iL+jR$
with **both** integer coordinates positive. If one coordinate were
nonpositive, the sign and size of the other basis cost would violate
one side of the strip.

| Floor of the entire segment | Ordinary time distance | Necessary distance between endpoints |
|---|---:|---:|
| $H$ | 1 through 186,265,759,594 | at least 10,890,332,519 |
| $2^{72}$ | 1 through 355,504,839,928 | above 8,600,000,000 |
| $s\,2^{75}$, integer $s\ge1$ | 1 through $10^{12}$ | above $842636283s$ |

With floor $H$ and $0<k<355504839929$, distance at most ten billion
requires exactly $k=186265759595$ and $(t,d)=(114208327604,72057431991)$.
Consequently no three observations in this time span can fit in a
single interval of width ten billion.

[Segment cost](../../ConjectureLab/CollatzReturnCost.lean) ·
[Logarithms and integer basis](../../ConjectureLab/CollatzReturnLattice.lean) ·
[Return times](../../ConjectureLab/CollatzReturnTimes.lean) ·
[Scale dependence](../../ConjectureLab/CollatzHeightScale.lean)

## Eleven pairs through one trillion steps

A sharper estimate uses blocks of 665 odd inputs. If $T_i$ counts
halvings from a block start to input $i$, the log heights differ from
a common origin by

$$
(1054i-665T_i)\frac{\log 2}{665}+\varepsilon_i,\qquad
0\le\varepsilon_i\le10^{-4}.
$$

The 665 grid indices are all different modulo 665. Order them from
one extreme and replace each difference by its least nonnegative
residue. Summing a geometric progression in each direction, then
bounding the final incomplete block, gives

$$
3mE\le0.7222d+185,\qquad 3ME\ge1.44(d-665)
$$

when the floor is $m\ge H$ and all odd inputs are at most $M$.
For a return $y=x$, $E=g$. Combining the upper bound with the basis
restricts the coordinates to $1\le i\le5$ and
$\lceil i/2\rceil\le j\le i$ for $k\le10^{12}$.

The table lists **necessary** count pairs for a return, allowing multiple
turns around the same cycle. The last two columns use the smallest and
largest odd entries of the return. They are outward-rounded consequences
of the displayed bounds and the basis enclosures. Neither a word nor a
starting integer is known to realize any row.

| $i$ | $j$ | Ordinary steps | Halvings | Odd inputs | $\min/H <$ | $\max/H >$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 186,265,759,595 | 114,208,327,604 | 72,057,431,991 | 1.3332 | 2.6580 |
| 2 | 1 | 355,504,839,929 | 217,976,794,617 | 137,528,045,312 | 15.6029 | 31.1107 |
| 2 | 2 | 372,531,519,190 | 228,416,655,208 | 144,114,863,982 | 1.3332 | 2.6580 |
| 3 | 2 | 541,770,599,524 | 332,185,122,221 | 209,585,477,303 | 3.3339 | 6.6473 |
| 3 | 3 | 558,797,278,785 | 342,624,982,812 | 216,172,295,973 | 1.3332 | 2.6580 |
| 4 | 2 | 711,009,679,858 | 435,953,589,234 | 275,056,090,624 | 15.6029 | 31.1107 |
| 4 | 3 | 728,036,359,119 | 446,393,449,825 | 281,642,909,294 | 2.4089 | 4.8030 |
| 4 | 4 | 745,063,038,380 | 456,833,310,416 | 288,229,727,964 | 1.3332 | 2.6580 |
| 5 | 3 | 897,275,439,453 | 550,161,916,838 | 347,113,522,615 | 4.8425 | 9.6554 |
| 5 | 4 | 914,302,118,714 | 560,601,777,429 | 353,700,341,285 | 2.0688 | 4.1249 |
| 5 | 5 | 931,328,797,975 | 571,041,638,020 | 360,287,159,955 | 1.3332 | 2.6580 |

All rows require a minimum below $2^{75}$. A floor of
$\lceil4H/3\rceil$ excludes all diagonal rows. At $2^{73}$ only
$(2,1),(4,2),(5,3)$ remain. At $2^{74}$ only $(2,1),(4,2)$ remain.

**Relation to published bounds.** [Hercher, Remark 28 and Corollary
29](https://arxiv.org/abs/2201.00406) uses an additional computation and
a verified prefix through $1536\cdot2^{60}$ to obtain more than
$1.375\cdot10^{11}$ odd members in a nontrivial cycle. Barina's published
prefix suffices for this premise. Combining this result with the count
pairs excludes the first row and gives the familiar lower bound of
355,504,839,929 ordinary steps. The [corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)
addresses Theorem 21. Our local lattice filter alone retains the first
row. Excluding that length as a period does not exclude every multiple
of it as a possible *first* period.

[Odd inputs](../../ConjectureLab/CollatzReturnInputs.lean) ·
[Grid](../../ConjectureLab/CollatzHeightGrid.lean) ·
[Block sums](../../ConjectureLab/CollatzHeightBlock.lean) ·
[Estimates](../../ConjectureLab/CollatzHeightEstimate.lean) ·
[Lengths and extrema](../../ConjectureLab/CollatzHeightPeriods.lean)

## Counting how often a high cycle rises

Let $N_M$ count odd inputs above $M$ in a return. Order the grid of
**negated** log heights relative to a minimum index among the inputs
at most $M$. Those inputs have ranks in a permutation of
$0,\ldots,664$. An input of rank $r$ contributes at least

$$
(0.9999)^2 \exp(r\log(2)/665)
$$

to $3ME$. For a large input we instead allow a penalty $B$. Thus any
weight bounded above by both this geometric expression and $B$, with
average at least $A$ over the ranks, gives

$$
A(d-665)\le 3Mg+B N_M .
$$

Two valid pairs are $(A,B)=(1.44,2)$ from the geometric expression
itself, and $(1.25,1.34)$ from the weights
$\min(134000,99900+104r)/100000$. This remains valid if the whole
block is above $M$.

For the second row of the table $3Hg\le6365666469$. The capped weights
at $M=12H$ and the full weights at $M=31H$ give the two counts in the
opening summary. Distinctness is essential here. A repeated value inside
the lap would split it into two positive returns, both with length
186,265,759,595 by the short return test. Their sum is too large.

[Rank bounds](../../ConjectureLab/CollatzHeightRanks.lean) ·
[Population and distinctness](../../ConjectureLab/CollatzHeightPopulation.lean)

## How far pure path counting goes

Take $H\le m<2^{75}$ and an orbit staying at or above $m$ forever.
Any 72,057,431,991 consecutive odd inputs are distinct by the integer
basis test. Every window of 50 odd inputs inside $[m,3.1m]$ can be
encoded by the position of its minimum and the division counts relative
to that position. The grid of possible **integer times** gives at most
63,350,767,616 codes. At least 77 divisions are needed. The resulting
congruence modulo $2^{77}$ recovers the starting value uniquely. A
large input can spoil at most 50 windows. It follows that every such
long segment has at least 174,133,287 different odd values above
$3.1m$. This applies to the actual minimum of any high return through
a trillion steps.

For a verified floor $m$ and an orbit missing 1 we can use the wider
band $[m,4m]$. All gaps within it have length one or two. On either
side of a minimum there are at most two possible cumulative division
counts at each distance. Ranking allowable paths in those two states
gives 49,000,828,877 codes for 48 observations.

For equal codes the division clocks agree. If $Y_0<Z_0$, then
$2^{T_i}(Z_i-Y_i)=3^i(Z_0-Y_0)$. At index 47 the two odd values differ
by at least $2\cdot3^{47}>1.4m$. The ratio $Y_i/Z_i$ is nondecreasing.
Consequently the smaller trace is entirely within $[m,2.6m]$. Give
such traces a separate set of 10,223,616 codes. A second collision
would put the smaller trace in $[m,1.2m]$, impossible for even one
odd transition at this height.

For $n$ distinct consecutive odd inputs and $B$ of them above $4m$,

$$
n\le 49011052493+47+48B.
$$

This gives the stated 480,132,906 distinct large inputs per long
window, with no reliance on either C++ search. In addition, the
[early growth certificate](../../ConjectureLab/CollatzHeightFirst.lean)
uses a [binary subdivision](../../ConjectureLab/CollatzHeightJump.lean)
checked in the Lean kernel. It forces the factor 2.4 by ordinary step
121 from any forward minimum in $[H,2^{75})$.

[Odd run](../../ConjectureLab/CollatzHeightRun.lean) ·
[Unrestricted gaps](../../ConjectureLab/CollatzHeightRange.lean) ·
[Short paths](../../ConjectureLab/CollatzHeightPaths.lean) ·
[Decoding](../../ConjectureLab/CollatzHeightDecode.lean) ·
[Fourfold band](../../ConjectureLab/CollatzHeightFour.lean) ·
[Searches, examples and reproduction](four-window-search.md)

## Limits

The least counterexample might lie above the entire finite range, and
a larger value along an orbit need not imply divergence. A cycle might
also be far longer than a trillion steps. The estimates restrict what a
counterexample could look like. They give no existence proof.

# Recovering first visits from short jumps and one real parameter

16 December 2026 · [First visits](delay.md) · [Block evaluation](marked-jump.md) · [Sparse lists](sparse-graph.md)

A possible intermediate integer can be specified by a date, an odd count
and a small rounding correction. We give an exact criterion for a
**single center** to work at many such dates. We can also determine
the fewest changes of center needed on a fixed grid, without knowing
a trajectory in advance. The failure certificates are disjoint pairs
of constraints. A finite horizon is required for a decision with a
guaranteed stopping time.

## 1. Why shift by one quarter?

Take $x\ge1$ and $T(y)=y/2$ for even $y$, $(3y+1)/2$ for odd $y$.
Put $y_i=T^i x$ and let $a_i$ count odd inputs strictly before $i$.
Use
$$
 W_i=3^{a_i}2^{-i},\quad h_i=W_i^{-1},\quad
 Q_i=4y_i+1,\quad U_i=Q_i h_i.
$$
Then
$$
              U_{i+1}-U_i=h_i,\qquad
              h_{i+1}/h_i\in\{2,2/3\}.                        \tag{1}
$$
Indeed $2Q_{i+1}=3^{y_i\bmod 2}(Q_i+1)$. The shift is forced if
$(y_i+c)h_i$ is to increase by the same multiple of $h_i$ on both
branches, since $c=(1-c)/3$.

A center $C$ with radius $H\ge0$ lists the triple $(i,a,y)$ precisely
when $|(4y+1)2^i-C3^a|\le H2^i$. At the true date this means
$$
   C\in I_i=[l_i,r_i]=[U_i-Hh_i,U_i+Hh_i].
$$
For a finite nonempty set of dates $G$ the least possible radius is
$$
 \boxed{\quad H_*(G)=\max_{\substack{i,j\in G\\i\le j}}
       \frac{\sum_{i\le k<j} h_k}{h_i+h_j} .\quad}             \tag{2}
$$
The maximum lower endpoint must be at most the minimum upper
endpoint. Since $U$ increases, the only nonautomatic comparisons
are $l_j\le r_i$ for $i<j$, giving (2). Equality is allowed.
The radius depends just on the intervening parity word.
For example among all words of length $a+b$ with $a$ odd and $b$
even inputs, the largest ratio in (2) **for the two endpoints**
is
$$
                 \frac{4\cdot2^b-1-3h}{1+h},
                  \qquad h=2^b(2/3)^a .
$$
Exchange an adjacent odd-even pair for even-odd. Only the middle
weight changes, and increases. Sum (1) for $b$ evens then $a$ odds.

If $b\in G$ maximizes $W_b$, the center $U_b$ works at radius
$2H_*(G)$ by the triangle inequality. More generally if one center
works at $i,b$ with radius $H$ but $U_b$ misses $i$ at radius
$(1+q)H$, $q\ge0$, then $W_i>qW_b$. These comparisons can be
used without computing the best center.

[Lean, including `fit_set_iff`, `pivot` and `missed`](../../ConjectureLab/CollatzQuarterCenter.lean)

## 2. Variable jump lengths

Let $t$ be the first shortcut date at 1. There is a chain of jumps
of lengths $1,\ldots,L$, $L\ge1$, with every intermediate triple
listed at $C,H$, exactly when every length-$L$ window strictly
between $0$ and $t$ contains a listed date. Take the first subsequent
listed date or the visit itself each time. A gap longer than $L$
leaves an empty window. Each jump is checked locally, including the
absence of a visit before its endpoint. In particular the chain
certifies the first visit and gives ordinary time $t+a_t$.

For $H\ge3/5$ the union of the intervals $I_i$ of any consecutive
nonempty window $J$ is itself an interval
$$
                    I_J=[\min_{i\in J} l_i,\max_{i\in J} r_i].
                                                               \tag{3}
$$
In fact $h_i/(h_i+h_{i+1})$ is $1/3$ or $3/5$. Consecutive
intervals intersect by (1). Thus a single center works for all the
windows exactly when the largest window lower endpoint is at most
the smallest window upper endpoint. With no such windows any center
works. For a failed window, even its last $U_i$ determines on which
side of $C$ **all** successful centers for this window must lie.

[Lean, windows](../../ConjectureLab/CollatzQuarterWindow.lean) ·
[Lean, `links_iff` and integer cells](../../ConjectureLab/CollatzQuarterLinks.lean)

## 3. The minimum number of cuts

Here fix an increasing grid of dates, for example $0,L,2L,\ldots$
strictly before the first hit or the chosen shortcut horizon, whichever
comes first. Break the list into contiguous nonempty parts.
In each part choose either a free center or, in a more restrictive
problem, the value $U_b$ at its first date $b$. A cut before $j$
has position $j$. For each pair of grid dates $i<j$, declare the
half-open interval $(i,j]$ to be a conflict when
$$
 U_j-U_i >
 \begin{cases}
 H(h_i+h_j) & \text{free center},\\
 Hh_j & \text{center fixed at the start of each part}.
 \end{cases}                                                   \tag{4}
$$
In either problem a part is feasible exactly when it contains no
conflicting pair. In the second case use $U_b\le U_i$.

**Minimum cuts = maximum number of disjoint conflicts.** Cut at the
right endpoint of the earliest conflict and repeat, keeping this
endpoint as the next start. Each chosen interval requires some cut,
and they are disjoint. Conversely the resulting parts are feasible.
An empty grid requires no cuts. The same packing proof applies to a
list of windows using (3) and incompatibility of their intervals.
A cut in that last statement separates *window constraints*, which
may overlap in dates.

[Lean, abstract packing, optimality and the two date criteria](../../ConjectureLab/CollatzQuarterPacking.lean)

## 4. Online choice of the free center

There is an advantage to choosing a center that can only miss in
one direction. Put
$$
           \rho=\min(H,3),\qquad S_i=U_i+\rho h_i .
$$
Then $l_i\le S_i\le r_i$ and $S_i$ never decreases. On an even
step it increases by $(1+\rho)h_i$, on an odd step by
$(1-\rho/3)h_i$. At $\rho=3$ this is $S_i=4(y_i+1)h_i$.

At the beginning $b$ of a part take $C=S_b$. Store the smallest
upper endpoint $A$ of the dates already accepted in the part,
together with a date attaining it. At the next date $j$ use these
rules in order.

1. If $l_j\le C$, keep $C$. Indeed $C\le S_j\le r_j$.
2. If $C<l_j\le A$, raise $C$ to $\min(A,S_j)$. This retains every
   earlier lower and upper bound and covers date $j$.
3. If $A<l_j$, the attaining date and $j$ force a cut. Start a new
   part at $j$ with $C=S_j$ and $A=r_j$.

In the first two cases update $A$ to $\min(A,r_j)$. Inductively the
upper guarantee holds at every subsequent test. A raise does not
count as a cut. At $H\le3$, $r_b$ is already optimal on every part
and no raises occur. More generally, if a common center at radius $H$
works at $b\le j$ but $S_b$ formed at test radius $R\ge H$ misses
$j$ at that radius, then
$$
                  (R-H)h_j < (H-\min(R,3))h_b .               \tag{5}
$$
Subtract the missed lower bound from the comparison in (2).
The online rule extends to windows in order of increasing last date,
using (3) and $S_{\max J}$ in place of $S_j$.

[Lean, the date rule and (5)](../../ConjectureLab/CollatzQuarterShift.lean)

## 5. Building the maps from an input

The programs take the input, a shortcut horizon, the grid spacing
$L$ and an integer $H$. No odd count or parity certificate is given.
One block is an exact [marked jump](marked-jump.md), which can report
a first visit even if it is internal to the block.

* [Fixed anchor](verify_quarter_grid.py). After a restart at
  $v=y_b$, at distance $k$ list $0\le d\le k$ and positive $y$ with
  $$
       0\le (4y+1)2^k-(4v+1)3^d\le H2^k .                     \tag{6}
  $$
  By (1) this gives precisely the fit test on the true path for
  center $U_b$. For each $d$ there are at most $\lfloor H/4\rfloor+1$
  integers. With any odd input in the cumulative history one can
  also discard $3\mid y$, since the odd branch produces a unit
  modulo 3 and halving preserves units.
* [Free center](verify_free_grid.py). From the current confirmed
  state at $b$, for $a_b\le a\le a_b+k$ list
  $$
              -\rho\le4y+1-C3^a/2^{b+k}\le H .                 \tag{7}
  $$
  There are at most $\lfloor(H+\rho)/4\rfloor+1$ choices per count.
  The narrowed lower bound is valid because $C\le S_{b+k}$.
  Along with each map keep the smallest upper endpoint among its
  source dates and an index attaining it. The minimum over two
  concatenated maps is the minimum of the two summaries on the
  actual route. A center change needs no recalculation of earlier
  maps.

In both constructions all the layers for a fixed center and batch
can be built independently. Map each listed source to the first
visit in its block or the exact end triple. At a join keep the first
visit or the first unlisted triple, without trying to skip over a
miss. Otherwise compose through the shared triple. A balanced tree
uses logarithmically many rounds of map composition. Taking the
confirmed start as the only source in the first layer is sufficient.

The free version tries batches of $1,2,4,\ldots$ blocks, restarting
at size 1 after a change. At the end of a batch test the last target
unless it is a visit or the horizon. Caps include *sources*, so a
new last target is charged when it becomes a source. In particular
the horizon and the first visit are never compulsory grid points.
Induction over joins and then batches proves correctness even if
every trial center fails at its first test. Success in finding one
global center is optional.

In a batch of $m$ blocks the number of local block evaluations is
$O(1+(H+1)(m+Lm^2))$. This counts speculative computations. The
Python programs run them serially. With `--lazy` only reached sources
are evaluated and the blocks then depend on each other. Neither
mode treats an entire block as one elementary arithmetic operation.

## 6. A certificate with six small corrections

Use $x=11964567888947214024703$. The fixed-anchor program first
strips $r=\nu_2(x+1)$ initial odd inputs as
$T^rx=3^r((x+1)/2^r)-1$ for $x>1$, truncating $r$ at the horizon
if necessary. The increasing run cannot hide a visit. By default
one more block calibrates the center. Here $r=50$, $L=122$, $b=172$,
$a_b=135$ and
$$
                    v=51535577998490764452488932005708917 .
$$
For $H=14$ write $y=\lceil((4v+1)3^d-2^k)/2^{k+2}\rceil+c$.
The following entries suffice.

| $k$ | $d$ | $c$ |
|---:|---:|---:|
| 122 | 73 | 2 |
| 244 | 142 | 2 |
| 366 | 213 | 2 |
| 488 | 286 | 3 |
| 610 | 340 | 0 |
| 732 | 393 | 0 |

The last entry gives 74. From it 14 shortcuts with six odd inputs
give 4, then two halvings give 1. For a first-visit check, reaching
4 excludes any earlier 1 since 1 stays on the loop through 2.
Thus $t=920$, $a_t=534$, $D=1454$. These parameters were selected
using a known example. The table is independently checkable and
is not needed by the programs. The [Lean example](../../ConjectureLab/CollatzQuarterExample.lean)
checks the cells, the jumps, first arrival and a failure of (6)
off-grid at date 256.

~~~sh
python3.13 -B verify_quarter_grid.py 11964567888947214024703 --horizon 1024 --jump 122 --radius 14
python3.13 -B verify_free_grid.py 11964567888947214024703 --horizon 1024 --jump 122 --radius 14
python3.13 -B verify_free_grid.py 11964567888947214024703 --horizon 919 --jump 122 --radius 14 --lazy
python3.13 -B -m unittest -v test_quarter_grid test_free_grid
~~~

The two grids have different origins. The calibrated one used
5,598 block evaluations with one grid anchor. The free grid from
date zero used 664, raised the center at date 122 and certified
exactly four necessary cuts by
$$
            (122,244],\quad(244,488],\quad(488,610],
              \quad(610,854].
$$
Each run used eight blocks on its actual path, excluding the initial
closed-form run in the calibrated case. With horizon 919 both
methods exclude a visit through that horizon. If every date from
0 to 919 is required, the least integer free radius is 2,233.
At 2,232 the pair $(256,585]$ is a conflict.

## 7. How often does the anchor reset?

For any deterministic schedule of inspections, consider the fixed
anchor test (6) starting at date zero. At time $i$ write
$E_i=(U_i-U_b)/h_i$ for the error after any reset, where $b$ is the
current anchor. The raw update is $E'=3^{y_i\bmod2}(E_i+1)/2$.
At an inspected date with $E'>H$ replace this by zero and increment
the count $N$ of resets. Over a complete residue system modulo $2^k$,
through the first $k$ steps,
$$
             \mathbb E(1+wH)^N\le (1+w)^k\quad(w\ge0).           \tag{8}
$$
Indeed the two lifts at step $i$ have common history and opposite
next parities. With potential $(1+wH)^N(1+wE)$ an inspection can only
reduce the raw potential. The conditional average of $1+wE'$ is
$1+wE+w\le(1+w)(1+wE)$. These are also coefficientwise comparisons
of polynomials in $w$. Consequently for $H>0$,
$$
 \mathbb E\binom Nq\le \binom kq H^{-q},\qquad
 \Pr(N\ge q)\le \binom kq H^{-q},\qquad \mathbb E N\le k/H .
$$
A free partition needs no more cuts than the anchored one on the
same grid. After conditioning on an exact initial odd run of length
$r$, the next parity is already determined. A calibration of at
least one additional step consumes that bit. In applying (8) after
a prefix, only count the remaining free bits. These estimates do
not assert independence through the first visit.

[Lean proof of (8)](../../ConjectureLab/CollatzQuarterRestarts.lean)

## 8. An infinite-horizon interpretation

On a bounded orbit $C=0$ works at radius $4\max_i y_i+1$. Suppose
instead the orbit escapes. Then one finite radius and one center work
on **all** dates if and only if there are constants $c>0,\lambda>1$
with $W_j/W_i\ge c\lambda^{j-i}$ for every $j\ge i$. Indeed any
unbounded orbit of a positive integer tends to infinity, since any
repeated state would force a bounded tail. The [balance function](balance.md)
$g(x)=\inf_i W_i/(y_i+1)$ is positive on such an orbit. Thus
$h_i\to0$ and $U_i\to4/g(x)$ by (1) and monotonicity of
$4(y_i+1)h_i$. This forces $C=4/g(x)$. The test becomes
$$
                A_i=\sum_{j\ge i}h_j\le H h_i .
$$
It follows that $H>1$ and $A_{i+1}\le(1-1/H)A_i$, giving the
asserted growth. Conversely the geometric series bounds $A_i/h_i$
uniformly. This characterization alone neither produces nor excludes
an escaping orbit.

## 9. Optimal changes with variable jumps

Here is a second rule for (3) that allows a single local block at
a time and settles the optimization over the jump locations too.
Let $t$ be the earlier of the first visit and the horizon, and set
$n=\max(0,t-L)$. For $0\le i<n$ write
$$
       [A_i,B_i]=\bigcup_{i<k\le i+L}I_k,\qquad H\ge3/5.
$$
The subscripts in this section are window **starts**. A path goes
from 0 to $t$ in positive jumps of length at most $L$. Label each
jump landing strictly before $t$ by a center admissible at its
landing. The final jump is free. Count the changes in this list of
labels.

**Theorem.** The minimum over all paths and labels equals the
maximum number of disjoint intervals $(i,j]$ of window starts with
$B_i<A_j$. Endpoints of two such intervals may coincide. A greedy
partition of the window list attains it.

In fact $A_i\le U_{i+1}\le U_{j+1}\le B_j$ for $i<j$.
Hence the only possible incompatibility is $B_i<A_j$. A landing at
$k$ from $s$ covers every window with index in $[s,k)$ that is still
required, all with the same label. So any route gives a partition
with no more cuts than the route has changes. Conversely assign one
common center to a greedy part ending just before index $j$. The
window at $j$ rejects that center. Starting from the left cut, take
any fitting date in the next window until reaching or crossing $j$.
Crossing strictly would put the landing in the rejected window.
Thus the part ends **exactly** at $j$. The last part only needs to
reach $[n,t)$ before the free final jump, with an empty path allowed
at $t=0$. Apply the disjoint-interval argument of §3.

**Discovering the partition.** When the current source is $s$, test
a marked block of at most $L$ steps. Finish immediately if the block
hits 1 or reaches the horizon. Otherwise compute $A_s,B_s$ from the
block, using (1) on its parity word. Maintain the rightmost common
center $C$ of the earlier windows of this part, and one witness
window for its upper bound.

* Start a part at $B_s$ if there is no current part.
* If $C<A_s$, record the conflict between the witness and $s$.
  Start a new part here at $B_s$.
* Otherwise take $\min(C,B_s)$. All earlier lower endpoints are at
  most $B_s$, so a decrease is safe. Update the witness when the
  center decreases.

Take the farthest fitting date $k\in(s,s+L]$ at the new center.
All skipped windows contain $k$ and their upper endpoints are at
least this center. Thus neither the optimality of the current price
nor its witness requires a look ahead past the block. A provisional
landing can cease to fit after a decrease. Replay with the final
centers to obtain the actual optimal route. This is why the search
and the final route can use different numbers of blocks.

[Lean, caps and the online update](../../ConjectureLab/CollatzQuarterMoves.lean) ·
[Lean, `optimal_route`](../../ConjectureLab/CollatzQuarterRoute.lean) ·
[Program](verify_window_clock.py) · [Independent tests](test_window_clock.py)

~~~sh
python3.13 -B verify_window_clock.py 11964567888947214024703 --horizon 1024 --jump 122
python3.13 -B verify_window_clock.py 11964567888947214024703 --horizon 1024 --jump 122 --radius 9
python3.13 -B -m unittest -v test_window_clock
~~~

For the example in §6 the least **positive integer** radius for one
center is as follows. Fixed spacing here requires the internal dates
$L,2L,\ldots<t$, with no constraint at zero. There is no calibration.

| Maximum jump $L$ | Variable jumps | Fixed spacing |
|---:|---:|---:|
| 1 | 2233 | 2233 |
| 8 | 585 | 1488 |
| 16 | 172 | 351 |
| 32 | 48 | 351 |
| 64 | 36 | 172 |
| 80 | 26 | 312 |
| 100 | 10 | 167 |
| 122 | 10 | 125 |
| 150 | 10 | 167 |
| 200 | 3 | 167 |
| 256 | 2 | 96 |

At $L=122,H=10$ the search used 64 trial blocks at this radius.
Finding the least integer radius also used other radii. The final
center is
$$
 C=(4\cdot11766977296464811598121984743075887+11)2^{209}/3^{157}.
$$
The nine jumps visit these dates and cumulative odd counts.

| Date | 0 | 110 | 209 | 306 | 427 | 538 | 652 | 768 | 890 | 920 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Odd count | 0 | 89 | 157 | 213 | 282 | 348 | 416 | 469 | 523 | 534 |

At $H=9$ the windows starting at 134 and 457 are incompatible.
The greedy route has one change, at 457. This proves optimality
within the stated model. The Python computations and numerical
minima in this section are separate from the general Lean theorem.

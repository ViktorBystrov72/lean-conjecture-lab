# Finite searches at a minimum

All times in this report count ordinary steps. The even rule halves a
number and the odd rule replaces it by $3n+1$. An odd transition takes
one odd step and then $g\ge1$ halvings to the next odd value. We call
$g$ its gap. Here $H=2^{71}$.

The computations below establish finite results for **selected** starts.
They give no contiguous verification up to $2^{75}$ or $2^{77}$.
For a list of other restrictions, see [high returns](near-returns.md).
For a complementary search that forces growth instead of delaying it,
see [long rises and smaller partners](long-runs.md).

## Consequence of the two endpoint searches

Suppose $H\le m<2^{75}$ and all positive integers below $m$ reach 1.
On a positive orbit missing 1,

* every 94 consecutive odd values include one above $4m$,
* every 245 consecutive ordinary observations include one above $12m$.

If the least counterexample $x$ lies in this size range we may set $m=x$.
By ordinary step 119 the orbit must reach an odd $y$ with

$$
4x<y<6x,\qquad y\equiv5\pmod6.
$$

The next step must exceed $12x$. Minimality supplies the verified floor
in this case. For an arbitrary counterexample one can instead set $m=H$
using [Barina's published computation](https://doi.org/10.1007/s11227-025-07337-0).
Being the minimum of one particular cycle is insufficient on its own
to assume that every smaller start reaches 1.

**Evidence boundary.** The [Lean reduction](../../ConjectureLab/CollatzHeightAnchors.lean)
takes the proposition `AnchorCheck` as an explicit argument.
The [C++ program](verify_four_windows.cpp) verifies a finite superset of
the required starts. The [Python calculation](verify_four_counts.py)
independently counts both covers by a different method. The C++ run is
an external computation. It is not a Lean proof term.

### Reduction to 47 transitions

If an odd input $z\le4m$ has three or more halvings then $z=4u+1$
with $u$ positive, odd and below $m$. Since $C^3(z)=C(u)$, the orbit
would reach 1. Thus any segment in $[m,4m]$ on a failing orbit can only
use gaps one and two.

Take a minimum among 94 consecutive odd values. At least 47 transitions
lie to one side of the minimum. If the entire window stayed in
$[m,4m]$, we would get 48 consecutive odd values $Y_0,\ldots,Y_{47}$
with gaps one or two, and with the following properties for an endpoint
$a\in\{0,47\}$.

$$
H\le Y_i<2^{77},\qquad Y_a\le Y_i\le4Y_a\quad(0\le i\le47).
$$

The finite assertion is that each such $Y_a$ reaches 1. We call $Y_a$
the anchor. When the start is already the least counterexample the
anchor is at index zero, so the first crossing needs at most 47 odd
transitions.

Let $d$ be the number of odd transitions and $t$ the total number of
halvings. For $d\le93$ and odd inputs at least $H$,

$$
1\le \frac{2^tY_d}{3^dY_0}
 =\prod_{i<d}\left(1+\frac{1}{3Y_i}\right)
 \le 1+\frac{d}{10^{15}}.
$$

The [finite bound](../../ConjectureLab/CollatzHeightRun.lean) follows
by induction. If $Y_0=x$ and $Y_d>4x$ with $d\le47$, it forces
$t<73$. Hence $t+d\le119$. Crossing from at most $4x$ requires a gap
of one, so $2Y_d=3Y_{d-1}+1$, giving the residue and upper bound.

For an arbitrary odd input $Y_0\le4m$, a crossing in at most 93
transitions instead gives $t<148$. One more step then exceeds $12m$
by time 241. An even observation at most $12m$ can have at most three
consecutive halvings before an odd input, since four would put it
below $m$. This gives the ordinary window from time $s$ to $s+244$,
including both endpoints.

### What was enumerated

Describe every path outward from the anchor by its word of gaps. At
distance $d$ with $t$ accumulated divisions, put $a/b=3^d/2^t$ going
forward and $a/b=2^t/3^d$ going backward. By the product estimate the
ratio of the current value to the anchor lies between
$(a/b)/(1+\epsilon)$ and $(a/b)(1+\epsilon)$, with $\epsilon=10^{-12}$.

Discard a word if $b>(1+\epsilon)a$ or $a>4(1+\epsilon)b$ at any
prefix. For each remaining prefix the anchor must be below
$2^{77}(1+\epsilon)b/a$. The program rounds this upper bound **outward**.
Starting with $2^{77}$ it takes the minimum with

$$
2^{57}\big(\lceil2^{20}b/a\rceil+1\big)
$$

at every prefix. The extra unit covers the error since
$2^{20}b/a\le2^{21}$. A candidate below the resulting ceiling may
miss a band constraint. Checking that extra candidate is harmless.

For each word the valid odd anchors and the corresponding current
values are $x+\Delta_x j$ and $y+\Delta_y j$, $j\ge0$. At the root
$x=y=1$ and both strides are two.

| Direction | $\Delta_x$ | $\Delta_y$ | Condition determining the next digit of $j$ |
|---|---:|---:|---|
| Forward | $2^{t+1}$ | $2\cdot3^d$ | $(3y+1)/2+3^{d+1}j\equiv2^{g-1}\pmod{2^g}$ |
| Backward | $2\cdot3^d$ | $2^{t+1}$ | $2^g(y+2^{t+1}j)\equiv1\pmod3$ |

The linear coefficients are units. Each child therefore has exactly
one residue of the required digit. The forward condition enforces
exactly $g$ divisions. The backward condition makes the previous odd
integer integral. This exhausts each word. For gaps one and two the
backward word is unique when it exists, since $y\bmod3$ determines
the gap. An anchor can be tested in both directions, so we report
the counts separately.

| Direction | Words of length 47 | Anchor tests | Reached 1 | Latest first arrival | Anchor with that time |
|---|---:|---:|---:|---:|---:|
| Forward | 2,189,656,191 | 3,568,921,182 | 3,568,921,182 | 1,964 | 21601565857166323894343 |
| Backward | 1,340,886,193 | 971,836,216 | 971,836,216 | 1,678 | 38781231392186345459809 |

For the backward search the clock starts at the **anchor**, after the
reconstructed history. The forward record first drops below itself
at step 132. It reaches its peak of 675582921931620043592224 at step 207.
The backward record first drops below itself at step 3. Its peak is
1105416429360243041696704 at step 127.

### Independent count by joining two parts

Split a word after 24 gaps. Rather than choosing one digit at a time,
compute the affine intercept $c$ of each half using

$$
2^t\,\mathrm{last}=3^d\,\mathrm{first}+c.
$$

Appending a forward gap replaces $c$ by $3c+2^t$. Extending in reverse
replaces it by $2^gc+3^d$. Solve the resulting congruence for the least
odd residue of the anchor in each half.

At the join let the first half end at $y+2sj$. The second half needs
a start $r$ modulo $2P$. Thus

$$
j+s^{-1}\lfloor y/2\rfloor\equiv s^{-1}\lfloor r/2\rfloor\pmod P.
$$

Group the second halves by period and ceiling, then sort the right
sides. The intersection of the two anchor bounds gives one interval
of $j$ for each first half and group. Two binary searches and the
number of full periods give the exact count. Both word counts and both
anchor counts agree with the C++ enumeration. This independent check
does not evaluate the tails.

## A second family chosen for delayed exits

[The separate search](verify_near_returns.cpp) covers exactly the odd
$x$ in $[2^{71},2^{75})$ whose **first 50 odd values**, including $x$,
lie in $[x,3.1x]$. Here gaps may be arbitrarily long. It found
70,779,903 starts, including 66,058,974 at or above $2^{72}$. Every one
reached 1. The first odd exit was upward for 24,349,628 starts.

| Extremum in this sample | Start | First odd exit index | Ordinary exit time | First descent | First 1 |
|---|---:|---:|---:|---:|---:|
| Latest odd exit | 15480987123419007410171 | 78 | 202 | 202 | 759 |
| Latest descent | 4542633222632124383995 | 51 | 130 | 706 | 1,300 |
| Latest visit to 1 | 7222367648215189479419 | 50 | 130 | 130 | 1,704 |

The start has odd index zero. An even intermediate value may exceed
$3.1x$ before the first odd exit. Descents and arrivals count every
ordinary step. Ties in the searches select the smallest start.

**The long descent hides a much earlier meeting.** Put
$x=4542633222632124383995$ and $u=3453457177832849714407$. Then

$$
C^{32}(x)=4u+1,\qquad C^{35}(x)=10360371533498549143222=C(u).
$$

The smaller start rules out $x$ as a least counterexample 671 steps
before its own descent. Both other records are 2 modulo 3 and have
the smaller partner $(2x-1)/3$ already at time zero.
[Lean checks the three individual traces and partners](../../ConjectureLab/CollatzHeightExamples.lean).
Their extrema within the sample are results of enumeration.

After $k$ shortcuts and $d$ odd operations a node covers starts
$x+2^kj$ with current values $y+3^dj$. The parity of $j$ chooses
the next branch. The same product estimate bounds the current ratio
to the start by $3^d/2^k$ and $(1+10^{-12})3^d/2^k$ on a surviving
prefix. The upper limit is tested only at odd inputs. Any intermediate
value below the start would force the next odd input below it as well.
The program checks at initialization that no relevant cutoff is
ambiguous in this error interval and that no 49th odd operation can
occur before the 75th bit is read. At that point the full start is
known and direct iteration completes the check.

## Arithmetic and reproduction

The two programs use unsigned 128-bit integers. The largest word
indices are 47 odd transitions and 94 halvings. Before a cross product
involving $10^{12}$ the two operands must pass a coarse ratio test.
The other search uses powers through $3^{49}$. In the [tail routine](collatz_tail.hpp)
a 14-shortcut lookup is used only below $2^{115}$ and from a value of
at least $2^{14}$. Its high part is below $2^{101}$ and the multiplier
is at most $3^{14}<2^{23}$. A visit to 1 cannot occur strictly inside
the chunk. Large inputs use a checked individual step. A guard failure,
an unfinished orbit or an overflow in these two searches causes an
error. The accelerator is compared with literal iteration on every
14-bit residue translated by $2^{72}$.

From this directory, with a C++17 compiler supporting `__uint128_t`,

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror verify_four_windows.cpp -o /tmp/four_windows
/tmp/four_windows
python3 -B verify_four_counts.py
c++ -O3 -std=c++17 -Wall -Wextra -Werror verify_near_returns.cpp -o /tmp/near_returns
/tmp/near_returns
python3 -B -m unittest discover -s . -p 'test_*.py'
```

The full two-sided run used 32 disjoint shards. To reproduce this
partition run `/tmp/four_windows i 32` for each integer $0\le i<32$.
The program assigns successive admissible prefixes of length 14
round-robin within each direction. Sum the word counts and tested
anchors, and take the largest arrival time with the smallest start
as tie breaker. The tests use a single smaller shard, the complete
independent count and literal comparisons at reduced depths.

From the repository root,

```sh
lake build
lake env lean --trust=0 -DwarningAsError=true results/collatz-3x-plus-1/Audit.lean
lake env leanchecker --fresh ConjectureLab
```

# Reading an entire odd-count budget from one scaled product

16 December 2026 · Finite results · [Implementation](verify_offset_graph.py) · [Tests](test_offset_graph.py)

Write $T(2v)=v$, $T(2v+1)=3v+2$. A first visit to 1 at shortcut
time $t$ with $d$ odd inputs has ordinary time $t+d$.
Throughout $x$ is a positive integer and budgets include equality.

**One-product test.** Set $s=\lfloor\log_2 x\rfloor$. Given $M\ge0$,
form just one quotient and one nonnegative remainder
$$
        3^M x+C=2^s Q,\qquad 0\le C<2^s.                       \tag{1}
$$
Even if the first visit uses fewer than $M$ odd inputs, the same
product suffices. Read $C$ in digits of $L$ bits where $2^L>3^M$.
More than $2M$ nonzero digits rule out the whole budget. Otherwise a
sparse decoder either rules it out or returns a pair $(a,K)$.
The state at time $s$ and the odd count up to that point are then
$$
                  y=(Q+K)/3^{M-a},\qquad a.                   \tag{2}
$$
It remains to test a start with $O(M+1)$ bits through $3M+1-a$
ordinary steps and check the total odd count. This test returns the
first visit or certifies its absence within the budget.

The digits in (1) can instead be supplied **with binary addresses**.
The work after reading the data is polynomial in $M+1$ and the
lengths of the addresses, even when $s$ is exponential in those
lengths. This is a decision, with no promise on the orbit. An
unknown finite odd count can be covered by doubling. There is no
known guarantee that such a search succeeds for every start.

Sections 1–3 give the one-product method. Sections 4–5 give separate
fixed-count tests, one with independently constructible layers.
Binary splitting alone still has data dependence between its halves.

## 1. A binary residue determines a count as well as a sum

Write $P(h,a,w)$ if there are $0\le i_1<\cdots<i_a<h$ such that
$$
                   w=\sum_{j=1}^a 2^{i_j}3^{a-j}.             \tag{3}
$$
The empty sum is allowed. By the [positions identity](positions.md)
a path of length $h$ from $v$ to $y$ with $a$ odd inputs is
equivalent to $3^a v+w=2^h y$ with $P(h,a,w)$.
For every residue $z\bmod 2^h$ there is a **unique pair**
$$
             R_h(z)=(a,w),\qquad P(h,a,w),\quad
                   w\equiv 3^a z\pmod {2^h}.                   \tag{4}
$$
Indeed take any positive $v\equiv-z\bmod 2^h$. Its path gives
existence. Conversely any candidate pair gives an integer endpoint
and hence that same path. The count, endpoint and sum are forced.

For $h=0$ the answer is $(0,0)$, and $R_1(z)=(z\bmod2,z\bmod2)$.
Take the representative $0\le z<2^{h+k}$ and put
$$
 \begin{aligned}
 (a,w)&=R_h(z\bmod 2^h),\\
 (b,v)&=R_k\big((3^a z-w)/2^h\bmod 2^k\big),\\
 R_{h+k}(z)&=(a+b,3^b w+2^h v).                               \tag{5}
 \end{aligned}
$$
The division is exact by (4). Concatenation in (3) gives the
displayed sum, and the congruence follows by substitution. The
implementation splits at the midpoint and stops early at residue
zero. This recovers the same parity data as the corresponding
initial segment of $T$. It need not store its intermediate states.
The binary parity correspondence is classical, see [Bernstein's
formula](bernstein.md). Our use of (4) is to read the digits of a
single product with a *variable* remaining power of three.

## 2. Carry, skips and rejection

Suppose a block of $h$ bits has value $c<2^h$, incoming carry $K$,
and a remaining budget $r$. A consistent choice of positions with
count $a$ and outgoing carry $J$ means
$$
  a\le r,\quad P(h,a,w),\qquad K+3^{r-a}w=c+2^h J.             \tag{6}
$$
Start at $K=0,r=M$ and read from the least significant end. At
each step compute
$$
  (a,w)=R_h\big((c-K)3^{-r}\bmod 2^h\big).                    \tag{7}
$$
Equation (4) forces this answer in (6). Reject if $a>r$. Otherwise
(6) defines $J$ by exact division, and $J\ge0$ because $c$ is the
least nonnegative residue. Continue with $J,r-a$. The inverse
$3^{-M}$ can be computed once modulo $2^L$ and updated by
multiplication by $3^a$ after a block. The top block may be short.

Splitting (3) after $h$ slots gives exactly the two equations (6)
for the low and high blocks, with a common intermediate carry.
Conversely the two equations add up to (6) for their concatenation
after scaling the second by $2^h$. In particular no choice of
intermediate carries has to be searched. For $K=c=0$ the answer is
$(0,0)$ and $J=0$, even for a block of unbounded length. Hence the
decoder jumps directly over an arbitrary number of such digits.

The exact envelope of (3) is
$$
                w+2^h\le (3/2)^a 2^h .                        \tag{8}
$$
Putting the positions as far right as possible gives equality.
In particular (6) preserves the bound
$$
                        K+3^r\le 3^M.                          \tag{9}
$$
Indeed $2^h(J+3^{r-a})\le K+3^r2^h\le 3^M2^h$.
Thus $K<2^L$. At a full digit with no new position one has $c=K$
and $J=0$. Each full digit actually processed either uses at least
one position or clears a carry left by such a digit. There are at
most $2M$ such digits, plus a possible short last digit or a failing
test. If a failing full digit is reached after using the entire
budget, it is the final test.

More precisely a valid prefix with **actual** count $a$ has at most
$2a$ nonzero digits of $C$, even if $M>a$. To see this, apply the
same argument to the full integer $3^{M-a}w$, padding the pattern
on the high side by zero positions. Each group without new positions
contributes at most one nonzero digit, to clear a carry, and follows
a group with new positions. Reducing modulo $2^s$ cannot increase
the number. This proves the early rejection in the statement.

## 3. Endpoint, input format and work

After $s$ slots write $a$ for the total count and $K$ for the final
carry. The single concatenated equation is
$3^{M-a}w=C+2^s K$. Adding (1) gives $3^{M-a}(3^a x+w)=2^s(Q+K)$.
Since the two bases are coprime, (2) is integral and the positions
identity proves that it is the required endpoint. Conversely the
actual path with count at most $M$ supplies this very decomposition.

A first visit cannot precede $s$ since $2^i T^i x\ge x$.
The [strict residue bound](residue.md) gives
$t=\lceil\log_2(3^d x)\rceil$ at a first visit. In particular
$t+d\le s+1+3M$ when $d\le M$. A [marked block](marked-jump.md)
of ordinary budget $3M+1-a$ from $y$ suffices. If its first hit is
$(k,b)$ and $a+b\le M$, return $(s+k,a+b)$. All other outcomes
exclude a first visit with at most $M$ odd inputs. This handles
$x=1$ and $M=0$ too.

`bounded(x,M)` forms (1). In `scaled(s,M,Q,blocks)` the input
instead represents $x=(Q2^s-C)/3^M$. A block is a pair
$(i,c_i)$ for $C=\sum_i c_i 2^{iL}$, in strictly increasing order
with $0<c_i<2^L$. Here $L$ is the length of $3^M$ in bits rounded
up to a whole byte. Require $C<2^s$, $3^M\le Q\le2\cdot3^M$,
with $C=0$ at the lower endpoint and $C>0$ at the upper.
Check integrality modulo $3^M$ by modular powering at each listed
address. These tests are equivalent to the specified input length
and integrality. A malformed input raises an exception.

With quasi-linear multiplication, (5) at length $h$ costs
$O(h\log^2(2h))$ bit operations for $h>0$, using binary powering
of three with geometrically increasing operand lengths. The total
work on accepted digit lists, excluding addresses, validation and
the marked block, is $O((M+1)^2\log^2(2+M))$. There are only
$O(1+s/L)$ possible digits on an expanded input. Multiplying its
length-$s+1$ expansion by $3^M$ in chunks of width $L$ and scanning
the result takes $O((s+M+1)\log(2+M))$ bit operations in the same
model. Address validation uses $O(1+\log(2+s))$ modular
multiplications per digit. The validation cost is charged on the
whole supplied list, even if too many digits already disprove the
budget. These are algorithmic bounds, independent of the particular
multiplication routines in Python.

## 4. A single proposed count

At $d$ the only candidate is
$$
      t=\operatorname{bitlength}(3^d x-1),\quad
      W=2^t-3^d x,\quad l=\max(t-2,0).                        \tag{10}
$$
Use bit length zero for zero. The answer is yes precisely for
$P(l,d,W)$. The last two slots are reserved for the two halvings
from 4. These exclude earlier hits of 1, since the cycle through
1 does not contain 4. At $t<2$ the empty pattern gives the correct
special cases. Equation (4) gives a complete test
$$
                          R_l(-x)=(d,W).                        \tag{11}
$$
Equivalently one can use $W3^{-d}$ in place of $-x$. For a sparse
description of the **whole** $W$, use (7) through $l$ low bits
with $M=d$. Now require $a=d$ and
$K=\lfloor W/2^l\rfloor$. The upper bits are prescribed, in contrast
to the unknown outgoing carry in (2). This is `pattern_blocks`.

Here is a second algorithm for (10), with all local maps independent.
A vertex at layer $i$ is $(a,w)$ with $0\le a\le\min(i,d)$,
$d-a\le l-i$, and
$$
   3^{d-a}w\equiv W\bmod 2^i,\qquad
   3^{d-a}w\le W,\qquad 0\le w\le 2^i((3/2)^a-1).              \tag{12}
$$
Use an inverse of $3^{d-a}$ to obtain the first residue. By (8)
there are at most $\lfloor(3/2)^a\rfloor$ possible $w$ at each
$(i,a)$. The bit at position $i$ of $W-3^{d-a}w$ determines the
outgoing edge. Zero keeps $(a,w)$, one gives $(a+1,3w+2^i)$.
Discard inadmissible choices. Start at $(0,0)$ and require $(d,W)$
at layer $l$. A pattern gives all these vertices by splitting at
each $i$, and every path to the target constructs that pattern.
The independent maps compose in a binary tree. The layer width is
$O((3/2)^d)$ even for large $l$. The Python implementation `dense`
builds dictionaries and performs the joins serially.

## 5. Long zero gaps and a faster sufficient test

The binary population of $W$ in (3) is at most $d^2$ since addition
cannot raise the sum of the populations and $3^j$ has at most
$2j+1$ digits. A long run of zeroes can also be removed exactly.
For $0\le c<2^r$, $s\ge r+2d^2$, one has
$$
 P(s+l,d,c+2^s v)\ \Longleftrightarrow\
 \exists a+b=d,\ \exists u,\quad P(r,a,u),\quad c=3^b u,
                              \quad P(l,b,v).                  \tag{13}
$$
When $c>0$, $b=\nu_3(c)$, because the final term in a nonempty
pattern is a unit modulo three. Thus the cuts in (13) can be
performed before testing any individual piece.

For the carry issue, suppose $P(s,a,w)$, $e+a\le d$,
$3^e w\equiv c\bmod 2^s$ and $s\ge r+2da$. We prove $3^e w=c$
by induction on $a$. This is immediate for $a=0$. If the last
position $k$ is below $r+2d(a-1)$, (8) on the preceding pattern
gives $3^e w<2^{k+2d}\le2^s$. Otherwise write $w=3w'+2^k$.
Modulo $2^k$ the induction hypothesis gives $3^{e+1}w'=c$.
Then $3^e w-c=3^e 2^k$ has valuation exactly $k<s$, impossible.
Applying this to the lower pattern after the split proves (13).
The code `pattern_graph` first removes initial zeroes, shortens
unused high slots and makes these cuts. Shorter gaps can transmit
a carry. For example positions $0,3,5$ give $9+24+32=65$.

Without an odd budget, `run_test` tries a prediction from the
[leading bits and odd runs](mantissa-runs.md). It removes powers
of two and tests groups of set bits of the proposed offset. If an
odd run has length $j$ and $b$ odd inputs follow, its unshifted
contribution is $3^b(3^j-2^j)$. A positive answer verifies all
these identities, the positions and the ending. A negative answer
is inconclusive, even when the predicted count is right.

## 6. Examples and proof scope

~~~sh
python3.13 -B verify_offset_graph.py 11964567888947214024703 --max-odd 533
python3.13 -B verify_offset_graph.py 11964567888947214024703 --max-odd 600
python3.13 -B verify_offset_graph.py 159 --max-odd 18 --graph
python3.13 -B -m unittest -v test_offset_graph test_compressed_clock
~~~

For the 74-bit start the first test excludes the budget. Both 534
and 600 give $a=64$ and $y=4349783453496891729575575571000$
at $s=73$, then $(t,d)=(920,534)$ and $t+d=1454$. Most of the
work on this example lies in the final marked block. The independent
graph at 159 gives $(36,18)$.

For a test with long gaps take $k=2^{160}+1$ and
$x=(41\cdot 2^k-1)/3$, so $s=k+3$. For $M\ge1$ put
$$
 P=3^{M-1},\qquad Q=\lceil41P/8\rceil,\qquad
                    C=(8Q-41P)2^k+P .
$$
For $M=3,40,41,48$ this is a description by at most three nonzero
digits. The first two budgets fail. The last two both give
$t=k+69$, $d=41$. The [compressed numerator](compressed-clock.md)
gives an independent check, including a Lean proof for all odd $k$.

The Lean namespace is `ConjectureLab.Collatz.OffsetGraph`.

* [Graph](../../ConjectureLab/CollatzOffsetGraph.lean) proves (8),
  the index bound, uniqueness and the exact path criterion.
* [Gaps](../../ConjectureLab/CollatzOffsetGap.lean) proves (13),
  the power of three at the cut and the fixed-count equivalences.
* [Splitting](../../ConjectureLab/CollatzOffsetSplit.lean) defines
  `decode`, proves (4)–(5) and `clock_decode`.
* [Digits](../../ConjectureLab/CollatzOffsetDigits.lean) gives the
  full-offset update, carry bound, skip and occupied-digit count.
* [Budget](../../ConjectureLab/CollatzOffsetBudget.lean) proves
  `part_iff`, `parts`, `part_skip`, `Part.occupied_le`,
  `cut_product` and the two-way first-visit test `scaled_clock`.

These formal statements concern the mathematical relations. Parsing,
Python arithmetic, resource estimates and branch selection in the
program are outside the formalization. For an input available only
through its most significant bits see [the prefix test](odd-budget.md).

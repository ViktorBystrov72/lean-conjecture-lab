# First visits within a budget and recognition of bounded Collatz orbits

Let $C$ halve an even integer and send an odd integer $z$ to $3z+1$.
Use the shortcut $T(2z)=z$, $T(2z+1)=3z+2$. For an integer $x\ge1$
let $D(x)$ be the first ordinary time at 1, taking the value $\infty$
if no such time exists. Let $n=\lceil\log_2(x+1)\rceil$ be its binary
length. For an integer budget $B\ge0$ we give two finite computations.

* One marked block returns $D(x)$ if $D(x)\le B$, and an exact miss
  otherwise. Its bit cost is $O(n+(B+1)\log^2(B+2))$.
* A parity word of length $n+2B$ determines **every** $i<B$ with
  $T^i x=T^B x$. This list is nonempty exactly when a state has
  repeated by shortcut time $B$. The bit cost including the word
  and the comparisons is $O((n+B)\log^2(n+B+2))$.

With doubling, the combined procedure stops exactly on bounded orbits.
It returns either the exact first time or evidence of a nontrivial cycle.
The estimates depend on the numerical value of $B$, which may be
exponential in its binary length. They provide no universal bound on
the required budget as a function of the input length.

The arithmetic uses the binary splitting of affine Collatz blocks.
[Elsenhans, Sections 3–5](https://doi.org/10.1007/s40993-026-00811-5)
already gives such a splitting for standard polynomials and near-linear
verification on the class $G_c$ of starts reaching 1 within $cn$
shortcuts for fixed $c$. The present construction augments a block
with a last-position marker and a count, so that a jump past the first
visit still gives its exact time. The bounded-orbit test uses an
optional second output of the same recursion. We make no priority claim.

## 1. One extra bit for a marked block

Write $u_i(z)$ for the number of odd inputs in the first $i$ shortcuts
from $z$, excluding $T^i z$ itself. For a length $k\ge1$ use the summary

$$
 F(k,z)=(u_k(z),T^k z,m).
$$

Here $m$ is empty if no $T^i z$ with $0\le i<k$ is divisible by 4.
Otherwise $m=(i,u_i(z))$ for the **last** such $i$. The notation
describes the desired answer. The recursion below computes it without
materializing $k$ successive states or storing their parity word.

Put $r=z\bmod 2^{k+1}$ and $q=\lfloor z/2^{k+1}\rfloor$. For
$0\le i\le k$,

$$
 u_i(z)=u_i(r),\qquad
 T^i z=T^i r+2^{k+1-i}3^{u_i(r)}q .
 \tag{1}
$$

For the induction, the difference at each $i<k$ is divisible by 4.
The two inputs have the same parity. Their difference is halved on
an even input and multiplied by $3/2$ on an odd one. This proves (1)
and simultaneously shows that the marker is invariant under the
reduction to $r$. Thus if $F(k,r)=(u,y_0,m)$ the answer is

$$
 F(k,z)=(u,y_0+2\cdot3^u q,m).
 \tag{2}
$$

For this specific marker the extra bit is necessary in general.
The positive starts $2^k$ and $2^{k+1}$ agree modulo $2^k$. At
input index $k-1$ their states are 2 and 4, so their markers differ.

For $k=1$ use the following four rows, followed by (2).

| $r$ | $u$ | $y_0$ | $m$ |
|---|---|---|---|
| 0 | 0 | 0 | $(0,0)$ |
| 1 | 1 | 2 | empty |
| 2 | 0 | 1 | empty |
| 3 | 1 | 5 | empty |

For a power of two $k=2l$ compute

$$
 (u_L,y_L,m_L)=F(l,r),\qquad (u_R,y_0,m_R)=F(l,y_L).
$$

Set $u=u_L+u_R$. If $m_R=(i,v)$ use $m=(l+i,u_L+v)$.
Otherwise retain $m_L$. The two index ranges are consecutive and the
second count starts after exactly $u_L$ odd inputs, so this is the
correct marker for $r$. Finish with (2) for $z$. This proves the
recursion by induction. Zero is a valid local argument, even for
positive original inputs.

The right call depends on the left output. A logarithmic recursion
stack does not imply logarithmic parallel depth for this algorithm.

[Lean definition of valid summaries, composition and lifting](../../ConjectureLab/CollatzMarkedBlock.lean)
· [Recursion and correctness](../../ConjectureLab/CollatzMarkedJump.lean)

## 2. Recovering the first time after an overshoot

Take

$$
 k=2^{\lceil\log_2(B+1)\rceil},\qquad (u,y,m)=F(k,4x).
$$

Return $t+d$ exactly when $y\le2$, $m=(t,d)$ and $t+d\le B$.
In all other cases report $D(x)>B$.

**Proof.** Suppose $x$ first reaches 1 after $t$ shortcuts, with
$d=u_t(x)$. The first ordinary time is $t+d$ because an odd shortcut
uses two ordinary steps and its omitted intermediate value is above 1.
The [shift by two halvings](queries.md) gives a first visit to 1 from
$4x$ at $t+2$. Its last two shortcuts must be $4\to2\to1$.
Indeed, the only positive predecessor of 1 is 2 and the only
predecessor of 2 above 1 is 4. This includes $x=1,2$. Consequently

$$
 T^t(4x)=4,\qquad u_t(4x)=d,\qquad
 T^k(4x)\le2\ \Longleftrightarrow\ t<k.
 \tag{3}
$$

For the count, the first two and the last two shortcuts of the
shifted path are even. Removing either pair leaves all $d$ odd
inputs. After time $t$ only 2 and 1 occur, so the last input
divisible by 4 in any block covering $t$ is precisely at $t$.
Conversely $y\le2$ forces a visit to 1 and hence the existence of
$t,d$ in (3). Therefore the test reads the true pair even after an
arbitrarily long overshoot. Every $D(x)\le B$ has $t\le B<k$, which
proves completeness.

If $y=4$, the relevant 4 is at the excluded position $k$. An earlier
multiple of 4 in the tag would give the wrong time. For instance
$F(8,96)$ has $y=4$ and marker $(7,2)$, whereas $D(24)=10$.
For $x=1,B=0$ the block has length one, with output 2 and marker
$(0,0)$, giving the correct answer 0.

This test finds the count $d$ directly. It does not require a supplied
count in the [terminal rounding formula](residue.md), a search over
[sets of odd positions](delay.md), or a binary search in the endpoint
oracle of [the query report](queries.md).

[Lean theorems `Valid.read_iff`, `deadline_iff` and `deadline_none`](../../ConjectureLab/CollatzMarkedJump.lean)

## 3. Work and the size of the bottom tables

Let $M(s)$ bound multiplication time on $s$-bit inputs, with $M(s)/s$
nondecreasing and $M(2s)=O(M(s))$. First reject $n>B+1$ because every
ordinary step decreases a positive input by at most a factor of two.
After this check the input to the root has $O(k)$ bits.

At a node of length $s$, the reduced argument has at most $s+1$ bits.
Every output on this argument has $O(s)$ bits since $T(z)\le2z$.
In fact if $r<2^{s+1}$ then $T^s r<2\cdot3^{u_s(r)}$ by the
[block bound](../../ConjectureLab/CollatzMarkedJump.lean).
For clarity, if $r<2^s v$ one has $T^s r<3^{u_s(r)}v$ for every
positive integer $v$. For $s>0$ the first shortcut takes an even $r$
below $2^{s-1}v$ and an odd $r$ below $3\cdot2^{s-1}v$. Induction
proves the claim. The left child receives the reduced argument and
the right child receives the output on that argument after half the
steps. Both thus have $O(s)$ bits. No child receives the unreduced
high part of its parent's input. This proves the local operand bound
at every scale.

The power $3^u$ in (2) can be obtained in $O(M(s))$ work by recursive
squaring on geometrically decreasing exponents. The lift, shifts,
additions and marker operations fit the same bound. At a level of
$k/s$ nodes of length $s$,
$(k/s)M(s)\le M(k)$. There are $1+\log_2 k$ levels and $B+1\le k<2(B+1)$,
so the total including input inspection is

$$
 O\big(n+M(B+1)\log(B+2)\big).
 \tag{4}
$$

[Harvey and van der Hoeven](https://doi.org/10.4007/annals.2021.193.2.4)
give $M(s)=O(s\log(s+2))$. The bound then has the form in the
introduction. Doubling from the first power of two at least $n$ costs
$O((D+1)\log^2(D+2))$ if the first time $D$ exists, since $n\le D+1$.

With unit leaves there are still $k$ leaf calls. The work reduction
comes from local arithmetic on short operands. One may also reduce
the number of dependent calls in a random-access implementation.
For large $B$ choose the largest power of two $s\le(\log_2 B)/4$.
Store all $2^{s+1}$ reduced rows of length $s$. Even constructing
each row independently by $s$ elementary steps on $O(s)$-bit
operands costs in total $O(B^{1/4}\log^2(B+2))$ bit operations.
A row uses $O(\log(B+2))$ bits. At this cutoff the evaluation tree
has $k/s=O(B/\log B)$ table lookups, and fewer internal nodes than
lookups. No table exponential in the full budget is needed. Estimate
(4) also holds with unit leaves and no random access.

## 4. Detecting any earlier repeat from the final window

For this part the start is $x$ itself and $B$ measures **shortcuts**.
Write

$$
 z_i=T^i x,\qquad v_i=z_i\bmod 2,\qquad L=n+B.
$$

Use the recursion of Section 1 at length $2^{\lceil\log_2(L+B)\rceil}$
with one additional output. A leaf returns its input parity, and an
internal node concatenates the two words in order. Equation (1)
preserves all the bits returned from its reduced argument. Thus this
gives the first $L+B$ actual parities after discarding surplus bits.
The word requires $O(n+B)$ bits. Copying words at every level takes
$O((n+B)\log(n+B+2))$ work in total.

**Window criterion.** For every $0\le i\le B$,

$$
 z_i=z_B
 \quad\Longleftrightarrow\quad
 (v_i,\ldots,v_{i+L-1})=(v_B,\ldots,v_{B+L-1}).
 \tag{5}
$$

The forward implication is determinism. For the converse, starts
$a,b$ sharing $L$ parities with $u$ odd inputs satisfy

$$
 2^L(T^L a-T^L b)=3^u(a-b).
$$

The same affine offsets cancel at each step. Hence $a\equiv b\pmod{2^L}$.
This is the standard finite-prefix property of Collatz parity vectors.
Here $T(z)\le2z$ and $x<2^n$, so $z_j<2^{n+j}\le2^L$ for every
$j\le B$. The congruence therefore gives equality. No heuristic on
the growth of the orbit is involved.

Now put $I_B=\{i:0\le i<B,\ z_i=z_B\}$. Some pair $z_a=z_b$ with
$a<b\le B$ exists if and only if $I_B$ is nonempty. Indeed, shift both
indices forward by $B-b$ to get $a+B-b\in I_B$. This removes the need
to compare all pairs of windows.

[Lean parity output and window criterion](../../ConjectureLab/CollatzMarkedParity.lean)
· [Finite-prefix equivalence](../../ConjectureLab/CollatzCylinders.lean)
· [Repeat through a given index](../../ConjectureLab/CollatzMarkedCycle.lean)

### Computing the list by one exact product

The empty list is immediate for $B=0$. Otherwise take a power of two
$W=2^{\lceil\log_2(L+1)\rceil}>L$ and form

$$
 U=\sum_{j=0}^{B+L-1}v_j W^j,\qquad
 V=\sum_{j=0}^{L-1}v_{B+j} W^{L-1-j}.
$$

Each coefficient of the formal product has at most $L$ unit
contributions, so there are no carries in base $W$. The digit of
$UV$ at position $i+L-1$ is therefore

$$
 c_i=\sum_{j=0}^{L-1}v_{i+j}v_{B+j}.
$$

With $w_i=\sum_{j=0}^{L-1}v_{i+j}$, the Hamming distance between the
two windows is exactly $w_i+w_B-2c_i$. Retain index $i<B$ precisely
when this is zero. This is binary pattern matching by convolution.
The window weights follow from $w_{i+1}=w_i+v_{i+L}-v_i$.
Everything is exact, with no hash collisions or per-candidate
recomputation of orbit states.

Let $N=n+B$. Pack the fields consecutively and read the product
digits sequentially, using $O(N\log(N+2))$ bit operations apart from
the multiplication. Shifting the entire product for every query
would spoil this bound. The two operands have $O(N\log(N+2))$
bits each. One fast multiplication and the parity recursion together
cost $O(N\log^2(N+2))$ bit operations. This covers returning all
indices in binary. If only existence is needed, exact string matching
with the final window also suffices.

### Least period and first cycle index

If $I_B$ is nonempty, the least shortcut period $p$ on the eventual
cycle and its entry index $\mu$ can be read from the same data. Set

$$
 i_*=\max I_B,\qquad p=B-i_*.
$$

The equality $z_{i_*}=z_B$ gives $z_{j+p}=z_j$ for $j\ge i_*$.
If $z_B$ had a smaller positive return time $q<p$, then
$z_{i_*+q}=T^q z_B=z_B$ would contradict maximality. This proves
minimality.

To recover $\mu$, use the last index $0\le j<i_*$ at which
$v_j\ne v_{j+p}$ and add one, or return 0 if there is no mismatch.
Indeed, given $z_{j+1}=z_{j+p+1}$, the equality $z_j=z_{j+p}$
is equivalent to equality of their parities. Each branch of $T$
is injective. Starting at $i_*$ and moving backwards therefore
extends periodicity exactly to this stated index. An earlier
entry onto the same cycle would make its least period $p$ hold
there too, contradicting the mismatch. The extra work is one
comparison of two bit strings. The ordinary duration of a period
is $p+\sum_{j=i_*}^{B-1}v_j$.

## 5. What doubling certifies

At each power of two $B$ first run the deadline test of Section 2,
using the ordinary budget $B$. Also test the shortcut horizon $B$
of Section 4. Obtain $z_B$ as the endpoint of $F(B,x)$ if needed.
This additional evaluation fits the same work bound.

* If the deadline succeeds, return the first ordinary time.
* If $I_B\ne\varnothing$ and $z_B>2$, report a nontrivial cycle.
  Any $i\in I_B$ gives $T^{B-i}z_B=z_B$ and the corresponding
  ordinary return by adding the odd count of that block.
* Otherwise increase the budget. A repeat with $z_B\le2$ is on the
  trivial shortcut cycle. The ordinary time may still exceed $B$.

A positive repeated state above 2 cannot later visit 1. Such a visit
would trap every sufficiently late state in $\{1,2\}$, contradicting
arbitrarily late returns to that state. This also excludes an earlier
visit to 1 from the given $x$. Conversely, if the shortcut orbit is
bounded then a state repeats. In case of a visit to 1, eventually the
deadline covers the exact ordinary cost. If there is no such visit,
every endpoint is above 2 and every sufficiently large $B$ detects
a repeat. Either successful exit implies boundedness, by eventual
periodicity. Boundedness for the ordinary and shortcut maps is
equivalent since the omitted ordinary states are of the form $3z+1$.

It follows that the procedure runs forever exactly on unbounded orbits.
For a map on positive integers such an orbit is injective and eventually
leaves every bounded set. Failure at any finite budget supplies no
certificate of this behavior.

For a bounded shortcut orbit with preperiod $\mu$ and least period $p$
there is a repeat at $\mu+p$. If 1 ever occurs, it first occurs before
$\mu+p$, and the first ordinary time is at most $2(\mu+p)$. Thus
starting at the least power of two at least $n$ and doubling gives
the unconditional output-dependent bound

$$
 O\big((n+\mu+p)\log^2(n+\mu+p+2)\big).
$$

The costs form a geometric sum up to logarithmic factors. For the
trivial cycle the algorithm can stop before the first repeat is tested.
If the cycle indices themselves are requested, continue to the first
budget with a repeat.

[Lean proofs of the cycle witness, exclusion of a visit, and `bounded_iff`](../../ConjectureLab/CollatzMarkedCycle.lean)

## 6. Formal scope and references

The Lean modules prove the summary law, the deadline test in both
directions, correctness of the optional parity word, (5), the equivalence
with any repeated pair, and the characterization of bounded orbits.
The Lean definition `repeatTest` is a direct specification of the
window comparisons. The packed product, the recovery of the least
period and preperiod, the table implementation and the complexity
estimates are mathematical arguments here. The running time of the
literal Lean list operations is not used in these arguments.

* R. Terras, [A stopping time problem on the positive integers](https://doi.org/10.4064/aa-30-3-241-252), *Acta Arithmetica* **30** (1976), 241–252. Background on finite residue classes for the shortcut map.
* A.-S. Elsenhans, [Numerical verification of the Collatz conjecture for billion digit random numbers](https://doi.org/10.1007/s40993-026-00811-5), *Research in Number Theory* **12** (2026), article 116. See Section 4.2, Lemmas 5.4 and 5.6, and Theorem 5.8.
* D. Harvey and J. van der Hoeven, [Integer multiplication in time $O(n\log n)$](https://doi.org/10.4007/annals.2021.193.2.4), *Annals of Mathematics* **193** (2021), 563–617.

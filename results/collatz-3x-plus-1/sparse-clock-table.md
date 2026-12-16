# An indexed table of exact Collatz clock reductions for all inputs through N

[The sparse set and its distribution](tilted-carrier.md) ·
[Interval compression](tilted-compression.md) ·
[Information in the density](record-information.md)

For the same construction with a smaller set and exponent $15/16$,
see [Binary fourth moments, §6](tilted-energy.md#6-a-smaller-set-carrying-the-remaining-clocks).

## 1. A finite algorithm

Write $T(2v)=v,\ T(2v+1)=3v+2$. Let $J_i(x)$ count the odd
inputs before time $i$ in the shortcut orbit, so the corresponding
ordinary time is $i+J_i(x)$. Use
$$
 n=\operatorname{bitlength}(N),\quad \gamma=\log_2 3,\quad
 \delta=1/100000,\quad M=2^{20},\quad \eta=9399/10000 .
$$
The following result concerns a data structure for many possible
queries on $1\le x\le N$. The model is a word RAM with
$\Theta(\log(2N))$-bit words, random access, arithmetic including
multiplication, comparisons, shifts and bitwise operations.
An integer of at most $C n$ bits, with $C$ an absolute constant,
can be represented and manipulated in a constant number of word
operations. The constants in the algorithm are large.

**Theorem.** There is deterministic preprocessing using
$$
           O(N^\eta\operatorname{polylog}(2N))\text{ time},
           \qquad O(N^\eta)\text{ words of storage}.              \tag{1}
$$
Afterwards each query takes $O(1)$ word operations. The following
outputs are available.

1. An integer $v\le x$ on the orbit and the **exact** pair of
   accumulated counts $a,b$. Every preceding state exceeds $v$.
   The first-arrival time at 1 from $x$ is exactly
   $a+b+D(v)$, where $D(v)$ is the ordinary first-arrival time
   from $v$ and $\infty$ is allowed. The possible $v$ belong
   to an enumerated set of size $O(N^\eta)$.
2. For any chosen deadline $B\le n^C$ at preprocessing, with
   $C>0$ fixed, the exact first shortcut, odd and ordinary counts
   if 1 is reached by $B$ shortcuts, and a single symbol for
   later arrival or nonarrival. One may use an ordinary deadline
   instead, or query any shorter deadline.
3. With no time deadline the table returns either exact arrival
   clocks, a certified eventual nontrivial cycle, or a first
   exit from the **enumerated set of states** through $N$, with
   its integer value and two accumulated counts. A query within
   the table can point to stored cycle data. Listing an entire
   cycle has an additional output cost.

For the last assertion we follow each state of a specified sparse
set $\mathcal V$ to its next visit to $\mathcal V$. Exiting means
that the next such visit exceeds $N$. The full orbit is allowed
to exceed $N$ between visits. The algorithm finds all cycles
whose members in $\mathcal V$ are at most $N$, including every
cycle with ordinary maximum at most $N$. A reported exit is
inconclusive about the subsequent orbit.

Among $x\le N$ the number of bounded starts for which the table
reports an exit is $o(N)$. Thus the fraction of all starts
reporting an exit tends to the natural density of escaping
orbits. This last conclusion is qualitative. No absence of exits,
cycles or escaping orbits is asserted.

**Scope.** These are algorithmic bounds on paper. The deterministic
construction and its correctness need no theorem asserting
arrival at 1, positive density or a time bound on successful inputs.
The sublinear exponent in (1) uses the paper input
[Interval compression, part 1](tilted-compression.md), with
ineffective constants. For the final density assertion we use
[The sparse set, Theorem 2](tilted-carrier.md), abbreviated TC.
In particular no numerical saving at presently practical $N$ is
claimed. The lookup time does not include preparation. Storing
the table is exponential in the bit length of an individual query.
Section 7 gives the exact reduction and a smaller graph search
on one $n$-bit input without preprocessing in
$O(n\log^2(2n))$ bit operations. Section 8 concerns verification
of a whole initial segment.

The [Lean proof](../../ConjectureLab/CollatzCarrierTest.lean)
includes the deterministic reduction in §2, the block exclusion
in (7) and the equivalence of §8. In its notation
`Carrier.Hit.tail` places the first hit in the local block.
The lemma `Carrier.block_bound` proves the strict bound by
$M2^p$ when there is a later crossing, and `Carrier.Hit.last`
gives the unique maximizing position in a large block.
`Carrier.verify_iff` is the verification equivalence, with
the descent tested in shortcut time. Construction of the
indices, the graph algorithms and all complexity and density
estimates are outside the formalization.

For comparison, [Information in the density](record-information.md)
uses a first failure of a halving test and an oracle precision
bound. The method here uses a tilted test to obtain a sparse
set with deterministic enumeration and direct indices. Block
iteration via low residues is classical, for example in
[Bařina (2025), §3.3](https://doi.org/10.1007/s11227-025-07337-0).
The split into two parity words uses their affine inverse
formula. For prior use of a split modular sum and sorted range
counts on a different family of Collatz words, see
[rStation 151, “Computing $T_b(Y)$”](https://rstation.ai/problems/collatz/papers/151),
an online research manuscript. The additional points are to count the range matches
by compression, assign a direct address to each match, and locate
the first failure without a separate online query at every step.

## 2. The reduction and the exact integer tests

Let $R_i(x)=(1-\delta)i-\gamma J_i(x)$, with $R_0=0$.
A record means $R_i\ge R_j$ for $0\le j<i$. Write $L(x)$ for
the first positive record or infinity. Use
$$
 k(y)=\max(0,\lceil(4/3)\log_2(y/M)\rceil)\quad\text{for odd }y
$$
and the maximum of this value and one for even $y$. Define
$\mathcal V=\{y:L(y)>k(y)\}$ and
$$
     a(x)=\min\{i:T^i x\in\mathcal V\},\quad b(x)=J_{a(x)}(x),
                   \qquad r(x)=T^{a(x)}x .                     \tag{2}
$$
Every even $y$ passes the record test in one step, so the set
is odd and includes all odd $y\le M$. By TC §2, (2) always
exists, $a(x)$ is a record, $r(x)\le x$ and every earlier value
exceeds $r(x)$. We may use the bound $a(x)<100010n+32$.
The same proof applies at any new starting point.

All finite tests may use integer comparisons. For example
$R_i\ge R_j$ uses
$$
                2^{99999(i-j)}\ \ge\ 3^{100000(J_i-J_j)} .
$$
Such comparisons are used during preprocessing. For an odd
input $y$, once a first record at time $l>0$ is known,
$$
              l>k(y)\quad\Longleftrightarrow\quad
                            y^4\le M^4\,2^{3(l-1)} .            \tag{3}
$$
If no record has occurred through $\lceil4n/3\rceil$ and
$y\le N$ is odd, the answer is also failure. No floating-point
arithmetic is needed.

## 3. Enumerating and indexing the sparse set

For a parity word $w$ of length $t$ write $j_i$ for its
number of ones before position $i$, with positions starting
at zero. Define its residue
$$
        A_w=-\sum_{0\le i<t,\ w_i=1}
                    2^i 3^{-j_i-1}\pmod {2^t}.                  \tag{4}
$$
Use the least nonnegative residue. The map from starting
classes modulo $2^t$ to words is bijective. In fact the two
lifts of a class have states at time $t$ differing by
$3^{j_t}$, so they give opposite next parities. The affine
iteration formula gives (4). For a prefix $p$ of length $l$
let $A_{p,t}$ denote the **sum in (4) lifted to modulus $2^t$**,
using each inverse at that larger modulus. Knowing only the
least representative modulo $2^l$ is insufficient.
For a split $w=pq$ with prefix count $j$ one has
$
           A_{pq}\equiv A_{p,t}+2^l3^{-j}A_q\pmod {2^t}.        \tag{5}
$

Treat integers below $2M$ separately by a fixed table. For
$j_0\ge1$ divide the shell $M2^{j_0}\le y<M2^{j_0+1}$ into
$M$ blocks
$$
                I=[c2^{j_0},(c+1)2^{j_0}),\qquad
                       M\le c<2M .
$$
For the top shell we may enumerate it fully and ignore $y>N$.
Let $t=\lceil4j_0/3\rceil$ and $l=\lfloor t/2\rfloor$.
Every member of $\mathcal V$ here has $R_i(y)<0$ for
$1\le i\le t$, since $k(y)\ge t$. We enumerate **all** starts
in $I$ with these prefix inequalities.

* Enumerate every prefix $p$ of length $l$ satisfying the
  inequalities through $l$. Store $A_{p,t}$ and the count $j$.
* For each possible $j$ form a list of all suffixes $q$ of
  length $t-l$ satisfying
  $$(1-\delta)(l+i)-\gamma(j+j_i(q))<0
                                    \qquad(1\le i\le t-l).$$
  Sort the list by the integers
  $B_{j,q}=[2^l 3^{-j} A_q]_{2^t}$, where the brackets mean
  least residues. These integers are distinct for fixed $j$
  by the parity bijection and invertibility of three modulo
  powers of two. Store also a direct array from $q$ to its
  rank, using its $t-l$ bits as index.
* For each prefix $p$ use its count $j$ and search in that
  sorted list for the circular interval
  $I-A_{p,t}$ modulo $2^t$. This gives at most two ordinary
  rank intervals by binary search. Each match is a distinct
  starting integer. Indeed $2^{j_0}\le2^t$, so the residue
  in (5) has exactly one representative in $I$ for a match.
  Conversely every required start occurs.

All matches already satisfy the hypothesis of the compression
estimate at $j_0,t$, since
$\gamma J_i-i>-\delta i\ge-\delta t$. Hence there are
$O(2^{\eta j_0})$ matches per block. Testing (2) on each
matched start through $k(y)$, which may exceed $t$, filters
to precisely the elements of $\mathcal V$ there. Construction
of the lists, sorting, and the binary searches before listing
matches cost
$$
              O(2^{2j_0/3}\operatorname{poly}(1+j_0)).
$$
This follows from $\max(l,t-l)\le2j_0/3+1$ and polynomial cost
per word, including the integer powers in the tests. Since
$2/3<\eta$ and $M$ is fixed, summing the preprocessing and the
match costs over the shells gives (1) for enumeration.

### 3.1. A direct address

Reserve a constant number of words per **unfiltered** match.
For each triple $(j_0,c,p)$ store the count $j$, the at most
two rank intervals just found and the beginning of the storage
for each. The address of a given valid $v$ is now determined
by its shell and block, the first $l$ parities $p$ and the
suffix rank for its next $t-l$ parities. Subtract the beginning
rank of the matching interval and add its storage offset.
The extra arrays indexed by prefixes or suffixes have combined
size $O(N^{2/3}\operatorname{polylog}(2N))=O(N^\eta)$.
There is no hashing or search through a list at query time.

To recover the two words from $v$, for each short block size
through $\lceil2n/3\rceil+2$ one may store the forward parity
word and endpoint data by low residue, as in §4. Reading the
prefix, jumping to its endpoint and reading the suffix then
costs $O(1)$ operations. Shell indices and binary lengths are
also available in constant time by splitting an $n$-bit number
into a bounded number of chunks of at most $\lceil n/3\rceil$
bits and tabulating the bit lengths on chunks. Each shell and
block uses direct arrays of pointers to its prefix and rank
tables. The extra space bound just given includes these tables.

## 4. Finding the first failure in constant query time

Take $p=\max(1,\lfloor n/3\rfloor)$ for the block length in
this section. A bounded initial range of $n$ can be handled
directly. A block with integer input $Y=r+2^p q$,
$0\le r<2^p$, satisfies at every $0\le i\le p$
$$
       J_i(Y)=J_i(r),\qquad
       T^i Y=T^i r+3^{J_i(r)}2^{p-i}q .                        \tag{6}
$$
Here $T(0)=0$ for constructing the table. Store the counts,
the powers and the integer endpoints on the right, and the
last local record index among $0,\ldots,p$, all by residue $r$.
Use the same construction for the additional short block lengths
in §3.1. This takes $O(2^{2n/3}\operatorname{poly}(n))$
storage and time with rounding constants absorbed.

We explain first how to test membership in $\mathcal V$ on a
given $v\le N$ in $O(1)$ operations. Check parity. For odd $v$
run blocks of length $p$ up to $\lceil4n/3\rceil$ with one
possibly shorter last block. For each block size, entering low
residue, elapsed length and preceding odd count, tabulate
the first strictly positive index within that block with
nonnegative tilted value **relative to the original start**,
or the absence of such an index. In fact at elapsed time $e$
with count $j$ the test at offset $i>0$ uses
$(1-\delta)(e+i)-\gamma(j+J_i(r))\ge0$. All parameters other
than the residue have only polynomially many possibilities in
$n$. Use (6) to move between the bounded number of blocks.
If a crossing occurs apply (3) with the first crossing length.
Otherwise accept the odd input as a member of $\mathcal V$.
All integer powers involving the large denominator of $\delta$
are needed only to build the tables.

The following observation avoids applying even this test to
every state along (2). Partition the first $100010n+32$ steps
into length-$p$ blocks, extending the last one to length $p$.
Use the left endpoint of each block and exclude its right
endpoint for assigning potential hits. The total number of
blocks is bounded absolutely. Earlier states before the first
failure can move up as well as down. The states examined through
this horizon still have $O(n)$ bits since $T(y)\le2y$ for $y\ge1$.

Suppose the first failure is at position $i<p$ within a block
starting at $Y$. It is a **local** record of that block because
it is a record of the entire path. If there is a later local
record in the block, including the right endpoint, let $i+l$
be the next one. This $l$ is precisely $L(T^i Y)$, since the
height at $i$ was the maximum up to $i$. By (3) necessarily
$$
        Y\le 2^i T^i Y\le M2^{i+3(l-1)/4}<M2^p .               \tag{7}
$$
The strict inequality follows from $l\ge1,\ i+l\le p$.

* For **every** $Y<M2^p$ tabulate the first visit to $\mathcal V$
  in offsets $0\le i<p$, including the two counts and value, or
  a mark that none occurs. This costs only
  $O(M2^p\operatorname{poly}(n))$ time and words, since all
  the checks have length $O(n)$.
* For $Y\ge M2^p$ the only candidate for the **global first**
  visit in this block is its last local record, by (7).
  Retrieve it by (6). If it is the right endpoint, let the
  following block handle it. Otherwise evaluate the single
  candidate and test membership as above. Values larger than
  $N$ can be ignored since $r(x)\le x\le N$.

Take the earliest hit found, using the accumulated counts from
previous blocks. All reported hits are real visits, and the
global first one is among them by the two cases. The time
bound in TC §2 ensures one is found before the final right
endpoint. This proves the constant-time retrieval of (2).
In fact the auxiliary tables in this section alone, for returning
$(a,b,v)$ without a direct address in the sparse set, can use
$O_\epsilon(N^\epsilon)$ time and space of preprocessing for
any fixed $\epsilon>0$. Take $p=\max(1,\lfloor c_\epsilon n\rfloor)$
with $0<c_\epsilon<\min(1/3,\epsilon)$ and omit the larger block
tables of §3.1. The number of online blocks then depends on
$\epsilon$ but remains constant in $N$.

## 5. The deadline and the graph

For a deadline $B\le n^C$ prepare from each filtered $v$ its
first clocks at 1 through $B$ shortcuts or the later symbol.
The preprocessing per $v$ is polynomial in $n$, since the
intermediate values have at most $n+B$ bits. This is also
possible by whole blocks (6) during preparation. A hit within
$p$ steps requires the block input to be at most $2^p$, by
$2^iT^i Y\ge Y$. The first hit within such a block is therefore
tabulated exactly on $1\le Y\le2^p$, including the endpoint.
Use a shorter final block if required. The preparation can
reuse scratch space, and each retained answer needs only a
constant number of words. On a query retrieve $v$ and its
address and add $a,b$. Compare with the requested deadline,
using the sum of the two counts for ordinary time. A preparation
through $B$ shortcuts suffices for any ordinary deadline at
most $B$. This proves the second output.

For the third output put one directed edge from each filtered
$v\ne1$ to
$$
         s(v)=r(Tv),\qquad
         (\Delta a,\Delta b)=(1+a(Tv),\,1+b(Tv)).               \tag{8}
$$
The starting $v$ is odd. Stop at 1. Mark an exit if
$s(v)>N$. One has $s(v)\le Tv=(3v+1)/2$ and the length
of this edge is $O(n)$ by TC. During preprocessing it can be
found by the finite test from $Tv$ in $\operatorname{poly}(n)$
time even when $Tv>N$. All steps to $s(v)$ after the first
one avoid $\mathcal V$ strictly before that endpoint, by
definition of $r$. This is therefore the exact first-return
map to the sparse set on nonterminal vertices. For an in-range
successor use the direct address of §3.1.

Process the directed graph once, with a stack of currently
visited vertices and the completed outcomes at previously
processed vertices. A walk ends at 1, a marked exit, a
completed outcome or a vertex on the current stack. In the
last case the relevant stack suffix gives a cycle with period
obtained by summing its edge counts. Propagate the ending type
and the cumulative counts backwards, storing the counts to first
arrival at 1, first exit, or the first vertex on the indicated
cycle of the sparse graph. Each new vertex is pushed and
completed once, with a constant number of words. All counts
are $O(n(1+N^\eta))$, hence fit in $O(1)$ words. Reattaching
the initial prefix from §4 gives the desired output.

A cycle in (8) lifts to a closed walk under $T$. It cannot
contain 1, since 1 is a terminal vertex and belongs to
$\mathcal V$. The sum of its edge lengths is the **least**
shortcut period along a simple graph cycle. Indeed an earlier
return to its starting vertex would be another visit to
$\mathcal V$, contradicting either the first-return property
inside an edge or simplicity on the graph. Adding the odd
counts gives the least ordinary period, since every cycle here
contains an odd vertex and skipped states are even. Conversely
every cycle visits $\mathcal V$ by TC §2. Following its
successive visits gives the graph cycle whenever all these
visits are at most $N$, with the trivial cycle represented
by termination at 1. Full paths can be regenerated from the
listed vertices and lengths. A pointer to this description
costs one word.

The construction uses storage (1), since every enumerated key
and graph vertex has constant final storage and transient
polynomial workspaces can be reused. A simple comparison sort
on the smaller half-word lists suffices. The construction need
not know the ineffective constant in the cardinality bound.
For example, count the matches by the rank intervals before
allocating their storage.

## 6. What remains after a graph exit

The fraction of bounded starts through $N$ reporting an exit
tends to zero. To see this, fix a cutoff $Y$ first. All bounded
orbits of the finitely many $v\le Y$ have a common finite
bound. Once the graph limit exceeds that bound, no bounded
start with $r(x)\le Y$ can report an exit. No computable value
of the common bound is required for this argument. The remaining
fraction is $O(Y^{-\chi})$ by TC (3). First let $N$ and then
$Y$ tend to infinity. Every escaping start reports an exit,
since it cannot stay on a finite graph indefinitely. Existence
of its natural density follows from TC (3) by summing the
limiting distribution of $r(x)$ over the escaping states.

The argument still works when the graph limit is an arbitrary
$P=P(N)\le N$ tending to infinity. Treat $r(x)>P$ itself as
the initial exit, and use the index and graph of §§3, 5 up to
$P$ with the separate reduction tables of §4 up to $N$.
For fixed $\epsilon>0$ the preprocessing in this variant costs
$$
           O_\epsilon(N^\epsilon+
                     P^\eta\operatorname{polylog}(2P)).
$$
The same finite-cutoff argument gives $o(N)$ unresolved bounded
starts for **every** such choice of $P$. Even in the absence
of a deadline, all the reported arrival times are exact. An
unresolved exit remains a third outcome, including on inputs
which eventually return. No result here bounds the time before
such a return for a particular unresolved start.

## 7. One input without a prepared table

Here $n$ denotes the bit length of the specified positive integer
$x$ itself. The following result counts bit operations. It does
not require a word RAM of word length $n$.

**Theorem.** The exact reduction $(a,b,v)$ in (2) can be computed
in $O(n\log^2(2n))$ bit operations without any table depending on
an upper limit for the input. In the same cost one may continue
to the first of the following outcomes on the graph through $n$
(the *value* $n$, not $2^n$).

* Exact first arrival at 1, including both clocks.
* A certified nontrivial cycle.
* A visit to $\mathcal V$ above $n$, with exact vertex and
  clocks, leaving the future unresolved.

The number of unresolved bounded starts through $X$ is $o(X)$.
The number for which the *initial* reduction already has
$v>n$ is $O(X(1+\log X)^{-\chi})$, $\chi=1-\eta$.
This quantitative statement is only about the first reduction.

**Reading records.** Put $L=100010n+32$. Produce the parity
word of length $L$ by the binary splitting in
[Marked jumps, §§1–3](marked-jump.md). The affine splitting
method also appears in [Elsenhans, §§3–5](https://doi.org/10.1007/s40993-026-00811-5).
For a block of length $s$ only the low $s$ bits of its
argument are needed to get all its parities. Recursively process
the first half on its own low residue, restore the endpoint
by (6), and use this as the second input, reducing again.
Return the count and reduced endpoint by the same formula.
Each level involves $O(n)$ bits in total and $O(n\log(2n))$
work with the multiplication bound of
[Harvey and van der Hoeven](https://doi.org/10.4007/annals.2021.193.2.4).
Powers of three by binary powering have the same work order
as a multiplication at the final size, by geometric summation.
Copying the parity lists costs at most linear work per level.
The recursion has $O(\log(2n))$ levels. It recovers a parity
word but does not form all successive full-size orbit values.

For a scan of the tilted records it suffices to compare
$p\ln2-q\ln3$ to zero for
$p=99999(i-j)>0$, $q=100000(J_i-J_j)\ge0$ and $0\le j<i\le L$.
Use the uniform bound
$$
                   |p\ln2-q\ln3|\ge 1/(16p^{15})
$$
from [Two logarithms](approximations.md), with a
[Lean certificate](../../ConjectureLab/LogTwoThreeCertificate.lean).
Compute both logarithms to absolute error at most
$1/(128(100000L)^{16})$ as dyadics with a common denominator.
The resulting linear form has the correct sign, since its
error is at most $1/(64(100000L)^{15})$. This precision takes
$O(\log(2n))$ bits. For instance use the series
$2\sum_{j\ge0}v^{2j+1}/(2j+1)$ for $v=1/3,1/2$ with a geometric
tail bound, taking polynomial work in $\log(2n)$.
Updating the two possible increments of the scaled tilted value
now uses $O(\log(2n))$ bits each time. Scan for its record indices,
retaining the odd counts as well.

**Selecting a record.** Use all complete gaps between successive
records through position $L$, in chronological order. Each gap
starts at a record and has length $l$ equal to the first positive
record time from there. Group consecutive gaps in a binary tree
balanced by *number of gaps*. The length $s$ of a node is the
sum of its gap lengths. At each node store the affine data
$$
                    Y\longmapsto(3^jY+B)/2^s
$$
for its parity subword. For two children with successive lengths
$s_1,s_2$ and data $(j_1,B_1),(j_2,B_2)$ the combined numerator
offset is $3^{j_2}B_1+2^{s_1}B_2$ and the count is $j_1+j_2$.
All entries need $O(s)$ bits apart from indices. Within each
leaf compute these data by balanced splitting of its letters.
Over all leaves the cost is $O(n\log^2(2n))$. At each higher
level the lengths sum to at most $L$, so the combined data have
the same overall cost bound. Carrying lengths and tree indices
takes at most $O(n\log(2n))$ additional bits per level.

At a node with starting value $Y$, if $Y\ge M2^s$ skip every
record at the start of one of its gaps. None can be the desired
failure by (7), applied to that gap inside this length-$s$ block.
Otherwise the input has $O(s+1)$ bits. At a leaf test oddness
and (3) exactly. At an internal node the input to the right
child is obtained using the affine data of the left child.
Test the left child first and use the right child only if
necessary. This uses $O(s\log(2s))$ bit operations at a node
which is not skipped. The test for skipping uses the length
of $Y$ since $M$ is a power of two. A long operand passed
to a skipped child has already been charged to the parent,
or to the original input at the root. Again the costs sum to
$O(n\log^2(2n))$. One can process the lists by levels, passing
a flag for all descendants of a skipped node and selecting the
earliest qualifying leaf at the end. This gives the same bound
with sequential copying and scans.

If no complete gap starts at a failure, the last record through
$L$ must be the required hit, since $a(x)<L$ and it is a
record. This includes the case of no complete gap. Its state
can be read by the full product over the completed gaps,
with empty product allowed. Together with the stored counts
this proves the bit bound for (2). The use of the complete-gap
tree is the additional step beyond computing a marked block
or checking repetitions through a fixed budget.

**Small graph.** If $v\le n$, one may follow (8) on the fly
until reaching 1, leaving $[1,n]$ or detecting a repetition.
There are $O(n^\eta)$ possible in-range vertices. On $O(\log(2n))$-bit
inputs each edge of (8) costs only $\operatorname{polylog}(2n)$
bit operations by the direct finite rule. It is sufficient to
use the two-speed repetition test, advancing one copy by one
edge and another by two. If a terminal or exit occurs, replay
the single walk for its clocks. Otherwise once both are on a
cycle their phase difference advances by one each round.
They meet within one additional lap. A further traversal can
supply the whole cycle and its counts. This gives
$O(n^\eta\operatorname{polylog}(2n))=o(n)$ extra work for large
$n$, with no random-access graph required. The exponent saving
uses the compression estimate, unlike the initial bit reduction.

For $x>\sqrt X$ one has $n\ge(\log_2 X)/2$. The claimed bound
on first exits follows from TC (3), including the discarded
$\sqrt X$ smaller starts. For the qualitative assertion about
all exits on bounded orbits, apply the same fixed-cutoff
argument as in §6 with this variable graph size.

## 8. Verifying a finite initial segment

There is also a certificate application of §3 which does not
require a table of finite first-arrival times. The following
two assertions are equivalent.

1. Every positive integer through $N$ reaches 1.
2. Every $v\in\mathcal V\cap[2,N]$ has a positive iterate
   strictly below $v$.

The forward implication is immediate. For the converse, every
$2\le x\le N$ outside $\mathcal V$ has a smaller iterate by
(2), since the first visit is at positive time and strictly
below $x$. Strong induction now handles all $x\le N$. Given
a common bound $B$ on the length to try at the enumerated
vertices, one can decide whether all of these witnesses occur
through $B$ in $O(N^\eta\operatorname{poly}(n+B))$ bit operations
by §3 and direct checking on the sparse set. For
$B=\operatorname{poly}(n)$ this is sublinear in $N$.
A missing witness through the chosen bound is inconclusive.
Neither an a priori polynomial bound for such witnesses nor
the result of a numerical verification run is claimed.

# Constant-depth tests for a prescribed Collatz delay

Use the ordinary Collatz map $C$ and its shortcut $T$, with
$T(2z)=z$ and $T(2z+1)=3z+2$. Write $u_s(x)$ for the number of odd
inputs in the first $s$ shortcuts, $D(x)$ for the first ordinary time
at 1 when it exists, and $R=4/3$. The candidate

$$
d=d(x)=\min\{j\ge 0:3^jx\le 4^j\},\qquad D(x)=3d
$$

comes from [the balanced clock](balanced-clock.md). It can fail, even
at $x=2$. We give an input-only test that certifies the candidate on a
large class. Rejection gives no conclusion about convergence.

**Result.** Fix any $A>0$. There is a logspace-uniform family of
constant-depth, polynomial-size Boolean circuits with threshold gates
that, on a positive binary input $x$, returns either a certified first
time $3d(x)$ or a rejection. In every sufficiently large $[X,2X)$ the
test certifies at least

$$
 X\exp\!\left(-O_A\!\left(\frac{\log X}{(\log\log X)^A}\right)\right)
 \tag{1}
$$

distinct inputs **at one and the same time**. These inputs are units
modulo three. The lower bound is $X^{1-o(1)}$ and allows a proportion
tending to zero. It does not imply a bound for every input.

The soundness statements hold for all positive inputs and need no
analytic hypothesis. The count uses the uniform one-block estimate
from [Sections 3 and 4 of the balanced clock](balanced-clock.md),
including its local growth control. We specify that input in Section 2.
The formal results below prove the finite implications, with the estimate
as an explicit hypothesis. The analytic estimate and the circuit and
bit-complexity arguments are on paper. This tradeoff gives a weaker
count than the longer-depth test in the balanced clock report.

## 1. Multiplying counts without passing states between blocks

For $i\ge 0$ write

$$
 Y_i(x)=\left\lceil 3^i x/4^i\right\rceil .
$$

A segment of size $a\ge 1$ from $z$ to $y$ has the following conditions.

* $3\nmid z$, $T^{2a}z=y$, and $u_{2a}(z)=a$.
* Its additive error satisfies
  $0\le y-(3/4)^a z\le 1/16$.
* It satisfies an optional local condition $Q(a,z,y)$.

A schedule $(a_1,\ldots,a_k)$ is fixed in forward order. Set $i_0=0$ and
$i_j=a_1+\cdots+a_j$, with $i_k=d$. At block $j$ the test asks for a
segment from $Y_{i_{j-1}}(x)$ to $Y_{i_j}(x)$. Every pair of endpoints
is available before any segment test has taken place. Below we implement
the segment tests by small graphs.

**Why these endpoints work.** Along any concatenation of segments, let
$e_j$ be its actual output after $j$ segments minus $(3/4)^{i_j}x$.
Starting at $e_0=0$,

$$
 0\le e_j=(3/4)^{a_j}e_{j-1}+\epsilon_j<1/4,
 \qquad 0\le\epsilon_j\le 1/16.
 \tag{2}
$$

Indeed $(3/4)(1/4)+1/16=1/4$, and the inductive bound on the previous
error is strict. Each output is an integer, so it equals $Y_{i_j}(x)$.
In particular a concatenation ending at 1 has
$3/4<(3/4)^dx\le1$, hence $d=d(x)$. Conversely if $d=d(x)$ then
$Y_d(x)=1$, so the independent tests imply a concatenation ending at 1.

This hit is the first one. An earlier hit would force the final two
shortcuts to be $1\to2\to1$, contributing at least $1/4$ to the final
error. That contradicts (2). The omitted ordinary steps at odd inputs
only introduce values $3z+1>1$. Thus $2d$ shortcuts with $d$ odd
departures give exactly $3d$ ordinary steps. For the empty schedule
the positive input with $d=0$ is 1.

**Product bound.** Suppose each unit target $y$ has at least $B(a)$
distinct unit sources for every requested segment size $a$. Construct
the concatenations backwards from 1. In one stage the sources supplied
for distinct targets cannot overlap because the forward map at time
$2a$ is a function. Keeping only units allows the next inverse stage.
The number of distinct inputs is therefore at least

$$
 \prod_{j=1}^{k} B(a_j).
 \tag{3}
$$

This is an existence argument. The inverse tree plays no role in
testing an input.

[Lean proof of (2), the independent tests and (3)](../../ConjectureLab/CollatzBalancedFamilies.lean)
· [First-arrival criterion](../../ConjectureLab/CollatzBalancedClock.lean)

## 2. The input from inverse counting

We use the following statement about **one** segment, for absolute
constants $c,c_0>0$ and all sufficiently large $a$. For every positive
$y$ prime to three there are at least

$$
 B(a)\ \ge\ R^a\exp(-c\sqrt{a\log a})
 \tag{4}
$$

unit sources of segments of size $a$ as above, with the additional
property that every available subinterval of $l\ge c_0\log(a+2)$
shortcuts having $r$ odd inputs satisfies $3^r/2^l\le 1/2$. Here
$B(a)$ can be the ceiling of the right-hand side. All logarithms
without a subscript are natural.

This follows from the uniform-target construction through equation (7)
in [the balanced clock report](balanced-clock.md). It uses the published
marginal mixing estimate of [Tao, Proposition 1.14](https://doi.org/10.1017/fmp.2022.8),
the selection and weighted residue argument discussed there, and the
[fixed-clock routing theorem](linear-routing.md). In particular the
claim is uniform in $y$. A count only for the target 1 would not
justify the multiplication in (3). No claim about a joint mixing
theorem conditioned on an exact total is needed here.

Given $1\le h\le d$, choose a deterministic schedule

$$
 a_1=h+(d\bmod h),\qquad
 a_2=\cdots=a_{\lfloor d/h\rfloor}=h .
 \tag{5}
$$

All sizes lie in $[h,2h)$ and their sum is $d$. Choose a common
positive length $L\ge c_0\log(2h+2)$. Let $Q$ require simply that
each length-$L$ interval in the segment have multiplier $3^r/2^L\le1$.
Then every source counted in (4) satisfies $Q$. For $h$ sufficiently
large the product bound gives at least

$$
 R^d\exp\!\left(-c\,d\sqrt{\frac{\log(2h)}{h}}\right)
 \tag{6}
$$

certified inputs, since $\sqrt{a\log a}\le
a\sqrt{\log(2h)/h}$ throughout the schedule.

For fixed sufficiently large $h$ this already gives exponent
arbitrarily close to one. The circuits below allow $h$ to grow with
the input, with no need to know $c,c_0$ or their thresholds.

[Lean proof of the schedule and conditional lower bound](../../ConjectureLab/CollatzBalancedSchedule.lean)

## 3. A graph for one segment

Fix $a,L$ and a candidate segment input $z$. For $0\le i\le 2a$ write

$$
 U_i=u_i(z),\quad W_i=3^{U_i}/2^i,\quad Z_i=T^i z-W_i z .
$$

These quantities describe the proof. The graph will use all possible
counts $0\le u\le i$. Under $Q$ any subinterval has multiplier at
most $3^L$ by removing whole length-$L$ pieces and bounding the
remainder directly. The affine shortcut formula gives

$$
 Z_i=\frac12\sum_{\substack{0\le j<i\\T^jz\text{ odd}}}
       \frac{W_i}{W_{j+1}} .
$$

Each summand after the factor $1/2$ is at most $3^L/2$, so
$0\le Z_i\le K$ with the convenient integer $K=2a\,3^L$. Thus
$T^i z=\lfloor 3^{U_i}z/2^i\rfloor+e_i$ where
$e_i=\lceil Z_i\rceil\in[0,K]$. This also holds at integral main terms.

Use vertices $(i,u,e)$ with $0\le i\le 2a$, $0\le u\le i$, $0\le e\le K$,
of value

$$
 V(i,u,e)=\lfloor 3^u z/2^i\rfloor+e.
$$

Join $(i,u,e)$ to $(i+1,v,f)$ exactly when
$v=u+(V(i,u,e)\bmod2)$ and $V(i+1,v,f)=T(V(i,u,e))$.
Every edge can be determined directly from $z$ and the indices.
Compute reachability from $(0,0,0)$. Accept the path part at target
$y$ if a reachable vertex at $(2a,a,e)$ has value $y$. In addition,
for every pair of reachable vertices $(i,u,e),(i+L,v,f)$ require

$$
 3^v\le 3^u\,2^L .
$$

Check $3\nmid z$ and $16(4^ay-3^az)\le4^a$ as separate integer tests.

Every reachable vertex has the true count and value, by induction
along its edges. A reachable final vertex has a reachable predecessor
at every earlier layer. Hence the pair tests really check $Q$ on
every length-$L$ subinterval. Conversely, when $Q$ holds, the estimate
on $Z_i$ places a correct vertex at every layer and all its consecutive
edges are present. This proves equivalence to the segment test. No
stopping rule at an intermediate 1 is needed in this graph, because
(2) rules out an early visit for an accepted schedule.

[Lean proof of the error and vertex bounds](../../ConjectureLab/CollatzBalancedGuard.lean)
· [Graph equivalence, soundness and count](../../ConjectureLab/CollatzBalancedGraph.lean)

## 4. Constant depth with an explicit choice of lengths

For an $n$-bit input, $0\le d(x)\le 3n$ because $R^3>2$. In parallel
for every $d$ in this range test $3^dx\le4^d$ and, if $d>0$,
$3^{d-1}x>4^{d-1}$. Only the unique passing branch may output a time.
The branch $d=0$ accepts $x=1$. For $d>0$, fix an integer $p\ge1$
and set

$$
 \ell=\lfloor\log_2(d+2)\rfloor,\qquad
 h=\ell^p,\qquad L=\lceil\sqrt{\ell}\rceil,\qquad b=\max(2,L).
 \tag{7}
$$

Reject a branch with $h>d$. Otherwise use (5) and the graph test
of Section 3 at every cut. The parameters and edge bounds are
computable without analytic constants.

For fixed $p$, both $h\le d$ and $L\ge c_0\log(2h+2)$ hold for all
sufficiently large $d$. We now verify that the whole test is in
logspace-uniform $\mathrm{TC}^0$.

1. The powers of three, products, shifts, remainders, tests at the
   two powers bounding $d$, and all $Y_i$ and vertex values are
   exact integer operations on $O(n)$ bits for the active branches.
   Use the uniform constant-depth threshold circuits for iterated
   multiplication and division of
   [Hesse, Allender and Barrington](https://doi.org/10.1016/S0022-0000(02)00025-9).
   Powers of two can instead be handled by wiring. All indices of
   the schedules are fixed in each $d$ branch.
2. The graph size is at most $(2a+1)^2(K+1)$, where $a<2\ell^p$
   and $K=2a\,3^L$. Each vertex address therefore has $O_p(b)$
   bits. There are polynomially many branches and blocks.
3. Add identity edges for the reachability calculation. For each
   pair of vertices compute the $b$-th Boolean power of the relation
   by an OR over the $b-1$ intermediate vertices, and an AND over
   the $b$ links. One tuple takes $O_p(b^2)=O_p(\log(d+2))$ bits,
   so the total number of tuples is polynomial in $n$. Repeat this
   operation $2p+2$ times, a constant independent of $n$. Since
   $b^{2p+2}\ge4\ell^p\ge2a$, the resulting relation includes
   every reachable pair. Identity edges only pad the length.
4. The remaining comparisons over reachable vertices and the final
   conjunction of segment tests use constant depth. The output bits
   can be selected by an OR over the accepted $d$ branches, together
   with a separate success flag.

The descriptions, including the intermediate vertex tuples and the
addresses of the links in each tuple, can be enumerated in
$O_p(\log n)$ working space. The generator needs only the small
parameters of a branch, not the integers $3^i x$. This yields the
claimed uniformity. The polynomial degree and the depth may depend on
$p$. No threshold circuit is being asked to iterate a varying relation
an unbounded number of times.

With (7), the loss in the exponent of (6) is

$$
 O_p\!\left(d\sqrt{\log\log d}\,(\log d)^{-p/2}\right).
$$

Choose any fixed integer $p>2A$. For a sufficiently large real $X$
choose the largest integer $d$ with $R^d<2X$. Then $R^d\ge3X/2$
and all the inputs from (6) lie in
$(3R^d/4,R^d]\subset[X,2X)$. As $d=\Theta(\log X)$ this proves (1).
Choosing the schedule from $d$ also ensures that the test is the
same throughout this class even when the input bit lengths differ.

## 5. A separate near-linear bit-work evaluation

The circuit above is meant for depth. The same predicate admits a
different evaluation using $O(M(n)\log(n+2))$ bit operations, where
$M$ is the cost of integer multiplication with $M(t)/t$ nondecreasing
and $M(2t)=O(M(t))$. One may use the bound
$M(t)=O(t\log(t+2))$ of
[Harvey and van der Hoeven](https://doi.org/10.4007/annals.2021.193.2.4).
The following argument does not assign the work bound to the
constant-depth circuits.

Compute $d$ by binary search with exact powers. Each candidate power
can be built by repeated squaring in $O(M(n))$ work because the bit
lengths grow geometrically. For a sublist of the schedule of total
size $m$ with its own input $z$, ask for the segment conditions,
without prescribing a final value. Split the sublist in two with
total sizes $s,m-s$. Check the first half from $z$ and the other half
from $\lceil 3^s z/4^s\rceil$. Both inputs are known before checking
either half. This split is valid because the first half, when it
passes, necessarily reaches the predicted endpoint by (2). If it
fails, the sublist fails. An induction on the sublist proves the
claim without assuming that arbitrary compositions of ceilings commute.

One can reduce each input to its positive representative modulo
$3\cdot4^m$. Indeed, adding $3\cdot 4^m q$ to $z$ increases the
predicted value at size $i\le m$ by $3^{i+1}4^{m-i}q$.
This preserves the unit condition. At a block of size $a$ after
size $i$, the increment is divisible by $4^a$, so it preserves the
first $2a$ parities and the local multiplier tests. If the block has
$a$ odd inputs, its output increases by exactly
$3^{i+a+1}4^{m-i-a}q$. The additive error and the endpoint test are
therefore unchanged. The factor 3 in the modulus preserves the unit
test also at the start of a sublist.

At one leaf of size $a$ it suffices to work with integers of $O(a)$
bits. Here is a direct divide-and-conquer implementation of the
needed parity and output data. For $k$ shortcuts and $0\le r<2^k$,
return the parity word, its weight $u$ and $T^k r$. Take $k=l+j$
with nearly equal parts, and $r=r_0+2^l q$, $0\le r_0<2^l$.
The first recursive call on $(l,r_0)$ gives $u_0,y_0$. Put
$w=y_0+3^{u_0}q$. The second call on $(j,w\bmod 2^j)$ gives $u_1,y_1$.
Concatenate the words and return $u_0+u_1$ and

$$
 y_1+3^{u_1}\lfloor w/2^j\rfloor .
$$

The familiar identity $T^k(r+2^k q)=T^k r+3^{u_k(r)}q$ proves the
recursion and also handles the high part of a leaf input. Its two
recursive calls are dependent **inside one leaf**. They need not
be used in the graph implementation. The recurrence uses
$O(M(k)\log(k+2))$ work, as every local product has $O(k)$ bits.
A sliding count of the $L$-letter intervals in the returned word
tests $Q$ in $O(k\log(k+2))$ more work. Compare counts to the largest
$r$ with $3^r\le2^L$, computed once. The unit, odd count and error
tests now use the returned data and the leaf input.

At the higher levels, split by the number of blocks. All block sizes
lie in $[h,2h)$, so there are $O(\log n)$ levels, with $O(n)$ total
input bits per level. Forming the predicted second input and the
two reduced representatives costs $O(M(m))$ at a node of total size
$m$. Reduction modulo $3\cdot4^m$ uses a shift and a remainder modulo
three. Summing these costs and the leaf bounds proves the stated
work estimate.

For a version using only short table lookups at the bottom of the
local recursion, stop at $k\le \max(1,\lfloor(\log_2 n)/4\rfloor)$.
The complete tables for those lengths have
$O(n^{1/4}\log^2(n+2))$ bit construction cost by direct enumeration
with elementary arithmetic. The word and output of every table entry
have $O(\log(n+2))$ bits. In a random-access model, for the schedules
in (7) there are $O_p(n/\log(n+2))$ such lookups on large canonical
$n$-bit inputs. The bit-work proof above also applies with unit-length
leaves and does not require random access.

## Scope of the result

* Counting proceeds by inverse paths. Recognition uses the binary
  input only, with every scheduled boundary predicted independently.
* The count uses local control of multiplier growth at all sufficiently
  long subintervals of each block. The test checks only the single
  chosen length $L$ in each block.
* The separate near-linear work and constant-depth results give
  different implementations. Neither gives an upper bound for the
  first time on rejected inputs.

## References

* T. Tao, [Almost all orbits of the Collatz map attain almost bounded values](https://doi.org/10.1017/fmp.2022.8), *Forum of Mathematics, Pi* **10** (2022), e12. Proposition 1.14 concerns the marginal distribution of the random offset.
* W. Hesse, E. Allender and D. A. Mix Barrington, [Uniform constant-depth threshold circuits for division and iterated multiplication](https://doi.org/10.1016/S0022-0000(02)00025-9), *Journal of Computer and System Sciences* **65** (2002), 695–716.
* D. Harvey and J. van der Hoeven, [Integer multiplication in time $O(n\log n)$](https://doi.org/10.4007/annals.2021.193.2.4), *Annals of Mathematics* **193** (2021), 563–617.
* The analytic one-block input, including the distinction between the published mixing theorem and more recent manuscripts, is discussed in [the balanced clock report](balanced-clock.md).

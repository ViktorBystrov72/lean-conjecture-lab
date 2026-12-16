# First Collatz times from binary windows and rational-base digits

Use the ordinary map $C(2z)=z$, $C(2z+1)=6z+4$ and the shortcut
$T(2z)=z$, $T(2z+1)=3z+2$. Write $u_s(x)$ for the number of odd
inputs among $x,Tx,\ldots,T^{s-1}x$. A first hit of 1 in $t$ shortcuts
with $d=u_t(x)$ takes $D=t+d$ ordinary steps. For $x>2$ the final two
shortcuts are $4\to2\to1$. Conversely a visit to 4 certifies a first
hit of 1 two shortcuts later, since 1 and 2 form a closed shortcut
cycle. This is the [first-visit criterion](delay.md).

We give two tests on the **starting integer alone**.

* One reads independent binary windows of products of the input.
  A fixed six-bit mask gives a class of exactly $3\cdot2^{j-1}$
  inputs with $D=7j+2$ for every $j\ge1$.
* The other accepts exactly the first visits for which the odd count
  stays in a prescribed band at equally spaced cuts before the visit
  to 4. The answer is a linear function of the length of a rational-base
  expansion plus one of finitely many corrections. The expansion
  itself can be computed in parallel from binary.

Both tests can reject inputs that reach 1. Neither supplies a proof
of convergence or a general formula for the odd count. The independent
window test is in logspace-uniform $\mathrm{TC}^0$ for fixed parameters.
The fixed-band test has a logarithmic-depth, polynomial-size Boolean
implementation. Both also have separate near-linear bit-work
implementations. The complexity arguments below are on paper.

## 1. An explicit mask

For $x>0$ choose the least $j\ge0$ such that $3^j x\le4\cdot64^j$.
This comparison of integers needs no numerical logarithm. Check

$$
 3\cdot64^j<3^jx,\qquad
 \left\lfloor\frac{3^i x-1}{64^i}\right\rfloor\bmod64
       \ \in\ \{15,19,20,31,39,41\}\quad(0\le i<j).
 \tag{1}
$$

If all checks pass, the first ordinary time is $7j+2$ and the odd
count is $j$. For example, $x=1696$ has $j=2$. Its two windows are
31 and 15, and $3\cdot64^2<9\cdot1696\le4\cdot64^2$. The certified
time is 16. At $j=0$ the only accepted input is 4.

[Lean proof of the mask, its time and its exact size](../../ConjectureLab/CollatzDiagonalSix.lean)

## 2. General independent windows

Fix integers $a\ge0$ and $b\ge1$ with $P=3^a<S=2^b$. Use the finite set

$$
 \mathcal B=\left\{\sum_{r=1}^{a}3^{a-r}2^{p_r}:
  0\le p_1<\cdots<p_a<b,\quad
  P+\sum_{r=1}^{a}3^{a-r}2^{p_r}\le S\right\}.
$$

For $a=0$ the sum is zero. A block from $z$ to $y$ is allowed if
$Pz+B=Sy$ for some $B\in\mathcal B$. By the
[position sum theorem](../../ConjectureLab/CollatzDelayPositions.lean)
this is an actual block of $b$ shortcuts with $a$ odd inputs. The
offset constraint $P+B\le S$ is the extra restriction being imposed.

For each $i$ form two input-only quantities

$$
 Y_i=\left\lceil \frac{P^ix}{S^i}\right\rceil,\qquad
 w_i=\left\lfloor\frac{P^ix-1}{S^i}\right\rfloor\bmod S .
$$

The test at $i$ checks whether some $B\in\mathcal B$ satisfies

$$
 P(w_i+1)+B\equiv0\pmod S .
 \tag{2}
$$

**Exact recognition.** A chain of $j$ allowed blocks takes $x$ to $y$
if and only if the tests (2) pass for $0\le i<j$ and $Y_j=y$.

To prove this, the error $E_i$ at a successful cut is the actual
output minus $P^ix/S^i$. It satisfies $E_0=0$ and

$$
 E_{i+1}=(P E_i+B)/S .
$$

Thus $0\le E_i<1$ implies $0\le E_{i+1}<1$. Any actual allowed
block from a successful cut therefore ends at $Y_{i+1}$. Conversely
$w_i+1\equiv Y_i\bmod S$, and a passing test constructs an allowed
block with integral output. The same strict error bound identifies
that output with $Y_{i+1}$. This proves both implications by
induction. No identification with the actual shortcut state is
made after a failed earlier test.

Taking $y=4$ gives the two integer comparisons

$$
 3 S^j<P^j x\le4 S^j.
 \tag{3}
$$

Consequently the first visit has $t=bj+2$, $d=aj$ and

$$
 \boxed{D=(a+b)j+2.}
 \tag{4}
$$

If $4P\le3S$, only the least $j$ with $P^j x\le4S^j$ can work.
It is at most $3\lceil\log_2 x\rceil$ because $(4/3)^3>2$.
More generally $(S/P)^P\ge(1+1/P)^P\ge2$, so one needs at most
$P$ consecutive candidates starting at the least such $j$. The
least one is at most $P\lceil\log_2 x\rceil$.

At $(a,b)=(1,6)$ the offsets are precisely $1,2,4,8,16,32$.
Solving (2) gives (1).

[Lean recognition and first visit](../../ConjectureLab/CollatzDiagonalWindow.lean)
· [Splitting and the unique candidate for $4P\le3S$](../../ConjectureLab/CollatzDiagonalSplit.lean)
· [Integer power bound](../../ConjectureLab/CollatzDigitWidth.lean)

## 3. How many inputs pass?

Consider the inverse tree rooted at 4. A target $y>0$ has as its
predecessors precisely

$$
 z=(Sy-B)/P,\qquad B\in\mathcal B,\qquad B\equiv Sy\pmod P .
 \tag{5}
$$

The offset bound guarantees positivity. Different offsets give
different sources. Different targets have disjoint predecessor sets
because a forward block has a unique output. A predecessor is a unit
modulo three exactly when $B\not\equiv Sy\bmod 3P$. For $a>0$ no
multiple of three has predecessors, since $B$ is a unit by its last
summand.

In particular, if every unit $y\bmod 3P$ admits at least $c$ offsets
in (5) after excluding $B\equiv Sy\bmod 3P$, then there are at least
$c^j$ unit starts at level $j$. This is a finite test on **one**
block for fixed $a,b$.

For the six-bit mask, the exponents in $B=2^p$ range over one full
period modulo 9. Each unit $y$ has three predecessors. Exactly two
remain units, since the three choices have distinct residues modulo
9 before division by 3. Thus there are $2^j$ unit starts and, including
the last choice that need not be a unit, exactly $3\cdot2^{j-1}$ starts
for $j\ge1$. The same period argument works at $a=1$ for any positive
multiple $b$ of 6. At level $j\ge1$ the total is then
$(b/2)(b/3)^{j-1}$. The bound $3+2^{b-1}\le 2^b$ ensures that all
$b$ offsets are allowed.

[Lean inverse count](../../ConjectureLab/CollatzDiagonalCount.lean)
· [Finite residue criterion](../../ConjectureLab/CollatzDiagonalOffsets.lean)

### Every rational frequency up to $210/419$

There is an absolute $C$ such that for $A\ge C$ and $419A\le210B$
the test with parameters $(A,B)$ accepts at least
$2^{\lfloor A/165\rfloor j}$ units at every level $j$. This uses
[the linear inverse routing theorem](linear-routing.md), independently
of any analytic counting hypothesis.

Indeed, for a unit target $y$, take precision one and any fixed
residue for the left endpoint in that theorem. There are at least
$2^{\lfloor A/165\rfloor}$ disjoint pairs of consecutive starts,
each member $z$ of each pair having $B$ shortcuts with $A$ odd inputs
to $y$ and satisfying

$$
 0\le 2^B y-3^A z <2^{\lfloor419A/210\rfloor-\lfloor A/500000\rfloor}.
$$

For $A\ge500000$ the right-hand side is at most $2^{B-1}$, while
$3^A\le 2^{5\lceil A/3\rceil}\le2^{B-1}$. Thus every such block
satisfies the offset constraint. At least one member of each pair is
a unit. Multiplication of the one-block lower bounds proves the claim.

Now fix positive $a,b$ with $419a\le210b$ and take $A=am,B=bm$ for
one sufficiently large, fixed $m$. This gives an infinite class at
frequency $a/b$ with first times $(a+b)mj+2$. The grouped blocks
have an additional property. At all smaller cuts $bi$, $0\le i\le mj$,

$$
 |u_{bi}(x)-ai|\le am .
 \tag{6}
$$

Between two grouped cuts both quantities lie between the odd counts
at those cuts. This observation will also place the class inside the
digit test below. The construction gives no practical upper bound on
the threshold $C$.

[Lean proof of the grouped counts and inclusion](../../ConjectureLab/CollatzDiagonalMany.lean)

## 4. A rational-base interpretation

Use the rational-base convention of
[Akiyama, Frougny and Sakarovitch](https://doi.org/10.1007/s11856-008-1056-4).
An integer $X$ in base $S/P$ is read from the least significant end by
repeated Euclidean division

$$
 X_0=X,\qquad P X_i=S X_{i+1}+d_i,\qquad 0\le d_i<S .
 \tag{7}
$$

At a positive $X_i$ the next quotient is smaller. After the first
zero quotient we continue with zeros when convenient. This convention
is distinct from an arbitrary string over the $S$ symbols. We only
use the digits of canonical integer inputs. Eliahou and Verger-Gaugry
[study a different Collatz connection in base $3/2$](https://doi.org/10.5802/crmath.662),
where appending 1 represents the odd shortcut on odd inputs.

For (2) take $X=x-1$. The relation for an allowed block is equivalent to

$$
 P(z-1)=S(y-1)+(S-P-B).
$$

The last summand is an actual digit since $0\le S-P-B<S$.
Consequently (2) for $j$ blocks together with (3) is equivalent to
requiring the first $j$ digits of $x-1$ to belong to
$\{S-P-B:B\in\mathcal B\}$ and the remaining quotient to equal 3.
This gives an exact digit condition on a specified integer without
assuming every allowed string occurs.

[Lean proof of the digit condition](../../ConjectureLab/CollatzDiagonalRadix.lean)

## 5. Variable odd counts through a finite-state machine

For the rest of the report use (7) on **$X=x$**. Fix $H\ge0$ and
let $N$ be the first index with $X_N=0$. For a first visit from
$x>2$ write the shortcut time uniquely as

$$
 t=bm+c+2,\qquad 0\le c<b.
$$

The precise domain of the test is the set of such visits satisfying

$$
 |u_{bi}(x)-ai|\le H\qquad(0\le i\le m).
 \tag{8}
$$

The machine checks this restriction. It needs neither the parities
nor $m$ as additional input.

Set $R_0=3^H$ and take an integer $K$ such that

$$
 K(S-P)\ge S+R_0(3^b-S).
$$

For example, take the ceiling of the corresponding quotient.
The initial state is $(H,0)$. After $i$ digits the state $(h,e)$
satisfies

$$
 \begin{aligned}
 h&=H+u_{bi}(x)-ai,\qquad 0\le h\le2H,\\
 R_0 T^{bi}x&=3^h X_i+e,\qquad 0\le e<K3^h .
 \end{aligned}
 \tag{9}
$$

Precompute, for every $0\le r<S$, the pair

$$
 u=u_b(r),\qquad B=S T^b r-3^u r.
$$

The first $b$ parities and $B$ depend only on the residue modulo $S$.
The affine formula gives $0\le B\le3^b-S$. For the upper bound set
all $b$ parity bits to 1 in the sum of their contributions. This
gives $\sum_{i=0}^{b-1}3^{b-1-i}2^i=3^b-2^b$.

On reading $d_i$ form the residue

$$
 r=(3^h d_i+P e)(P R_0)^{-1}\bmod S .
$$

The inverse exists because $P R_0$ is odd. By (7) and (9), $r$ is
exactly the residue of the current shortcut state. Use its table
entry $(u,B)$, put $h'=h+u-a$, and reject if $h'\notin[0,2H]$.
Otherwise the successor is $(h',e')$ with

$$
 e'=\frac{3^{h'}d_i+3^u e+R_0 B}{S}.
 \tag{10}
$$

Multiplying (9) by $3^u$, substituting (7), and using
$3^{h+u}=3^{h'}P$ proves (10), integrality and the next equality
in (9). The numerator is nonnegative and strictly less than

$$
 3^{h'}\big(S+PK+R_0(3^b-S)\big)\le 3^{h'} SK.
$$

This proves the next bound on $e'$. By induction, the first rejected
digit is exactly the first exit in (8) at a completed block. Transitions
on unreachable states can be completed arbitrarily within the finite
state set, for example by sending invalid arithmetic to rejection.

There are at most $1+K\sum_{h=0}^{2H}3^h$ states, including rejection.
The dependence on $H$ is exponential, and the residue table has $2^b$
entries. All fixed-size claims below treat $a,b,H$ as constants.

[Lean transition bounds](../../ConjectureLab/CollatzDigitTransition.lean)
· [Exact machine invariant and rejection](../../ConjectureLab/CollatzDigitMachine.lean)

## 6. Obtaining the first time from the length

There are only a constant number of candidate displacements $m-N$.
For any first visit in (8),

$$
 -R_0\,2^{b+1}\le m-N\le R_0K .
 \tag{11}
$$

Indeed $T^c(T^{bm}x)=4$ implies $T^{bm}x\le4\cdot2^c\le2^{b+1}$
because each shortcut decreases a positive integer by at most a
factor of two. Equation (9) implies $X_m\le R_0\,2^{b+1}$. The
strict decrease of positive quotients gives $N\le m+X_m$.
For the other direction, when $m>N$, each state $T^{bi}x$ for
$N\le i<m$ is strictly less than $R_0K$ by (9), since $X_i=0$ and
$h\le2H$. Those states are distinct. A repeated state strictly before
a first arrival would repeat the future and give an earlier arrival.
This proves (11).

For each nonnegative candidate $m$ in (11) take the state $(h_m,e_m)$
after exactly its first $m$ digits, using zeros beyond the end.
If that prefix has failed, discard this candidate. A later failure
does not disqualify it. The input's remaining suffix gives $X_m$,
reconstructed by (7) from the most significant end, starting at
$X_N=0$, or simply zero for $m\ge N$. There are only boundedly many
nonpadding digits to reconstruct. Put

$$
 z=(3^{h_m}X_m+e_m)/R_0 .
$$

For $0\le c<b$ check $T^c z=4$. Upon success return

$$
 \boxed{
 D=(a+b)N+\big((a+b)(m-N)+c+2+h_m-H+u_c(z)\big).
 }
 \tag{12}
$$

The bracket ranges over a fixed finite set. To see exactness, the
prefix count is $am+h_m-H$ by (9), and the last two shortcuts add
no odd input. The check at 4 proves first arrival and excludes any
second successful pair $(m,c)$. Conversely the block decomposition
of a first visit satisfying (8) gives a surviving candidate by (11)
and (9). This proves both directions of the domain claim.
The trivial inputs 1 and 2 can be returned directly with times 0 and 1.

On a canonical unpadded digit stream the bounded part of this
calculation is finite-state. Retain the last $R_0 2^{b+1}$ digits
and their preceding states, finishing the positive displacement
tests after the end marker by appending $R_0 K$ zeros. Retain
previous states even if a later prefix has failed. The only
unbounded term in the output is the length in (12). If padded digits
are used, $N$ is one plus the last nonzero index, because
$d_{N-1}=P X_{N-1}>0$ for $N>0$.

[Lean length bounds](../../ConjectureLab/CollatzDigitLength.lean)
· [Exact correction and domain equivalence](../../ConjectureLab/CollatzDigitClock.lean)

## 7. Computing the digits from binary in parallel

Successive divisions in (7) alone would give a sequential conversion.
Here is a balanced construction with independently specified child
tables. Let

$$
 F(X)=\lfloor PX/S\rfloor,\qquad A_k(X)=\lfloor P^k X/S^k\rfloor.
$$

Choose an integer $J$ with $PJ+S-1\le SJ$, for example $J=S-1$.
For each $0\le c\le\min(J,X)$ the row of a table of length $k$
returns the first $k$ digits of $X-c$ and the outgoing index

$$
 e=A_k(X)-F^k(X-c).
$$

**Bound on the indices.** For $y=X-c$, induction on $k$ gives

$$
 S^k F^k(y)\le P^kX\le S^k(F^k(y)+J).
 \tag{13}
$$

The upper bound follows from $PF^k(y)=SF^{k+1}(y)+d_k$ and
$d_k+PJ\le SJ$. The lower bound uses $d_k\ge0$. Thus
$0\le e\le \min(J,A_k(X))$.

**Composition.** For $k=l+m$, compute the length-$l$ table at $X$
and the length-$m$ table at $A_l(X)$ independently. A row of the left
table returns the index $e_l$ used to select a right row. Concatenate
the two words. If the right outgoing index is $e_r$, the final index is

$$
 e_r+\delta,\qquad \delta=A_{l+m}(X)-A_m(A_l(X))\in\{0,1\}.
 \tag{14}
$$

Indeed the difference before the final floor is a discarded fractional
part times $(P/S)^m$, hence less than one. The formula follows by
subtraction, since $A_l(X)-e_l=F^l(X-c)$. The base case $k=1$ uses
one division per row. For the parallel evaluation **materialize all
the valid rows of both child tables** before selecting any output row.
Evaluating only one row by demand can introduce a long chain of
dependencies.

**Truncation.** At a length-$k$ node replace $X$ by

$$
 X'=\min(J,X)+\big((X-J)_+\bmod S^k\big).
$$

This preserves the set of admissible indices and satisfies
$X'<J+S^k$. Adding $S^k q$ to an input preserves the first $k$
digits by (7) and adds $P^k q$ to both $F^k$ and $A_k$.
Consequently the entire row, including its outgoing index, is
unchanged. Retaining $J$ in the representative avoids negative
arguments at the bottom of the row range.

For $n=\lceil\log_2(x+1)\rceil$, the expansion length satisfies
$N\le Pn$ by (13) with $c=0$ and $2P^P\le S^P$. Take the least
power of two at least $Pn+R_0K$ for the root length. Its zero-index
row gives all necessary digits, including padding. The equivalence
of this calculation followed by (11)–(12) to the domain (8) is the
theorem `parallel_forecast_iff`.

[Lean bounds and shifts](../../ConjectureLab/CollatzDigitSplit.lean)
· [Balanced recursion](../../ConjectureLab/CollatzDigitParallel.lean)
· [Sufficient length and suffix reconstruction](../../ConjectureLab/CollatzDigitWidth.lean)
· [Input-to-first-visit theorem](../../ConjectureLab/CollatzDigitResult.lean)

## 8. Two complexity bounds

Here the input is binary and $a,b,H$ are fixed. We give separate
constructions for work and for circuit depth.

**Bit work.** Let $M(n)$ be multiplication cost with $M(n)/n$
nondecreasing and $M(2n)=O(M(n))$. The root length in Section 7 is
$O(n)$. By truncation, the integers at a length-$k$ node have $O(k)$
bits, including the products for (14). Fixed powers $P^{2^j}$ can be
shared down the tree, or formed at a node by repeated squaring at
geometrically increasing sizes in $O(M(k))$ work. Each table has
only a constant number of rows. Even with explicit copying of
the digit lists, the work per level is $O(M(n))$ over $O(\log(n+2))$
levels. The finite-state functions on the digits can be composed in
a balanced tree, in the original digit order. Products for the bounded
number of queried prefixes or even all prefix products cost $O(n)$
finite-state operations. The bounded suffix tests add only a constant
number of arithmetic operations on bounded integers.

The window method of Section 2 has the same work bound. To check
$l+m$ windows starting at $x$, check the first $l$ from $x$ and the
other $m$ from $Y_l$, independently. If the left check succeeds it
reaches $Y_l$ by exact recognition. If it fails, the full test fails.
For any positive input $z$ a length-$k$ check can replace it by
$1+((z-1)\bmod S^k)$, since adding $S^k q$ shifts $Y_i$ by
$P^i S^{k-i}q$ for $i\le k$. This positive representative works
also for a zero residue. Binary search finds the least candidate
of (3) in $O(\log(n+2))$ comparisons, each using $O(M(n))$ work.
Therefore both methods use $O(M(n)\log(n+2))$ bit operations,
or $O(n\log^2(n+2))$ with
[Harvey and van der Hoeven's multiplication bound](https://doi.org/10.4007/annals.2021.193.2.4).

**Circuit depth.** For the window test all $O(n)$ candidates and
windows are independent integer products and comparisons, followed
by fixed-mask lookups and conjunctions. The uniform iterated
multiplication result of
[Hesse, Allender and Barrington](https://doi.org/10.1016/S0022-0000(02)00025-9)
gives logspace-uniform $\mathrm{TC}^0$, including selection of the
answer or rejection. The number of bits needed for every product
is $O(n)$.

For the band test there is a second conversion, convenient for depth.
Compute all $A_i=A_i(x)$ independently by the same circuits. Set
$c_i=A_i-X_i$, with $0\le c_i\le J$ by (13), $c_0=0$, and form
the signed digits $s_i=P A_i-S A_{i+1}$. The real number
$P^{i+1}x/S^i$ differs from $P A_i$ by less than $P$ and from
$S A_{i+1}$ by less than $S$, both differences being nonnegative.
Thus $-P<s_i<S$. Euclidean division with nonnegative remainder gives

$$
 d_i=(s_i-Pc_i)\bmod S,\qquad
 c_{i+1}=(Pc_i-s_i+d_i)/S .
$$

These follow immediately by replacing $X_i$ by $A_i-c_i$ in (7).
For each signed digit this is a function on a fixed finite set,
with arbitrary completion on invalid states. Compute all prefix
products of these functions by balanced trees to obtain all $d_i$.
The same construction computes the states of (9). Finding the last
nonzero digit and choosing among the bounded suffix tests takes
at most logarithmic depth with bounded fan-in. A constant-depth
threshold circuit of polynomial size also has a logarithmic-depth
bounded-fan-in simulation by parallel addition and comparison.
Together these give polynomial size and $O(\log(n+2))$ Boolean
depth. This argument does not give the bit-work estimate for this
particular circuit.

## 9. Limits and sources

Equation (6) provides unbounded odd counts in the band test for every
indicated rational frequency. A second application uses
[balanced schedules](balanced-schedules.md). For a fixed schedule
scale $h$, the inputs counted there satisfy (8) with $a=1$, $b=2$,
$H=2h$, because each of the two counts at a cut inside a block
lies between the counts at the block endpoints. Under the analytic
one-block estimate in that report, for each $\epsilon>0$ a fixed
band suffices to include at least $X^{1-\epsilon}$ such starts in
every sufficiently large $[X,2X)$. The threshold may depend strongly
on $\epsilon$. A fixed band is not asserted to work for a positive
proportion of inputs.

The position-sum criterion and the formula
$D=\lceil\log_2(x6^d)\rceil$ for an already known first-visit odd
count $d$ are [earlier results](residue.md). Here the mask or the
finite-state test determines the count on a restricted class.
We make no priority claim.

* S. Akiyama, C. Frougny and J. Sakarovitch, [Powers of rationals modulo 1 and rational base number systems](https://doi.org/10.1007/s11856-008-1056-4), *Israel Journal of Mathematics* **168** (2008), 53–91.
* S. Eliahou and J.-L. Verger-Gaugry, [The number system in rational base $3/2$ and the $3x+1$ problem](https://doi.org/10.5802/crmath.662), *Comptes Rendus Mathématique* **363** (2025), 329–336.
* W. Hesse, E. Allender and D. A. Mix Barrington, [Uniform constant-depth threshold circuits for division and iterated multiplication](https://doi.org/10.1016/S0022-0000(02)00025-9), *Journal of Computer and System Sciences* **65** (2002), 695–716.
* D. Harvey and J. van der Hoeven, [Integer multiplication in time $O(n\log n)$](https://doi.org/10.4007/annals.2021.193.2.4), *Annals of Mathematics* **193** (2021), 563–617.

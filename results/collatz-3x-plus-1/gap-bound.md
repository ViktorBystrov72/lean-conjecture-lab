# Predicting a neighbour's first visit

Suppose $x>0$ first reaches 1 after $t$ shortcuts with $a$ odd inputs.
Its ordinary first visit is at $D=t+a$. For the neighbouring start
$x+1$ we have an exact test. Choose any $d\ge a$ and any $k$ with
$H^*(d)\le k$ and $2^k\le x$. Then

$$
 \boxed{\ x+1\text{ first reaches 1 at }D
              \quad\Longleftrightarrow\quad u_k(x+1)\le d.\ }
$$

Here $u_k$ counts odd inputs to the first $k$ shortcuts. The least
meeting time $H^*(d)$ is defined in [Late meetings](late-meetings.md).
The test is unconditional. An explicit choice is $d=a$,
$k=H_a$ from the [quadratic bound](coalescence.md#a-deadline-for-meeting)
when $2^{H_a}\le x$. For example $x=20$ and $x=21$ both take seven
ordinary steps, each with one odd input. With $d=1$ and $k=4$, the
test for 20 accepts 21 and the test for 21 rejects 22.

For the forward implication, adjacent positive starts with the same
ordinary first-visit time have identical shortcut and odd counts by
the [integer window](coalescence.md#the-two-labels). For the reverse
implication, the two prefixes have met by $k$. The second path therefore
reaches 1. Its first visit cannot precede $k$ since $x+1\ge2^k$.
Meeting at or before the earlier first visit forces both clocks to agree.

The test requires a known clock for the reference start. Failure
excludes one time and gives no verdict on eventual convergence.

[Lean test](../../ConjectureLab/CollatzGapFixed.lean) ·
[Transfer between clocks](../../ConjectureLab/CollatzGapPrediction.lean)

## Computing the least time

[The Python recurrence](verify_deadline.py) tracks the remaining
budgets $a,b$ and the signed integer $G=3^a z-3^b w$, where $z,w$
are the current states. Start at $(d,d,-3^d)$. As long as both counts
stay within budget, $G=0$ is equivalent to meeting. Indeed, the state
with more odd inputs cannot be divisible by three.

For either choice of the left parity $p\in\{0,1\}$ the right parity
is $q=(G+p)\bmod 2$. Both choices are realizable because adding the
next free bit to the common start changes the two states by odd numbers.
Discard $p>a$ and $q>b$. Set

$$
 a'=a-p,\qquad b'=b-q,\qquad
 G'=\frac{G+p3^{a'}-q3^{b'}}2.
$$

Keep transitions with $G'\ne0$. Either $a+b$ decreases or $|G|$
halves. The longest path from the root has length $H^*(d)-1$.
An all-zero low residue can always be lifted to a positive input.

| $d$ | Computed $H^*(d)$ | Proven $H_d$ | Distinct recurrence states |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 1 | 3 | 4 | 5 |
| 2 | 7 | 8 | 15 |
| 3 | 13 | 13 | 36 |
| 4 | 16 | 20 | 84 |
| 5 | 25 | 28 | 180 |
| 6 | 30 | 38 | 374 |
| 7 | 35 | 49 | 770 |
| 8 | 40 | 63 | 1588 |
| 9 | 45 | 77 | 3224 |
| 10 | 50 | 93 | 6541 |
| 11 | 55 | 111 | 13389 |
| 12 | 67 | 131 | 27554 |
| 13 | 70 | 152 | 56657 |
| 14 | 87 | 174 | 116542 |

The exact values in the second column come from a finite Python
calculation. The tests compare all binary classes through $d=4$
and check the state counts and longest-path witnesses through $d=14$. For example
$52898986706672549888$ and its successor yield $(380999,12)$ and
$(380998,12)$ after 66 shortcuts. The bound $5d$ fails here.
The [general lower bound](late-meetings.md) excludes every fixed
linear bound.

~~~sh
python3 verify_deadline.py 14
python3 -B -m unittest test_gap
~~~

## Uniform upper bound with the subspace theorem

Write $T(2x)=x$, $T(2x+1)=3x+2$. Assuming
[`Sparse.RationalCase`](../../ConjectureLab/CollatzSparseSubspace.lean),
for each integer $M>0$ and all sufficiently large $d$, the following
holds simultaneously for all $x,y,b,t$. If $|x-y|\le2^b$ and
$u_t(x),u_t(y)\le d$ and the paths have yet to meet, then

$$
 M\max(t-b,0)<d^2. \tag{1}
$$

In particular $H^*(d)=o(d^2)$, and an entire interval has met by
time $t$ if $Mt\ge d^2$ and each count is at most $d$.
For two distinct first-visit clocks with counts bounded by $d$,
(1) holds at the earlier shortcut time. If both starts are at least
$2^k$, then $M\max(k-b,0)<d^2$ as well.

The external premise is the rational case of
[Schlickewei's subspace theorem, Bilu, Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4)
at the places $\infty,2,3$. The Lean proofs take it as a parameter.
See [the prior comparison](sparse-blocks.md#scope-of-the-formal-verification)
for the scope of the formalization. These estimates give no explicit
lower threshold on $d$.

[Uniform rate](../../ConjectureLab/CollatzGapRate.lean) ·
[Least deadline](../../ConjectureLab/CollatzGapThreshold.lean)

### Normalizing the difference

Write $U_i(x)=3^{d-u_i(x)}T^i x$ and $G_i=|U_i(x)-U_i(y)|$.
At an even input $2U_{i+1}=U_i$. At an odd input the right side
increases by $3^{d-u_{i+1}}$, at most $3^d/3$. It follows that

$$
 4G_{i+1}\le2G_i+3^d,\qquad
 2^i(2G_i)\le3^d(2|x-y|+2^i).
$$

Thus $G_i\le3^d$ for $i\ge b+1$. This bound persists. For
neighbours it already holds at zero.

[One step](../../ConjectureLab/CollatzGapLevel.lean) ·
[Contraction](../../ConjectureLab/CollatzGapContraction.lean)

### A divisibility lemma

Fix $A>0$ and a rational linear form $c$ in a fixed number of
coordinates. For large enough $n$, uniformly in $t$, take positive
integers $v_i=3^{e_i}b_i$ satisfying

$$
 \max_i v_i\le 2^{An},\qquad b_i2^{2n}\le2^t.
$$

Every coordinate except possibly the first is supported on primes
2 and 3. If $c(v)\in2^t\mathbb Z$, then $c(v)=0$.

Use induction on the dimension. In one dimension clear the fixed
denominator and cancel the powers of three. For a nonzero coefficient
the absolute numerator is eventually less than $2^n$, so the required
divisibility is impossible. In higher dimension a zero first coefficient
allows us to discard that coordinate. Otherwise at the place 2 replace
the first coordinate form by $c/c_0$. Use ordinary coordinate forms
everywhere else. The products for all other coordinates cancel.
For large $n$ the remaining product is at most

$$
 b_0 |c_0^{-1}|_2 2^{-t} \le 2^{-n}\le \|v\|_\infty^{-1/A}.
$$

The subspace theorem confines the vectors to finitely many proper
rational subspaces. On each choose a hyperplane relation and use it
to delete one coordinate from the form. The smaller vector still
satisfies the hypotheses. The form changes by fixed rational
coefficients and its value is unchanged. Take a common threshold
over this finite list.

[Coordinates](../../ConjectureLab/CollatzGapBox.lean) ·
[Product](../../ConjectureLab/CollatzGapProduct.lean) ·
[Subspaces](../../ConjectureLab/CollatzGapSubspace.lean) ·
[Elimination](../../ConjectureLab/CollatzGapElimination.lean)

### Counting inputs on a block

Fix an integer $A>0$, take $n=\lfloor d/A\rfloor+1$, and assume
$d\ge A$. Then $d\le An\le2d$. Start a block at $i$ with
$0<G_i\le3^d$. Suppose both paths make only even steps in the
last $2n$ steps of a segment of length $s+2n$ with
$2An\le s\le4An$. If each path has at most $A$ odd inputs in
the first $s$ steps, subtract their two normalized path identities,
orienting the larger starting state first. This gives

$$
 2^{s+2n}\big(U_{i+s+2n}(x)-U_{i+s+2n}(y)\big)
 = G_i+\sum 2^{r_j}3^{e_j}-\sum 2^{r'_j}3^{e'_j}.
$$

Here $x$ denotes the path with larger initial **normalized** state.
The binary exponents are below $s$ and the ternary exponents are
at most $d$. The divisibility lemma applies with height exponent
$6A$ since $3^d\le2^{2An}\le2^s$. Only finitely many sign patterns
are needed. Thus the paths have met by the end of the segment.

Consequently each full block of length $B=4An$ before a meeting
spends at least $A$ odd inputs in total. Otherwise divide its second
half into $A$ consecutive pieces of length $2n$. One must contain
only even inputs on both paths, contradicting the preceding result.

If $t\ge b+1$, apply the block estimate with starting index $b+1$,
where $G_{b+1}\le3^d$. Summing full blocks from that index gives

$$
 A(t-b-1)<(2d+A)B\le24d^2.
$$

Choose $A=48M+1$. The spare factor absorbs the single step and
proves (1), including the immediate case $t\le b$.

[Expansion](../../ConjectureLab/CollatzGapTerms.lean) ·
[Divisibility](../../ConjectureLab/CollatzGapDifference.lean) ·
[Segment](../../ConjectureLab/CollatzGapSegment.lean) ·
[All-even suffix](../../ConjectureLab/CollatzGapSilence.lean) ·
[Full blocks](../../ConjectureLab/CollatzGapBlock.lean) ·
[Sum](../../ConjectureLab/CollatzGapEstimate.lean)

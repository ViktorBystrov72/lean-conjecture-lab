# Repeated parity words and finite-state prediction

13 December 2026 · [Lean audit](Audit.lean) · [External statement check](check_curve_input.py)

Let $T(2a)=a$ and $T(2a+1)=3a+2$. Write down the parities of the **inputs** $x,Tx,\ldots,T^{t-1}x$. A block is $w^n$, with $1\le |w|\le L$ and $n\ge1$. Each block may use its own word and exponent. For $L=1$ the blocks are runs of constant parity.

The proofs below take the rational case of Schlickewei's subspace theorem as an explicit parameter in Lean. They require no conjecture about the irrationality exponent of $\log 2/\log 3$.

## Length of a short description

Fix positive integers $L,K,m$. There is a constant $C$ such that for every $x>0$, if at most $K$ blocks cover the parity word of length $t$, then at least one of the following holds.

* A state repeats within the segment, with $T^{i+p}x=T^i x$, $1\le p\le L$ and $i+p\le t$.
* The length satisfies
  $$(2^t)^m\le C x^{m+1}. \tag{1}$$

For sufficiently large $x$ the same implication holds with $C=1$. Apply (1) with $2m$ and absorb the constant into an extra factor of $x$ before taking square roots. Thus for every fixed $\varepsilon>0$, a description with at most $K$ blocks beyond $(1+\varepsilon)\log_2 x$ steps forces a short true cycle when $x$ is large.

For $L=1$ the first case is impossible. There is no positive fixed point of $T$. The leading coefficient one in the logarithmic length is sharp. The input $2^h$ has $h$ zero bits, and $2^h-1$ has $h$ one bits for $h\ge1$. At $L=2$ the exception matters, since $x=1$ produces $(10)^n$ for every $n$.

[Definitions](../../ConjectureLab/CollatzSparseBlocks.lean) · [Bound and threshold](../../ConjectureLab/CollatzSparseThreshold.lean) · [Sharp examples](../../ConjectureLab/CollatzSparseExamples.lean)

## Growth with the length

Fix $L\ge1$ and any integer $A\ge1$. Each row below gives a class of words for which every cover by $k$ blocks eventually satisfies

$$p^A<2^k. \tag{2}$$

| Word to cover | Length parameter $p$ | Threshold may depend on |
| --- | --- | --- |
| Prefix of a fixed positive escaping orbit | Number of shortcut steps | $L,A$ and the start |
| One lap of a positive cycle, starting anywhere | Least shortcut period | $L,A$ |
| True shortcut segment in a [record return](markers.md) | True steps plus appended binary deletions | $L,A$ |

The third row only counts blocks on the true segment. The appended deletions need not follow $T$. For example, $T^{24}(47)=377$ and deleting three low bits gives 47. The 24 input parities have twelve changes and admit this five-block cover with $L=4$.

~~~text
1111 | 0101 | 10111011 | 1101 | 0011
~~~

The first three blocks are $1^4,(01)^2,(1011)^2$. The [audit](Audit.lean) checks the cover. This is a return at $(p,u)=(27,17)$, and 47 actually reaches one.

[Escaping prefixes](../../ConjectureLab/CollatzSparseCount.lean) · [Cycles](../../ConjectureLab/CollatzSparseCycles.lean) · [Record returns](../../ConjectureLab/CollatzSparseReturns.lean) · [Quantifiers in (2)](../../ConjectureLab/CollatzSparseGrowth.lean)

## Consequences for prediction

A predictor starts in any of at most $L$ states. At each step it guesses a bit from its current state, observes the true input parity and updates the state using that bit. The transition and guess functions stay fixed during the word. In each row of the table, **every** such predictor eventually makes more than $A\log_2 p$ mistakes. The choice of machine and initial state may depend on the word.

On an interval of correct guesses the state iterates a single function. Its first $L+1$ iterates, including the initial state, contain a repetition. Thus the correct interval consists of a transient of length at most $L$, copies of a word of length at most $L$ and a possible final fragment. Even when the interval ends during the transient, three blocks suffice. Charge each error one further block. With $e$ errors there is a cover by at most $4e+3$ blocks. Apply (2) with exponent $4A+3$ and use $p\ge2$.

The same conclusion holds for the number of mismatches between parities at any fixed positive lag $L$. Only pairs entirely inside the true word are compared. Cutting just before the later bit of each mismatch leaves pieces of period $L$, each covered by at most two blocks. At lag one these mismatches are exactly the changes of parity.

[Breaks at a fixed lag](../../ConjectureLab/CollatzSparseBreaks.lean) · [Finite state model](../../ConjectureLab/CollatzSparsePrediction.lean) · [Cover from mistakes](../../ConjectureLab/CollatzSparseMachines.lean) · [Uniform estimates](../../ConjectureLab/CollatzSparseErrors.lean)

These results give no positive lower bound on the fraction of errors. They allow orbits with frequent parity changes. Neither escape nor a second positive cycle has been excluded.

## Turning a word into an integer vector

For one copy of a fixed word of length $q\le L$ and odd count $d$, the shortcut identity is $2^q T^q x=3^d x+c$, where $0\le c\le3^q$. Set

$$M=(3^L+2^L)!,\qquad a=\frac{Mc}{3^d-2^q},\qquad B=M3^L.$$

The denominator is nonzero and its absolute value divides $M$. The integer shift $a$ satisfies $|a|\le B$. If the word repeats $n$ times, we have one equation with $r=nq$, $w=nd$, $Y=Mx$ and $Z=MT^r x$,

$$2^r(Z+a)=3^w(Y+a). \tag{3}$$

If $Y+a=0$, the equation for **one copy** gives $T^q x=x$. This explains the first case of (1). Otherwise $2^r$ divides $Y+a$. In particular,

$$2^r\le Y+B,\qquad 2^r Z\le (B+1)^2 3^wY.$$

The second inequality follows from (3) by the triangle inequality and the first bound.

[Clearing denominators](../../ConjectureLab/CollatzSparseShift.lean) · [Repeating the word](../../ConjectureLab/CollatzSparsePowers.lean) · [One equation](../../ConjectureLab/CollatzSparseLink.lean)

Use $k\le K$ equations (3) in sequence with sources $Y_0,\dots,Y_{k-1}$, last target $Y_k$, and shifts $a_i$. Put $a_{-1}=0$. Write $s_i,u_i$ for the elapsed length and odd count before block $i$, and $t,u$ for the totals. For $Y=Y_0$ and $X=3^uY$ we obtain

$$
 X+\sum_{i=0}^{k-1}(a_i-a_{i-1})v_i=2^t(Y_k+a_{k-1}),
 \qquad v_i=2^{s_i}3^{u-u_i}. \tag{4}
$$

Only finitely many coefficient vectors occur for fixed $K,L$. Each $v_i$ has no prime factors other than two and three. There is no such restriction on $Y$, on $Y_k+a_{k-1}$ or on the sum. The growth bound up to $Y_i$ gives $2^{s_i}Y_i\le (B+1)^{2i}3^{u_i}Y$. Consequently $D v_i\le X$ whenever all the sources are at least $D(B+1)^{2K}$.

[Chains](../../ConjectureLab/CollatzSparseChain.lean) · [Expansion](../../ConjectureLab/CollatzSparseExpansion.lean) · [Finite coefficient set](../../ConjectureLab/CollatzSparseNumerator.lean)

## The subspace step

For $k>0$ fix a rational coefficient vector $b$ and a positive integer $h$. For the induction, allow any $X=3^uY>1$ with $Y$ a positive integer and any $v_i=2^{a_i}3^{b'_i}\le X$, all exponents nonnegative integers. These coordinates need not come from a chain. Consider the points $(X,v_0,\ldots,v_{k-1})$ satisfying

$$
 X+\sum b_i v_i\in2^t\mathbb Z,\qquad Y^h X\le(2^t)^h. \tag{5}
$$

Use coordinate forms at infinity and at $3$. At $2$ replace the first coordinate form by $X+\sum b_i v_i$. At each place the forms are linearly independent. Each $v_i$ contributes exactly one to the product of absolute values over the three places. The remaining product is bounded by

$$
 X |X|_3\left|X+\sum b_i v_i\right|_2
 \le Y/2^t\le X^{-1/h}.
$$

Here $X$ is the sup norm of the integer vector. Schlickewei's subspace theorem puts all these points in finitely many proper rational subspaces. Enlarge each to a hyperplane.

[Linear forms](../../ConjectureLab/CollatzSparsePlaces.lean) · [Local factors](../../ConjectureLab/CollatzSparseNorms.lean) · [Product and height](../../ConjectureLab/CollatzSparseProduct.lean) · [Subspaces to hyperplanes](../../ConjectureLab/CollatzSparseSubspace.lean)

Now impose $D v_i\le X$. If the coefficient of $X$ in a hyperplane equation is nonzero, a sufficiently large $D$ rules that equation out by the triangle inequality. Otherwise express one $v_j$ as a rational linear combination of the remaining $v_i$ and substitute in (5). This keeps $X,Y,t$ unchanged, and each remaining coordinate still has the same prime support and size bound. Induct on $k$. At $k=0$ we would have $2^t\mid Y$, impossible because (5) and $X>1$ imply $Y<2^t$. Only finitely many hyperplanes occur at each stage, so one $D$ works for all the coefficient vectors in (4).

Choose $h=3m+2$. If $Y^{m+1}<(2^t)^m$, then $3^u\le(2^t)^2$ gives $Y^h X\le(2^t)^h$. For all sources sufficiently large, (4) now contradicts the exclusion just proved. At the first source below this threshold, stop and apply the argument to the preceding blocks. The remaining length is bounded by a constant because (3) bounds the length and output of a block with bounded source and there are at most $K$ blocks. Absorb both this suffix and the factor $M$ into $C$ in (1).

[Elimination](../../ConjectureLab/CollatzSparseElimination.lean) · [Induction](../../ConjectureLab/CollatzSparseDescent.lean) · [High sources](../../ConjectureLab/CollatzSparseLength.lean) · [Removing the floor](../../ConjectureLab/CollatzSparseUniform.lean)

## From a fixed block count to (2)

Fix $d\ge1$. If the start is at most $2^b$, (1) with $m=1$ bounds the length of any group of up to $2d$ blocks without a short repetition by $W+2b$, where $W$ depends on $L,d$. Each step increases the bit bound by at most one. If $s$ steps have elapsed, the current bit bound is $b+s$. The quantity $s+b+W$ therefore grows by a factor at most three per group. As $3\le 2^2$, using $\lfloor k/(2d)\rfloor+1$ groups suffices to give

$$
 (t+b+W)^d\le 2^k(3(b+W))^d. \tag{6}
$$

For an escaping orbit, $b$ is fixed and no two states coincide. For a least period $p>L$ no short repetition occurs on the lap. A [cycle minimum estimate](cycle-rows.md) supplies a vertex at most $16p^{16}$. A [record return](markers.md) has a vertex at most $6p^{16}$, and its true segment has no repetitions by record separation.

In either of the latter two cases write $p=t+r$, where $r=0$ for the cycle. We have $2^r x\le T^t x$. Cut at a small vertex $T^s x\le2^b$. A cut splits at most one block into at most four, since each part consists of whole copies of a possibly rotated pattern and a possible fragment. Apply (6) to the final $t-s$ steps. The resulting endpoint is at most $2^{t-s+b}$, so $r\le t-s+b$ and $x\le2^{t-s+b}$. Apply (6) to the initial $s$ steps with this last bound on $x$. Combining both gives

$$
 p^d\le2^{k+3}(18(b+W))^d.
$$

Take $b=4+16(\lfloor\log_2 p\rfloor+1)$ and apply this estimate with $2d$ in place of $d$. The elementary bound $(\lfloor\log_2 p\rfloor+1)^2\le4p$ allows cancellation of $p^d$. Thus in each row $p^d\le C_d 2^k$. Taking $d=A+1$ and $p>C_d$ proves (2).

[Group estimate](../../ConjectureLab/CollatzSparseGroups.lean) · [Cuts](../../ConjectureLab/CollatzSparseCuts.lean) · [The two arcs](../../ConjectureLab/CollatzSparseJoin.lean) · [Absorbing the bit length](../../ConjectureLab/CollatzSparseClosed.lean)

## Scope of the formal verification

The only external premise in these estimates is `Sparse.RationalCase`. It is the rational special case of [Schlickewei's theorem as stated by Bilu, Theorem 2.3, page 4](https://arxiv.org/pdf/0907.2098#page=4), with $S=\{\infty,2,3\}$. The classical theorem already suffices. It gives no numerical values for the thresholds in this argument.

The [integer subspace statement in OpenAI's family 382](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L186-L200) also specializes to this premise. The [comparison script](check_curve_input.py) checks the source digest, extracts the theorem signature and type-checks the specialization with the external theorem as a parameter. Follow the [reproduction instructions](curve-periods.md#external-input-and-local-verification). The comparison neither imports nor rebuilds the external proof.

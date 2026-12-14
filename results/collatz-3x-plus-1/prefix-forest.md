# A forest of proper ternary prefixes

13 December 2026 · [Lean audit and examples](Audit.lean) · [Reproduction](choices.md#reproduction)

Use the shortcut map $T(2z)=z$, $T(2z+1)=3z+2$ on positive integers. All displacements use this clock. In ordinary time even a single odd step $x\mapsto3x+1$ would append a ternary digit. Say that $x$ has a **copy at displacement $p$** if the ternary expansion of $T^p x$ begins with the entire ternary expansion of $x$ and has at least one more digit. Equivalently,

$$
\left\lfloor T^p x/3^r\right\rfloor=x\quad\text{for some integer }r>0.
$$

All times, displacements, counts and indices are nonnegative integers. Parity words below refer to the actual shortcut orbit. Write $x_i=T^i n$ for a fixed start $n>0$.

## Main results

* The ordinary orbit from $n$ escapes to infinity **if and only if for every $m>0$ there exist $j\ge m$ and a positive multiple $p$ of $m$ such that $x_j$ has a copy at displacement $p$**.
* On escape, given any $i,L,M$, there is a single $p>M$ such that for **each** $1\le d\le L$ two successive states $x_j,x_{j+1}$ with $j>i$ both have copies at displacement $dp$. The index $j$ may depend on $d$.
* Fix $p$. Every string of consecutive copies ends. If it starts at $x$ and lasts through time $t$ inclusive, then $2^t<(x+1)^3$ and $27t<37p$. The parities of the first $t$ inputs have just two possible forms, given below. All starts with the same final copy form a tree of fewer than $3p$ vertices, with an exact code for each.
* For **all** positive integers $x$ and $p\le46$, copies occur precisely for $p=27$ and
  $$
  x\in\{27,31,41,47,55,62,83,94,125,188\}.
  $$

The criterion leaves open whether any positive integer passes every divisibility test. Excluding escape would still leave the problem of nontrivial cycles.

## Reading a copy from a restored image

Write $a_t(x)$ for the number of odd inputs during the first $t$ shortcut steps and $F(x)=3x+2^{\nu_2(x)}$. For fixed $(p,u)$ set

$$
H(x)=\frac{F^u(x)}{2^p}-x,\qquad E(x)=2^p H(x).
$$

The **strip** for $(p,u)$ consists of points with $0<H(x)<1$. Lean compares integers and defines `excess` by truncated subtraction, so it represents $\max(E(x),0)$. For example, at $(p,u,x)=(27,17,71)$ it is zero even though $E(x)=-2^{25}$.

A copy at $p$ is equivalent to membership in a strip for a **unique** $u$. Its extra length in ternary digits is $r=a_p(x)-u$. In fact

$$
3^r x<T^p x<3^r(x+1).
$$

To see this, write $F^u(x)=2^k y$ with $y$ odd. The [restoration identity](partners.md#from-two-labels-to-one-integer) and [odd endpoint lemma](../../ConjectureLab/CollatzDefectPrecision.lean) give $T^k x=y$ and $a_k(x)=u$. Inside the strip, $k<p$ since the image is not divisible by $2^p$. There is a rise at $y$, so $a_p(x)>u$. Deleting the final $a_p(x)-u$ ternary digits gives $\lfloor y/2^{p-k}\rfloor=x$ by the [digit identity](choices.md#ordinary-orbits-and-leading-digits). The suffix cannot be zero because after a rise all further states are prime to three.

Conversely a copy cannot remove more than $a_p(x)$ ternary digits, since deleting all of them already gives $\lfloor x/2^p\rfloor$. Put $u=a_p(x)-r$. Then $k<p$, and the digit identity gives the same binary quotient. Its remainder is nonzero by oddness of $y$. This proves membership. Another restored iterate would differ by a factor of at least three, too large for the same strip.

The path to $y$ followed by $p-k$ optional binary deletions closes at $x$. It stays above two. Indeed powers of two cannot lie in a strip, and from 1 or 2 the optional graph cannot return to a vertex above two. The [closed-walk rate bound](cuts.md) and the endpoint inequalities give

$$
3\le x,\qquad 17p\le27u,\qquad 3^u<2^p,\qquad x+1<3^p.
$$

For the power comparison, $3^u(x+1)\le 2^k(y+1)\le 2^p(x+1)$, and equality of the powers is impossible. For the height bound use $2^k y<3^u x+3^k$ together with $2^p\ge 3^u+1$.

[Strip and uniqueness](../../ConjectureLab/CollatzStripLevel.lean) · [Closing the path](../../ConjectureLab/CollatzStripClosing.lean) · [Ternary equivalence](../../ConjectureLab/CollatzStripPrefixes.lean)

## How consecutive copies end

At an even input $H(Tx)=H(x)/2$. At an odd input, with $k$ as above,

$$
2H(Tx)=3H(x)-1+2^{k-p}.
\tag{1}
$$

In the strip $2^k$ divides both $E(x)$ and $2^p$. Thus $2^{k-p}\le \min(H(x),1-H(x))$. The value cannot increase at an odd input, and it strictly decreases on a halving. There cannot be infinitely many successive odd inputs, since each such step removes one factor of two from $x+1$. Thus the first failure comes after finitely many steps. The last member $z$ is odd, with $H(Tz)\le0$. We call it the exit.

No change of $u$ can join two blocks at adjacent states. Indeed at an odd step $Tx-1/2<F^u(Tx)/2^p<Tx+1$. If $Tx$ also has a copy, then $Tx\ge3$ and the factor of three between distinct iterates excludes every other count. The even step is immediate. Hence the exit is also the last copy of the consecutive string at this displacement.

Every existing odd predecessor of a strip member lies in the strip. In (1), the power $2^k$ also divides $F^u(Tx)$, so $k<p$ when $Tx$ is in the strip, which gives the claim by solving (1) for $H(x)$. An even predecessor $2x$ is admitted exactly when $H(x)<1/2$. On an odd step that stays in the strip,

$$
H(x)>1/4,\qquad H(x)<1/2\ \Longleftrightarrow\ H(Tx)<1/4.
$$

For the second inequality use the spacing $2^{k-p}$ of the possible values below $1/2$. At $H(x)\ge1/2$ the next value is strictly above $1/4$.

[Odd step](../../ConjectureLab/CollatzStripOdd.lean) · [Quarter thresholds](../../ConjectureLab/CollatzStripQuarters.lean) · [Termination](../../ConjectureLab/CollatzStripTrail.lean) · [Adjacency](../../ConjectureLab/CollatzStripAdjacent.lean)

## Recovering the entire tree

Fix an exit $z$. Its tree consists of the points $x$ whose string ends there, including $z$. The unique code $(a,b,e)$ of a point is specified by

$$
e\in\{0,1\},\quad 2e\le a,\quad 2^a E(z)<2^p,\quad
3^{b+e}\mid 2^a z+1.
$$

Every such code occurs. It gives the initial value and time to the exit by

$$
x+1=\frac{2^b(2^a z+1)}{3^{b+e}},\qquad t=b+a.
$$

The input parities up to but **excluding** $z$ are

| $e$ | Word ($1$ odd, $0$ even) | Odd inputs |
|---|---|---|
| 0 | $1^b0^a$ | $b$ |
| 1 | $1^b01\,0^{a-2}$ | $b+1$ |

Here powers of digits denote repetition. For example $1^2 01$ denotes $1101$. The exit itself contributes a further odd input at which the string stops.

To verify the classification, trace backwards. Doublings give $2^a z$ up to the bound in the code. A run of $b$ odd predecessors of $w$ satisfies $3^b(x+1)=2^b(w+1)$, which is also sufficient by induction. Two or more odd predecessors preclude another doubling by the quarter thresholds. After just one odd predecessor of $2^s z$, a doubling is possible exactly when $2^{s+2}H(z)<1$. The resulting point is above half, and so are all its odd predecessors. This is the second word, with $a=s+2$. In both words the divisibility condition recovers integral predecessors. The first failure fixes $t$ and the true orbit fixes the count $b+e$. The remaining equation $3^{b+e}(x+1)=2^t z+2^b$ fixes $b$.

[Odd runs](../../ConjectureLab/CollatzStripRuns.lean) · [Additional branch](../../ConjectureLab/CollatzStripFork.lean) · [Two shapes](../../ConjectureLab/CollatzStripShape.lean) · [Unique codes](../../ConjectureLab/CollatzStripCodes.lean)

### Number of points and duration

All codes have $a<p-u$ because the restored image at $2^a z$ has binary valuation at least $a+u$ and less than $p$. Also $b+e<p$ by the height bound at $2^a z$. Write $D=p-u$. The codes with $b+e=0$ contribute at most $D$. For $b+e=v+1$ the condition $3^{v+1}\mid 2^a z+1$ confines $a$ to one class modulo $2\cdot 3^v$, when it has a solution, by the order of two. This gives at most $1+D/(2\cdot3^v)$ exponents, each with at most two codes. Thus the size is at most

$$
D+2(p+3D/4)\le79p/27<3p.
$$

The duration satisfies $t<2p-u$. A bound independent of $p$ follows from $2^b\mid x+1$, giving $3^b\le(2^b)^2\le(x+1)^2$. Since $z\ge3$,

$$
3\cdot 2^t\le 2^t z<3^{b+e}(x+1)\le3(x+1)^3.
$$

Also $3^e(z+1)\le2^a z+1$, so $2^b(z+1)\le3^b(x+1)$ and $z+1\le(x+1)^2$. These duration and height bounds apply to any initial part of the string.

[Exponent spacing](../../ConjectureLab/CollatzStripRows.lean) · [Finite table](../../ConjectureLab/CollatzStripTable.lean) · [Counting and partition](../../ConjectureLab/CollatzStripCount.lean) · [Local bounds](../../ConjectureLab/CollatzStripLocal.lean)

## Two kinds of exit

For a strict exit $H(Tz)<0$, the [return equivalence](markers.md#why-a-true-segment-has-to-return) gives an odd endpoint $y=T^k z$, with $a_k(z)=u$, $\ell=p-k$, and

$$
2^\ell z<y,\qquad 3y+1<2^\ell(3z+1).
$$

Conversely every such return with odd $z,y$ gives a strict exit. Its binary closure drops digits that the shortcut orbit would have to process.

For an equality exit $H(Tz)=0$, the second comparison becomes an equality. Then $\ell=2j$ for $j>0$ by reduction modulo three, and $y$ comes from $z$ by iterating $w\mapsto 4w+1$ exactly $j$ times. Hence $y\equiv5\bmod8$. Since $F(y)=2^\ell F(z)$ and $u>0$, we get $F^u(y)=2^p y$. The odd endpoint lemma now gives a genuine $T^p y=y$ with $u$ odd inputs.

Conversely, if $u>0$ and a point $y\equiv5\bmod8$ returns to itself with these labels, write $y=4z+1$. The point $z$ is odd. The same scaling gives $H(z)=1/4$ and $H(Tz)=0$. More generally, if the point $y$ reached by $j>0$ lifts from an odd $z$ returns to itself with these labels, then $H(z)=(1-4^{-j})/3$ and $H(Tz)=0$. Thus for $u>0$ a nonempty strip is equivalent to the existence of a strict return or a periodic point with the indicated residue and labels. The alternatives classify individual exits. A cycle with no point of residue five modulo eight is outside the equality test.

[Equality](../../ConjectureLab/CollatzStripTie.lean) · [Both converses](../../ConjectureLab/CollatzStripRoots.lean)

## The last copy on an escaping orbit

Say that $(p,u)$ is **near at $N$** if $g=2^p-3^u>0$ and $3Ng\le3^u$. At an exit $z$ the inequality $F^u(Tz)\le2^p Tz$ and the first increment $3F^u(Tz)\ge(3Tz+1)3^u$ imply

$$
2\cdot3^u\le(9z+3)g<9(x+1)^2g
$$

for every starting point $x$ of that tree. In particular the strip misses $x$ if the pair is near at $2(x+1)^2$.

Suppose $n$ escapes and the pair is near at $n$. The [last crossing theorem](markers.md#why-a-true-segment-has-to-return) gives the last index $i$ with $F^u(x_i)\ge2^p x_i$. This is a strict exit. It is the **last copy at displacement $p$**, even if we drop the count when looking for later copies. Indeed $2^p<3^{u+1}$, so every strip at this displacement has count at most $u$. Its members would satisfy the same lower comparison.

When the pair is near at $2(n+1)^2$, trace this final string back until the preceding failure, which exists because $n$ is outside this strip. The state before entry cannot have any copy at $p$ by adjacency. It must be even, and the entry value of $H$ is at least $1/2$. At the exit $H<1/2$. Thus the string has at least two members. This applies at every sufficiently late record.

[Exclusion of bounded inputs](../../ConjectureLab/CollatzStripClearance.lean) · [Last index](../../ConjectureLab/CollatzStripLast.lean) · [Entry and exit](../../ConjectureLab/CollatzStripBlock.lean)

### Divisible displacements

For any $N,L,M$ take a [record](markers.md#records-and-simplicity) near at $L(3N+1)+3^M$. This gives $p>M$ and makes $(dp,du)$ near at $N$ for every $1\le d\le L$. Indeed, for $A=2^p$, $B=3^u$, $m=d(3N+1)$, we have $mA\le(m+1)B$. Induction gives $m A^d\le m B^d+d A^d$, which is the required bound after cancellation.

Take the orbit starting at $x_i$ and put $N=2(x_i+1)^2$. The preceding result gives the pairs of copies for all $d$ in the stated range. In particular take $i=L=d=m>0$ for the divisibility test. For the converse, a trajectory that repeats has a periodic tail of period $k>0$. Choose $m$ a multiple of $k$ past the transient. For every $j\ge m$ and every multiple $p$ of $m$, $T^p x_j=x_j$, so there is no proper copy. This proves both equivalences.

[Simultaneous multiples](../../ConjectureLab/CollatzStripGrid.lean) · [Digit criteria](../../ConjectureLab/CollatzStripDivisible.lean)

### Order of the last indices

Let $I(p,u)$ denote the last index at which the restored lower comparison holds, whenever it exists. Then, whenever all three indices exist,

$$
I(p+q,u+v)\le
\max\{I(p,u),I(q,v)-u\}.
$$

Indeed if a proposed index is past the first crossing, split the restored image after $u$ rises. The second comparison must succeed at that later point, at least $u$ steps from the proposed index. Consequently no positive multiple has a later index than the original pair. This applies to last copies when both pairs are near at the start.

At $x=x_{I(p,u)}$ the values $F^{du}(x)/2^{dp}$ decrease strictly for $d\ge1$, since each additional segment of $u$ rises starts after the last crossing. On escape they eventually fall below $x$. In fact $F^{du}(x)/3^{du}$ is bounded by the [normalized height estimate](../../ConjectureLab/CollatzEscape.lean), and $3^u/2^p<1$. Thus the positive multiples retaining this same last crossing are exactly $1,\ldots,D$ for some finite $D$. This statement concerns the restored comparison even when a multiple falls outside the near range.

[Order](../../ConjectureLab/CollatzStripOrder.lean) · [Finite initial interval](../../ConjectureLab/CollatzStripPlateau.lean)

## Short displacements

For $p\le46$ only $(27,17)$ and $(46,29)$ satisfy $u<p$, $17p\le27u$ and $3^u<2^p$. An equality exit would supply a cycle through $y\equiv5\bmod8$. It cannot reach 1, so [small-start descent](../../ConjectureLab/CollatzTallyFloor.lean) keeps it above or at 8192. The [segment charge](../../ConjectureLab/CollatzMarkerCharge.lean) would give $24577g\le u2^p$, false in both cases. The [strict return test](../../ConjectureLab/CollatzMarkerExamples.lean) leaves only the exit $z=47$ at $(27,17)$. Here $F^{17}(47)=2^{24}\cdot377$, giving $H(47)=1/8$. The codes have $a=0,1,2$, with $2^a z+1=48,95,189$ respectively. Their ten values are exactly the set in the main results.

The code $(2,2,1)$ gives the following path. For these six inputs $a_{27}(x)=19$.

| $x$ | $T^{27}x$ | $\lfloor T^{27}x/9\rfloor$ | $H(x)$ |
|---:|---:|---:|---:|
| 27 | 251 | 27 | $13/16$ |
| 41 | 377 | 41 | $3/4$ |
| 62 | 566 | 62 | $3/4$ |
| 31 | 283 | 31 | $3/8$ |
| 47 | 425 | 47 | $1/8$ |
| 71 | 638 | 70 | $-1/4$ |

The five copies end at 47. The strict exit there is local, and the ordinary orbit reaches 1.

[Unique short exit](../../ConjectureLab/CollatzStripShort.lean) · [Exact tree and five copies](../../ConjectureLab/CollatzStripExample.lean)

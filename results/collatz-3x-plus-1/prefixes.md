# Binary and ternary prefixes on Collatz paths

12 December 2026 · [Lean audit](Audit.lean) · [Cycle comparisons](phases.md) · [Period bounds](periods.md)

All starts and cycle vertices here are positive integers. We use the shortcut $T(2x)=x$, $T(2x+1)=3x+2$. A cycle has least shortcut period $p$ and $u$ odd inputs per lap. The ordinary period is $p+u$.

**All cycles whose odd states lie in one common interval $[m,M]$ with $M<9m+2$ have the same pair $(p,u)$.** This does not prove that the cycles themselves coincide. A second result applies when each cycle has its own interval. For any fixed bound on the ratio of largest to smallest odd state strictly below nine, the number of distinct periods in a window of length $H$ is $O(1+\log H)$, uniformly in the location of the window.

The proofs compare the leading digits of different states. We first give an exact identity for open paths and a characterization of finite unions of cycles. The Collatz conjecture remains open.

## Two ways to count a prefix

For a positive integer $m$, let $P_b(x,m)$ be 1 if $\lfloor x/b^i\rfloor=m$ for some integer $i\ge0$, and 0 otherwise. The digits of $m$ are read in base $b$. The whole number is an allowed prefix. For example, $m=3$ means the word $10$ in base three and $11$ in base two.

Along $x_0,\ldots,x_t$ with $x_{i+1}=T(x_i)$ put

$$
A_t(m)=\sum_{i<t}P_3(x_i,m),\qquad
B_t(m)=\sum_{i<t,\ x_i\ {\rm odd}}P_2(x_{i+1},m).
$$

The first sum tests **every input**. The second tests **the output of each odd input**. Count the pairs of truncation depths by

$$
H(x,m)=\#\{(a,b)\in\mathbb N^2:\lfloor x/(2^a3^b)\rfloor=m\}.
$$

Here $\mathbb N$ includes zero. For each fixed $b$ there is at most one suitable $a$. Splitting by whether $b=0$, or instead by whether $a=0$, gives

$$
H(x,m)=P_2(x,m)+H(\lfloor x/3\rfloor,m)
       =P_3(x,m)+H(\lfloor x/2\rfloor,m).
$$

When $x$ is odd, $\lfloor T(x)/3\rfloor=\lfloor x/2\rfloor$. Applying these identities at each step and cancelling the interior terms gives

$$
\boxed{H(x_0,m)+B_t(m)=A_t(m)+H(x_t,m).}
$$

For instance, $T^{27}(47)=425$. For $m=2$ the four terms, in order, are $2,11,10,3$. At time 54 the endpoint is 46. Since 46 and 47 have the same quotients on division by two and by three, their $H$ values agree for every $1\le m<46$. All these prefix counts agree on the 54 steps even though the path is open.

[Lean definitions, boundary terms and tests](../../ConjectureLab/CollatzPrefixBalance.lean)

### Escape and the visit to 1

Fix **any one** $m>0$. The difference $B_t(m)-A_t(m)$ tends to $+\infty$ exactly when the orbit escapes. A repeated orbit has only finitely many endpoint values. In the other direction $H(x,m)$ tends to infinity with $x$. Indeed the [truncation lemma](choices.md#proof) supplies $L,K$ so that every $x\ge L$ has a witness with $b\le K$. Dividing first by $3^{K+1}$ and applying the lemma again supplies a disjoint group of depths. Any prescribed number of groups works for all sufficiently large $x$.

At $m=2$ there is an exact test for reaching 1 from $x_0>0$. Some $t$ must have $A_t(2)=H(x_0,2)+B_t(2)$, and this condition is sufficient. The positive endpoints with $H(x_t,2)=0$ are 1 and 3, both in the basin of 1. To check the list, 2 itself gives a witness, each integer from 4 to 7 gives one after division by two or three, and all larger integers reduce to these by halving. No bound on the time needed for this equality is asserted.

### A test for arbitrary finite sets

For a finite set $S$ of positive integers, the following are equivalent.

1. For every $m>0$, $\sum_{x\in S}P_3(x,m)=\sum_{x\in S,\ x\ {\rm odd}}P_2(Tx,m)$.
2. $T(S)=S$, or equivalently $S$ is a union of complete cycles.

Sum the one-step identity over $S$. The first condition becomes equality of the sums of $H(\cdot,m)$ over the inputs and over the outputs with multiplicity. The matrix $H$ has $H(x,x)=1$ and $H(x,m)=0$ for $x<m$. If the two lists had unequal multiplicities, the largest index of disagreement would contradict equality in its column. Conversely a permutation preserves all the sums. Only heads up to the largest input or output need be tested.

[Lean converse and prefix equivalence](../../ConjectureLab/CollatzPrefixCycles.lean)

## Directed pairs between cycles

Write $x\to y$ here for the [ternary mark](phases.md#the-comparison), independently of whether the two vertices lie on the same orbit. Thus $x$ is odd and

$$
3^e x< y<3^e(x+1/3)\qquad(e\ge2).
$$

Every positive periodic state is a unit modulo three, in the sense that three does not divide it. At a periodic $y$ the mark is equivalent to $P_3(y,3x)=1$ for odd $x$. Indeed a depth of zero would make $y=3x$, and equality at the lower end at any other depth would also make $y$ a multiple of three.

For each fixed odd $x$, the number of marked $y$ on a cycle equals the number of odd $z$ on that cycle with

$$
  2^r x<z,\qquad 3z+1<2^r(3x+1)\qquad(r\ge3).
$$

This is the prefix identity at $m=3x$. The binary condition tests $Tz$ and the depth is $r-1$. Oddness of $z$ rules out equality at $2^rx$. Neither $r=1$ nor $r=2$ leaves room for an integer. The first possible value is $z=8x+1$. Both types of marks occur on the path from 47, at $T^{24}(47)=377$ and $T^{27}(47)=425$. This path is not a cycle.

### An exact determinant

For cycles $C,D$ let $K(C,D)$ count the ordered pairs $x\in C,y\in D$ with $x\to y$. For their least periods and odd counts we have

$$
\boxed{K(C,D)-K(D,C)=p_Cu_D-p_Du_C.}
$$

For distinct vertices put $s(x,y)=\lfloor\log_3(y/x)\rfloor$, and write $w(x)=x\bmod2$. No ratio of two distinct periodic vertices is an integer power of three, and their images are still distinct. After removing the shift $w(y)-w(x)$ the ratio changes from $y/x$ to $(3y+w(y))/(3x+w(x))$.

For a downward crossing of a power $3^e$ we must have $w(x)=1$, $3^ex<y$ and $3y<3^e(3x+1)$. These inequalities force $e\ge2$ by the spacing of integers. Conversely the two sides of the last inequality are multiples of three, so adding $w(y)$ on the left preserves it. At most one boundary can be crossed, since the correction changes the ratio by at most a factor $4/3$. An upward crossing reverses the two roles. We get

$$
s(Tx,Ty)+w(x)+[x\to y]=s(x,y)+w(y)+[y\to x].
$$

For $x=y$ the identity holds with any fixed diagonal value of $s$. Summing over all pairs cancels the scales because $T$ permutes each cycle. The Lean proof uses only integer comparisons for the scales.

Taking $C=\{1,2\}$ shows that exactly $2u_D-p_D$ vertices of $D$ have ternary prefix $10$. No mark can point to 1 or 2. In particular the formula includes the trivial cycle itself.

[Lean scale changes and determinant](../../ConjectureLab/CollatzPrefixTurns.lean) · [Digit count and common periods](../../ConjectureLab/CollatzPrefixBands.lean)

### Why the common band works

A mark from $x$ to a vertex $y$ of $D$ forces its largest odd state $M_D$ to satisfy $M_D\ge9x+2$. Indeed $y$ is $9x+1$, $9x+2$ or greater than $27x$. Every vertex is at most $(3M_D+1)/2$. The first candidate is 1 modulo three and has forced predecessor $2y$, so apply the cap to $2y$. The second candidate is itself odd. The last exceeds the required bound even after allowing for the cap.

Thus $u_D/p_D>u_C/p_C$ forces $M_D\ge9m_C+2$, where $m_C$ is the smallest odd state of $C$. In a common band with $M<9m+2$ there are no marks in either direction. The determinant vanishes. The [coprimality result](phases.md#why-a-common-divisor-forces-crossings) puts both fractions in lowest terms, so the periods and the odd counts agree.

## A logarithmic window bound

Let $r\ge1$ be an integer and $A,h$ be nonnegative integers. Count the distinct integers $w=ap+bu$ in any window $[A,A+2^h)$ for fixed nonnegative integers $a,b$ with $a+b>0$. Include all cycles with largest odd state at most $9r/(r+1)$ times the smallest odd state. Then the number of readings is at most

$$
 1+r\cdot23\big(9+74(h+12)\big).
$$

This includes shortcut periods with $(a,b)=(1,0)$ and ordinary periods with $(a,b)=(1,1)$. For instance $r=8$ covers odd ratios up to eight. Every fixed ratio strictly below nine is covered by some $r$. For general $H\ge1$ use $h=\lceil\log_2 H\rceil$. The constants make this an asymptotic estimate.

**High cycles, with no ratio assumption.** Set $E=74(h+12)$ and $k=23(9+E)$. If every state is at least $2^k$, its [gap](periods.md#2-how-many-cycles-have-a-large-logarithmic-gap) $g=p\log2-u\log3$ satisfies

$$
0<g\le267(97/100)^k<2^{-E},
$$

since $(97/100)^{23}<1/2$. Two such cycles with different readings at distance at most $2^h$ would have positive differences $P=\Delta p,U=\Delta u$ in order of increasing reading, with $P\le2^{h+1}$. Indeed opposite orders or a tied count would give a gap difference of at least $\min(\log 2,\log 3)$. Also $P>2U$ would give at least $\log 2$. The [two-logarithm inequality](logarithms.md) gives

$$
1\le(2048P)^{74}|P\log2-U\log3|<2^E2^{-E}.
$$

This contradiction leaves at most one reading from all high cycles combined.

**Lower cycles.** The smallest state $m$ is odd, since an even minimum would halve to a smaller state. Divide each shell $[2^j,2^{j+1})$, $0\le j<k$, into $r$ half-open intervals of equal width. Two minima in the same interval have ratio at most $(r+1)/r$. Hence both cycles fit into one band of odd ratio at most nine. They give the same reading by the common-band result. There are $kr$ intervals.

[High-cycle separation](../../ConjectureLab/CollatzHighClocks.lean) · [Shell argument](../../ConjectureLab/CollatzBandWindows.lean) · [Reproduction commands](choices.md#reproduction)

Different cycles may contribute the same reading, which counts only once. They do not exclude wide cycles, give an upper bound on the last possible period, or settle divergence.

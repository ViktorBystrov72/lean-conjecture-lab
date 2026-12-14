# Ternary prefixes forced by a Collatz cycle

12 December 2026 · [Proof audit](Audit.lean) · [Interval bound](intervals.md) · [Distinct periods](periods.md)

Let $T$ halve an even integer and send an odd $x$ to $(3x+1)/2$. Consider a positive cycle of least shortcut period $p$ with $u$ odd inputs. Write $d=\gcd(p,u)$. Suppose all its **odd** states belong to $[m,M]$.

* If $M<9m+2$, then $d=1$. In particular this holds in every odd band with ratio at most nine.
* If $d>1$ and $2M<27m+7$, then $M\ge 9m+2+108(d-2)$.
* Without a ratio restriction, at least $d-1$ **different vertices** $y$ of the cycle have a ternary expansion beginning with the digits of some odd vertex $x$ of this cycle, then a zero and at least one more digit. The $x$'s may coincide.

There is a joint bound. For any finite family of different cycles sharing the same bounds $m,M$ on their odd states,

$$
\sum_C(\gcd(p_C,u_C)-1)\le 12 \big(2\max(M-9m,0)\big)^{19/20}.
$$

These restrictions leave all coprime period pairs to be tested separately. They do not exclude a second positive cycle or an escaping orbit. No numerical verification threshold enters the proofs.

## The comparison

Let $a_q(x)$ count the odd inputs in the first $q$ shortcut steps and write $y=T^q x$. For a nonnegative integer $c$, compare

$$
3^{a_q(x)} x \quad\text{and}\quad 3^c y .
$$

A crossing means the left side is strictly smaller at $x$ and strictly larger at $Tx$, with $q,c$ fixed. For any nonnegative $x,q$, some $c$ gives a crossing exactly when

$$
x\ \text{is odd},\qquad 3^e x<y<3^e(x+1/3)\quad\text{for some }e\ge2. \tag{1}
$$

Call $(x,y)$ a marked pair. This is the ternary prefix condition in the introduction. The trailing $e$ digits start with zero and cannot all be zero. At a crossing $e=a_q(x)-c$.

To verify the test, put $a=a_q(x)$, $w=x\bmod2$, $v=y\bmod2$. Sliding the window changes $a$ to $a+v-w$. The reversed comparison, after clearing powers of two and three, implies

$$
3^w(3^c y)<3^a(3^w x+w).
$$

Together with the first comparison this forces $w=1$. Now $3^{c+1}y$ lies strictly between $3^a(3x)$ and $3^a(3x+1)$. There is no such multiple of $3^a$, giving $a\ge c+2$. Conversely the quotient identity $\lfloor y/3^a\rfloor=\lfloor x/2^q\rfloor$ implies $e\le a$ in (1). Take $c=a-e$. Since $3y$ and $3^e(3x+1)$ are multiples of three, $3y+v<3^e(3x+1)$. This more than suffices for the reversed comparison, including when $v=0$.

Both smallest offsets occur on finite shortcut segments. Lean checks $T^{54}(27)=244=9\cdot27+1$ with $c=34$ and $T^{27}(47)=425=9\cdot47+2$ with $c=17$. Neither segment is a cycle.

[Exact prefix equivalence](../../ConjectureLab/CollatzCrossing.lean)

## Why a common divisor forces crossings

On a lap, no vertex is divisible by three. Such a vertex would have only even predecessors, doubling at every backward step. A proper shift $0<q<p$ therefore gives unequal sides in the comparison at every vertex, since equality would identify the two vertices after removing powers of three.

If there is no downward crossing for this $q,c$, the sign is constant around the lap. Multiplying all the comparisons gives the sign of $qu-cp$. Each odd input is counted in $q$ windows. Lean obtains the same result by advancing $p$ times in jumps of $q$ steps.

Consequently **each** of the choices

$$
q=i\,p/d,\qquad c=i\,u/d,\qquad 1\le i<d
$$

forces a crossing. More generally, in the absence of any marked pair the comparison at every vertex and every proper shift has exactly the sign of $qu-cp$.

[Phase order and the product argument](../../ConjectureLab/CollatzPhase.lean)

## What happens in a narrow band?

The smallest possibilities in (1) are $y=9x+1$ and $y=9x+2$. All others satisfy $y>27x$. Every shortcut vertex is at most $(3M+1)/2$, by considering the predecessor of a maximum.

Suppose $M<16m+1$. The third possibility exceeds this cap. The first is even and congruent to one modulo three. Using the cap to eliminate the parent $36x+4$ of $18x+2$ forces the backward chain

$$
9x+1\ \leftarrow\ 18x+2\ \leftarrow\ 12x+1\
\leftarrow\ 24x+2 .
$$

The last number exceeds $(3M+1)/2$. At each step the possible parents of a vertex $z$ are $2z$ and, only when $z\equiv2\bmod3$, $(2z-1)/3$. Here and in the next chain the cap eliminates any other surviving branch, sometimes after one further forced doubling.

The second possibility forces

$$
9x+2\ \leftarrow\ 6x+1\ \leftarrow\ 12x+2\ \leftarrow\ 8x+1 .
$$

Neither $x$ nor $8x+1$ is divisible by three, hence $x\equiv5\bmod6$. The vertex $9x+2$ is odd and $M\ge9m+2$. This proves the first claim for positive $m$. The Lean argument also handles a lower bound of zero.

If $2M<27m+7$, then $x\equiv11\bmod12$, since $x\equiv5\bmod12$ would give the odd successor $(27x+7)/2>M$ at $9x+2$. Different displacements $q$ now require different $x$, because $y=9x+2$ is determined by $x$ and a least lap cannot hit the same $y$ from $x$ twice before $p$. At least $d-1$ points of one residue class modulo 12 lie in $[m,(M-2)/9]$, proving the spacing claim.

[Band, predecessors and spacing](../../ConjectureLab/CollatzPhaseRange.lean)

## Counting different endpoints at any width

Write $r=p/d$ and $s=u/d$, and fix the starting point $n$. Put $X_j=T^j n$ and $a_j=a_j(n)$. At time $0\le t\le r$, order the $d$ labels $i=0,\ldots,d-1$ by the integers

$$
F_t(i)=3^{p+is-a_{ir+t}}X_{ir+t}.
$$

The exponents are nonnegative and the rows have distinct entries. The final row, multiplied by $3^s$, is the initial row shifted cyclically by one label.

If the entry at $i$ is $3^a x$, the corresponding entry in the next row times six is $3^a(3x+x\bmod2)$. When $i$ overtakes $j$, the current entries satisfy

$$
3^a x < 3^b y < 3^a(x+1/3)
$$

with $x$ odd. This gives (1) for the actual vertices $x,y$. It also shows that $i$ overtakes every label currently between $i$ and $j$. Its entry lies strictly inside the same interval. The grid argument from the comparison test applies and leaves room for the odd correction at this intermediate entry.

Number the ranks from zero. Fix $1\le k<d$. If the occupant of rank $k$ were never overtaken, every label at rank at least $k$ would stay at rank at least $k$ on the next row. Otherwise some lower label would have passed it and also passed the occupant of rank $k$. Over $r$ steps this would make a nonempty proper subset of labels closed under cyclic shift by one. That is impossible.

Thus for each positive rank there is a time $t<r$ and an overtaken label $j$ at that rank. Distinct ranks give distinct pairs $(t,j)$, hence distinct positions $jr+t<p$ and distinct marked targets. This step is needed because a long ternary expansion may have several eligible shorter prefixes.

[Rank lemma](../../ConjectureLab/CollatzPhaseRanks.lean) · [Lifted rows and different targets](../../ConjectureLab/CollatzTernaryRows.lean)

## Across cycles

Each target belongs to $[9m+1,9m+1+2\max(M-9m,0))$. For $9x+2$ use the odd cap. For $9x+1$ its doubled parent is compulsory, giving $4y\le3M+1$. For $y>27x$ combine $2y\le3M+1$ with $y\ge27m+1$.

Different cycles have disjoint vertices. If $M\le 9m$ the target interval is empty, so every summand is zero. When $M>9m$, apply the [translated interval estimate](intervals.md) to their combined targets, using injectivity of the shortcut map on all periodic points. The theorem `joint_gcd` gives the integer inequality obtained by taking twentieth powers.

[Window and combined count](../../ConjectureLab/CollatzPhaseCount.lean)

## Related work

[Paper 114](https://rstation.ai/problems/collatz/papers/114) studies inversions at odd positions scaled by powers of two, including the pair $x,8x+1$ at width three. [Paper 259, §2.1](https://rstation.ai/problems/collatz/papers/259) proves a small-span order theorem for rational cycles. Here we use every shortcut position, powers of three and a bound on the ratio of the actual odd states. Discrepancy span and the actual height ratio are different quantities. [Paper 309](https://rstation.ai/problems/collatz/papers/309) also considers shifts whose two clocks differ by a determinant of one. No priority claim is intended.

[Reproduction commands](choices.md#reproduction)

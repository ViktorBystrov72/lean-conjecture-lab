# Three paths to one target

13 December 2026 · [Lean examples and audit](Audit.lean) · [Inverse slopes](inverse-mass.md) · [Primitive classes](primitive.md)

**Partial results.** A positive orbit escapes exactly when it admits only finitely many different spacings between the three paths defined below. In every escaping component some start admits only the zero spacing. We also give a separate test for reaching 1 and a limitation of finite searches. We have neither proved that every positive start admits a nonzero spacing nor ruled out additional cycles.

## The two coordinates

Use the shortcut $T(2x)=x$, $T(2x+1)=3x+2$. A path with labels $(i,d)$ takes $i$ steps and has $d$ odd inputs, excluding its endpoint. For a positive integer $n$, allow a pair $(t,u)$ of nonnegative integers if three paths from $a,n,b$ to a common positive integer $y$ have labels

$$
 (i,d),\qquad (i+t,d+u),\qquad(i+2t,d+2u).
 \tag{1}
$$

The positive outer starts may coincide with each other or with $n$. The pair $(0,0)$ always works. Count different pairs, irrespective of how many witnesses each has.

For example, $71$, $47$ and $31$ reach $71$ in zero, one and two steps with every input odd. Another example is

| Start | Shortcut path to 91 | Time | Odd inputs |
| --- | --- | ---: | ---: |
| 94 | $94,47,71,107,161,242,121,182,91$ | 8 | 5 |
| 63 | $63,95,143,215,323,485,728,364,182,91$ | 9 | 6 |
| 41 | $41,62,31,47,71,107,161,242,121,182,91$ | 10 | 7 |

Write $F(x)=3x+2^{\nu_2(x)}$. A row at index $d$ means that (1) is possible with this value of $d$. Equivalently,

$$
 F^{u+d}(n)=2^t F^d(a),\qquad
 F^{2u+d}(b)=2^t F^{u+d}(n).
 \tag{2}
$$

Indeed a path to $y$ with labels $(i,d)$ satisfies $F^d(a)=2^i y$. Conversely factor the first image $F^d(a)$ into $2^i y$ with $y$ odd. Both other images have the required exponents, giving paths to this same $y$. Each row is a finite test since $x\le F^j(x)$ bounds both witnesses in (2). Once a row holds, it holds at every larger index by commutation with doubling.

[Rows](../../ConjectureLab/CollatzMidpointRows.lean) · [Path equivalence](../../ConjectureLab/CollatzMidpointPaths.lean) · [Witness bounds](../../ConjectureLab/CollatzMidpointTests.lean)

## Escape and the number of pairs

Write $G$ for the [balance weight](balance.md) denoted by $g$ there. For positive starts it is positive exactly on escaping orbits, and $G(x)\le1/(x+1)$. On a path with labels $(i,d)$ from $x$ to $y$ we have $G(x)=3^d 2^{-i}G(y)$. Thus the outer weights in (1) are

$$
 G(a)=\frac{2^t}{3^u}G(n),\qquad G(b)=\frac{3^u}{2^t}G(n).
$$

If $n$ escapes, choose the larger of the two. Its factor is at least 1, strictly so off the origin. These larger factors are distinct for different pairs. For equal orientations this follows by unique factorization, and for opposite orientations equality would give $2^{t+t'}=3^{u+u'}$.

Take any integer $B$ with $B G(n)\ge1$. For an escaping start one may take $B=\lceil(n+1)e^{1300}\rceil$ by the [adjusted height bound](../../ConjectureLab/CollatzEscape.lean). All chosen starts lie below $B$, and distinct weights imply distinct [synchronization classes](primitive.md). The [interval count](intervals.md) therefore bounds the **total number** of pairs by

$$
 12 B^{19/20}. \tag{3}
$$

This gives no upper bound on either coordinate of the last pair. For a repeating orbit a lap of time $p>0$ with $q>0$ odd inputs supplies all pairs $(jp,jq)$ for $j\ge0$. In fact one index $d$ works for all of them. At some depth $d$ we have $F^{q+d}(n)=2^pF^d(n)$, so iteration gives (2) with $a=b=n$. This proves both directions of the finiteness criterion.

Call two positive integers linked if their shortcut orbits meet, allowing different times. On an escaping component the maximum of $G$ is attained, since all weights at least $G(n)>0$ have bounded indices. A maximizing start admits only $(0,0)$ by the strict gain of the larger outer weight. Consequently

$$
 \text{no positive orbit escapes}\quad\Longleftrightarrow\quad
 \forall n>0\ \exists\,t,u>0\ \text{such that (1) holds}.
 \tag{4}
$$

[Reciprocal factors](../../ConjectureLab/CollatzMidpointWeights.lean) · [Maximum in each component](../../ConjectureLab/CollatzMidpointIsolation.lean) · [Distinct factors](../../ConjectureLab/CollatzMidpointFactors.lean) · [Counting](../../ConjectureLab/CollatzMidpointCounts.lean) · [Translations](../../ConjectureLab/CollatzMidpointTranslation.lean)

## Which pairs occur on a repeating orbit?

Use $x\sim y$ when $F^i(x)=F^i(y)$ for some $i$. The rank of $n$ is the greatest $r$ such that $n\sim2^r z$ for some $z$. Call the class full if such a representative exists for every $r$. A class of rank zero is primitive. Taking the two equalities in (2) up to synchronization gives precisely

$$
 F^u(n)\sim 2^t a,\qquad F^u(b)\sim 2^t n.
 \tag{5}
$$

The common row index can always be made large enough. Each section at fixed $u$ is an interval in $t$ since lowering $t$ preserves the first condition and raising it preserves the second.

* If $n$ has finite rank $r$, take $n\sim2^r z$ with $z$ primitive. Write $j$ for the rank of $F^u(n)$ and take a primitive $x$ with $F^u(x)\sim2^k z$ by the [backward construction](../../ConjectureLab/CollatzPrimitiveReverse.lean). The exact section is $k\le t+r$ and $t\le j$. For the lower endpoint, a smaller $t+r$ in (5) would make $x$ divisible by two in its class. Otherwise $b=2^{t+r-k}x$ works.
* For a full class every pair works. The first condition follows by preservation of fullness. To get the second at $t=0$, first remove $W_u+2$ powers of two within the class, where $W_u$ is the worst inverse time. The two extra powers provide a representative prime to three, then the [inverse cover](frontier.md) provides $b$. Conversely the section $u=0$ already detects fullness.

For any lap with labels $(p,q)$, the pair $(t+p,u+q)$ is allowed if and only if $(t,u)$ is. Subtraction of the lap requires $t\ge p$ and $u\ge q$. This follows by cancellation of $F^q$ and $2^p$ in the classes in (5). In finite rank the bounds $u\le t+r$ and $t\le r+W_u+2\le r+4u+2$ leave only finitely many initial pairs with $t<p$ or $u<q$. The set is therefore a finite union of parallel rays. Each initial pair satisfies $t<p+r+4q+2$ and $u<p+r+q$. In this finite-rank case, any pair whose every multiple is allowed satisfies $tq=up$.

[Exact sections](../../ConjectureLab/CollatzMidpointSections.lean) · [Parallel rays](../../ConjectureLab/CollatzMidpointRays.lean)

## A price test and an infinite series

For a positive integer $y$ prime to three, let $C_j(y)$ be the shortest time to $y$ from any positive start with exactly $j$ odd inputs. At central depth $D=u+d>0$ take the actual time $I$ and odd endpoint $y$ from $F^D(n)=2^I y$. Then $3\nmid y$ and (2) is equivalent to

$$
 t+C_{D-u}(y)\le I,\qquad C_{D+u}(y)\le I+t.
$$

The inequalities suffice because one can prepend initial halvings to each shortest path. Removing a prefix with $u$ odd inputs gives $u+C_{D-u}(y)\le I$. Thus some $t$ works precisely when the sum of the prices is at most $2I$. In the example at 91 the three shortest times are $7,8,10$, while $I=9$. Replacing $I$ by the central minimum 8 would reject a genuine row.

For $u\ge1$ let $K(u)$ be the least integer $k\ge0$ for which **some** central depth $D\ge u$ has

$$
 C_{D-u}(y)+C_{D+u}(y)\le 2I+2k.
 \tag{6}
$$

This is exactly the least $k$ for which $2^k n$ admits a pair $(t,u)$. At any given radius the inequality persists to all larger central depths once true. On escape, (3) for $2^k n$ shows that at most $12(2^k B)^{19/20}$ radii satisfy $K(u)\le k$. In particular, for every fixed additive margin $M$, all sufficiently large $u$ satisfy

$$
 C_{D-u}(y)+C_{D+u}(y)>2I+M\qquad\text{for every }D\ge u.
$$

Conversely, even $M=0$ in this eventual statement would preclude all laps. An equivalent series criterion for each $0\le q<2^{-19/20}$ is

$$
 n\text{ escapes}\quad\Longleftrightarrow\quad
 \sum_{u\ge1}q^{K(u)}<\infty .
$$

On escape, sum the count bound at each exact value $k$. Writing $r=2^{19/20}q$, the contribution from $K(u)\ge k$ is bounded by $12 B^{19/20}r^k/(1-r)$. In particular at $q=1/2$ the full sum is at most $384 B^{19/20}$. On repetition infinitely many exponents are zero. Lean uses $0^0=1$ and indexes $K(u)$ by $u-1$.

[Price equivalence](../../ConjectureLab/CollatzMidpointPrices.lean) · [Uniform excess](../../ConjectureLab/CollatzMidpointDefect.lean) · [Least tolerances](../../ConjectureLab/CollatzMidpointTolerance.lean) · [Geometric estimate](../../ConjectureLab/CollatzMidpointSeries.lean) · [Series criterion](../../ConjectureLab/CollatzMidpointSummability.lean)

## Reaching one

Fullness alone leaves open the possibility of an additional cycle. Keeping track of the index in (2) gives the following exact test.

$$
 n\text{ reaches }1
 \quad\Longleftrightarrow\quad
 \exists u>0,\quad n^5\le2^u,\quad
 \text{the row }(d,t,u)=(99u,2u,u)\text{ holds}.
 \tag{7}
$$

If $F^i(n)=2^w$, then $F^{i+j}(n)=2^{w+2j}$ for $j\ge0$. Thus $a=b=n$ works for the two starts in every row with $d\ge i$ and $t=2u$. If $n$ misses 1, the [growth estimate](../../ConjectureLab/CollatzSavingLimit.lean) and the first equality in (2) give

$$
 768^{u+d}\,2^t a\le 769^{u+d}\,3^u n.
$$

At the indices in (7), $2(769^{100}3)^5<(768^{100}2^2)^5$ gives $2^u a^5<n^5$. This is impossible for $a\ge1$ under the displayed threshold. In particular the truth value of the diagonal row eventually agrees with whether $n$ reaches 1. There is no upper bound here on when a successful row must first occur.

[Diagonal proof](../../ConjectureLab/CollatzMidpointDiagonal.lean)

## A uniform slope gap and a limitation of searches

At a maximum-weight start $n$ of an escaping component, every shortcut path from $n$ has the largest slope $3^u/2^t$ among all paths to its endpoint. There is even a **single** $0\le r<1$ such that every path to that endpoint with a different pair of labels has slope at most $r$ times the slope from $n$. This holds simultaneously for every prefix. Indeed the ratio of slopes equals the ratio of the starting weights. Equality forces identical labels by unique factorization. Weights at least half the maximum occur at only finitely many starts, giving the uniform gap. Conversely, even weak optimality at every prefix forces isolation by (1), hence escape.

No bounds fixed in advance on the central time and extra odd count can exclude this behavior by finite comparisons. Fix $L,v\ge0$. Arbitrarily large starts **reaching 1** satisfy

$$
 2^{L+1}\mid n+1,\qquad 3^v\mid n
$$

by the simultaneous residue construction and [arrival in every progression](progressions.md). For each $D\le L$ the first $D$ steps are odd and the endpoint is odd as well. Compare any path to this endpoint with at most $D+v$ odd inputs and a different label pair. Its time is unrestricted.

* Fewer odd steps give a ratio at most $2/3$, attained by dropping the first step when $D>0$.
* The same odd count requires at least one extra step, giving a ratio at most $1/2$.
* For $D+h$ odd steps with $1\le h\le v$, write the competing time as $D+s$ and its start as $x$. The [block identity](../../ConjectureLab/CollatzMeetings.lean) gives $\lfloor x/2^s\rfloor=n/3^h$. The remainder cannot be zero, since $s$ initial halvings would leave room for only $D$ odd steps. Hence $x\ge2^s n/3^h+1$. The [lower envelope](../../ConjectureLab/CollatzTailWidth.lean) gives $3^h(x+1)\le2^s(n+1)$, so $2\cdot3^h<2^s$, with equality excluded by divisibility. The ratio is strictly below $1/2$.

For $v=L$ this forbids every row with $u>0$ and $u+d\le L$, at every time spacing. The extra binary digit ensures that the intervening odd endpoint needs no further halvings. For instance $63+1=2^6$ and $9\mid63$. The slope comparison holds up to time 6 with at most two extra odd inputs. At six odd inputs three further halvings lead to 91 and the row above. Thus an obstruction for fixed finite ranges is compatible with reaching 1.

[Uniform gap](../../ConjectureLab/CollatzMidpointOptimal.lean) · [Converse](../../ConjectureLab/CollatzMidpointMaxima.lean) · [Extra odd inputs](../../ConjectureLab/CollatzMidpointRuns.lean) · [Finite comparisons](../../ConjectureLab/CollatzMidpointWindows.lean) · [Failure of a fixed cutoff](../../ConjectureLab/CollatzMidpointBarrier.lean)

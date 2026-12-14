# Which returns have disjoint ternary prefixes?

13 December 2026 · [Lean audit](Audit.lean) · [Reproduction](choices.md#reproduction)

Let $T$ be the shortcut Collatz map on positive integers and $D(z)=\lfloor z/2\rfloor$. Recall the [returns forced by escape](markers.md). At a record pair $(p,u)$ a return starts at an odd $x>0$, follows $T$ for $k$ steps with $u$ odd inputs to an odd $y$, then takes $\ell=p-k$ binary deletions. The endpoint satisfies

$$
2^\ell x<y,\qquad 3y+1<2^\ell(3x+1).
$$

Write $X_0=x,\ldots,X_k=y,\ldots,X_p=x$ for the lap. We call it **separated** if no one of the first $p$ positions is a ternary prefix of another. Equality counts as a prefix. This includes the starting point and all the extra deletions.

The main conclusions are as follows.

* Testing only for the prefix $x$ at the other positions suffices. Those positions that do have prefix $x$ identify exactly the shorter binary lengths at which a return starts at this same $x$.
* There are arbitrarily large records at which **every** return is separated. On an escaping orbit each such record, once sufficiently large, forces a separated lap. Its last crossing occurs strictly later than every hit at any shorter length with a positive gap.
* Each separated lap minimizes the net rise rate among closed walks of positive binary length in a specific set of descendants. The competing walks may also delete ternary digits.

These results give necessary conditions for escape. They leave open whether a single positive trajectory can supply the required laps. In particular a return may leave the true orbit at $y$.

## Exact test at the initial point

Write $F(z)=3z+2^{\nu_2(z)}$ and $\delta(p,u)=p\log2-u\log3$. Lengths and counts are nonnegative integers. A hit at $(p,u)$ means $F^u(x)\ge2^p x$. Throughout the threshold comparisons require $\delta(p,u)>0$. A record has smaller gap than every positive gap at a shorter length. A return is equivalent to a hit at $x$ followed by a miss at $Tx$. Both directions of this local equivalence follow from factoring $F^u(x)=2^k y$ with odd $y$. [Threshold](../../ConjectureLab/CollatzMarkerThreshold.lean) · [Local equivalence](../../ConjectureLab/CollatzMarkerReturn.lean)

For any record return and $0<q<p$, the following are equivalent.

1. $\lfloor X_q/3^a\rfloor=x$ for some $a\ge0$.
2. Some $v\ge0$ has $\delta(q,v)>0$ and $F^v(x)\ge2^q x$.
3. A return at some $(q,v)$ with positive gap starts at $x$.

The shorter pair need not be a record. To see that 1 implies 2, put $t=\min(q,k)$ and $b=q-t$. The hypothesis is

$$
\left\lfloor\frac{T^t x}{2^b3^a}\right\rfloor=x.
$$

There must be at least $a$ odd inputs in the $t$ steps. Otherwise dividing the endpoint by $3$ once per odd input already gives $\lfloor x/2^t\rfloor\le x$, leaving a further division by three. Cut off a suffix with exactly $a$ odd inputs. By the [digit identity](choices.md#ordinary-orbits-and-leading-digits), ternary deletion of the last $a$ rises is equivalent to binary deletion from the earlier vertex. For some $j\le t$ this gives $\lfloor T^j x/2^{q-j}\rfloor=x$. Write $v$ for the first $j$ odd count. Then $F^v(x)=2^jT^j x\ge2^q x$. The upper endpoint inequality gives $3^v(x+1)\le2^q(x+1)$, strict by parity. Also $v+a$ is the rise count through time $q$, so $a\le q$.

For 2 implies 3, a shorter hit at $Tx$ would imply a hit at $(p,u)$ there by [nesting](markers.md#records-and-simplicity). This contradicts the local crossing. For 3 implies 1, the shorter return leaves the true orbit earlier since $v<u$. At its departure point the remaining binary divisions would recover $x$. Following the original lap instead and cancelling the remaining rises produces the same quotient.

[Short closures](../../ConjectureLab/CollatzSeparationShort.lean) · [Earlier hits](../../ConjectureLab/CollatzSeparationNovel.lean) · [Locations and finite test](../../ConjectureLab/CollatzSeparationLocations.lean)

### Why no other prefix needs to be tested

Suppose $1\le i\le k$ and $i<j\le p$. Put $t=\min(j,k)-i$, $b=j-i-t$, $z=X_i$, $w=T^t z$. The [two endpoint comparisons](../../ConjectureLab/CollatzMarkerWindow.lean) on the interior of the return give, with $d$ rises over $t$ and $e=u-d$,

$$
3^d(z+1)\le2^t(w+1),\qquad 3^e w\le 2^{p-t} z.
$$

If $\lfloor X_j/3^a\rfloor=z$, the preceding argument at $z$ supplies $v+a=d$ and $3^v<2^{t+b}$. Also $2^b3^a z\le w$, hence $3^{e+a}<2^{p-t-b}$ by the second comparison and parity. This splits the record into two shorter positive gaps, which is impossible.

Two positions in the final decreasing suffix cannot give a later vertex with an earlier prefix. For the other direction, positions 1 through $k$ were already [handled](markers.md#ternary-prefixes). A prefix relation from $X_0$ down to $X_j$ with $j\le k$ is covered by using $X_p=X_0$ in the preceding argument. Finally, if $i<j<p$, $j>k$ and $\lfloor X_i/3^a\rfloor=X_j$, apply the last $p-j$ deletions to both sides. Following the lap from $i$ and cancelling the intervening rises then makes $x$ a prefix of $X_{i+p-j}$ with $0<i+p-j<p$.

Thus for a record return, separation is equivalent to having no shorter hit at the input. [Interior arcs](../../ConjectureLab/CollatzSeparationInterior.lean) · [Reduction to one input](../../ConjectureLab/CollatzSeparationFirst.lean)

## A uniform margin

Call a record **sharp** if $2\delta(p,u)<\delta(q,v)$ for every shorter positive gap. There are sharp records of arbitrarily small gap and arbitrarily large length.

Allow signed ternary exponents temporarily. Arbitrarily small positive gaps come from the [integer approximation](markers.md#records-and-simplicity). Given a small positive gap $\eta$, take $\lfloor\log 3/\eta\rfloor$ copies and subtract $\log 3$. This gives a strictly negative gap of absolute value below $\eta$ since positive powers of two and three cannot agree.

Given a tolerance below $\log 3$, first take the least binary length $q$ giving a negative gap $-b$ within the tolerance. Then take the least length $p$ giving a positive gap $a<b$. A positive gap $c$ at length $0<s<p$ has $c\ge b$. If $c\le2a$ then $a-c$ is negative with magnitude at most $a$. For $p-s<q$ this contradicts the first minimality. Otherwise $a-c+b$ lies strictly between zero and $b$ and has length $p-s-q<p$, contradicting the second. The final ternary exponent is nonnegative since $a<\log 3$. Choosing tolerances below gaps at arbitrarily late ordinary records forces unbounded $p$.

[Signed approximations](../../ConjectureLab/CollatzSeparationDrift.lean) · [Sharp records](../../ConjectureLab/CollatzSeparationSharp.lean)

### The peak of the lower endpoint

Set $R=2^p/3^u$ and $A_i=2^iX_i/3^{d_i}$ with $d_i$ rises before position $i$. The $A_i$ increase weakly for $0\le i\le k$ and decrease weakly for $k\le i\le p$. The [lower bound on the minimum](markers.md#a-finite-search-with-polynomially-many-triples) gives $2^p\le2(2^p-3^u)(x+1)$, hence $3^u\le(2^p-3^u)3x$. Consequently

$$
A_0=x,\qquad A_p=Rx,\qquad A_k < R(x+1/3)\le R^2 x.
$$

For every directed arc $z\to w$ of length $0<q<p$ with $d$ rises,

$$
2^q w\le R^2 3^d z.
$$

Indeed for $i<j$ the forward ratio is $A_j/A_i\le R^2$. The other ratio is $RA_i/A_j$, at most $R$ if $j\le k$ and at most $R^2$ otherwise since $A_j\ge Rx$ then.

If $\lfloor w/3^a\rfloor=z$, the upper endpoint bound gives $3^d\le 2^q3^a$. Put $v=\max(d-a,0)$. Then $3^v<2^q$ and

$$
\frac{2^q}{3^v}z\le\frac{2^q}{3^d}w\le R^2z.
$$

This contradicts sharpness. The argument separates every pair before closure, regardless of which position comes first.

[Coordinate](../../ConjectureLab/CollatzSeparationScale.lean) · [Peak](../../ConjectureLab/CollatzSeparationPeak.lean) · [Arcs](../../ConjectureLab/CollatzSeparationArcs.lean) · [Separation](../../ConjectureLab/CollatzSeparationFree.lean)

## A region determined by one lap

For any separated closed lap of positive length in the binary graph on positive integers, repeat its positions periodically. Form the set

$$
C_X=\left\{z\in\mathbb N:
 \left\lfloor z/(2^a3^b)\right\rfloor=X_i
 \text{ for some } i<p,\quad a,b\ge0\right\}.
$$

It contains every sufficiently large integer. It is the smallest [region](cuts.md#finding-the-reference-circuit) containing the lap. Every new member has an immediate binary or ternary parent in the set. Every original vertex has its successor on the lap.

In fact $\lfloor X_i/(2^a3^b)\rfloor=X_j$ holds exactly when $b=0$, all the next $a$ moves from $i$ are binary deletions, and $X_{i+a}=X_j$. Indeed $\lfloor X_i/2^a\rfloor=\lfloor X_{i+a}/3^d\rfloor$ where $d$ is the number of rises during those $a$ moves. Separation forces $d+b=0$.

Thus $\lfloor X_i/3\rfloor$ is outside $C_X$. At each rise the unused binary deletion is the ternary parent of the next vertex and is also outside. The lap therefore follows the [boundary rule](cuts.md). In particular $p,u$ are coprime. For every walk entirely in $C_X$ ending at or above its start, with $t$ binary moves, $d$ rises and $b$ ternary deletions,

$$
tu+pb\le pd.
$$

This applies to every closed walk in $C_X$. The separated lap attains equality. The region condition is essential. No minimum on an arbitrary height interval follows here.

[Periodic extension](../../ConjectureLab/CollatzSeparationRepeat.lean) · [Mixed prefixes](../../ConjectureLab/CollatzSeparationPrune.lean) · [Region](../../ConjectureLab/CollatzSeparationCone.lean) · [Rate comparison](../../ConjectureLab/CollatzSeparationRim.lean)

## Where an escaping orbit would have to cross

On any positive shortcut orbit, minimize the length $p$ of a hit with positive gap over the entire orbit. A hit exists at the initial point by sufficiently close approximation. The minimizing pair is a record. Otherwise a shorter positive gap $\delta(q,v)$ no larger than $\delta(p,u)$ would have $v<u$ by minimality. The remaining gap $\delta(p-q,u-v)$ is strictly positive by parity. At the point of the hit factor $F^v(x)=2^t T^t x$. Missing the first threshold at $x$ and the second at $T^t x$ would imply $F^u(x)<2^p x$, a contradiction.

In case of escape take the last hit at this minimizing pair. It gives a separated return since there are no shorter hits anywhere on the orbit. One can apply this argument to any tail. Also every sufficiently late sharp record gives a separated return above any prescribed floor. Its last hit occurs strictly later than **all** shorter hits with positive gap. Earlier hits are excluded at that input by separation and at every later point by nesting. Conversely, arbitrarily long such returns on one positive orbit imply escape by simplicity. A true cycle with record parameters is separated by the [interior comparison](markers.md#ternary-prefixes) for cycles and has the same regional minimum property.

The known return from 47 is separated, although $(27,17)$ is not sharp because of $(8,5)$. The pair $(65,41)$ is sharp. This assertion about the exponents does not imply the existence of a return at that pair.

[First hits](../../ConjectureLab/CollatzSeparationEarliest.lean) · [Escape and true cycles](../../ConjectureLab/CollatzSeparationApply.lean) · [Examples](../../ConjectureLab/CollatzSeparationExamples.lean)

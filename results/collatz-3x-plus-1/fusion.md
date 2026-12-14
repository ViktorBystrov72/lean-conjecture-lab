# Consecutive partners and first arrivals from above

13 December 2026 · [Binary residues](families.md) · [Critical rate](frontier.md) · [Lean audit](Audit.lean)

**Partial results.** For example, each of $98,\ldots,102$ first reaches 1 at ordinary time 25. Each of $130,\ldots,134$ does so at time 28. All ten integers are partners of 16. We give an exact time constraint within a class and construct arbitrarily long consecutive intervals satisfying it. We do not know whether every positive integer belongs to such a class.

Use the shortcut map $T(2x)=x$, $T(2x+1)=3x+2$, the ordinary map $C$, and $F(x)=3x+2^{\nu_2(x)}$ for $x>0$. In $t$ shortcuts let $d$ count odd inputs, excluding the endpoint. The ordinary time is $t+d$ and $F^d(y)=2^t T^t(y)$. Two starts are partners if they have a common $F$-image at some common depth. This is equivalent to meeting at the same shortcut time with the same odd count. Parameters are nonnegative integers unless specified otherwise.

## Three statements with different quantifiers

1. A positive integer has partners divisible by $2^k$ for every $k$, allowing a different partner each time, **if and only if** its partner class contains intervals of every finite length. This is the [full class](primitive.md) condition.
2. Fix $n>0$, a leading block $m>0$, a trailing block $c<2^r$ and a length $D+1$. The ordinary orbit of $n$ reaches 1 **if and only if** there are integers $s>0,y>0,i\ge0$ with $y\equiv c\bmod 2^r$ such that for all $0\le j\le D$,

$$
 F^{4s}(n)=F^{4s}(y+j),\qquad 2^s n\le y+j,\qquad
 \lfloor(y+j)/2^i\rfloor=m.
$$

3. At a prescribed odd count $d$, consider the time to reach **every** positive target $x$ prime to three. Requiring disjoint intervals of starts, first arrival from above, and prescribed low digits of their initial members leaves the [critical exponential rate](frontier.md) unchanged for fixed interval data. Here the starts can depend on the target.

The first statement does not impose a growth test. A hypothetical additional cycle has not been excluded by any of these statements.

## A deterministic construction in a prescribed binary class

After an initial block of shortcuts, write two branches as $3^az+x$ and $3^bz+y$, with accumulated odd counts $a,b$. We choose a common $z\ge0$ to make both states and both counts agree. Specifying $z$ modulo $2^t$ fixes the next $t$ decisions. If the first branch has $i$ odd inputs in those decisions, increasing $z$ by $2^t w$ increases its new state by $3^{a+i}w$.

For equal counts let the distance be $h>0$ and put the smaller state first. If $h$ is even, put both states in the even class to halve their distance. For odd $h$, choose the smaller state modulo eight by the following rule.

| $h\bmod 8$ | 1 | 3 | 5 | 7 |
|---|---:|---:|---:|---:|
| Smaller state | 4 | 2 | 5 | 5 |
| Larger state | 5 | 5 | 2 | 4 |

Each makes one odd step in three shortcuts, with output $\lfloor(3v+4)/8\rfloor$ at input $v$. The new distance is at most $h/2$. Thus $h<2^L$ requires at most $3L$ more steps. This uses the mod-eight construction of [Deterministic Pair-Synchronization Horizons, §2](https://rstation.ai/problems/collatz/papers/287), with a looser constant.

[Affine extensions and contraction](../../ConjectureLab/CollatzAffineFusion.lean)

Now let $b=a+g$ with $g>0$. The difference $\Delta=3^g x-y$ is independent of $z$. Put

$$
 e_g=\nu_2(3^g-1)=
 \begin{cases}1&g\text{ odd},\\2+\nu_2(g)&g\text{ even}.\end{cases}
$$

If $\Delta$ is nonzero modulo $2^{e_g+1}$, choose the second branch divisible by $2^{e_g+1}$. The first branch must take an odd step during these halvings. Stop at its first such step. If $\Delta$ vanishes modulo $2^{e_g+1}$, first put both inputs in the odd class. The new difference satisfies $2\Delta'=3\Delta+3^g-1$ and is nonzero modulo $2^{e_g}$. Apply the same halving argument with $e_g$ remaining steps.

Either way the count gap decreases by one in at most $e_g+1$ shortcuts. A bound $|\Delta|\le B$ with $B\ge2\cdot3^g$ survives. Indeed, immediately before the halving argument the absolute difference is at most $2B-3^{g-1}$, even if we used the extra shared odd step. After $i$ shared halvings and a single unmatched odd step the new difference is the preceding one divided by $2^{i+1}$ plus $3^{g-1}/2$. Summing costs gives

$$
 \sum_{g=1}^G(e_g+1)\le7G/2
$$

since the sum of the valuations of $1,\ldots,\lfloor G/2\rfloor$ is at most $\lfloor G/2\rfloor$. Thus a bound $B<2^L$ gives a total cost of at most $7G/2+3L$.

[Valuations](../../ConjectureLab/CollatzCountDelay.lean) · [Halvings](../../ConjectureLab/CollatzCountHalvings.lean) · [Closing the gap](../../ConjectureLab/CollatzCountDrop.lean)

For arbitrary $x,y<2^{r+1}$ there exists $0\le z<2^{10r+6}$ such that $2^r z+x$ and $2^r z+y$ have equal states and odd counts after $11r+6$ shortcuts. The first $r$ steps give $G\le r$ and $B=2\cdot3^r$ by the [binary digit identity](../../ConjectureLab/CollatzArrival.lean). Take $L=2r+2$. We may reduce the extension modulo $2^{10r+6}$ because after equalization any common higher digits leave both equalities intact.

For $c,D<2^r$, start at $c$ and add one point at a time. With $h_0=r$, $h_{j+1}=11h_j+6$, the next extension preserves all earlier equalities. There is a residue $u<2^{h_D}$, $u\bmod 2^r=c$, such that for every nonnegative $Y\equiv u\bmod 2^{h_D}$ the integers $Y,\ldots,Y+D$ meet with equal counts at time $h_D$. In particular they have the same quotient by $2^{h_D}$. The bound $5h_D+3=(5r+3)11^D$ is large. For related existence results by Said Duran and Valbuena, and stronger probabilistic estimates by Leen and Weaver, see [the references and bounds for growing families](https://rstation.ai/problems/collatz/papers/124).

[Pair with fixed low digits](../../ConjectureLab/CollatzFusionLifts.lean) · [Intervals](../../ConjectureLab/CollatzFusionRuns.lean)

## In one partner class

To include every $c<2^r$ with no restriction on $D$, use the construction with initial precision $r+D$. Write $H(r,D)$ for its final $h_D$. To get at least $2^b$ different starts per $c$ take

$$
 k\ge U(r,D,b)=5H(r,D)+2\cdot3^{H(r,D)}+6b .
$$

Apply the [family construction](families.md) with precision and odd budget both $H(r,D)$, using one further odd position. Since the whole run has the same high quotient and image at any depth at least $H(r,D)$, each chosen start supplies $D+1$ consecutive partners in the same interval $[2^k X,2^k(X+1))$. Here runs can overlap. In a full class the quotient $X$ can be arbitrarily large. Conversely every interval of $2^k$ consecutive integers contains a multiple of $2^k$. At finite rank $a$ no run has more than $2^{a+1}-1$ members.

For $n$ reaching 1 use the [window theorem](families.md#depth-size-and-the-leading-block) for the same families. The indices $s$ in statement 2 meet every sufficiently late integer window $[S,S+J(m)]$, simultaneously for all $c<2^r$. Only the threshold can depend on $n,r,D$ as well as $m$. In the reverse direction use the first point of any such run in the [single-witness test](routing.md).

[Full classes](../../ConjectureLab/CollatzFusionTable.lean) · [Wide runs and bounded gaps](../../ConjectureLab/CollatzWideRuns.lean)

## Keeping the first visit

A path from $y$ to $v$ in $s$ shortcuts with $d$ odd inputs has offset $w=2^s v-3^d y$. Call it tight if $w<2^s$. This property passes to every suffix. Cutting after $j$ shortcuts writes the original offset as a nonnegative term plus $2^j$ times the suffix offset. The [position formula](positions.md) gives $3^d\le3w+1$, including $d=0$. Hence $3^d\le3\cdot2^s$ and $v<3y+1$. Every state $z$ along the path satisfies $v<3z+1$ by the same argument.

Choose a positive target $x$ prime to three and $L\ge2$. End a tight path at $v=2^L x$. Until then every state exceeds $x$. Appending $L$ halvings gives first arrival at $x$ from above. Expanding each odd shortcut into two ordinary steps inserts a state even larger than its source, preserving the strict condition.

A second useful fact is that any $y'\ge y$ with $F^d(y')=F^d(y)$ keeps a tight path to $v$ at exactly the same time, even for even $v$. Its offset is no larger. A later $d$th odd input would contribute at least $2^s$ to that offset. Once the count $d$ is reached the restored image supplies all remaining halvings.

[First arrivals from a tight path](../../ConjectureLab/CollatzFirstFromAbove.lean)

### Disjoint runs with prescribed trailing digits

Let $R_0=2r+D+1$, $H=H(R_0,D)$ and fix

$$
 d\ge H+1+b,\qquad k\ge U(R_0,D,b),\qquad L\ge2 .
$$

Suppose every unit target has a tight path of time $s$ and depth $d$. For each such $x$ set $t=k+s+L$. There is a single interval $[2^k X,2^k(X+1))$ with the following properties.

* For each $c<2^r$ there are $2^b$ runs of length $D+1$ starting at numbers congruent to $c\bmod 2^r$. All selected runs are disjoint, including across different $c$.
* Every member $y$ first reaches $x$ from above at ordinary time $t+d$ with exactly $d$ odd departures. Moreover $0\le x-3^d y/2^t<2^{-L}$.

Indeed, take a tight path from $z$ to $2^L x$ and prepend $k$ halvings. This gives the class of $2^k z$ at depth $d$. The family construction supplies $X\ge z$, so every replacement is at least $2^k z$ and the preceding tightness argument applies. For disjointness prescribe the starting residue $(2^{r+D}+1)c$ modulo $2^{R_0}$. Adding $0\le i\le D$ stays below the modulus in this encoding and uniquely determines $c,i$. Equal points thus force equal starting numbers as well.

[Separate residues and first arrivals](../../ConjectureLab/CollatzArrivalRows.lean)

### Time bounds

The [uniform preimage estimate](routing.md) gives an absolute integer $K$ such that tight paths to all unit targets exist when $s\ge K+\lfloor419d/210\rfloor$ and $d>0$. Indeed the error bound is strictly below $2^s$ after increasing $K$ if necessary. Apply [transfer to every unit](frontier.md#what-one-finite-interval-certifies). Thus any ordinary time $N$ with

$$
 210N\ge629d+210(K+k+L)
$$

suffices under the displayed constraints on $d,k,L$. In particular the depth and the logarithm of the multiplicity may both grow linearly with time for fixed $r,D$ and $L$.

More precisely fix $k,L,r,D,b$ satisfying the width and accuracy conditions. For real $\rho>3$ the following are equivalent.

1. The unrestricted worst inverse time satisfies $2^{W_d}=O(\rho^d)$.
2. For each $d\ge H+1+b$ some common exact shortcut time $t_d$ with $2^{t_d}=O(\rho^d)$ gives the disjoint runs and error bound above for every unit target.

The forward implication uses the [equivalent uniform bound on the error](frontier.md#proof-of-the-common-rate), say $C\rho^d$ with $C\ge1$. It suffices to take any $s$ with $2^s>C\rho^d$, and the least such power is at most $2C\rho^d$. The reverse implication follows from $W_d\le t_d$ at those depths. This proves equality of critical rates, including equivalence at the critical base itself. The existence of a constant at that base is open.

For comparison, [Counting consecutive Collatz blocks with a prescribed first arrival](https://rstation.ai/problems/collatz/papers/307) studies the number of blocks under fixed odd budgets. The rate here is for a common time as the odd count tends to infinity.

[Exact rate and uniform times](../../ConjectureLab/CollatzArrivalRate.lean)

## All integer labels on the component of one

If a visit to 1 takes $t$ shortcuts with $d$ odd inputs, its class has label $t-2d$. The visit need not be the first. Indeed $F^d(y)=2^t$, and each further application multiplies this image by four. Two such starts are partners exactly when their labels agree. In the opening example the pairs $(18,7)$ and $(20,8)$ both have label four, the same as $(4,0)$ for 16.

Every integer label $\ell$ occurs. Write $\ell=i-2a$ with nonnegative $i,a$. At depth $d$ the only possible first ordinary arrival time in that class is $3d+\ell$. The disjoint runs above exist at **every** such time once $d\ge A(a)+210(k+L)$, with $k,L$ as above. The inequality follows by substituting $N=3d+\ell$ in the time bound, and the width condition already implies $H+1+b\le k$. This is a statement about different starts in the class as $d$ varies.

[Class labels and first times](../../ConjectureLab/CollatzArrivalClasses.lean)

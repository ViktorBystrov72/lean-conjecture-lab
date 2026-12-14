# The growth rate of the preimage error

13 December 2026 · [Lean examples and axiom audit](Audit.lean)

Write $T(x)=x/2$ at even inputs and $T(x)=(3x+1)/2$ at odd inputs. A path of time $t$ and odd count $d$ from $y$ to $x$ means $T^t(y)=x$ with exactly $d$ odd inputs among the first $t$ steps. Call an integer prime to three a unit.

For $n>0$ and $d\ge0$, put

$$
 F(n)=3n+2^{\nu_2(n)},\qquad
 M_d(n)=\max\{y>0:F^d(y)=F^d(n)\},\qquad
 E_d(n)=F^d(n)-3^d M_d(n).
$$

The [inverse construction](routing.md) bounds $E_d(n)$ uniformly in $n$. How much could one improve the exponential base by restricting the starts to powers of two?

**The same base is necessary even on the doublings of any single positive integer.** It is also the exponential base of the binary cost of reaching every unit target. More precisely, define

- $W_d$ as the least $t$ such that every positive unit $x$ has a path to it of time $t$ and odd count $d$ from some positive $y$. This $y$ may be divisible by three.
- $P_d=2\cdot3^{d-1}$ for $d>0$ and $H_d(n,b)=\max_{0\le i<P_d}E_d(2^{b+i}n)$ for integers $b\ge0$.
- $R$ as the infimum of the real $\rho>3$ for which some $C>0$ satisfies $E_d(n)\le C\rho^d$ at all depths and all positive starts.

Then

$$
 2^{110/67}\le R\le 2^{419/210},\qquad
 \lim_{d\to\infty}(2^{W_d})^{1/d}
 =\lim_{d\to\infty}H_d(n,b)^{1/d}=R .
 \tag{1}
$$

The estimates are uniform in $n,b$. The [Lean statement](../../ConjectureLab/CollatzCommonRate.lean) uses powers. For every $0<r<R<q$, both quantities before taking the $d$th root lie between $r^d$ and $q^d$ for all sufficiently large $d$, with a common threshold for every $n>0,b\ge0$.

In particular $F^d(n)/3^d-M_d(n)$ has no constant upper bound over all powers of two and all depths. **The maximizing exponent of two can depend on the depth.** This leaves open the behavior of that difference at one fixed input, and (1) does not decide the Collatz conjecture.

## The two finite estimates

For $d>0$ we have

$$
 2R^d\le 2^{W_{d+1}}\le 2H_{d+1}(n,b).
 \tag{2}
$$

In the other direction, at all $d\ge0$,

$$
 2E_d(n)\le\sum_{i=1}^d 3^{d-i} 2^{W_i}.
 \tag{3}
$$

For example, $W_1=2$ and $W_2=6$. The error $E_1(2^k)$ is 1 at even $k$ and 2 at odd $k$. At depth 5 a full period can still lower an early error,

$$
 E_5(902)=1486,\qquad E_5(2^{162}\cdot902)\le1243 .
$$

[Time bounds](../../ConjectureLab/CollatzWorstClock.lean) · [Recurrence](../../ConjectureLab/CollatzDefectRecurrence.lean) · [Exact examples](../../ConjectureLab/CollatzDefectPrecision.lean)

### Relation to inverse costs

[*Worst-root inverse cost and smaller visitors to Collatz triples*, §2](https://rstation.ai/problems/collatz/papers/229) studies the largest minimal inverse time over ternary units, requiring the final inverse state to be a unit as well. Denote this time by $S_d$. In the integer formulation we have $W_d\le S_d\le W_{d+1}-1$. Indeed, remove the first odd input and everything before it from a path with $d+1$ odd inputs. The remaining start is a unit and at least one step is saved. Pad with initial halvings as necessary. Reading a path backwards, any unused doublings at its end can be discarded when minimizing time.

The finite tests below show why ordinary positive unit representatives suffice for the ternary residue conditions. In particular (1) identifies the rate for the errors with $2^{\lim S_d/d}$. The cited paper gives a stronger numerical inverse speed using stationary laws. Here the link to the errors and both bounds in (1) are proved in Lean independently of that result.

## Transferring an error

Every path as above satisfies $F^d(y)=2^t x$. If the odd count at time $t$ is $a<d$, then

$$
 F^d(y)=2^t F^{d-a}(T^t y)\ge 3^d y+2^t
$$

because a positive input gains at least one beyond multiplication by three at each application of $F$. Thus $F^d(y)-3^d y<2^t$ forces the $d$th odd input to occur within the first $t$ steps when $d>0$.

Suppose $E_d(n)<2^t$ and $2^t\mid F^d(m)$ with $F^d(n)\equiv F^d(m)\pmod {3^d}$. Follow $M_d(n)$ until the prescribed odd count is attained, say at time $r\le t$. The endpoint is $F^d(n)/2^r$. Replace it by $F^d(m)/2^r$. The two endpoints agree modulo $3^d$. In a path of time $r$ the low $r$ binary digits of the start determine the low $d$ ternary digits of the endpoint. The remaining high parts are identical integers. Replacing those high parts together realizes the new endpoint with the same affine error, proving

$$
 E_d(m)\le E_d(n).
 \tag{4}
$$

If $2^t\mid F^d(n)$ too, the path from $M_d(n)$ can continue with halvings up to time $t$. If $2^t$ is the **exact** power of two dividing $F^d(n)$, the path with $d$ odd inputs to the odd quotient exists even without the small-error hypothesis. Any time with that count is at most $t$ by divisibility. Hence (4) also holds without a size condition whenever the new image has at least as many trailing zeroes as the old one and the residues agree.

[Time cut and transfer](../../ConjectureLab/CollatzDefectCut.lean) · [Comparison at high divisibility](../../ConjectureLab/CollatzDefectResidues.lean) · [Exact valuation](../../ConjectureLab/CollatzDefectPrecision.lean)

### Periodicity in the number of doublings

For $d>0$, $F^d(n)$ is a unit and $F^d(2^k n)=2^k F^d(n)$. Powers of two run through the units modulo $3^d$ in exact period $P_d$. Since $E_d(n)\equiv F^d(n)\pmod{3^d}$, equal errors on the doublings of $n$ already require a multiple of that period. By (4) in its exact valuation form, $E_d(2^{k+P_d}n)\le E_d(2^k n)$ at every $k\ge0$.

For $k\ge\lfloor5d/2\rfloor+5$ the [earlier bound](partners.md#uniform-error-at-every-target-in-the-image) ensures the error is strictly below the power of two dividing the image. Now apply (4) in both directions at this common precision. The sequence repeats with least period $P_d$, and any two such tails are cyclic shifts of each other. The example at 902 shows why the initial condition matters. There $F^5(902)=2^9\cdot431$ and none of the integers from 903 to 908 gives the same endpoint at time 9 with five odd inputs. Larger candidates exceed the affine upper bound. The image $F^5(391)=2^{11}\cdot47$ has error at most 1243 and agrees with $2^{162}F^5(902)$ modulo $3^5$, so (4) applies.

[Unit periods](../../ConjectureLab/CollatzUnitPeriods.lean) · [Least period and shifts](../../ConjectureLab/CollatzDefectPeriod.lean)

## How often can an error be small?

For arbitrary $t,b\ge0$ and $d>0$,

$$
 \#\{0\le i<P_d:E_d(2^{b+i}n)<2^t\}\le {t\choose d}.
 \tag{5}
$$

Take any small error. Move to the same phase of the period at a large enough exponent that the image is divisible by $2^t$. By (4) the error is still small. The low $t$ bits of the largest preimage now give a block with $d$ odd inputs. Its image under $F^d$ has the same residue modulo $3^d$ as the original image. Distinct positions in the interval have distinct residues, so the blocks are distinct. The two extensions of a binary block give opposite parities at the next input. Pascal's recurrence counts the blocks and proves (5), including intervals starting at zero.

Take $d=25j,t=41j$ with $j>0$. The binomial theorem gives

$$
 {41j\choose25j}25^{25j}16^{16j}\le41^{41j},
 \qquad 25\cdot41^{41}<24\cdot3^{25}\cdot25^{25}16^{16}.
$$

The fraction in (5) is therefore at most $(3/2)(24/25)^j$. For every $j\ge10$ the interval contains an error at least $2^{41j}\ge 2^j3^{25j}$.

More generally, for integers $0<b'<a$,

$$
 a^a < (3b')^{b'}(a-b')^{a-b'}
 \quad\Longrightarrow\quad 2^a\le R^{b'} .
$$

Indeed, use the corresponding weights $b',a-b'$ at depths $b'j$ and times $aj$. The proportion in (5) tends to zero. If $R^{b'}<2^a$, choose $\rho>R$ with $\rho^{b'}<2^a$. The uniform error bound at that base would make the proportion one at all sufficiently large $j$. The pair $a=110,b'=67$ gives the lower bound in (1). Its upper bound follows from [the uniform inverse estimate](routing.md#the-offset-and-the-largest-preimage).

[Injection](../../ConjectureLab/CollatzDefectCount.lean) · [Binomial count](../../ConjectureLab/CollatzParityClasses.lean) · [Explicit obstruction](../../ConjectureLab/CollatzDefectBarrier.lean) · [Lower bounds](../../ConjectureLab/CollatzCriticalFloor.lean)

## What one finite interval certifies

Fix any $n>0$ and $b\ge0$. For every real $q>3$ the following three assertions are equivalent.

1. $R<q$.
2. Some integers $d>0,t\ge0$ satisfy $2^t<q^d$ and $H_{d+1}(n,b)<2^t$.
3. Some integers $d>0,t\ge0$ satisfy $2^t<q^d$ and $S_d\le t$.

The path and error conditions in 2 and 3 are finite tests for given integers $d,t$. To check the full witness one also needs to decide $2^t<q^d$, for example by exact comparison for rational or algebraic $q$. There is no bound here on the depth needed to find a witness. To test $W_d\le t$ for $d>0$ it suffices to use unit targets $x<3^d$ and search starts $y<2^t$. To test $S_d\le t$, use unit targets $x<3^{d+1}$ and unit starts $y<3\cdot2^t$. In the second test the extra ternary digit keeps the start unchanged modulo three when lifting to a larger target.

For the first implication take $\rho$ strictly between $R$ and $q$. There is a constant $C$ for $\rho$ by the definition of the infimum and monotonicity. Choose $d$ large, then an integer $t$ with $C\rho^{d+1}<2^t<q^d$.

For the next implication suppose $H_m(n,b)<2^t$ for some $m>0$. Every unit residue modulo $3^m$ occurs among the images in that interval. Thus (4) applies to every restored image divisible by $2^t$. For a given unit target $x$, choose a doubling of $n$ with image $2^t v$ where $v\equiv x\pmod{3^m}$. The time cut and the change of high digits give a path of time $t$ to $x$ with $m$ odd inputs and error below $2^t$. This proves $W_m\le t$. With $m=d+1$ the removal of the first odd input gives $S_d\le t-1$.

Conversely take a unit cover in 3 and choose $3<\rho<q$ with $2^t\le\rho^d$. Repeat the cover. For every depth $m$ there is a common time $k$ with $2^k\le A\rho^m$ and a path to every unit with error at most $B\rho^m$. For $m<d$ use time $4d$ and $A=3^{4d}$. The shortcut envelope bounds the error by $A$. To extend from $m$ to $m+d$, first go backwards by the unit cover and then use the depth $m$ path. The combined error is at most

$$
 2^k3^t+3^dB\rho^m\le B\rho^{m+d}
$$

provided $B\ge A$ and $B(\rho^d-3^d)\ge A3^t$. If $2^k\mid F^m(n)$, applying this construction to the quotient gives the desired error bound. Otherwise the final increment of $F$ above multiplication by three is at most $2^k/2$. Since $M_m(n)\ge M_{m-1}(n)$, a constant $C\ge B$ with $C(\rho-3)\ge A\rho$ suffices by induction. Hence $R\le\rho<q$.

[From one interval to all units](../../ConjectureLab/CollatzDefectCover.lean) · [Repeating a cover](../../ConjectureLab/CollatzCoverRate.lean) · [Equivalent tests](../../ConjectureLab/CollatzRateCriterion.lean) · [Critical base](../../ConjectureLab/CollatzCriticalRate.lean)

## Proof of the common rate

Since $R>3$, assertion 3 fails for $q=R$. Thus $R^d\le2^{S_d}\le2^{W_{d+1}-1}$ for $d>0$. Also $H_m(n,b)<2^{W_m-1}$ would imply $W_m\le W_m-1$ for $m>0$. This proves (2).

For (3), take time $t=W_{d+1}$. Some $y$ with $F^{d+1}(y)=F^{d+1}(n)$ has final increment at most $2^{t-1}$. If the image is divisible by $2^t$, take a start from the inverse cover. Its last odd step occurs at an index below $t$. Otherwise use $n$ itself, since the power of two added by the last application of $F$ divides its output. As $M_{d+1}(n)=M_{d+1}(y)\ge M_d(y)$ we get

$$
 2E_{d+1}(n)\le 6E_d(y)+2^{W_{d+1}}.
$$

Iterate this inequality from $E_0=0$. The start can change at each step.

For $q>R$, choose $R<\rho<q$. The uniform error bound $C\rho^d$ and (2) give the two eventual upper bounds $q^d$. For $0<r<R$, (2) gives both lower bounds $r^d$ eventually. This proves (1).

At the endpoint, (2) and (3) show that $E_d(n)\le CR^d$ uniformly in $n,d$ for some constant $C$ **if and only if** $2^{W_d}\le C'R^d$ for some constant $C'$ at every depth. Under this latter assumption, the right side of (3) divided by $R^d$ is at most $C'\sum_{j=0}^{d-1}(3/R)^j$, which is bounded since $3/R<1$. We have not established either endpoint bound.

[Endpoint equivalence and finite unit test](../../ConjectureLab/CollatzRateEndpoint.lean) · [Reproduction commands](choices.md#reproduction)

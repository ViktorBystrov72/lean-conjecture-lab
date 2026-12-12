# Optional deletions, leading digits and boundedness

12 December 2026 · [Lean examples and axiom audit](Audit.lean)

**The main question remains open.** For one extension of the Collatz graph we obtain an all-or-finite-families alternative for bounded reachability. We also obtain a power saving for the number of starts admitting any path that never drops below its start. For the ordinary Collatz map a separate result gives a polynomial bound in the bit length on the number of starts missing a prescribed leading binary block.

## Three versions of the dynamics

Use $T(x)=x/2$ on even inputs and $T(x)=(3x+1)/2$ on odd inputs. Include zero as a fixed point. We will distinguish the following rules.

| Rule | Moves available at $x$ | Lean |
| --- | --- | --- |
| Shortcut | $T(x)$ | [orbit](../../ConjectureLab/Collatz.lean) |
| Optional binary deletion | $T(x)$ or $D(x)=\lfloor x/2\rfloor$ | [Walk](../../ConjectureLab/CollatzChoices.lean) |
| Both deletions | The preceding choices and $E(x)=\lfloor x/3\rfloor$ | [Route](../../ConjectureLab/CollatzChoiceRoutes.lean) |

Call the second graph $R$. Under $x\mapsto x+1$ it is precisely the graph $G\langle\varnothing,2\mathbb N\rangle$ in [Oleg Vasilyev, *Up or down at every integer*, §2 and Question 7.5](https://arxiv.org/abs/2611.20344v2). Binary deletion becomes $z\mapsto\lceil z/2\rceil$ and the extra choice at even $z$ is $3z/2$. The question there is whether this graph has a ray. A ray is an infinite path with distinct vertices. In a finitely branching graph an unbounded reachable set gives a ray by taking the tree of shortest paths and applying König's lemma.

Write $V(x)$ for the set reachable from $x$ in $R$, including $x$ itself. Call $x$ bounded when $V(x)$ is bounded. If all starts are bounded, every ordinary Collatz orbit eventually repeats. A proof excluding other cycles would still be needed.

## A dichotomy for the whole graph

The following two alternatives exhaust the possibilities.

1. Every start is bounded.
2. There is a finite nonempty set $S$ of odd integers congruent to $1,3,7$ modulo $8$. The positive bounded starts are exactly
   $$2^a\left(4^b r+\frac{4^b-1}{3}\right),\qquad r\in S,\quad a,b\ge0.$$
   Every other positive start reaches **every nonnegative integer** in $R$.

In the second case each representation is unique. On the shell $2^k\le n<2^{k+1}$ the exact number of bounded starts is

$$
\sum_{\substack{r\in S\\\lfloor\log_2 r\rfloor\le k}}
\left(1+\left\lfloor\frac{k-\lfloor\log_2 r\rfloor}{2}\right\rfloor\right).
$$

In particular, a single unbounded reachable set would leave only $\Theta((\log N)^2)$ bounded positive starts below $N$. The lower bound follows already from $r=1$. A sufficient and necessary condition for the first alternative is the existence of arbitrarily large bounded odd $r$ in the three indicated residue classes. We call these odd numbers **cores**.

For any fixed target $m$, in **either** alternative, at most $C_m(1+\lfloor k/2\rfloor)$ starts on the shell fail to reach $m$ in $R$.

[Core paths](../../ConjectureLab/CollatzCorePaths.lean) · [Families and equivalence](../../ConjectureLab/CollatzCoreFamilies.lean) · [Exact shell counts](../../ConjectureLab/CollatzCoreCounts.lean)

### Proof

**Leading digits.** For any fixed $m>0$ there are $N,K$ such that every $y\ge N$ has
$\lfloor y/(2^i3^j)\rfloor=m$ for some $i\ge0$ and $0\le j\le K$. Pigeonhole the first $m+1$ powers of three, normalized by powers of two into $[1,2)$, in $m$ equal bins. They are distinct. Clearing denominators gives products of powers of two and three $B<A$ with $mA<(m+1)B$. Since $A\ge B+1$, the binomial lower bound gives $A^B\ge2B^B$. For $y\ge mB^B$ choose $s$ with $2^s mB^B\le y<2^{s+1}mB^B$. The scales $2^s A^u B^{B-u}$, $0\le u\le B$, cover the entire required interval, with adjacent ratios less than $(m+1)/m$. Only $s$ needs to vary without bound. [Integer proof](../../ConjectureLab/CollatzSmoothPrefixes.lean)

**Unbounded implies universal.** A path using a rise can replace its last rise $2z+1\mapsto3z+2$ by the deletion $2z+1\mapsto z$. Any subsequent binary deletions commute with division by three, so this reaches the original endpoint divided by three, rounded down. Every endpoint above the start must have used a rise. To obtain $m>0$, first prescribe the leading block $m2^s$ above the start. All ternary truncations needed to produce this block are then legal. Halve $s$ more times. Zero follows from 1. [Truncation lemma](../../ConjectureLab/CollatzHeads.lean)

**Large cores reach each fixed target.** From every core one can make exactly one rise, interspersed with deletions, and reach a core again within six moves. With $U$ denoting an odd rise, the seven paths below suffice, read from left to right.

$$
U,\quad UD,\quad DUD,\quad UDDD,\quad DUDDD,\quad D^4U,\quad D^5U .
$$

The precondition for a rise and the final residue modulo eight depend only on the input modulo $512$. Lean checks all residues, then proves the lift to arbitrary integers. After $K$ such paths the endpoint $y$ is at least $\lfloor x/2^{6K}\rfloor$. For each $j\le K$, replacing the last $j$ rises by deletions reaches $\lfloor y/3^j\rfloor$. Thus every core $x\ge N2^{6K}$ reaches $m$. In particular, if some $m$ has unbounded reachability, so do all sufficiently large cores.

**Removing lifts.** A start is bounded exactly when all its immediate successors are bounded. Hence $2x$ has the same status as $x$. For odd $x$, the two branches from $4x+1$ go to $2x$ and $6x+2$. The first reaches $x$ by forced halving and the second reaches $T(x)$ by two forced halvings. This proves the same equivalence for $4x+1$ and $x$. Removing factors of two and undoing the latter lift while the odd part is $5\bmod8$ gives the unique core. In binary the two operations in the forward direction append $01$ a total of $b$ times and then append $a$ zeros. The length increases by $2b+a$, giving the shell formula. Every family member can also reach its core, so missing one fixed target restricts the start to finitely many cores.

## A simultaneous descent bound

Even with **both** deletions available at every step, let $F(N)$ count the positive starts below $N$ admitting at least one infinite path staying at or above its initial value. Then

$$
F(N)^{317}\le 672^{317}N^{316}.
$$

Outside this one exceptional set **every** path descends, with arbitrary adaptive choices. The finite-time part gives a bound at the first crossing described below. The exponent is a strict power saving. The numerical constant makes this particular estimate weak for moderate $N$.

This is compatible with both alternatives above. A path can drop below its start, reach a small vertex with unbounded reachability and later climb arbitrarily high. Even a bounded start can belong to the exceptional set. For example a path from 47 reaches 377 and takes $377\to188\to94\to47$ to complete a loop. The ordinary shortcut from 377 goes to 566 and $T^{54}(47)=46$. This illustrates the additional cycles in $R$, also discussed by Vasilyev.

### Counting affine maps

Label binary steps by $e,d,u$ for even halving, odd deletion and odd rise. A word of length $t$ with $h$ rises has the equation

$$2^t y=3^h x+c,$$

where $c$ is a signed integer. A fixed triple $(t,h,c)$ allows at most one starting residue modulo $2^t$. A legal word also satisfies $y<3^h q$ whenever $x<2^t q$.

Count the lexicographically least word for each triple, with $e<d<u$. For instance, $ud$ can be replaced by $du$, and $uee$ by $deu$. The replacement preserves the triple in any surrounding word. The proof only uses the equation for the representative, so there is no need to preserve intermediate heights. A machine with 31 states either remembers a suffix or rejects with an explicit smaller replacement. Every least word is accepted. The converse is unnecessary.

The state weights $w$ are integers at least 1000, with initial weight 2000. Write $w_e,w_d,w_u$ for the successor weights, assigning zero to rejection. Lean checks every suffix, replacement and inequality

$$100(w_e+w_d+2w_u)\le309w.$$

Induction bounds the sum of $2^h$ over accepted words by $2(309/100)^t$. Consequently at most $2(309/100)^t/2^a$ starting residues can admit a word with more than $a$ rises. For example after $100j$ binary steps, among $0\le x<2^{100j}$ at most a fraction $2(7/8)^j$ admit even one endpoint at least $3^{63j}$.

[Affine words](../../ConjectureLab/CollatzChoices.lean) · [Machine and integer weights](../../ConjectureLab/CollatzChoiceMachine.lean) · [Residue estimate](../../ConjectureLab/CollatzChoiceCount.lean)

### Allowing ternary deletions

A ternary deletion can commute left past a binary deletion. Immediately after a rise it changes that rise into a binary deletion. Every finite route with $t$ binary moves therefore ends at the endpoint of some length-$t$ walk from $\lfloor n/3^j\rfloor$ in $R$. Here $j$ counts uncancelled ternary deletions. A route with this initial deletion is also legal.

For $0<n<2^k$ consider a route that stays above or at $3^a$ through $k$ binary moves. Stop at the first prefix with $2^t3^j>n$ in the preceding normalization. The scale increases by a factor of at most three at each move, so $2^t3^j\le3n$. The normalized start is below $2^t$ and the endpoint is at least $3^a$, forcing more than $a$ rises. At each $t$, appending the lost ternary digits increases the residue count by a factor of at most $6\cdot2^{k-t}$. The resulting geometric sum bounds the total by $36(309/100)^k/2^a$.

On the shell $[2^m,2^{m+1})$ choose $a=\lfloor200m/317\rfloor$. The integer inequalities $3^{200}\le2^{317}$ and $309^{317}\le100^{317}2^{516}$ give a bound of $224\cdot2^{316m/317}$ for the shell. Summing by dyadic induction yields the stated bound for $F(N)$. An infinite route staying positive has infinitely many binary moves, since repeated ternary deletion alone reaches zero.

[Normalization](../../ConjectureLab/CollatzChoiceRoutes.lean) · [First crossing](../../ConjectureLab/CollatzChoiceBarrier.lean) · [Descent and the additional cycle](../../ConjectureLab/CollatzChoiceDescent.lean)

## Ordinary orbits and leading digits

Say that an orbit has head $m$ when $\lfloor T^t(n)/2^i\rfloor=m$ for some $t,i\ge0$. All deletions occur **after** the true trajectory. Lean proves two facts for the shortcut map.

- A positive ordinary orbit escapes to infinity if and only if it has every head.
- For each fixed $m$, at most $(k+1)^{K_m}$ starts in $[2^k,2^{k+1})$ miss this head. The integer $K_m$ is independent of $k$.

The qualitative leading-digit result for escaping orbits is also in [fourier_wren, Proposition 14](https://rstation.ai/problems/collatz/papers/64/v3), which uses irrational rotations in bases two and three. For related restrictions on phases at consecutive odd steps see [rStation paper 205](https://rstation.ai/problems/collatz/papers/205). Here an integer argument in base two also gives the finite-shell estimate.

For the first fact use the same truncation argument. If a suffix of $s$ shortcut steps from $z$ has $j$ odd inputs, then $\lfloor T^s(z)/3^j\rfloor=\lfloor z/2^s\rfloor$. This identity replaces the final $j$ rises by binary truncation of an earlier true state. Conversely a repeated state bounds all heads.

For the second fact, let $h$ count odd inputs in the first $k$ steps. If $n\ge2^k$, the same identity gives $T^k(n)\ge3^h$. When $h$ exceeds a constant depending only on $m$, this supplies both the height $N$ and the $K$ cancellable rises from the leading-digit proof. At most $(k+1)^a$ starts in a shell can have $h\le a$. To see this, extending the binary input by one high bit gives one extension of each parity at the next step. The resulting Pascal recursion gives the stated polynomial bound by induction.

Both conclusions also hold for the ordinary map. Expanding each shortcut step retains every shortcut state, so the ordinary orbit has at least the same heads. The missing-head count can only decrease. The inserted values are twice the next state, hence a shortcut orbit is bounded if and only if its expansion is bounded. Each unbounded positive orbit escapes, since a repeated state would make it bounded. The head sets need not agree for a bounded orbit. For example, 4 is a head for the ordinary orbit from 1 but not for the shortcut orbit.

Changing the order of the quantifiers would change the problem. These estimates allow a single orbit to contain every head. They do not settle escape or exclude additional positive cycles.

[True heads](../../ConjectureLab/CollatzHeads.lean) · [Polynomial bound](../../ConjectureLab/CollatzHeadCounts.lean)

## Reproduction

From the repository root, with the pinned toolchain and dependencies, run

~~~sh
lake build
lake env lean --trust=0 -DwarningAsError=true results/collatz-3x-plus-1/Audit.lean
lake env leanchecker --fresh ConjectureLab
~~~

The machine checks use kernel reduction. The proofs do not assume the result of an external range verification.

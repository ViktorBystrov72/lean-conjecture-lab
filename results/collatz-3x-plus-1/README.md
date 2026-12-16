# The classical Collatz conjecture

[Research guide, 16 December 2026](research-guide.md) · First visits, restrictions on counterexamples, proof status and reproducible examples.

**Open as of 27 November 2026.** The Collatz conjecture asserts that iterating the ordinary Collatz map from any positive integer eventually reaches 1. [Terence Tao, Conjecture 1.1](https://doi.org/10.1017/fmp.2022.8) · [Open status, Elsenhans, §1](https://link.springer.com/article/10.1007/s40993-026-00811-5)

## The exact question

For a positive integer $n$, put $C(n)=n/2$ if $n$ is even and $C(n)=3n+1$ if $n$ is odd. Write $C^0(n)=n$ and $C^{k+1}(n)=C(C^k(n))$. The claim is

$$
\forall n\in\mathbb Z_{>0}\quad \exists k\in\mathbb Z_{\ge 0}\quad C^k(n)=1.
$$

After the first visit to 1 the orbit repeats $1,4,2,1$. A counterexample would either enter a different cycle or tend to infinity. In fact, an orbit that never repeats can visit each member of any finite interval at most once, so it eventually stays above every fixed bound. [Tao, Conjecture 1.1](https://arxiv.org/html/1909.03562v7#S1.Thmtheorem1)

Some sources use $T(n)=n/2$ on even inputs and $T(n)=(3n+1)/2$ on odd inputs. An odd positive input produces an even $3n+1\ge4$. One shortcut step then traverses exactly two ordinary steps, and the omitted intermediate value cannot be 1. Expanding each shortcut step, or deleting each such intermediate value, preserves the visit to 1 in both directions. Even a convention requiring $k\ge1$ gives the same question at the starting value 1, since $T^2(1)=C^3(1)=1$. The number of steps does depend on the convention. [Erdős Problem 1135](https://www.erdosproblems.com/1135) · [Local Lean equivalence](../../ConjectureLab/Collatz.lean#L59-L65)

## Structural results

The [12 December 2026 report on competing paths](meetings.md) gives a necessary and sufficient condition for a smaller start to visit the end of an initial odd run, with the original start allowed to vary over a divisibility class. It proves sharp times on Mersenne families, a sparsity result for fast meetings and a separate criterion for escaping orbits. [Kernel examples and axiom audit](Audit.lean)

The [report on Bernstein’s series](bernstein.md) determines exactly which real limits an aperiodic word can attain at a prescribed binary precision. It gives two counterexamples to intermediate assertions in a preprint and proves that a single rational value agrees with both limits exactly for eventually periodic words, assuming real convergence.

The [balance equations and Green function](balance.md) give exact tests for repetition and for the visit to 1. They also show why a periodic function of any modulus cannot give a nonzero one-sided test for this inverse operator.

The [optional deletions report](choices.md) proves a dichotomy for bounded reachable sets and a simultaneous descent bound in a larger graph. It also characterizes escape of an ordinary orbit using its leading binary digits and bounds how many starts can miss one fixed block.

The [path cost report](costs.md) bounds the sum of reciprocals over distinct vertices of disjoint paths and cycles. For paths with both deletion moves the minimum cost either grows without bound at each fixed start or tends to zero as the start increases, uniformly over all finite horizons.

The [boundary circuit report](cuts.md) minimizes the net rise rate at each feasible positive floor. With both optional deletions, a closed walk above 2 with positive binary length either has rate $17/27$ or has rate above $63/100$ and stays at least 512. Exactly 81 vertices occur in the first case, and each reaches 1 under the ordinary map.

The [return criterion](markers.md) detects escape on a single orbit. If the orbit escapes, each sufficiently large record requires a true segment followed by binary deletions that close a simple lap. The minimum and two lengths determine the entire lap. A polynomial bound on their ranges gives a finite search at each pair. Lean classifies all record returns through binary length 46.

The [prefix separation test](separation.md) checks just the starting point against the rest of a record lap. At arbitrarily large records all returns pass this test. Each separated lap minimizes the net rise rate of closed walks of positive binary length on its set of binary and ternary descendants.

Every 38 consecutive shortcut states at least 8192 include [one of nine ternary prefixes](tally.md). A cycle missing 1 with period $t$ and $d$ odd inputs must have exactly $27d-17t$ such visits per period. The proof also gives arbitrarily high true segments with 37 consecutive misses and a first-return test equivalent to the ordinary conjecture.

For consecutive visits along shortcut segments staying at least 8192, there are [exactly 18 ordered pairs of words](transitions.md). Each determines the time, between 20 and 38 steps. Every pair occurs in every starting progression on arbitrarily high segments, even if we prescribe a later target prime to three.

[Lists of consecutive visits](itinerary.md) of length $n\ge1$ have exactly $9n$ possibilities at arbitrarily large heights. Each occurs in every sufficiently high window of start positions of a suitable length depending on $n$, and each occurs on a trajectory that later reaches 1.

[The rotation of the nine intervals](rotation.md) gives a binary coding of consecutive visits. On any escaping orbit, the elapsed shortcut time of every sufficiently late run of $n$ transitions differs from $n\log3/(27\log2-17\log3)$ by less than $10.5$, simultaneously for all $n$. For each fixed length, the binary words have positive frequencies and polynomial waiting bounds sufficiently far along the orbit.

[Timed visits on record circuits](record-schedules.md) follow an exact rational clock after adjustment for the two endpoint labels. At each sharp record with $p>27$, at most 2304 timetables of ternary visits occur up to cyclic shift. The decoder uses rational comparisons. It applies to the closed tracks forced by a hypothetical escape.

[A forest of proper ternary prefixes](prefix-forest.md) classifies consecutive copies at a fixed displacement $p$ in shortcut time by two parity forms. Each exit admits fewer than $3p$ starting points. Escape is equivalent to the occurrence, on every tail, of copies with displacement divisible by any prescribed positive integer. On escape a single record supplies pairs of consecutive copies for every multiple up to a prescribed finite length. The unique short tree has ten points.

The [left endpoint rule](paired-cuts.md) gives a second cycle and a second prefix count. Every 84 shortcut steps with all outputs at least 1225 include an input with one of eleven ternary prefixes. Exactly three of these prefixes admit a first return to the list after 84 steps under that height condition. Between consecutive visits to the earlier nine words with all states at least 8192, the new count equals the rotation bit.

The [inverse slope series](inverse-mass.md) sums $3^d/2^{C_d(y)}$ over all odd counts $d\ge0$ at a fixed positive target prime to three. It converges even on cycles. The cycle bound is an equality exactly when every odd point on the cycle is primitive. On escape the sum divided by $y+1$ tends to the sum of the balance weights along both directions of the primitive classes. Decay over all targets plus one finite cycle test at a valid cutoff is equivalent to Collatz.

For $d\ge1$, the [slope moments](slope-moments.md) sum powers of $A_d(y)=3^d/2^{C_d(y)}$ over $0\le y<3^d$ prime to three and divide by $3^d$. The second moment decreases strictly from $15/16$ to a positive limit. Its exact decrease counts overlaps of even and odd extensions with geometric time weights. The moments of orders one and three tend to zero and infinity respectively.

The [mixed moments](mixed-slopes.md) of two largest inverse slopes at the same target decay exponentially in the difference of their positive depths. For each fixed difference they tend to a positive limit as the depths increase. They give the linear growth coefficient for the mean square through depth $n$, uniformly on intervals of $m\ge3^n$ consecutive nonnegative integers. For the full mean square they give a logarithmic lower bound on every sufficiently long interval.

The [harmonic sums](harmonic.md) add $3^d/(2^{C_d(y)}y)$ over odd $1\le y<3^d$ prime to three. Their limit counts one balance weight per primitive class. It vanishes exactly when every positive orbit repeats. The largest summand decreases strictly with positive depth to the maximum balance weight. This test permits additional cycles.

The [period test](cycle-rows.md) uses $B_d$ at finite depths. Each positive cycle of least shortcut period $p$ and log gap $g$ forces $p\le 4e^{1+g}dB_d$ on an interval containing a power of two. For disjoint cycles the corresponding weighted periods add at any common depth in their intervals. If $2^{6468+15j}B_{2^j}^{16}<1$ held for all $j\ge14$, the previous finite descent proof would settle the remaining cycles. The infinite family of inequalities is unproved.

The [curve period specialization](curve-periods.md) takes the external irrationality exponent theorem as a parameter. Under the exponent-two hypothesis the $203H^{19/39}$ estimate holds for all sufficiently large lengths and return searches have a nearly quadratic cap on the minimum. If in addition $B_d=O(d^{-\beta})$ for some $\beta>1/2$ along powers of two, there exists a finite cutoff for the remaining cycle check. Its value is unknown, and the decay estimate remains open.

The [previous record](record-steps.md) identifies exactly which $n$ first require each return test. One finite list covers all possible escapes from $1\le x\le n$. An escaping orbit would reach a successful minimum $m$ on that orbit with $3n+1\le2(m+1)$. Both the length and the cap on $m$ have explicit bounds in terms of $n$.

Assume the rational case of the subspace theorem. For fixed $\varepsilon>0$ and a bounded number of [powers of bounded-length parity words](sparse-blocks.md), the length is at most $(1+\varepsilon)\log_2 x$ for all sufficiently large starts $x$, unless a genuine short repetition occurs. The block count grows faster than every constant multiple of the logarithm of the length for prefixes of each fixed escaping orbit, least-period laps and the true segments of record returns. The last comparison uses the total return length, including deletions. No numerical threshold is obtained.

The [effective abc argument](abc-blocks.md) bounds two odd runs separated by arbitrary halvings, consecutive ternary copies and powers of two variable words separated by an arbitrary word. In the last case the first copy of each repeated word must change the current state. Under the explicit radical inequality, the number of even-to-odd edges exceeds $3\log_2 p$ above a specified limit for fixed-start prefixes, least-period laps and record returns. For returns, $p$ includes deletions and only true edges are counted.

The [three-path test](midpoints.md) counts displacements in shortcut time and odd count about a fixed central start. On escape there are at most $12 B^{19/20}$ pairs when $B$ is an integer with $B g(n)\ge1$ for the [balance weight](balance.md) $g$. On repetition every multiple of a lap occurs at a common row index. A separate diagonal criterion detects reaching 1. The uniform slope gap and a family of terminating examples explain why a fixed range of comparisons cannot settle escape.

The [maximum slope to each target](peaks.md) gives a uniform interval sum and an exact description of each positive superlevel set outside a finite interval. On a cycle with record parameters, the times of all maximizing arrivals are distinct across vertices. Each extra strict improvement costs at least the distance to the next record in the span of these times. A separate example with odd numerator $3x+5\,077\,565$ tests the bound for a different map.

The [mass surviving first exits](flux.md) is the sum of squared maximal balance weights over escaping components. It equals a variational infimum, the asymptotic growth rate of an iteration, and the limit of strictly decreasing finite minima. First-exit trees compute each minimum and the largest transported mass above a cutoff.

The [excursion report](excursions.md) transfers power bounds with the same asymptotic coefficient to finite maxima. After the initial run and three halvings from $2^{2i}-1$, the states on every block of $2^m$ successive indices $i$ permute the residues modulo $2^m$. This rules out a uniform excursion bound with exponent $\log_2 3$.

The [descent report](descent.md) gives exact convergence conditions for every real moment of the minimum of $T^i(x)/x$ over $0\le i\le\lfloor\log_2 x\rfloor$. Every interval of $2^k$ successive integers starting at or above $2^k$ contains exactly $H_k$ starts with no strict drop through step $k$, where $H_k$ counts parity words whose prefix slopes never fall below one.

At $h=H_2(\log_3 2)$ the [tail of the sum of $x^{-h}$](descent-sieve.md) over starts with no drop by their binary block index has order $1/\sqrt{k+1}$ from $x=2^k$ onwards. A separate [integer test](verify_descent.py) has an optimal exponential threshold of $2^{h-2}$ for the cost of the untested blocks. The contribution from starts that never drop remains unknown.

For width $2^k$, let $C_k$ be the maximum number of distinct pairs of endpoint and odd count over translated intervals and common shortcut times $H$ with $6H\ge k(k+3)$. The [interval series](occupancy.md) $\sum (k+1)^{1/4}C_k\,2^{-hk}$ converges. It also bounds a weighted sum over all positive periodic points.

The [linear scan](linear-scan.md) computes exactly the terms of the harmonic sum above $2^{-k}$ at depth $d\ge k$ using only starts below $2^k$. With cutoff $2^k=2^r d$ and $d=2^j$, for fixed integer $r\ge0$, these sums tend to zero exactly when no orbit escapes. A separate sufficient test for the full conjecture uses starts $d/5<x<d/2$ with $x\equiv3\bmod4$ for every $j\ge14$. Its universal validity remains open.

Write $m_d=\min_{x>0}F^d(x)$ for $F(x)=3x+2^{\nu_2(x)}$. The [minimum return criterion](minimum-returns.md) equates absence of escape with two equal odd parts of $m_d$ at different depths on every tail. Under the same condition every tail has ten such occurrences. Positive upper frequency of some odd part is equivalent to all positive starts below $2^k$ reaching one fixed finite interval in $O(k)$ shortcuts for arbitrarily large $k$. A frequency of at least $1/163$ on arbitrarily long prefixes, even with varying targets, would imply Collatz. This remains unproved.

The [first-visit test](delay.md) uses the count $u_s$ of odd inputs in the first $s$ shortcuts. A positive start $x$ reaches 1 if and only if $2^{233u_s}x^{147}<2^{147(s+13)}$ for some $s$. At the first crossing its ordinary time $D$ satisfies $8357(s+u_s)/8360\le D\le s+u_s+261$. For $x\in[2^k,2^{k+1})$ there is an absolute $K$ such that whenever $s\ge1$ and $k\ge s+K$, any prediction using only $k$ and $x\bmod 2^s$ errs by at least $14385(k-s-K)/4567$ on some start that reaches 1. Both the direct equation and the forecast bounds leave universal termination open.

For a target $y\ge3^I$ and paths using at most $I$ odd inputs, the [smallest start maximizes the slope](contacts.md), with ties broken by the smaller source. A prefix of length $t$ compared with paths allowing $h$ additional odd inputs gives a test of period $2^t3^h$. Every rejected class admits an exact first-visit recurrence on its tail. A least counterexample $x$ would have to pass whenever $2h\le t$ and $16t^{16}<3x$, or whenever $2h\le t<2^{2049}$ and $256t^5<9x^2$. No fixed $t,h$ excludes all classes.

For a positive start $x$ that first reaches 1 after $d$ odd inputs, the [exact ordinary time](residue.md) is $\lceil\log_2(x6^d)\rceil$. The proof bounds the terminal residue strictly below 2 in Lean. With $u_s$ the odd count in $s$ shortcuts, the update $j\mapsto u_{\lceil\log_2(x3^j)\rceil}$ is nondecreasing. Iteration from zero stabilizes exactly on repeating orbits. A stable value predicts the first visit to 1 or certifies a nontrivial cycle if that visit fails. Whether every positive start stabilizes at a visit to 1 remains open.

For any finite family of disjoint positive cycles with $U$ odd inputs in total, the [sum of the ordinary periods](joint.md) is $\lceil\log_2 6^U\rceil$. The family may include the cycle of 1. On a simple prefix with inputs at least 16384, at time $s=\lceil\log_2(x3^j)\rceil$ the odd count is exactly $j+\lfloor\log_3(2T^s x)\rfloor$. For a given positive start this identity holds for every $j\ge0$ exactly when the orbit escapes. The universal question remains open.

For $v_i=T^i x$, the [leading ternary position](rounding.md) of $\lfloor(2^t v_t/x)^2\rfloor$ gives twice the number of odd inputs when $v_0,\ldots,v_{t-1}$ are distinct and greater than 1. If the first odd position occurs at $s$, the position four shortcuts later distinguishes a visit to 1 from a nontrivial cycle. The reading at $\max(0,s-3)$ recovers the first-visit time in the terminating case. Escape is equivalent to even positions at every time. A finite stretch of even positions leaves this question open.

Two [leading ternary digits](trits.md) equal to 2 four shortcuts apart recognize the states 2 and 8. Their first occurrence gives the exact first-visit time from the preceding digit counts and the initial ternary length, with $1,2,4$ handled separately. A hypothetical counterexample shares its first 12,078 leading digits and any fixed number of initial parities with starts of every sufficiently late first-visit time. This leaves the conjecture open.

Every counterexample would yield one at the minimum of a [palindrome of leading digits](palindromes.md) of length $q\ge12079$. Only strict lower records of $2^q/3^{\lfloor\log_3(2^q)\rfloor}$ can occur as minimal obstructions. Each such length gives at most one word and $O(q^2\log q)$ candidate pairs of minimum and position. The length-46 word gives an exact first-visit forecast from the initial ternary length and all observations through offset 61 from the occurrence, inclusive. Neighbours 1455 and 1456 prove this offset optimal. The reduction leaves unbounded record lengths to consider.

The [first-mismatch rule](mismatch.md) selects a minimal palindrome of length at least 5 in a polynomial number of shortcuts and restarts at its exit. The resulting lengths contain 5 exactly when the orbit reaches 1. They are unbounded exactly on escape. A nontrivial cycle is equivalent to some positive record $p>1$ having all of the first $\lceil p/2\rceil$ lengths strictly between 5 and $p$. Whether every positive start produces a 5 is open.

For the [binary readings](binary-readings.md) $B_d$, the first index $d$ with $B_{d+3}=B_d+6$ gives the number of odd inputs before the first visit to 1. The ordinary time is $B_d+d$. At every depth $d$, two consecutive starts can agree through index $d+2$ and differ on whether the first visit uses exactly $d$ odd inputs. Other intervals of arbitrary length share an entire infinite sequence of readings. Whether the equality occurs for every positive start remains open.

For $L\ge2$ consecutive starts, the fraction of residues modulo $2^t$ that have not [synchronized](synchronization.md) in both state and odd count by $t$ shortcuts has order $\min(1,\log L/\sqrt{t+1})$, uniformly in $L,t$. In every interval of $N$ positive starts, a proportion tending to one begin blocks sharing all binary readings and first-visit tests whenever $\log L=o(\sqrt{\log N})$. The bound allows exceptional starts and leaves the conjecture open.

For each integer $q\ge1$ and all sufficiently large $n$, there is a [common time](biased-fusion.md) $t$ with $t^q\le n^{q+1}$ such that every residue modulo $2^n$ extends to a class modulo $2^t$ where $2^n$ consecutive starts synchronize. If $n^{q+1}\le\min(d^q,w^q)$, a class can also be chosen with exactly $d$ odd and $w$ even inputs at time $d+w$. The choice of higher bits leaves open whether a given start reaches 1.

For every $b\ge128$ there are [common inverse clocks](bounded-routing.md) of total shortcut time $O(b(\log b)^J)$ for some absolute $J$. From any positive target prime to three, strictly increasing inverse steps with exponents from 2 to 108 reach every class modulo $3^b$. For each fixed integer $q\ge1$, all sufficiently large $n$ and all $d$ with $n^{q+1}\le d^q$, at least $2^{\lfloor d/165\rfloor}$ disjoint intervals of $2^n$ consecutive starts first reach any such target together from above at ordinary time $3d$ with exactly $d$ odd inputs. The left endpoints can all have any prescribed residue modulo $2^n$. This leaves convergence for arbitrary starts open.

A [linear synchronization bound](linear-synchronization.md) gives a common time $t=Kn$ for every $n\ge1$. Each choice of the low $n$ bits extends to a class modulo $2^t$ on which $2^n$ consecutive starts merge in state and odd count. The minimum common odd count is therefore of order $n$. Blocks sharing both infinite digit sequences occur in every interval of length polynomial in the block width. For simultaneous first arrivals at a prescribed target prime to three, the sufficient odd count improves to $d\ge Cn(\lfloor\log_2 n\rfloor+4)^J$ for absolute $C,J$. These statements concern selected starts.

The [linear inverse routing bound](linear-routing.md) gives common shortcut time $O(b)$ with every inverse exponent between 2 and 108. For each fixed positive target $z$ prime to three, some $C_z\ge1$ works for all $n\ge1$ and $X\ge2^{C_z n}$. Inside $(X,2X)$, for each chosen left residue modulo $2^n$, more than $X^{1/71}$ disjoint blocks of $2^n$ consecutive starts first reach $z$ together from above within $8\lfloor\log_2 X\rfloor$ ordinary steps. One pair of clocks works for every residue. A single counterexample would force such blocks of nonconvergent starts at every large scale. A finite count test expresses the remaining open condition.

The [synchronized partner spectrum](spectrum.md) counts $1\le y<B2^k$ with $F^k(y)=2^kF^k(n)$ for $F(x)=3x+2^{\nu_2(x)}$. Call this count $C_n(B,k)$. Collatz is equivalent to $C_n(n+1,k)\le(k+1)(1+C_n(n,k))$ for arbitrarily large $k$ at every $n\ge5$. At cutoff $2n$ the count grows at most polynomially exactly on eventually periodic orbits, and at least as $2^{\lfloor k/5\rfloor}$ on escape. A visit to one determines the exact growth degree at every cutoff. Convergent examples can violate the comparison over arbitrarily long intervals. The general recurrence of the inequality remains open.

For $F(x)=3x+2^{\nu_2(x)}$, a [dyadic drop](dyadic-minima.md) means $F^d y=2^kF^d n$ for some positive integer $y<2^k n$. The least possible $y/2^k$ at depth $d$ is attained with $k=3d$ and eventually stops changing as $d$ increases. Collatz is equivalent to a drop at some depth for every odd $n>1$. Among any $2^{33j}$ consecutive positive integers at most $2^{32j}$ odd starts survive through depth $20j$, for every $j\ge1$. Each surviving progression at any positive depth also contains copies of the entire first-visit problem that drop at the next depth. The universal drop condition remains open.

For the [inverse correction](increments.md), let $V_d(z)$ be the largest $z-3^d x/2^t$ among shortcut paths from $x$ to $z$ with $d$ odd inputs in $t$ steps. Set $A(z)=V_z(z)/z$ for $3\nmid z$ and zero otherwise. Every new shortcut cycle would have a maximum $z>2$ with $z\bmod18\in\{2,8\}$ and $A(z)>3/7$. Every such test success proves periodicity. An escape from $x$ forces $A(z)\ge1/(32x)$ somewhere in each window $B<z\le(3B+1)/2$ with $B\ge x$. Lean proves convergence of $V_d(z)$ at each fixed unit target. Decay of $A(z)$ and exclusion of further cycles remain open.

For [moving inverse depths](moving-depths.md), write $y_i=T^i n$ and let $u_i$ count the preceding odd inputs. On escape $V_{d_i}(y_i)/y_i\to0$ exactly when $u_i-d_i\to+\infty$. If $d_i-u_i\to+\infty$, the fractions have one common positive limit. The same limit occurs at depth $\lceil13y_i^{19/20}\rceil$ on records. A finite certificate at bound $B$ uses one inverse depth $D+1$ with $D=\min(B,\lceil15B^{19/20}\rceil)$ and checks returns through time $D$ at potential cycle maxima. Success bounds the first visit by $D$ shortcuts for every start in the certified range. Existence of certificates for all ranges remains open.

On any escape, [a profile indexed by all integer offsets](profiles.md) approximates the complete row of inverse corrections uniformly in depth after translation by the odd count. For $3\nmid n$, Lean also bounds its total variation. At nonperiodic targets tending to infinity, the set of limits over all depth choices is countable, with only finitely many accumulation points above each positive threshold. Ruling out all positive limits would exclude escape.

For odd-to-odd paths with one or two halvings per odd input, [the first possible loss of optimality](histories.md) occurs at 20 odd inputs. The [complete list](short-classes.md) consists of four progressions. Each start first meets its predecessor at ordinary step 51 or 52. Convergence on any tail of just one progression is equivalent to Collatz. At every target prime to three, a single infinite inverse path attains the limiting correction.

A [return above $2^{71}$](near-returns.md) in at most a trillion ordinary steps has only eleven possible pairs of operation counts. A least counterexample in $[2^{71},2^{75})$ would rise above twelve times its start by step 120, using [two finite searches](four-window-search.md) as external input. [Long initial rises](long-runs.md) can delay visits from smaller starts by arbitrarily many steps even on paths reaching 1. All 125,829,120 starts congruent to $-1$ modulo $2^{48}$ in that interval reached 1.

Each [shortcut block](queries.md) from $x>0$ to $y=T^{\lceil\log_2 x\rceil}x$ has exactly $\lfloor\log_3(2y)\rfloor$ odd inputs. This gives a finite first-visit test for any ordinary deadline. The [inverse formula](census.md) counts starts with prescribed shortcut time and odd count from a single period of recurrence data. For any fixed integer $q\ge1$ the counts for $k$ shortcuts, $1\le d\le k^{1-1/q}$ odd inputs and targets prime to three are [uniformly asymptotic](sparse-counts.md) to $\binom{k}{d}/(2\cdot3^{d-1})$ as $k$ grows.

Every positive start $x$ can be assigned a [disjoint pair of consecutive starts](pairs.md) whose first visits take exactly 13 more ordinary steps than that of $x$. If $x$ never reaches 1, neither member does. Thirteen is the least uniform shift. More generally, [intervals of any fixed length](layers.md) admit a common shift even with the first member in any prescribed residue class. These results leave the conjecture open.

Five consecutive starts first reach 1 together with three odd inputs exactly when the left endpoint $x$ and ordinary time $D$ satisfy $27x+170=2^{21+18j}$ and $D=24+18j$ for an integer $j\ge0$. A [meeting bound](coalescence.md) gives a finite test for the minimum odd count at any interval length. The [exact count](window-counts.md) of intervals with fixed shortcut and odd counts is eventually polynomial on each time residue. Neither result gives a universal first-visit deadline.

For each fixed $0<c<1$ and all sufficiently large odd counts $d$, [neighbours can stay apart](late-meetings.md) for $\lfloor c d\lfloor\log_2 d\rfloor\rfloor$ shortcuts and still first reach 1 together with exactly $d$ odd inputs each. Such pairs occur at every sufficiently late ordinary time depending on $d$. The least uniform meeting deadline is at most $(d+1)^2$. A [subquadratic bound](gap-bound.md) uses the rational subspace theorem as an explicit Lean hypothesis. The same report gives an unconditional test for a neighbour's first visit when one clock is known and the input is large enough for the prefix test.

The [cycle lengths report](periods.md) proves that the least periods of positive cycles have zero upper Banach density. The [updated estimates](windows.md) give at most $203H^{95/108}$ distinct least periods in **every** interval of $H$ consecutive integers, for both the ordinary and the shortcut map. For $H\le2^{4000}$ the bound improves to $203H^{19/39}$ by a [certificate for two logarithms](approximations.md). The smaller exponent also holds for all lengths from $\lceil Q/2\rceil$ to $(8Q)^{39/20}$ for arbitrarily large $Q$.

The [odd frequency report](frequencies.md) bounds the number of realized fractions $u/p$ with reduced denominator at most $H\ge1$ by $188H^{19/39}$. In any interval of length $H$, choose one cycle for each distinct least shortcut period $p$. If there are more than $203H^{19/39}$ such periods, all but at most $171H^{19/39}$ of the chosen pairs $(p,u)$ lie on a single affine line.

The [ternary prefix report](phases.md) shows that a cycle with least shortcut period $p$ and $u$ odd states requires at least $\gcd(p,u)-1$ distinct endpoints with a prescribed relation to earlier states. If $\gcd(p,u)>1$, the largest odd state is at least nine times the smallest plus two. The [interval estimate](intervals.md) bounds the number of distinct pairs of endpoint and odd count from any $D$ consecutive starts by $12D^{19/20}$ after an explicit common time.

The [binary and ternary prefix identities](prefixes.md) characterize finite unions of cycles. They express the determinant of two period and odd count pairs as a difference of prefix counts. In one common odd band $[m,M]$ with $M<9m+2$, all such pairs agree. If the ratio of largest to smallest odd state in each cycle has a fixed upper bound strictly below nine, the number of distinct least periods in any interval of length $H\ge1$ is $O(1+\log H)$.

The [synchronized preimage report](partners.md) uses $F(x)=3x+2^{\nu_2(x)}$ on positive integers. For integers $d\ge96j\ge0$ and every start $n>0$ there are at least $2^j$ distinct $y$ with $F^d(y)=F^d(2^d n)$ and $0\le F^d(n)/3^d-y/2^d\le16/4^j$. The largest such normalized preimage at each depth gives separate criteria for escape and for reaching 1.

A [uniform inverse construction](routing.md) gives an odd predecessor at any sufficiently large odd count $d$, in at most $419d/210$ shortcuts, for every positive target prime to three. It yields the unscaled test for $n>0$. The orbit reaches 1 exactly when $F^{4s}(n)=F^{4s}(y)$ for some integers $s>0$ and $y\ge2^s n$. There is no proof that every positive start has such a witness.

For $d>0$, the error $F^d(n)-3^d M_d(n)$ has [least eventual period](frontier.md) $2\cdot3^{d-1}$ under repeated doubling of any $n>0$, where $M_d(n)$ is the largest start with that image. The maximum error on any interval of this many doublings and $2^{W_d}$ have the same exponential rate. Here $W_d$ is the least time sufficient to reach every target prime to three with exactly $d$ odd inputs.

The [saving test](savings.md) asks for $F^{420s}(n)=2^s F^{420s}(y)$ with $s,y>0$. A success at every positive input, allowing $s$ to depend on the input, is equivalent to Collatz. At positive depth $d$ a saving of $k>0$ steps has least period $2^{W_d+k}$ as a predicate of the start. [Prescribing both ends](binary-ends.md) of the binary expansion gives a localized test and explains why even a long initial run of failures cannot certify a counterexample.

The [primitive classes](primitive.md) have no even member under the common-image relation. On an escaping component the forward and backward sequences of primitive classes obey opposite summability conditions. Each fixed leading binary block occurs in every sufficiently late forward window of a suitable length in odd depth.

In a single [partner class](families.md), either all binary residues occur at every precision or the fraction represented modulo $2^{839s}$ is at most $(1679/1680)^s$ for all sufficiently large $s$. When $n$ reaches 1, we can prescribe both binary ends of $y$ in the test $F^{4s}(n)=F^{4s}(y)$ with $y\ge2^s n$. The [position clock](positions.md) gives the least common exact times 1458 and 199 for covering all unit targets from any fixed class modulo $3^6$ with one and two odd inputs respectively.

The [consecutive partner theorem](fusion.md) characterizes full classes by the existence of arbitrarily long intervals. On the component of 1, two starts are partners exactly when their visits to 1 have the same $t-2d$, with $t$ shortcuts and $d$ odd inputs. Every integer label occurs. For fixed interval data the uniform time for disjoint runs of first arrivals from above at targets prime to three has the same critical rate as $2^{W_d}$ after exponentiating the shortcut time.

The [Fourier estimate](mixing.md) gives $C(a,D_k)\le3^{\lfloor a/k\rfloor+16\cdot2^{k-1}}$ at fixed odd count $D_k=2^{k+2}-2k-4$ for each integer $k\ge1$. In particular 22 odd inputs suffice for exponent $1/3$ and 52 for $1/4$. A quadratic construction gives $C(7h,4)\le1552\cdot3^{4h}$ for $h\ge1$.

The [progression test](progressions.md) restricts both input and witness to the same prescribed class modulo any $M>0$. For $J=\lceil\log_3 M\rceil$ and odd count $d\ge2J+6$, all starting classes and all positive targets prime to three admit a common time $W_d+(370669+16J)M$. The exact period of a saving test in an odd progression follows from the least common time when it exists. With two odd inputs that time is 16 modulo 5 and does not exist modulo 7.

The [local products report](products.md) bounds the number of representations of any product of $k$ odd states by $8^k(k!)^3$ when the sampled states exceed $6^{4kL}$ within $L$ odd transitions. This gives a bound on every fixed multiplicative moment, without limiting the lengths of the even runs.

## How far the computation reaches

Each upper endpoint below is **exclusive**. Showing that every new start $n>1$ reaches a positive value smaller than $n$ suffices: strong induction then supplies the rest of the trajectory to 1.

**The project's contiguous prefix reaches $1\le n<H=2\,392\,518\,189\,264\,310\,108\,160$, conditional on Barina's project results.** The table records exactly which range each result adds to the preceding ones. [Independent verification from $2^{71}$](#independent-verification-of-lane-71)

| Evidence | Newly covered range | Exclusive contiguous endpoint | Verification |
| --- | --- | --- | --- |
| David Barina, milestone reached 15 January 2025, published 2 May 2025 | $[1,2^{71})$ | $2^{71}=2\,361\,183\,241\,434\,822\,606\,848$ | Peer-reviewed computational result. The endpoint itself reaches 1 by 71 halvings. [Project log](https://pcbarina.fit.vut.cz/) · [Paper, Sections 2 and 6](https://doi.org/10.1007/s11227-025-07337-0) |
| Barina's live project, 27 November 2026 at 14:42:02 +0100 | $[2^{71},B)$ | $B=2\,175\,982\,616\cdot2^{40}=2\,392\,518\,188\,130\,438\,742\,016$ | The project reports all earlier work units verified. Unit 2,175,982,616 was the first with incomplete status. [Live project](https://pcbarina.fit.vut.cz/) |
| M3 Pro, 27 November 2026, Metal | $[B,F)$ | $F=B+2^{40}=2\,392\,518\,189\,229\,950\,369\,792$ | All $2^{40}$ starts descended. The block took 56.513 s of scan time. CPU and Metal also agreed on a $2^{34}$-start interval inside this block. [Replay and timings](../../tools/collatz-search/README.md#apple-m3-pro-control-runs) |
| M3 Pro, 27 November 2026, Metal and CPU | $[F,G)$ | $G=F+2^{34}=2\,392\,518\,189\,247\,130\,238\,976$ | Four Metal checkpoints and a full CPU replay agreed. All 17,179,869,184 starts descended. Scan times were 1.008 s on Metal and 5.014 s on the CPU. [Replay and timings](../../tools/collatz-search/README.md#apple-m3-pro-control-runs) |
| M5 Max, 28 November 2026, Metal and CPU | $[G,H)$ | $H=G+2^{34}=2\,392\,518\,189\,264\,310\,108\,160$ | Both runs verified all 17,179,869,184 starts in four blocks. [Paired run and timings](#m5-max-lane-71-comparison) |

John Fairfax-Ball reported 7,936 consecutive batches on 14 October 2026 covering $[B,E)$, where $E=B+79\,852\,170=2\,392\,518\,188\,130\,518\,594\,186$. We replayed this interval using exact integers. Even starts halve immediately. For $n\equiv1\pmod4$ in this interval, two shortcut steps reach $(3n+1)/4<n$. The other 19,963,042 starts all descended, with a maximum of 360 shortcut steps to first descent. [Fixed run report](https://github.com/jfairfaxball-348/CEML/blob/d88d8fb8bfd88e92a348891f80d5723479bb68f5/docs/RUN1_PROGRESS.md#L8004-L8008) · [Batch table](https://john-fairfaxball-research.vercel.app/collatz) · [Independent replay](verify_frontier.py)

On 27 November 2026 an additional Python run verified $[E,2\,392\,518\,188\,130\,652\,811\,914)$, a block of $2^{27}$ starts. It took 43.99 seconds on an Apple M3 Pro with one Python 3.9.6 process. A control run of $2^{23}$ starts beginning at $2^{71}$ took 2.77 seconds. Both runs contributed checks within the prefix in the table. [Verifier](verify_frontier.py)

Checking a huge individual input answers a different question about the computation. Andreas-Stephan Elsenhans reports a successful run for a number with **20 billion decimal digits** in §4.6. The paper gives no exhaustive verification of the intervening integers. [Research in Number Theory, 24 November 2026](https://doi.org/10.1007/s40993-026-00811-5)

## M5 Max lane 71 comparison

Lane 71 spans $[2^{71},2^{72})$. The pilot starts at $G$ inside that lane and checks four consecutive blocks of $2^{32}$ starts each. Its exclusive endpoint is $H=G+4\cdot2^{32}=G+2^{34}$.

On 28 November 2026, we repeated the four-block pilot on an Apple M5 Max with 18 CPU cores and 40 GPU cores, macOS 26.6.2, and Rust 1.100.1. Metal ran first, followed by the CPU replay. Both used `--threads 18`. In Metal mode, this Rayon pool builds the sieve and performs any exact CPU replays. The Metal backend sets the shader grid size. Each run started with a fresh state at $G$ and used the same exclusive target $H$, $2^{32}$ starts per block, a 24-bit sieve, and a limit of 10,000 shortcut steps. [Source revision](https://github.com/ViktorBystrov72/lean-conjecture-lab/commit/f06f8b30e366269df074c5196ce6a4208be72ea7) · [Replay commands](../../tools/collatz-search/README.md#run-a-pilot-with-an-explicit-stop) · [Earlier measurement with four Metal host threads](https://github.com/ViktorBystrov72/lean-conjecture-lab/blob/d847ffd5f9c641a17522b0f90102f12cc311358f/results/collatz-3x-plus-1/README.md#m5-max-lane-71-comparison)

Before the pilot, both backends passed the control on `[2392518188130518594186, 2392518188131592336010)` with an 18-bit sieve. Each sieved 1,043,042,304 starts, checked 30,699,520 orbits, and returned an empty unresolved list. The control scans took 0.034678250 s on Metal and 0.157525875 s on the CPU.

| From | To, exclusive | Metal scan (s) | CPU scan (s) |
| ---: | ---: | ---: | ---: |
| `2392518189247130238976` | `2392518189251425206272` | 0.063665875 | 0.408728917 |
| `2392518189251425206272` | `2392518189255720173568` | 0.062232959 | 0.416680708 |
| `2392518189255720173568` | `2392518189260015140864` | 0.062657167 | 0.413219750 |
| `2392518189260015140864` | `2392518189264310108160` | 0.062683250 | 0.429017583 |
| **Total scan** | | **0.251239251** | **1.667646958** |
| **Elapsed `work` command** | | **0.388866166** | **1.755366583** |

The scan totals sum the per-block times in the saved journals. The elapsed `work` times also include process startup, sieve construction, backend setup, and checkpoint writes. For this pair of runs, Metal delivered **6.64× the CPU scan throughput** and **4.51× the throughput across the full command**.

Each block sieved 4,221,602,560 starts and checked 73,364,736 orbits on both backends. Every block returned `unresolved: []` and `exact_replays: 0`. The saved coverage in each state reports the same gap-free interval `[2392518189247130238976, 2392518189264310108160)` and the same conditional contiguous endpoint `2392518189264310108160`.

## M5 Max Metal timing samples

These timing samples use the Apple M5 Max GPU with Metal 4 and `--backend metal --threads 18`.

Lane $e$ spans $[2^e,2^{e+1})$. Each sample covers four blocks of $2^{32}$ starts. The interval column gives the exact coverage of each sample, with an exclusive upper endpoint. The last column measures the `work` command for that interval, including sieve setup and checkpoint writes, rounded to milliseconds. [Original timings](https://github.com/ViktorBystrov72/lean-conjecture-lab/blob/1b9ee9b0c708d80d5884a6577fa77255f6873c01/results/collatz-3x-plus-1/README.md#m5-max-metal-runs)

| Lane | Descent-verified interval | Elapsed for the four blocks (ms) |
| ---: | --- | ---: |
| 71 | `[2392518189247130238976, 2392518189264310108160)` | 389 |
| 72 | `[4722366482869645213696, 4722366482886825082880)` | 391 |
| 73 | `[9444732965739290427392, 9444732965756470296576)` | 388 |
| 74 | `[18889465931478580854784, 18889465931495760723968)` | 389 |
| 75 | `[37778931862957161709568, 37778931862974341578752)` | 390 |

Every sample returned an empty unresolved list and zero exact CPU replays. The samples in lanes 72–75 were independent timing runs, separated from the contiguous prefix by the gap $[H,2^{72})$. [Independent verification of lane 71](#independent-verification-of-lane-71)

## Residue sieves

The verifier splits each retained class into two subclasses at the next power of two. A deeper table includes all certificates from the shallower tables. The descent sieve alone leaves exactly 7, 15, 27, and 31 at modulus 32. The combined sieves test merging with an orbit from a smaller start and apply a preimage filter to the remaining starts. [Elsenhans, §2](https://link.springer.com/article/10.1007/s40993-026-00811-5)

<!-- collatz-sieves:start -->
| Sieve | Bits | Power-of-two modulus | Classes after the power-of-two sieve | Fraction to check |
| --- | ---: | ---: | ---: | ---: |
| descent | 24 | 16777216 | 286581 | 1.7082% |
| descent | 30 | 1073741824 | 12771274 | 1.1894% |
| descent | 31 | 2147483648 | 23642078 | 1.1009% |
| combined | 31 | 2147483648 | 13834238 | 0.3579% |
| combined-729 | 31 | 2147483648 | 13699885 | 0.3448% |
| combined-729 | 32 | 4294967296 | 24832163 | 0.3125% |
| combined-preimages | 32 | 4294967296 | 24249497 | 0.3051% |
<!-- collatz-sieves:end -->

The descent count at modulus $2^{30}$ matches Elsenhans's table. At $2^{31}$ that sieve leaves 12,104,743,936 orbit checks in a block of $2^{40}$ starts. The last column measures individual orbit checks over a full period, including the preimage filter for each combined sieve. The worker saves each completed table in its run state and records its row for runs under the repository's `run-state` directory. It can load a deeper compatible table before starting the next block.

On the M5 Max, the Metal worker used the cached combined table with 18 host threads on `[2361183248031892373504, 2361183249131404001280)`. It checked 3,935,072,083 orbits in 5.908856417 s of scan time, with 6.019211500 s elapsed and zero unresolved starts.

### Preimage and path-merging certificates

Bařina's preimage sieve excludes residues 2, 4, 5, and 8 modulo 9 because each occurs on the orbit of a smaller positive start. The combined table also uses Angeltveit's two merging rules. For $m=T^j(n)\equiv2\pmod3$, the orbits of $n$ and $(2m-1)/3$ meet at $m$. When an odd-valued $m$ starts a run of odd steps followed by two even steps, its orbit merges with the orbit of $(m-1)/2$. The table accepts these rules only with a strictly smaller witness throughout the class. [Bařina, §3.2](https://link.springer.com/article/10.1007/s11227-025-07337-0) · [Angeltveit, §2.2–2.4](https://arxiv.org/html/2602.10466#S2)

A certificate linking $n$ to a smaller start extends convergence by strong induction from the verified base. A gap or unresolved start bounds the contiguous prefix.

The `combined-729` sieve derives the preimage classes modulo $3^6=729$ by enumerating short parity words. It reproduces the 335 excluded residues from Bařina's table, adding 11 residues to the 324 already excluded by the modulo 9 rule. For example, $T^6(64q+7)=81q+10$ gives a smaller preimage for every start congruent to 10 modulo 81. The precomputed table also checks the additional merging witnesses $(8m-5)/9$ for $m\equiv4\pmod9$ and $(4m-5)/9$ for $m\equiv8\pmod9$. It requires the residue of $m$ to be fixed throughout the class and the witness to be smaller than the original start. [Bařina, §3.2 and Table 1](https://link.springer.com/article/10.1007/s11227-025-07337-0) · [Angeltveit, §2.2–2.3](https://arxiv.org/html/2602.10466#S2)

### Exact criterion for a residue class

For $n\equiv r\pmod{2^k}$, the first $k$ parities are fixed. Write $T^j(n)=(A_j n+B_j)/2^j$ with $A_0=1$ and $B_0=0$. If $e_j$ is the parity of $T^j(n)$, then

$$
A_{j+1}=3^{e_j}A_j,\qquad B_{j+1}=3^{e_j}B_j+e_j2^j.
$$

Strict descent at step $j$ holds exactly when $(2^j-A_j)n>B_j$. When $A_j<2^j$, this gives the threshold $\lfloor B_j/(2^j-A_j)\rfloor+1$. Testing the first start in the class at or above the lower bound proves descent for the whole class when that start meets the threshold.

The same inequality test extends to a merging witness $m=(uT^j(n)-v)/w$. A valid witness must be a positive integer with a certified path to $T^j(n)$. It is smaller than $n$ exactly when

$$
(w2^j-u A_j)n>u B_j-v2^j.
$$

Increasing the depth splits each retained class into its two subclasses. This exhausts the chosen rules up to the selected depth. At depth 31, a separate evaluation of all 13,699,885 retained classes at $2^{71}+r$ certified zero additional classes with the same rules.

### One equation for descent, preimages, and merging

Fix two parity prefixes by writing $n=2^k q+r$ and $m=2^\ell p+s$. Their endpoints have the forms $T^k(n)=Aq+B$ and $T^\ell(m)=Cp+D$, where $A$ and $C$ are powers of three. A meeting with a smaller start is certified by

$$
Aq-Cp=D-B,\qquad 0<2^\ell p+s<2^k q+r.
$$

If $g=\gcd(A,C)$ divides $D-B$, the integer solutions form a progression $q=q_0+(C/g)t$, $p=p_0+(A/g)t$. Positivity and the smaller-start condition restrict the allowed values of $t$ by linear inequalities. This yields a residue class for $n$ modulo $2^k C/g$, with an applicable range. Taking $\ell=0$ gives descent certificates. Taking $k=0$ gives preimage certificates. Positive $k$ and $\ell$ give merging certificates. [Fixed parity prefixes and merging, Angeltveit, §2](https://arxiv.org/html/2602.10466#S2)

The affine identity is the standard-polynomial formula in Elsenhans's Fact 3.2, Bařina's equation (6), and Angeltveit's Lemma 2.3. Angeltveit's Lemma 2.7 applies it to a specific smaller-start witness. The Lean development checks the two-prefix equation and proves the progression criterion in both directions. A uniform certificate requires positive and ordered base starts, an ordered pair of input strides, and equality of both the initial endpoints and their strides. [Elsenhans, §3](https://link.springer.com/article/10.1007/s40993-026-00811-5) · [Bařina, §3.3](https://link.springer.com/article/10.1007/s11227-025-07337-0) · [General Lean criterion](../../ConjectureLab/Collatz.lean#L162)

The integer identities reproduce existing rules. For $q\ge0$, $T^4(16q+3)=9q+2$, $T^6(64q+7)=81q+10$, and $T^6(64q+15)=T(54q+13)=81q+20$. The smaller witnesses are respectively $9q+2$, $64q+7$, and $54q+13$.

Enumerating both prefixes through fixed depth bounds exhausts this family of certificates within those bounds. For any fixed $k$, starts in the class $-1\bmod 2^k$ have $k$ initial odd steps, with $T^j(n)+1=(3/2)^j(n+1)$ for $j\le k$. Thus a finite depth of descent checks still leaves some starts. A cover of every $n>1$ by smaller-start certificates would give the full conjecture by strong induction.

The verification of the Riemann hypothesis formalization provides a model for checking this work. Its challenge file fixes the theorem statement separately from the submitted proof, and independent checkers verify the exported proof. For Collatz, a verifier can check the two parity words, their affine identities, and the smaller-start inequality for a whole class. A further coverage check establishes which interval those certificates and explicit orbit checks verify. [Lean FRO and Mathlib verification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [Independent verification files](https://math.mit.edu/~drew/grh/)

### Additional classes from short preimages

For a short inverse branch $T^\ell(Pt+s)=Ct+D$, a forward prefix $y=T^k(n)=Aq+B$ supplies the proposed witness

$$
m=P\,\frac{y-D}{C}+s.
$$

The generator enumerates inverse branches through nine steps, with $P=2^\ell$, $C\le729$, and $0<s<D<C$ and $P<C$. It applies a branch where $C$ divides $A$ and $y$ has the required residue modulo $C$. The witness must be smaller at the first supported start in the class, and $PA\le C2^k$ keeps it smaller throughout the class.

The following six certificates were found among residues retained by the previous sieve. Lean proves both trajectory equalities and $0<m<n$ for every integer $q\ge0$. [Formal certificates](../../ConjectureLab/Collatz.lean#L279)

| Start $n$ | Smaller start $m$ | Common value |
| --- | --- | --- |
| $32768q+11247$ | $23328q+8007$ | $T^{15}(n)=T^5(m)=59049q+20270$ |
| $65536q+20383$ | $46656q+14511$ | $T^{16}(n)=T^6(m)=177147q+55100$ |
| $131072q+3999$ | $93312q+2847$ | $T^{17}(n)=T^7(m)=531441q+16220$ |
| $262144q+1127$ | $209952q+903$ | $T^{18}(n)=T^5(m)=531441q+2288$ |
| $524288q+52639$ | $419904q+42159$ | $T^{19}(n)=T^6(m)=1594323q+160076$ |
| $1048576q+5055$ | $944784q+4555$ | $T^{20}(n)=T^4(m)=1594323q+7688$ |

A separate search through 20 forward steps, with the same inverse depth of at most nine, counted first matching certificates at steps 18, 19, and 20 for 22,905, 19,275, and 38,393 of the old 32-bit residues, respectively. These are part of the 582,666 exclusions in the full 32-bit table.

Applying the same formula to the saved 32-bit table removed 582,666 additional residues. The next block, `[2361183252429938884608, 2361183253529450512384)`, required 3,355,146,291 orbit checks instead of the 3,435,763,765 counted from the previous sieve for that exact interval. The M5 Max Metal scan took 5.435415791 s and returned zero unresolved starts.

### Extending a meeting identity

A meeting $T^k(n)=T^\ell(m)$ gives $T^{k+a}(n)=T^{\ell+a}(m)$ by advancing both starts another $a$ steps. To retain the original meeting point and add a third start, take $N=2^a n$. Then $T^{a+k}(N)=T^k(n)=T^\ell(m)$. With $a=10$, the first three certificates give the step counts $(25,15,5)$, $(26,16,6)$, and $(27,17,7)$. This adds an even preimage of the original start, which the parity sieve already covers. [Lean extension rules](../../ConjectureLab/Collatz.lean#L202)

### Independent verification of lane 71

The independent run starts at $2^{71}$ and targets the exclusive endpoint $2^{72}$. It resumes from the saved checkpoint within lane 71.

The [four short-gap progressions](short-classes.md#what-a-verified-interval-buys) illustrate what can be proved above this target. On these progressions a verified prefix below $H$ implies convergence through $8H$. Lean separately proves that $2^{72}+8979021817$ and its immediate predecessor both first reach 1 at ordinary step 566.

In the first block below, the GPU submitted candidate residues from sampled trajectories that descended within 32 shortcut steps. The CPU confirmed 49,411 distinct samples and enumerated the entire next level. The 32-bit table excludes an additional 2,567,607 subclasses of previously retained classes. The worker saved that table and applied it before the second block. Both blocks used Metal with 18 host threads and finished with zero unresolved starts.

| Interval | Sieve bits | Individual orbit checks | Scan time (s) |
| --- | ---: | ---: | ---: |
| `[2361183250230915629056, 2361183251330427256832)` | 31 | 3791016342 | 5.970109666 |
| `[2361183251330427256832, 2361183252429938884608)` | 32 | 3435763604 | 5.527854583 |

The checkpoint covers eleven blocks of $2^{40}$ starts from $2^{71}$.

| Interval | Starts | Individual orbit checks with the combined-preimages sieve |
| --- | ---: | ---: |
| Full lane 71 | 2361183241434822606848 | 7205120675015346589 |
| Remaining from `2361183253529450512384` | 2361183229340194701312 | 7205120638108743628 |

These counts combine the saved power-of-two residue table with the 394 eligible residues modulo 729, accounting for the partial period at each interval boundary.

## What is known for infinitely many starts

| Result | Quantifiers and conclusion |
| --- | --- |
| Riho Terras (1976) | The set of starts whose orbit eventually falls below the starting value has natural density one. An exceptional set of density zero is compatible with this theorem. [Original paper](https://doi.org/10.4064/aa-30-3-241-252) |
| Ilia Krasikov and Jeffrey Lagarias (2002 preprint) | For all sufficiently large $x$, at least $x^{0.84}$ integers below $x$ have 1 in their forward orbit. Dividing that count by $x$ gives a lower bound of order $x^{-0.16}$ for the proportion. [Authors' paper](https://arxiv.org/abs/math/0205002) |
| Terence Tao (2019 preprint, 2022 journal article) | For **each** function $f(n)\to+\infty$, the set of starts for which $\min_{k\ge0} C^k(n)<f(n)$ has **logarithmic density one**. This means the sum of $1/n$ over exceptional $n\le X$, divided by $\log X$, tends to zero. Tao discusses the fixed-bound question in Remark 1.4. [Theorem 1.3 and Remark 1.4, corrected v7 of 16 July 2026](https://arxiv.org/html/1909.03562v7#S1.Thmtheorem3) · [Journal article](https://doi.org/10.1017/fmp.2022.8) |

Lech Mazur's 6 September 2026 manuscript reports that a positive lower natural density of starts reaches 1 within $10.46\log n$ ordinary steps. Its release records a Lean build and lists publication review as pending. Kenny Lau's October preprint gives an explicit lower bound for that proportion and links a formalization. Positive lower density permits infinitely many exceptions. These are partial results with different conclusions from Tao's. The external builds are reported by their projects. [Mazur, v2.1](https://www.proofatlas.ai/formalizations/positive-density-log-time-collatz/) · [Lau, v2](https://hexagonmath.org/2610.00249v2) · [Lau's code at a fixed revision](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42)

## What happened to recent claims

- **Proposed proof, revised.** Toshiharu Kawasaki's arXiv v1 (28 February 2025) claimed a proof by a fixed-point theorem. In v2 (7 March), the author changed the title and concluded §3 by identifying cases where the fixed-point hypotheses fail. The preprint remains on arXiv in its revised form. [Original abstract](https://arxiv.org/abs/2502.20642v1) · [Revised argument, §3](https://arxiv.org/html/2502.20642v2#S3)
- **Proposed proof, withdrawn by its author.** Joel Cruz Cabrera's July 2026 claim relied on checking twelve odd representatives modulo 24. The author withdrew it in September. One can see the obstruction directly: 1 and 25 are congruent modulo 24, but the odd parts of $3\cdot1+1=4$ and $3\cdot25+1=76$ are 1 and 19, which differ modulo 24. [Author's withdrawal](https://github.com/joelcanary/collatz-kodama-observable/blob/b77664dec222ff422667cf69344aac5ec1a988a9/docs/withdrawn-claims.md)
- **AI-assisted disproof, invalidated.** On 25 July 2026 Ramana Kumar published a purported Lean proof that some positive orbit never reaches 1, without giving a specific start. On 28 July Kiran Gopinathan reduced the argument to a proof of False. Lean's developers confirmed a kernel bug, fixed it and published a postmortem on 1 August. This establishes why the proposed disproof fails. [Original claim](https://github.com/xrchz/CollatzLean/blob/a79357462a33d2a6babd4cf6c8d8bcd25425d653/README.md) · [Lean developer's postmortem](https://leodemoura.github.io/blog/2026-8-1-postmortem-for-kernel-soundness-bug-14576/)
- **November index entry.** The aiXiv problem index marked the conjecture “claimed resolved”. The cited 16 November preprint by Justin Bondurant-David concerns the minimum attained by almost all **prime** starts, with a growing threshold and a weighted density on the primes. Its abstract makes this scope explicit. [Index entry](https://aixiv.online/problems/collatz-conjecture) · [Author's preprint](https://doi.org/10.5281/zenodo.24286158)

## What Lean checks

Google DeepMind's Formal Conjectures records the ordinary step and the full universal assertion in the declaration **CollatzConjecture.collatz_conjecture**. At revision **ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8**, the declaration is tagged *research open* and its body is **sorry**, a placeholder accepted by Lean. That revision pins Lean 4.33.1. [Exact declaration and body](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/Wikipedia/CollatzConjecture.lean#L43-L54) · [Upstream toolchain](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/lean-toolchain)

The original module `ConjectureLab.Collatz` uses only Lean's standard library and the repository's pinned Lean 4.36.0. It defines the open statement as a **Prop**, establishes the equivalence of the two reachability predicates for every start, and verifies the orbit starting at 27. With the start at step 0, the first visit to 1 is at step 111, and the maximum through that visit is 9,232, attained at step 77. The calculation for 27 has no axiom dependencies. [Local statement and proofs](../../ConjectureLab/Collatz.lean) · [Local toolchain](../../lean-toolchain)

The module proves the affine prefix identity, the necessary and sufficient conditions for a preimage, and the exact criterion for a uniform meeting certificate on an arithmetic progression. It also proves that convergence transfers at a common iterate and that a smaller-start certificate for every $n>1$ would prove the conjecture by strong induction. The six displayed classes have uniform Lean proofs. The axiom audit for these results uses only `propext`, `Classical.choice` and `Quot.sound`. The counts and times in the run tables come from the Rust and Metal computations above. [Affine and inverse formulas](../../ConjectureLab/Collatz.lean#L86) · [Convergence and induction](../../ConjectureLab/Collatz.lean#L251)

The [structural results](#structural-results) use additional modules and the pinned Mathlib. See the [full build, audit and kernel replay commands](choices.md#reproduction) to check the entire library, including those proofs.

To repeat the standalone Lean check and the finite interval replay, run from the repository root

~~~sh
lean --trust=0 -DwarningAsError=true ConjectureLab/Collatz.lean
python3 results/collatz-3x-plus-1/verify_frontier.py
python3 results/collatz-3x-plus-1/verify_frontier.py --start 2392518188130518594186 --count 134217728
~~~

To replay the kernel check of the compiled module in the project environment, run

~~~sh
lake build
lake env leanchecker --fresh ConjectureLab.Collatz
~~~

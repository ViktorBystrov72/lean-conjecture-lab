# Lean Conjecture Lab

Proofs and counterexamples to published mathematical questions. Each entry links to the original statement, explains the argument, and identifies what Lean checked.

## Results

| No. | Question | Result | Lean verification |
| ---: | --- | --- | --- |
| 1 | [OEIS A250346](https://oeis.org/A250346) · Arrays with bounded entries and multiplicity | [Proof of Hardin’s recurrence for every length and Barker’s generating function](results/oeis-a250346/) | ✅ [Recurrence](ConjectureLab/ShiftedArrays.lean) · [Generating function](ConjectureLab/ShiftedArraysSeries.lean) |
| 2 | [Packing eighteen unit squares](#packing-eighteen-unit-squares) | Minimum container side $(7+\sqrt{7})/2$ · [Independent verification](research/pack-18-squares/follow-up/endpoint.md) | 🟢 [Supporting lemmas](ConjectureLab/PackingEndpoint.lean) |

### Verification symbols

- ✅ Full result checked in Lean.
- 🟢 Partial Lean verification with a computer-assisted proof of the full result.
- 🟡 Partial Lean verification of a written proof.
- ⬜ Proof or verification outside Lean.
- ★ Documented independent external confirmation of the result.

The full packing verification uses C++ and Python. The linked reports credit the original authors and document the checks. The symbols follow Cinna Davis’s catalogue. [Source legend](https://github.com/1337isnot1337/solved-conjectures#results)

## Packing eighteen unit squares

**We independently confirmed Mira Cult's optimality result for Hämäläinen's 1980 packing.** The smallest square that holds eighteen unit squares has side $(7+\sqrt7)/2 \approx 4.822875655532295$. Each tile can move and rotate freely, and tiles may touch. The construction below attains the minimum. [Historical construction](https://erich-friedman.github.io/papers/squares/squares.html#figure7) · [Mira Cult's 2026 proof](https://github.com/Mira-Cult/math/tree/78bec6aacebf304d942a9225e16c2f18165778ff/notes/geometry/unit-square-packing-18)

<img src="research/pack-18-squares/layouts/hamalainen-rack.svg" width="400" alt="Eighteen unit squares in Hämäläinen’s packing, with one assigned dot per tile and three crosses for the unassigned marks.">

The dots and crosses explain how the proof covers every arrangement. Each tile can be assigned a distinct point from the same set of 21. The three unused points, shown as crosses here, determine one of 187 cases up to rotation and reflection.

We used Mira Cult’s points, division into cases and geometric argument. Our C++ and Python programs independently recomputed the possible positions and orientations of the tiles. They excluded 181 cases outright and checked all 193 regions of the other six. Together those checks rule out every smaller container. Lean verifies the supporting chord and separating-line inequalities. [Proof and scope](research/pack-18-squares/follow-up/endpoint.md) · [Verification output](research/pack-18-squares/follow-up/endpoint-replay.txt) · [Lean lemmas](ConjectureLab/PackingEndpoint.lean)

To replay the packing result from the repository root with Python 3.10 or later and a C++17 compiler, run

```sh
python3 research/pack-18-squares/follow-up/verify_endpoint.py --workers 3
```

## Open problems

[Collatz research guide](results/collatz-3x-plus-1/research-guide.md) · Exact first-visit tests, cycle certificates, constraints on escape and commands to reproduce the checks.

[The classical Collatz conjecture](results/collatz-3x-plus-1/) remains open. The report distinguishes the verified range from results on the density of starting values and examines recent proof claims. [Lean](ConjectureLab/Collatz.lean) states the conjecture, proves that the ordinary and shortcut maps reach 1 from the same starts, and checks the trajectory of 27.

The [odd-run meeting report](results/collatz-3x-plus-1/meetings.md) gives exact deadlines for competing paths in selected divisibility classes and an unconditional sparsity bound. It also characterizes the absence of escaping orbits by a family of finite tests. [Lean audit](results/collatz-3x-plus-1/Audit.lean)

The [Bernstein series report](results/collatz-3x-plus-1/bernstein.md) relates the real limit to the binary residues of the same partial sums. It gives sharp bounds for aperiodic words at every finite precision and a criterion for rational agreement.

A positive orbit escapes if and only if some probability distribution on the nonnegative integers satisfies the [balance equations](results/collatz-3x-plus-1/balance.md) for $p=2$. A Green function records visits to 1. Periodic test functions of any period cannot certify this criterion.

The [optional deletions report](results/collatz-3x-plus-1/choices.md) gives a simultaneous descent bound for a larger graph. A single unbounded reachable set there would leave only finitely many families of bounded starts. For true Collatz orbits, starts missing a fixed binary head have a polynomial count in the bit length.

The [path cost report](results/collatz-3x-plus-1/costs.md) bounds the number of distinct vertices on disjoint paths and cycles. A finite recursion has a uniform alternative for large starting values.

For the [optional deletion graph](results/collatz-3x-plus-1/cuts.md), at every feasible positive floor a circuit with coprime length and rise count minimizes the net rise rate among closed walks of positive binary length. Above 2 the least net rise rate is $17/27$, and all larger rates on such walks exceed $63/100$. An escaping Collatz orbit would require circuits at every floor.

An escaping orbit would contain [arbitrarily long segments](results/collatz-3x-plus-1/markers.md) that return to their start by discarding low binary digits at the end. At each record ratio of powers of two and three the possible segments can be reconstructed from a polynomial number of triples.

For [an unbounded sequence of records](results/collatz-3x-plus-1/separation.md), no vertex on any such return is a ternary prefix of another. On an escaping orbit the last hit at each of these records, when it exists, occurs strictly later than any hit at a shorter length with positive logarithmic gap.

Every 38 consecutive shortcut states at least 8192 include a number with [one of nine ternary prefixes](results/collatz-3x-plus-1/tally.md). This window is sharp at arbitrarily large heights. The conjecture is equivalent to eventual strict descent on the resulting first-return map at visits above the small verified range.

Exactly [18 transitions](results/collatz-3x-plus-1/transitions.md) occur between consecutive visits on shortcut segments staying at least 8192. In any starting progression, each transition occurs on an orbit that later reaches any prescribed positive target prime to three.

For every $n\ge1$, exactly [$9n$ lists of $n$ consecutive visits](results/collatz-3x-plus-1/itinerary.md) occur at arbitrarily large heights. A shortcut orbit escapes if and only if it contains every one of these lists for all lengths. Whether such an orbit exists remains open.

The nine intervals fit together into [one rotation](results/collatz-3x-plus-1/rotation.md). A bit recording four of the eighteen transitions has exactly $n+1$ possible length-$n$ words at arbitrary height. On any escaping orbit the count error for each fixed word is eventually at most $4n$ in windows of any length.

[Record circuits](results/collatz-3x-plus-1/record-schedules.md) longer than 27 have a fixed permutation of the marked phases. At each sharp record, one index and eight bits suffice to recover every visit time and ternary label after a cyclic shift. The decoder gives at most 2304 candidate schedules. It does not recover input parities or vertex heights.

[Proper ternary copies](results/collatz-3x-plus-1/prefix-forest.md) give a digit test for escape from a positive start. Use the shortcut map $T$ for all indices and displacements. Escape holds exactly when, for every positive integer $m$, some state at time $j\ge m$ is a proper ternary prefix of a later state at a distance divisible by $m$. At each fixed displacement $p$, the starts of strings ending at the same copy form a tree with fewer than $3p$ vertices. For $p\le46$ the only copies are ten inputs at $p=27$.

[Two boundary cycles](results/collatz-3x-plus-1/paired-cuts.md) approach the critical rate from opposite sides as the floor grows through levels admitting an infinite path with optional binary and ternary deletions. An escaping orbit would give such levels at arbitrarily large heights. Their periods and label sums determine the exact number of meetings between even halvings and odd left endpoint steps. Every 84 shortcut steps with all outputs at least 1225 include an input with one of eleven leading ternary words. The bound is sharp for true shortcut paths.

The [sum of the largest inverse slopes](results/collatz-3x-plus-1/inverse-mass.md) converges at every fixed positive target $y$ prime to three. Call the sum $H(y)$, including the empty path. Every positive shortcut cycle requires $H(y)\ge3y+1$ at all its points. Off periodic points, the positive limits of $H(y)/(y+1)$ along sequences tending to infinity are exactly the limits along escaping orbits. Uniform decay remains open.

At each positive odd count $d$, take the [first three moments of the largest inverse slope](results/collatz-3x-plus-1/slope-moments.md) over one period of length $3^d$, with zero at multiples of three. The mean decays exponentially, the mean square decreases strictly to a limit at least $7/8000$, and the mean cube grows exponentially.

The [mean square of the sum through depth $n$](results/collatz-3x-plus-1/mixed-slopes.md), divided by $n$, tends to a finite constant $\kappa\ge7/3200$ uniformly over intervals of at least $3^n$ consecutive nonnegative integers. For the full series the mean square grows at least logarithmically with the interval length, uniformly in its location. Multiples of three contribute zero.

The [sum of the largest inverse slopes divided by their targets](results/collatz-3x-plus-1/harmonic.md) over the odd targets prime to three in the first ternary block has a finite limit. It is positive exactly when some positive orbit escapes. The proof gives strictly decreasing rational upper bounds. Whether their limit is zero remains open.

The [cycle bounds for these sums](results/collatz-3x-plus-1/cycle-rows.md) apply to disjoint cycles simultaneously. A cycle with least shortcut period $p$, odd count $u$ and log gap $g$ forces $p\le 4e^{1+g}dB_d$ whenever $d\le u\lceil1/g\rceil\le2d$. An explicit upper bound at every dyadic depth starting at $2^{14}$ would imply the full conjecture. That upper bound remains open.

The [curve period argument](results/collatz-3x-plus-1/curve-periods.md) checks how OpenAI's irrationality exponent statement specializes to $\log 2/\log 3$. Assuming exponent two, the $203H^{19/39}$ count holds for all sufficiently large integer window lengths. A further bound $B_d=O(d^{-\beta})$ for some $\beta>1/2$ along powers of two would give a finite bound on the remaining cycle check. The numerical cutoff is unknown. We leave the external theorem as a hypothesis and the required decay open.

The [first record for a starting range](results/collatz-3x-plus-1/record-steps.md) gives one return test for all $1\le x\le n$. With $N=3n+1\le2^{2047}$, its binary length satisfies $p^2<1024(2N)^3$ and its cap on the return minimum satisfies $M^2\le33(4N)^5$. There are unconditional polynomial bounds for every $n\ge1$.

The [parity word estimates](results/collatz-3x-plus-1/sparse-blocks.md) use the rational case of Schlickewei's subspace theorem as a parameter. On any fixed escaping orbit, every predictor with a fixed bound on its number of states would eventually make more than $A\log_2 t$ mistakes in $t$ shortcut steps for each fixed $A>0$. The estimates also apply to long least periods and record returns.

Assuming the [explicit logarithmic abc inequality](results/collatz-3x-plus-1/abc-blocks.md), a shortcut prefix of length $t$ from each fixed positive start has more than $3\log_2 t$ even-to-odd transitions above an explicit threshold. A uniform version covers least periods and record returns. The thresholds are too large for practical enumeration.

A positive orbit escapes exactly when it has only finitely many [spacings of three paths](results/collatz-3x-plus-1/midpoints.md) to a common target, with the chosen start in the middle in both shortcut time and odd count. On every escaping component some start admits only zero spacing. Arbitrarily long finite comparisons can also hold at starts that reach 1.

For the [maximum slope over all shortcut paths](results/collatz-3x-plus-1/peaks.md) to $y$, write $J(y)=\max 3^d/2^t$. On every interval of $D$ positive integers the sum of $J(y)/y$ is at most $17D^{19/20}$. Pointwise decay of $J(y)/y$ is equivalent to no escape and remains open. For a record cycle of period $p$ with next record at length $P$, one source maximizes the slopes to every cycle vertex among all starts entering within $P-p$ steps.

The [sum of squared maximal balance weights](results/collatz-3x-plus-1/flux.md), one per escaping component, equals the infimum of a total deficit over finite supports. First exits give strictly decreasing upper bounds and an exact maximum over all paths ending above a height cutoff. Whether the sum vanishes remains open.

For $a=\log_2 3$ and arbitrarily large $x=2^k-1$, [two odd runs](results/collatz-3x-plus-1/excursions.md) give a shortcut height above $(x+1)^a k^{a-1}/12$. Thus a uniform power bound on excursions would require an exponent strictly greater than $a$. These climbs do not imply escape.

For the [smallest relative value in the first $\lfloor\log_2 x\rfloor$ shortcut steps](results/collatz-3x-plus-1/descent.md), the weighted moment series has an exact convergence region. The critical exponent for starts with no strict drop is $h=H_2(\log_3 2)<19/20$, including convergence at $h$.

The [critical tail and the integer descent test](results/collatz-3x-plus-1/descent-sieve.md) have different rates. At the critical exponent the tail from $2^k$ has order $1/\sqrt{k+1}$. A rational test gives a geometric bound for untested blocks. Collatz holds exactly when for arbitrarily large integers $b$ some test certifies all positive starts below $2^{b+1}$.

The [summable interval bound](results/collatz-3x-plus-1/occupancy.md) controls the number of different states of a shortcut orbit in any interval of length $D$. Uniformly over starts and interval locations this count is $o(D^h/(1+\lfloor\log_2 D\rfloor)^{1/4})$.

For $k\le d$, a [forward scan](results/collatz-3x-plus-1/linear-scan.md) of starts below $2^k$ computes the part of the depth-$d$ harmonic sum contributed by terms above $2^{-k}$. For $F(x)=3x+2^{\nu_2(x)}$ it would suffice to prove $1000\,3^d d\le1039 F^d(x)$ whenever $d=2^j$, $j\ge14$, $d/5<x<d/2$ and $x\equiv3\bmod4$. This inequality is open.

Let $y_d$ be the odd part of the minimum of $F^d(x)$ over positive starts. The [minimum return criterion](results/collatz-3x-plus-1/minimum-returns.md) says every positive orbit repeats exactly when every tail of $(y_d)$ contains ten occurrences of one value. For the full conjecture it would suffice to find one value occurring at least $D/163$ times in the first $D$ terms for arbitrarily large $D$. The value may depend on $D$. This frequency remains open.

The [first-visit equation](results/collatz-3x-plus-1/delay.md) gives the ordinary time from the positions of the odd shortcut inputs. A separate threshold using their count through time $s$ gives a certified interval when it is first crossed. Whether every start crosses remains open. Even among starts of the same binary length with identical low bits, the differences between finite first-visit times can grow linearly in the number of free bits.

The [comparison of paths to a common target](results/collatz-3x-plus-1/contacts.md) gives exact recurrences for first visits on arithmetic progressions. For every $n\ge0$, $64n+15$ reaches 1 if and only if $54n+13$ does. When they reach 1, the first start takes eight more ordinary steps. We also give a necessary slope test for the least possible counterexample. Every fixed test leaves some residue classes.

For a positive start $x$ that first reaches 1 after $d$ odd inputs, the [exact ordinary time](results/collatz-3x-plus-1/residue.md) is $\lceil\log_2(x6^d)\rceil$. The proof bounds the terminal residue strictly below 2 in Lean. With $u_s$ the odd count in $s$ shortcuts, the update $j\mapsto u_{\lceil\log_2(x3^j)\rceil}$ is nondecreasing. Iteration from zero stabilizes exactly on repeating orbits. A stable value predicts the first visit to 1 or certifies a nontrivial cycle if that visit fails. Whether every positive start stabilizes at a visit to 1 remains open.

For any finite family of disjoint positive cycles with $U$ odd inputs in total, the [sum of the ordinary periods](results/collatz-3x-plus-1/joint.md) is $\lceil\log_2 6^U\rceil$. The family may include the cycle of 1. On a simple prefix with inputs at least 16384, at time $s=\lceil\log_2(x3^j)\rceil$ the odd count is exactly $j+\lfloor\log_3(2T^s x)\rfloor$. For a given positive start this identity holds for every $j\ge0$ exactly when the orbit escapes. The universal question remains open.

For $v_i=T^i x$, the [leading ternary position](results/collatz-3x-plus-1/rounding.md) of $\lfloor(2^t v_t/x)^2\rfloor$ gives twice the number of odd inputs when $v_0,\ldots,v_{t-1}$ are distinct and greater than 1. If the first odd position occurs at $s$, the position four shortcuts later distinguishes a visit to 1 from a nontrivial cycle. The reading at $\max(0,s-3)$ recovers the first-visit time in the terminating case. Escape is equivalent to even positions at every time. A finite stretch of even positions leaves this question open.

Two [leading ternary digits](results/collatz-3x-plus-1/trits.md) equal to 2 four shortcuts apart recognize the states 2 and 8. Their first occurrence gives the exact first-visit time from the preceding digit counts and the initial ternary length, with $1,2,4$ handled separately. A hypothetical counterexample shares its first 12,078 leading digits and any fixed number of initial parities with starts of every sufficiently late first-visit time. This leaves the conjecture open.

Every counterexample would yield one at the minimum of a [palindrome of leading digits](results/collatz-3x-plus-1/palindromes.md) of length $q\ge12079$. Only strict lower records of $2^q/3^{\lfloor\log_3(2^q)\rfloor}$ can occur as minimal obstructions. Each such length gives at most one word and $O(q^2\log q)$ candidate pairs of minimum and position. The length-46 word gives an exact first-visit forecast from the initial ternary length and all observations through offset 61 from the occurrence, inclusive. Neighbours 1455 and 1456 prove this offset optimal. The reduction leaves unbounded record lengths to consider.

The [first-mismatch rule](results/collatz-3x-plus-1/mismatch.md) selects a minimal palindrome of length at least 5 in a polynomial number of shortcuts and restarts at its exit. The resulting lengths contain 5 exactly when the orbit reaches 1. They are unbounded exactly on escape. A nontrivial cycle is equivalent to some positive record $p>1$ having all of the first $\lceil p/2\rceil$ lengths strictly between 5 and $p$. Whether every positive start produces a 5 is open.

For the [binary readings](results/collatz-3x-plus-1/binary-readings.md) $B_d$, the first index $d$ with $B_{d+3}=B_d+6$ gives the number of odd inputs before the first visit to 1. The ordinary time is $B_d+d$. At every depth $d$, two consecutive starts can agree through index $d+2$ and differ on whether the first visit uses exactly $d$ odd inputs. Other intervals of arbitrary length share an entire infinite sequence of readings. Whether the equality occurs for every positive start remains open.

For $L\ge2$ consecutive starts, the fraction of residues modulo $2^t$ that have not [synchronized](results/collatz-3x-plus-1/synchronization.md) in both state and odd count by $t$ shortcuts has order $\min(1,\log L/\sqrt{t+1})$, uniformly in $L,t$. In every interval of $N$ positive starts, a proportion tending to one begin blocks sharing all binary readings and first-visit tests whenever $\log L=o(\sqrt{\log N})$. The bound allows exceptional starts and leaves the conjecture open.

For each integer $q\ge1$ and all sufficiently large $n$, there is a [common time](results/collatz-3x-plus-1/biased-fusion.md) $t$ with $t^q\le n^{q+1}$ such that every residue modulo $2^n$ extends to a class modulo $2^t$ where $2^n$ consecutive starts synchronize. If $n^{q+1}\le\min(d^q,w^q)$, a class can also be chosen with exactly $d$ odd and $w$ even inputs at time $d+w$. The choice of higher bits leaves open whether a given start reaches 1.

For every $b\ge128$ there are [common inverse clocks](results/collatz-3x-plus-1/bounded-routing.md) of total shortcut time $O(b(\log b)^J)$ for some absolute $J$. From any positive target prime to three, strictly increasing inverse steps with exponents from 2 to 108 reach every class modulo $3^b$. For each fixed integer $q\ge1$, all sufficiently large $n$ and all $d$ with $n^{q+1}\le d^q$, at least $2^{\lfloor d/165\rfloor}$ disjoint intervals of $2^n$ consecutive starts first reach any such target together from above at ordinary time $3d$ with exactly $d$ odd inputs. The left endpoints can all have any prescribed residue modulo $2^n$. This leaves convergence for arbitrary starts open.

A [linear synchronization bound](results/collatz-3x-plus-1/linear-synchronization.md) gives a common time $t=Kn$ for every $n\ge1$. Each choice of the low $n$ bits extends to a class modulo $2^t$ on which $2^n$ consecutive starts merge in state and odd count. The minimum common odd count is therefore of order $n$. Blocks sharing both infinite digit sequences occur in every interval of length polynomial in the block width. For simultaneous first arrivals at a prescribed target prime to three, the sufficient odd count improves to $d\ge Cn(\lfloor\log_2 n\rfloor+4)^J$ for absolute $C,J$. These statements concern selected starts.

The [linear inverse routing bound](results/collatz-3x-plus-1/linear-routing.md) gives common shortcut time $O(b)$ with every inverse exponent between 2 and 108. For each fixed positive target $z$ prime to three, some $C_z\ge1$ works for all $n\ge1$ and $X\ge2^{C_z n}$. Inside $(X,2X)$, for each chosen left residue modulo $2^n$, more than $X^{1/71}$ disjoint blocks of $2^n$ consecutive starts first reach $z$ together from above within $8\lfloor\log_2 X\rfloor$ ordinary steps. One pair of clocks works for every residue. A single counterexample would force such blocks of nonconvergent starts at every large scale. A finite count test expresses the remaining open condition.

The [synchronized partner spectrum](results/collatz-3x-plus-1/spectrum.md) counts $1\le y<B2^k$ with $F^k(y)=2^kF^k(n)$ for $F(x)=3x+2^{\nu_2(x)}$. Call this count $C_n(B,k)$. Collatz is equivalent to $C_n(n+1,k)\le(k+1)(1+C_n(n,k))$ for arbitrarily large $k$ at every $n\ge5$. At cutoff $2n$ the count grows at most polynomially exactly on eventually periodic orbits, and at least as $2^{\lfloor k/5\rfloor}$ on escape. A visit to one determines the exact growth degree at every cutoff. Convergent examples can violate the comparison over arbitrarily long intervals. The general recurrence of the inequality remains open.

For $F(x)=3x+2^{\nu_2(x)}$, a [dyadic drop](results/collatz-3x-plus-1/dyadic-minima.md) means $F^d y=2^kF^d n$ for some positive integer $y<2^k n$. The least possible $y/2^k$ at depth $d$ is attained with $k=3d$ and eventually stops changing as $d$ increases. Collatz is equivalent to a drop at some depth for every odd $n>1$. Among any $2^{33j}$ consecutive positive integers at most $2^{32j}$ odd starts survive through depth $20j$, for every $j\ge1$. Each surviving progression at any positive depth also contains copies of the entire first-visit problem that drop at the next depth. The universal drop condition remains open.

For the [inverse correction](results/collatz-3x-plus-1/increments.md), let $V_d(z)$ be the largest $z-3^d x/2^t$ among shortcut paths from $x$ to $z$ with $d$ odd inputs in $t$ steps. Set $A(z)=V_z(z)/z$ for $3\nmid z$ and zero otherwise. Every new shortcut cycle would have a maximum $z>2$ with $z\bmod18\in\{2,8\}$ and $A(z)>3/7$. Every such test success proves periodicity. An escape from $x$ forces $A(z)\ge1/(32x)$ somewhere in each window $B<z\le(3B+1)/2$ with $B\ge x$. Lean proves convergence of $V_d(z)$ at each fixed unit target. Decay of $A(z)$ and exclusion of further cycles remain open.

For [moving inverse depths](results/collatz-3x-plus-1/moving-depths.md), write $y_i=T^i n$ and let $u_i$ count the preceding odd inputs. On escape $V_{d_i}(y_i)/y_i\to0$ exactly when $u_i-d_i\to+\infty$. If $d_i-u_i\to+\infty$, the fractions have one common positive limit. The same limit occurs at depth $\lceil13y_i^{19/20}\rceil$ on records. A finite certificate at bound $B$ uses one inverse depth $D+1$ with $D=\min(B,\lceil15B^{19/20}\rceil)$ and checks returns through time $D$ at potential cycle maxima. Success bounds the first visit by $D$ shortcuts for every start in the certified range. Existence of certificates for all ranges remains open.

On any escape, [a profile indexed by all integer offsets](results/collatz-3x-plus-1/profiles.md) approximates the complete row of inverse corrections uniformly in depth after translation by the odd count. For $3\nmid n$, Lean also bounds its total variation. At nonperiodic targets tending to infinity, the set of limits over all depth choices is countable, with only finitely many accumulation points above each positive threshold. Ruling out all positive limits would exclude escape.

For odd-to-odd paths with one or two halvings per odd input, [the first possible loss of optimality](results/collatz-3x-plus-1/histories.md) occurs at 20 odd inputs. The [complete list](results/collatz-3x-plus-1/short-classes.md) consists of four progressions. Each start first meets its predecessor at ordinary step 51 or 52. Convergence on any tail of just one progression is equivalent to Collatz. At every target prime to three, a single infinite inverse path attains the limiting correction.

A [return above $2^{71}$](results/collatz-3x-plus-1/near-returns.md) in at most a trillion ordinary steps has only eleven possible pairs of operation counts. A least counterexample in $[2^{71},2^{75})$ would rise above twelve times its start by step 120, using [two finite searches](results/collatz-3x-plus-1/four-window-search.md) as external input. [Long initial rises](results/collatz-3x-plus-1/long-runs.md) can delay visits from smaller starts by arbitrarily many steps even on paths reaching 1. All 125,829,120 starts congruent to $-1$ modulo $2^{48}$ in that interval reached 1.

Each [shortcut block](results/collatz-3x-plus-1/queries.md) from $x>0$ to $y=T^{\lceil\log_2 x\rceil}x$ has exactly $\lfloor\log_3(2y)\rfloor$ odd inputs. This gives a finite first-visit test for any ordinary deadline. The [inverse formula](results/collatz-3x-plus-1/census.md) counts starts with prescribed shortcut time and odd count from a single period of recurrence data. For any fixed integer $q\ge1$ the counts for $k$ shortcuts, $1\le d\le k^{1-1/q}$ odd inputs and targets prime to three are [uniformly asymptotic](results/collatz-3x-plus-1/sparse-counts.md) to $\binom{k}{d}/(2\cdot3^{d-1})$ as $k$ grows.

Every positive start $x$ can be assigned a [disjoint pair of consecutive starts](results/collatz-3x-plus-1/pairs.md) whose first visits take exactly 13 more ordinary steps than that of $x$. If $x$ never reaches 1, neither member does. Thirteen is the least uniform shift. More generally, [intervals of any fixed length](results/collatz-3x-plus-1/layers.md) admit a common shift even with the first member in any prescribed residue class. These results leave the conjecture open.

Five consecutive starts first reach 1 together with three odd inputs exactly when the left endpoint $x$ and ordinary time $D$ satisfy $27x+170=2^{21+18j}$ and $D=24+18j$ for an integer $j\ge0$. A [meeting bound](results/collatz-3x-plus-1/coalescence.md) gives a finite test for the minimum odd count at any interval length. The [exact count](results/collatz-3x-plus-1/window-counts.md) of intervals with fixed shortcut and odd counts is eventually polynomial on each time residue. Neither result gives a universal first-visit deadline.

For each fixed $0<c<1$ and all sufficiently large odd counts $d$, [neighbours can stay apart](results/collatz-3x-plus-1/late-meetings.md) for $\lfloor c d\lfloor\log_2 d\rfloor\rfloor$ shortcuts and still first reach 1 together with exactly $d$ odd inputs each. Such pairs occur at every sufficiently late ordinary time depending on $d$. The least uniform meeting deadline is at most $(d+1)^2$. A [subquadratic bound](results/collatz-3x-plus-1/gap-bound.md) uses the rational subspace theorem as an explicit Lean hypothesis. The same report gives an unconditional test for a neighbour's first visit when one clock is known and the input is large enough for the prefix test.

The [cycle lengths report](results/collatz-3x-plus-1/periods.md) proves zero upper Banach density for the set of least periods of positive cycles. The [stronger window estimates](results/collatz-3x-plus-1/windows.md) give at most $203H^{95/108}$ distinct least periods in every interval of $H$ consecutive integers. The exponent improves to $19/39$ for $H\le2^{4000}$ and on arbitrarily long finite ranges of lengths. An [integer certificate for two logarithms](results/collatz-3x-plus-1/approximations.md) supplies the finite range.

The [odd frequency bound](results/collatz-3x-plus-1/frequencies.md) limits the number of distinct fractions $u/p$ on positive cycles to $188H^{19/39}$ when their reduced denominators are at most $H\ge1$. Here $u$ counts odd inputs over the least shortcut period $p$. The bound does not require $p\le H$.

The [ternary prefix report](results/collatz-3x-plus-1/phases.md) proves that if the odd states of a positive cycle lie within a factor of nine, its least shortcut period and odd count over that period are coprime. A [translated interval bound](results/collatz-3x-plus-1/intervals.md) limits the total excess of the common divisors in any fixed band.

The [prefix identities](results/collatz-3x-plus-1/prefixes.md) compare different cycles. Cycles whose odd states all lie in one common interval $[m,M]$ with $M<9m+2$ have identical least shortcut periods and odd counts. For a fixed bound below nine on the ratio of largest to smallest odd state in each cycle, any interval of length $H\ge1$ contains only $O(1+\log H)$ distinct least periods.

The [synchronized preimage report](results/collatz-3x-plus-1/partners.md) studies $F(x)=3x+2^{\nu_2(x)}$ on positive integers. For $n>0$, reaching 1 is equivalent to $F^{4s}(2^{4s}n)=F^{4s}(y)$ for some integers $s>0$ and $y\ge2^{5s}n$. The ordinary orbit escapes to infinity exactly when the largest preimages of $F^d(2^d n)$ under $F^d$, divided by $2^d$, remain bounded as $d$ increases.

The [inverse time bound](results/collatz-3x-plus-1/routing.md) removes the preliminary doublings from the test for reaching 1. For every $n>0$ it suffices and is necessary that $F^{4s}(n)=F^{4s}(y)$ for some integers $s>0$ and $y\ge2^s n$. When the orbit reaches 1, the number of these witnesses grows at least exponentially for all sufficiently large $s$.

The [preimage error report](results/collatz-3x-plus-1/frontier.md) identifies a common exponential rate $R$ for $2^{W_d}$ and the maximum error on any interval of $2\cdot3^{d-1}$ consecutive doublings of any fixed positive start. Here $W_d$ is the least time sufficient to reach every target prime to three with $d$ odd inputs. It proves $2^{110/67}\le R\le 2^{419/210}$. The exponent of the doubling that gives a large error can vary with the depth.

The [saving test](results/collatz-3x-plus-1/savings.md) gives another equivalent formulation. For every positive $n$, ask for integers $s,y>0$ with $F^{420s}(n)=2^s F^{420s}(y)$. A least counterexample would have no such witness. One can [prescribe both ends](results/collatz-3x-plus-1/binary-ends.md) of the binary expansion of the tested starts with a fixed delay in $s$. Each finite profile also occurs on starts reaching 1.

On a hypothetical escaping trajectory, [classes with no even partner](results/collatz-3x-plus-1/primitive.md) satisfy two summability estimates. Every leading binary block occurs with bounded gaps in odd depth along the forward sequence of these classes.

The [binary block test](results/collatz-3x-plus-1/families.md) lets us prescribe both ends of the witness $y$ in the criterion $F^{4s}(n)=F^{4s}(y)$ with $y\ge2^s n$. For a start reaching 1 the possible positive integers $s$ then have bounded gaps. Its [two-position construction](results/collatz-3x-plus-1/positions.md) covers all units modulo $3^{a+2}$ by $3\cdot2^i+2^j$ with $0\le i<j$ and $j=O(3^{2a/3})$.

The [consecutive partner theorem](results/collatz-3x-plus-1/fusion.md) allows a whole interval of witnesses in the binary block test. For every positive target prime to three, we can also construct disjoint intervals of starts with prescribed lengths and trailing residues of the initial members. All their members first reach the target from above at one common time. At fixed interval data this has the same critical exponential rate in the odd count as the unrestricted inverse problem.

For each integer $k\ge1$, a [Fourier estimate](results/collatz-3x-plus-1/mixing.md) gives a common time of $O_k(3^{a/k})$ shortcuts to reach any positive target prime to three from any prescribed residue modulo $3^a$. The number of odd inputs is fixed at $2^{k+2}-2k-4$, independently of $a$.

In the [saving test on a progression](results/collatz-3x-plus-1/progressions.md), the start and witness can both be restricted to any one prescribed residue class. At an individual $n>0$, reaching 1 is equivalent to $F^{420s}(n)=2^sF^{420s}(nq)$ for some positive integers $s,q$. The existence of such witnesses for all starts remains open.

The [local products report](results/collatz-3x-plus-1/products.md) proves an explicit bound for the number of ordered representations of any product on a high segment of an odd trajectory. It depends only on the number of factors once the height hypothesis holds.

[Rust and Metal experiments](tools/collatz-search/) provide shared range assignments, exact trajectory checks, and cycle screening on Apple Silicon.

## Verify the OEIS result

From a clone with [Elan](https://lean-lang.org/install/) and Python 3 installed, run the following commands. The repository pins Lean and Mathlib to version 4.36.0.

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Data.Fintype.BigOperators Mathlib.Tactic.FinCases Mathlib.RingTheory.PowerSeries.Basic Mathlib.Tactic.Ring Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.Tactic.FieldSimp Mathlib.Tactic.LinearCombination
lake build
lake env lean results/oeis-a250346/Audit.lean
lake env leanchecker ConjectureLab.ShiftedArrays
lake env leanchecker ConjectureLab.ShiftedArraysSeries
python3 results/oeis-a250346/verify.py
```

The Python check runs offline. To compare against the 210 published values, download the [OEIS table](https://oeis.org/A250346/b250346.txt) and pass its path to the script with `--b-file`.

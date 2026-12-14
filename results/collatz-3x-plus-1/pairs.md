# Thirteen extra steps for two consecutive starts

For every positive integer $x$ there is a pair $f(x), f(x)+1$ of
positive integers with the following property. For either member $w$,
its first visit to 1 occurs at ordinary time $D$ **if and only if**
$x$ first visits 1 at some time $N$ with $D=N+13$. In particular, if
$x$ never visits 1, neither member visits 1.

The constant 13 is the **least possible uniform shift**, even without
requiring disjointness. At 13 a single function works for all $x$,
the pairs are disjoint and both entries of the [first clock](queries.md)
translate by fixed amounts, 11 shortcuts and 2 odd inputs. With
$F(x)=3x+2^{\nu_2(x)}$ we also have

$$
f(x)\equiv4\pmod8,\qquad 96x\le f(x)<f(x)+1\le304x,\qquad
F^3(f(x)+i)=2^{11}F(x)\quad(i=0,1).
$$

[Uniform matching](../../ConjectureLab/CollatzQueryThirteen.lean) ·
[Optimality](../../ConjectureLab/CollatzQueryOptimal.lean)

## Why smaller constants fail

The complete layer at ordinary time 12 consists of

$$
17,\ 96,\ 104,\ 106,\ 113,\ 640,\ 672,\ 680,\ 682,\ 4096.
$$

It contains no consecutive integers. Start the backward recurrence
at $\{1\}$, taking $2y$ and also $(y-1)/3$ when $y\equiv4\bmod6$ and
$y>4$. The strict cutoff removes the return from 1. The Lean kernel
checks the finite list after the recurrence is proved exact.
Any proposed nonnegative shift $C\le12$ fails at $x=2^{12-C}$.
For $C>13$ one may apply the shift of 13 to $2^{C-13}x$. Thus the
possible uniform ordinary shifts are exactly $C\ge13$.

## Why thirteen suffices

Both $8q+4$ and $8q+5$ reach $3q+2$ in three shortcuts with one odd
input. We use the [inverse counts](census.md) to find enough such
intermediate points. Write $C(k,y)=C_1(2;k,2,y)$, the number of
sources congruent to 2 modulo 3 reaching $y$ in $k$ shortcuts with
two odd inputs. We need

$$
A(k,1,y)\le C(k+8,y).
$$

For a unit $y$, the period and stride formulas give
$C(l+18,y)\ge C(l,y)+l$. Indeed the change in $A(l,2,y)$ is
$A(18,2,y)+3l$, and the change in $C$ is one third of it.
For $0\le i<9$ the kernel checks $C(2i+9,y)\ge i+1$ for all 18
units modulo 27 using the exact inverse recurrence. The stride then
proves this for every $i\ge0$. This suffices for odd $k=2i+1$ since
$A(k,1,y)\le i+1$. For $k=2i+2$ use the even last step from $2y$
and $A(k,1,y)=i+1$. At $k=0$ or for $3\mid y$ the left side vanishes.
[Recursive evaluator](../../ConjectureLab/CollatzQueryEvaluate.lean) ·
[Capacity](../../ConjectureLab/CollatzQueryPairs.lean)

Suppose $x$ is not a power of two. Write $F(x)=2^k y$ with $y$ odd.
If $y=1$, decrease $k$ by two and take $y=4$ instead. This stops
the path after one odd input at a target above 2. Match the sources
of each $(k,1,y)$ injectively to the intermediate points just counted.
Prepend the common three shortcuts. Both members now reach $y$ in
$k+11$ shortcuts with three odd inputs. A path to a target above 2
cannot have visited 1. The common continuation gives the claimed
shift of the first clock, including equivalence of reachability.

For $x=2^j$ take a one-odd path of length $j+6$ to 4 from a source
congruent to 2 modulo 3. Such a path exists since six steps cover
all three source classes. Prepending the same pair and appending
$4,2,1$ yields the clock $(j+11,2)$.
[Matching](../../ConjectureLab/CollatzQueryMatching.lean) ·
[Canonical target](../../ConjectureLab/CollatzQueryCanonical.lean)

For a path with labels $(k,d)$ to $y$, the restored image is
$F^d(x)=2^k y$. This gives the stated image identity in the first
case. In the power-of-two case continue around the cycle of 1 for
one more odd input on both sides. The identity and
$3u\le F(u)\le4u$ give the size bounds. For sources other than
powers of two the image $2^{k+11}y$ determines $k,y$ uniquely under
the convention on $y$. Power-of-two inputs have output odd count
exactly two at the first visit, which excludes any overlap with the
first case. Distinct left endpoints are all 4 modulo 8. This proves
disjointness across the entire domain.

## A concrete choice of the matching

Lean proves existence using a finite injection in each fibre.
The [Python implementation](verify_pairs.py) chooses a particular
injection by rank. It uses only the first odd step of $x$.

For a nonpower, the one-odd positions $j$ satisfy
$3x+2^j=2^k y$, $0\le j<k$. They have fixed parity, so the
zero-based rank is $\lfloor\nu_2(x)/2\rfloor$. Order the two-odd
positions lexicographically by $(u,v)$ with $0\le u<v<k+8$. The
intermediate point $w$ must satisfy

$$
9w=2^{k+8}y-3\cdot2^u-2^v,\qquad 9w\equiv18\pmod{27}.
$$

The congruence selects a single class of $v$ modulo 18 for each $u$.
These integral solutions are positive since $y\ge3$. Reducing the
equation at the two powers of two verifies the prescribed odd positions.
Select the position pair of the same rank. For $x=2^j$ instead solve
$3w=2^{j+6}4-2^u$ with $3w\equiv6\bmod9$ and $0\le u<6$.
In both cases $f(x)=8\lfloor w/3\rfloor+4$.

| $x$ | $f(x)$ | $f(x)+1$ | First ordinary time of $x$ | Time of both outputs |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 212 | 213 | 0 | 13 |
| 27 | 6212 | 6213 | 111 | 124 |
| 1723519 | 392196396 | 392196397 | 556 | 569 |

## Consequences for hypothetical counterexamples

Suppose a positive $x$ never reaches 1. All odd inputs on each of
the three trajectories are then at least 16384. Each restored
step has growth factor between 3 and $49153/16384$. Applying these
bounds to the image identity narrows the location of **each** output
$w$ to

$$
227541x<1000w<227561x.
$$

Let $M(X)$ count the positive starts at most $X$ that never visit 1.
Let $P(X)$ count left endpoints $z$ of pairs of such starts, both
at most $X$, satisfying $z\equiv4\bmod8$ and $2^{11}\mid F^3(z)$.
These counts use an infinite-time predicate. The injection gives

$$
M(X)\le P(228X).
$$

If $M(X)>0$, there is some $0\le j\le228X$ such that at
$Y=228^j X$ one has $M(Y)<229P(Y)$. Otherwise iteration would give
$229^j\le M(228^j X)\le228^j X$, impossible at $j=228X$ by
$(1+1/228)^j\ge1+j/228$. Thus the eventual bound $229P(X)\le M(X)$
is equivalent to the conjecture. It is open. This argument gives a
relative count among misses, with no claim of positive density among
all integers.

The [general interval translation](layers.md) also shows that a single
counterexample would give arbitrarily long intervals of counterexamples
arbitrarily far out, with their left endpoints in any prescribed
residue class. One can first multiply the original input by any power
of two. In particular, an eventual finite bound on gaps between starts
reaching 1 would suffice to prove the conjecture.
[Locations and gaps](../../ConjectureLab/CollatzQueryMisses.lean) ·
[Relative count](../../ConjectureLab/CollatzQueryCrowding.lean)

## A finite test

Define $M_B,P_B$ by replacing nonarrival with no visit through ordinary
step $B$ inclusive, using the same marks. The unconditional size bound
and shift give $M_B(X)\le P_{B+13}(304X)$. If $X<2^J$ and for every
$1\le j\le J$ we have

$$
608P_{B+13j}(304^j X)\le M_{B+13j}(304^j X),
$$

then every positive start through $X$ reaches 1 by $B$. Iteration gives
$608^J M_B(X)\le304^J X$, so the nonnegative integer $M_B(X)$ is at most
$X/2^J<1$ and must vanish. The existence of such $B,J$ for every
$X$ is equivalent to Collatz. For the forward implication one can
take $J=X$ and a common deadline for all starts through $304^X X$.
The converse uses the finite test. No uniform construction of these
deadlines is known here. The cutoffs make direct enumeration expensive.

For example $(M_{110}(27),P_{110}(27))=(1,0)$ and
$(M_{123}(8208),P_{123}(8208))=(2028,9)$. The first enlarged cutoff
fails the required inequality. The remaining start 27 actually reaches
1 at 111. A failed test does not imply a counterexample.
[Pending starts](../../ConjectureLab/CollatzQueryLate.lean) ·
[Finite test](../../ConjectureLab/CollatzQueryTest.lean)

## Reproduction

```sh
python3 results/collatz-3x-plus-1/verify_pairs.py 1 27 1723519
python3 -B -m unittest discover -s results/collatz-3x-plus-1 -p test_pairs.py
```

The [tests](test_pairs.py) use ordinary trajectories, the full inverse
recurrence for small layers and a separate tree for the capacity checks.
See [library verification](choices.md#reproduction) for Lean.

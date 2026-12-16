# Four losses at depth 20 and the limits of a finite check

Write $C$ for the ordinary Collatz map. Its shortcut $T$ combines an odd
step and the following halving. A gap counts the halvings from one odd
input to the next. A short gap has length one or two.

The [first loss theorem](histories.md#short-gaps) gave one example at
depth 20 and excluded losses at all smaller depths. We classify every
loss at depth 20, identify its only smaller partner on a common scale,
and determine the first ordinary meeting time. We also show why checking
the rest of **one** of these progressions would settle Collatz.

## The complete list

Consider a path from odd $x$ to odd $z$ in $t$ shortcuts with 20 short
gaps. A loss means that some $T^s u=z$ with 20 odd inputs satisfies
$2^t u<2^s x$. The competing path can have arbitrary gaps.

Each row describes all triples

$$
x=a+2^{t+1}j,\qquad z=c+2\cdot3^{20}j,\qquad j=0,1,2,\ldots
$$

| $a$ | $t$ | $c$ | Last gap | First simultaneous meeting of $x,x-1$ in ordinary steps |
| ---: | ---: | ---: | ---: | ---: |
| 389087225 | 34 | 78968197 | 2 | 52 |
| 8979021817 | 33 | 3644720795 | 1 | 52 |
| 7975731193 | 32 | 6474939905 | 1 | 51 |
| 12270698489 | 33 | 4980862153 | 2 | 51 |

The [four-row theorem](../../ConjectureLab/CollatzShortRows.lean)
proves both directions. In particular the smallest losing start is
$389087225$. Every strictly better path satisfies
$2^t u=2^s(x-1)$. With an odd competitor this forces
$u=(x-1)/8$ and $s=t-3$. The even start $x-1$ prepends three halvings
to that path. Equivalently, at every denominator $2^k$ the only
[dyadic partner](dyadic-minima.md) strictly below $x$ is represented
by $2^k(x-1)$.

### Why the list is exhaustive

The [backward comparison](histories.md#why-the-certificate-covers-arbitrary-inputs)
uses $pv=qy+D$ for the two current endpoints. We also retain the affine
relation $pz=My+E$ for the reference suffix. Removing a reference gap
$g$ replaces $(M,E)$ by $(3M,2^gE+M)$. The cutoff bounds all longer
competing gaps. An identical pair of endpoints at equal scales reduces
to optimality through depth 19.

With one odd input left, the finite certificate permits a strict
improvement only if $p=4q$, $D=q$ and either

* $2^{31}\mid p$ and $E=6558925639$, or
* $2^{30}\mid p$ and $E=6014141255$.

The first gaps of the reference and odd rival must then be two and
one. Substituting $3x+1=4y$ yields
$4pz=3^{20}x+4E+3^{19}$. Cancelling the odd coefficient gives precisely
the two possible classes below. For each class the first 19 gaps are
short, and the nineteenth odd endpoint is $m$.

| Class | $x$ for $i\ge0$ | $m$ | Indices with last gap 1 | Indices with last gap 2 |
| --- | --- | --- | --- | --- |
| A | $389087225+2^{33}i$ | $105290929+2\cdot3^{19}i$ | $i$ odd | $i\equiv0\bmod4$ |
| B | $3680763897+2^{32}i$ | $1992103669+2\cdot3^{19}i$ | $i$ odd | $i\equiv2\bmod4$ |

The last two columns follow by testing $3m+1$ modulo eight. All other
indices have a longer final gap. The full classes A and B still give a
first dyadic drop at 20 in that case.

[Scan](../../ConjectureLab/CollatzShortScan.lean) ·
[Last comparison](../../ConjectureLab/CollatzShortLast.lean) ·
[Soundness](../../ConjectureLab/CollatzShortComparison.lean) ·
[Partners and first drop](../../ConjectureLab/CollatzShortClasses.lean)

## What a verified interval buys

Three ordinary steps before the meeting the starts $x,x-1$ respectively
reach $4m,4m+1$. Here $m$ is odd. The two continuations are

$$
\begin{aligned}
4m &\to 2m \to m \to 3m+1,\\
4m+1 &\to 12m+4 \to 6m+2 \to 3m+1 .
\end{aligned}
$$

The penultimate values differ. Determinism therefore rules out any
earlier equality at the same ordinary time. The meeting occurs at step
52 in A and 51 in B. A shortcut skips the intermediate value $4m$ on
the first path. Both starts have the same first-visit time to 1 whenever
either reaches 1.

Suppose every positive start below $H$ reaches 1. For $x$ in A or B,
$x=8u+1$ with $u$ odd. If $x\le8H$, then $0<u<H$. The neighbour
$x-1$ reaches $u$ by three halvings, so both neighbours reach 1.
The [Lean implication](../../ConjectureLab/CollatzShortClasses.lean)
takes the verification below $H$ as a hypothesis. The ordinary descent
$(3x+1)/4<x$ already holds in both classes since $x\equiv1\bmod4$.
The meeting gives the stronger reduction to a known start about one
eighth as large.

Using [Barina's published bound](https://doi.org/10.1007/s11227-025-07337-0)
$H=2^{71}$ gives this conclusion through $2^{74}$ on A and B.
In $[2^{72},2^{74})$ the four short rows have $1+2+4+2=9$ residues
modulo $2^{35}$, hence $9(2^{74}-2^{72})/2^{35}=3\,710\,851\,743\,744$
right endpoints. This leaves gaps in the [contiguous verification](README.md#how-far-the-computation-reaches).

One pair can be checked independently of that bound. Taking
$x=2^{72}+8979021817$ gives a first meeting at ordinary time 52.
Both starts first reach 1 at ordinary time 566. The certificate for
$x$ uses 375 shortcuts and 191 odd inputs.
[Ordinary meetings and the example](../../ConjectureLab/CollatzShortMeetings.lean)

## One more odd input can reach any target prime to three

Fix any one row and any positive $y$ with $3\nmid y$. Seek $j$ and
$r>0$ such that

$$
3(c+2\cdot3^{20}j)+1=2^r y.
$$

The powers of two run through all units modulo $3^{21}$ with
[period](../../ConjectureLab/CollatzUnitPeriods.lean) $P=2\cdot3^{20}$.
Thus $2^r y\equiv3c+1\bmod 3^{21}$ has one solution class modulo $P$.
Both sides are even, so

$$
j=\frac{2^r y-3c-1}{2\cdot3^{21}}
$$

is integral. Along the exponent class it exceeds every bound. The
corresponding pair reaches $y$ simultaneously in $t+r$ shortcuts with
21 odd inputs. When $y=1$ the ordinary first arrival is at $t+r+21$.
A short gap starting above 1 always ends above 1, so 21 is the minimum
possible odd count in these four rows.

For $y=1$ the least positive exponents for the rows in table order are
$6830355296$, $3308372980$, $6688645648$ and $6072368852$.
These numerical residues can be checked with modular exponentiation,
without expanding the starting values. The general proof uses existence
of the exponent class and needs none of the four numerical exponents.

~~~python
P = 2 * 3**20
for c, r in [(78968197, 6830355296), (3644720795, 3308372980),
             (6474939905, 6688645648), (4980862153, 6072368852)]:
    assert 0 < r < P and pow(2, r, 2 * 3**21) == (3*c + 1) % (2 * 3**21)
~~~

Finally take any positive $n$ and let $y$ be its shortcut value just
after the first odd input. This $y$ is prime to three. For every lower
bound on $j$ we can reach $y$ from a pair in the chosen row beyond
that bound. If every such right endpoint reaches 1, so does $n$.
Consequently convergence on **any tail of any one row** is equivalent
to the full conjecture. The individual terminating families above leave
that universal assertion open.

[First visits and equivalence](../../ConjectureLab/CollatzShortTails.lean) ·
[Axiom audit](Audit.lean) · [Reproduction](choices.md#reproduction)

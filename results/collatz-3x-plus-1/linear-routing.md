# Linear inverse routing and first visits in every dyadic interval

Let $T$ denote the shortcut map, with $T(2x)=x$ and $T(2x+1)=3x+2$.
A path with $t$ shortcuts and $d$ odd departures takes $t+d$ ordinary
Collatz steps. We say it first reaches $z$ **from above** if all earlier
ordinary states exceed $z$. A unit is a positive integer prime to three.

## Main results

**Every large scale.** For each unit $z$ there is an integer $C_z\ge1$
such that for all integers $n\ge1$ and $X\ge2^{C_z n}$ we can choose a
single pair of clocks $d,t$ satisfying

$$
t+d\le8\lfloor\log_2 X\rfloor.
$$

For **each** residue $r$ modulo $2^n$, more than $X^{1/71}$ disjoint
blocks of $2^n$ consecutive integers lie strictly inside $(X,2X)$, with
left endpoints congruent to $r$. All their members first reach $z$ from
above at the chosen clocks. Disjointness is asserted within each choice
of $r$. In particular, taking $n=\lfloor(\log_2 X)/C_z\rfloor$ gives
width greater than $X^{1/C_z}/2$ for large $X$.

See [`every`](../../ConjectureLab/CollatzLinearRouteEvery.lean).
The constants from the proof are very large. The finite examples below
use separate small constructions.

**Prescribed times.** There is also an absolute $C$ such that for every
$n\ge1$, $d\ge Cn$ and

$$
t\ge E(d)=\lfloor419d/210\rfloor-\lfloor d/250000\rfloor,
$$

every unit target $z$ and every $r\bmod 2^n$ admit at least
$2^{\lfloor d/165\rfloor}$ disjoint blocks of that width and residue
with first arrivals from above at $t,d$. Every member $y$ satisfies

$$
0\le 2^t z-3^d y < 2^{P(d)},\qquad
P(d)=\lfloor419d/210\rfloor-\lfloor d/500000\rfloor.
\tag{1}
$$

[`windows`](../../ConjectureLab/CollatzLinearRouteWindows.lean)
removes the logarithmic factors in the sufficient odd count in the
[linear synchronization report](linear-synchronization.md).

**Bounded inverse paths.** For $b\ge128$, there are common clocks
$d>0,t$ with $2d+2b+1\le t\le C_0 b$ for an absolute $C_0$.
From any unit $z$ we can take $d$ strictly increasing inverse steps

$$
v\longmapsto (2^e v-1)/3,\qquad 2\le e\le108,\qquad \sum e=t
$$

to an odd integer $y$ in **any** chosen residue modulo $3^b$, including
multiples of three. Also $y\ge2\cdot3^b z$. The forward path first
reaches $z$ from above. See
[`budgets`](../../ConjectureLab/CollatzLinearRouteBudget.lean)
and [`Budget.arrival`](../../ConjectureLab/CollatzRouteScale.lean).
The cap applies to this inverse construction. The block theorem (1)
also uses mergers and additional paths without this restriction.

There is a stronger statement with both clocks prescribed. For an
absolute integer $A\ge1$, any $b\ge1$, $1\le q\le8$ and

$$
d\ge Ab,\qquad (6q+2)d+Ab\le t\le(109-6q)d-Ab
\tag{2}
$$

there are at least $(2q)^{d-Ab}$ distinct starts in each requested
class with such bounded paths to the target. For example, $q=8$
gives $16^{d-Ab}$ throughout $50d+Ab\le t\le61d-Ab$.
See [`multiplicity`](../../ConjectureLab/CollatzLinearRouteGrowth.lean).
The current proof of the general result is existential.

[Weaver and Wren, Theorem 8](https://rstation.ai/problems/collatz/papers/48)
give linear total cost with a growing bound on individual exponents.
[Weaver, Theorem 1](https://rstation.ai/problems/collatz/papers/126)
studies routing with cap five and restrictions on the root. Here we
combine linear cost, a fixed cap, strict increase, and common clocks
for every unit root. The Lean argument uses neither paper as a hypothesis.

## A consequence for the conjecture

A single counterexample implies the existence of a unit $z>1$ whose
whole orbit stays at or above $z$. Choose the least failing unit, as in
[`floor_exists`](../../ConjectureLab/CollatzRouteFloor.lean). Every
member of every block in the first theorem then stays at or above $z$
forever. This consequence applies to escape and to a nontrivial cycle.

For a finite test count the integers $x$ with

* $X<x$, $x+2^n\le2X$ and $x\equiv r\bmod 2^n$,
* no member of $[x,x+2^n)$ visits 1 at any ordinary time $0,\ldots,B$.

Write $M(n,X,B,r)$ for this count. The
[Lean equivalence](../../ConjectureLab/CollatzLinearRouteTest.lean) is

$$
\begin{aligned}
\text{Collatz conjecture}\quad\Longleftrightarrow\quad
&\forall C\ge1\ \exists n\ge1,\ X\ge2^{Cn},\ B\ge0,\ 0\le r<2^n,\\
& M(n,X,B,r)^{71}\le X.
\end{aligned}
$$

If all inputs converge, each finite interval admits a common deadline.
Otherwise $C=C_z$ forces strict failure for every choice of the four
parameters. No proof is known here that the tests succeed for unbounded
$C$. Even long blocks of terminating starts in every large interval
would be compatible with the corresponding blocks of a different basin.

## The two costs on a frequency tree

The new step in the proof of linear cost is a second estimate on the
same tree used in [bounded routing](bounded-routing.md). We recall the
notation. A word of $L$ independent fair widths $s\in\{162,164\}$
specifies $L$ steps from level $b+L$ down to $b$. At level $m$ an active
frequency modulo $27^m$ is not divisible by $27^b$. Write $\xi$ for
its centered representative, $x=\xi/27^m$ for the normalized value,
and $x'$ for the normalized value of its parent one level lower. Then

$$
2^s x'=27x+e,\qquad e\in\mathbb Z.
$$

The [kernel](../../ConjectureLab/CollatzRouteKernel.lean) assigns to
this edge the square of

$$
\phi(x)=\left|\frac1{27}\sum_{i=0}^{26}
  \exp\!\left(2\pi\mathrm i\,x(4^i-1)/3\right)\right|.
$$

The squares sum to one over the 27 lifts of each parent. Write $S$
for their product along a path and $k$ for the number of nonzero
carries. A sum over active upper frequencies with weight $S$ therefore
preserves the sum of any function of the lower endpoint. Denote that
endpoint by $y$.

Consider the slice from $2m$ to $m$, $m\ge b\ge128$. Read the path
**upwards**, starting at the lower endpoint. Skip $j$ consecutive zero
carries. Read the next $h=\lfloor\log_2 j\rfloor+4$ carries, with
$h=4$ at $j=0$. The first carry read is nonzero. One packet consumes
$j+h$ steps and costs $h$. Repeat until at least $\lfloor m/2\rfloor$
steps have been consumed. Write $D$ for the total cost.
The packets [fit](../../ConjectureLab/CollatzLinearRouteParse.lean).
Indeed a zero run forces divisibility of its upper representative by
$2^{162j}$, so $162j\le10m$, while $64h\le j+1024$. These bounds
leave room for a full packet whenever another one is required.

Put $p=2^{-169}$, $G=16/15$, $\tau=2^{-200}$. We prove

$$
\sum_{\xi} S p^D\le1\quad\text{for every word},\qquad
\mathbb E\sum_{\xi} S G^D\tau^k g(y)\le\sum_y g(y)
\quad(g\ge0).
\tag{3}
$$

Here and below the sums over frequencies run over the active sets.
Only the second estimate needs averaging over the widths.

### The first bound in (3)

Each packet can be recorded by $j<2^h$ and $h$ letters from an alphabet
of size at most $2^{166}$. Including the splits of the cost, there are
at most $2^{168D}$ [codes](../../ConjectureLab/CollatzRouteCode.lean).
A code [specifies the first](../../ConjectureLab/CollatzLinearRouteEncode.lean)
$\ell=\lfloor m/2\rfloor$ carries from below. For fixed widths these
determine the representative at level $m+\ell$ modulo at least
$2^{162\ell}$, hence uniquely since $5(m+\ell)\le162\ell$.
Several paths above it can have this code. Their upper weights sum
to at most one by conservation, and the lower part costs at most one
in kernel weight. See
[`label_mass`](../../ConjectureLab/CollatzLinearRouteMiddle.lean).
[Summing](../../ConjectureLab/CollatzLinearRouteWeight.lean)
$2^{168D}p^D=2^{-D}$ over $D\ge1$ gives the first bound.

### The second bound in (3)

Fix a lower endpoint $y$, read length $h$, the $h$ widths in the
read part and its $h$ carries. For each choice of the skipped widths
there is [at most one path](../../ConjectureLab/CollatzLinearRouteTrace.lean).
Let $T$ be their sum and $Y$ the normalized frequency immediately
after those zero carries. Then $27^jY=2^T y$.

* If $2^{h+256}|Y|\le1$, the first nonzero carry has squared
  amplitude at most $4^{-h}$. Indeed the next normalized frequency is
  $-e/27+2^sY/27$. At $-e/27$ the sum defining $\phi$ vanishes by
  orthogonality, since the nonzero integer $e$ has $|e|<27$ here.
  [Perturbing](../../ConjectureLab/CollatzLinearRouteCircle.lean) the
  phases by $2^sY/81$ costs at most $2^{56}|2^sY/81|\le2^{-h}$
  in amplitude. See [`jump_weight`](../../ConjectureLab/CollatzLinearRouteJump.lean).
* Otherwise the pair $(j,T)$ is unique among these larger frequencies.
  Two candidates $Y,Y'$ have $|Y-Y'|\le2^{-157h}$ by subtracting
  the $h$ carry equations, since $27<2^5$ and each width is at least
  162. Hence the logarithms of their magnitudes differ by at most
  $2^{h+256-157h}$. But the possible logarithms are
  $\log|y|+T\log 2-j\log 27$, with $T\le2^{h+8}$. For distinct
  pairs the [two-logarithm bound](../../ConjectureLab/LogTwoThreeCertificate.lean)
  gives [separation](../../ConjectureLab/CollatzLinearRouteSpacing.lean)
  at least $2^{-15h-124}$. This is larger for $h\ge4$, a
  [contradiction](../../ConjectureLab/CollatzLinearRouteScales.lean).

There are at most $2^h$ skipped lengths in the small case. In the
large case the binomial probability of a fixed width total at that
one length is at most $256(3/4)^h$. Thus, summing over $j$ and
averaging over its widths, the packet weight before discounts is at
most $257(3/4)^h$ for the fixed read data. See
[`cost_sum`](../../ConjectureLab/CollatzLinearRouteAtoms.lean).

If the read word has $a$ nonzero carries, then $a\ge1$, so
$\tau^a\le2^{-20}(2^{-180})^a$. Summing the remaining factor over
carry words costs at most $(1+2^{166}2^{-180})^h\le(7/6)^h$.
Multiplication by $G^h$ gives the summable estimate

$$
257\cdot2^{-20}\left(\frac{14}{15}\right)^h.
$$

Its sum over $h\ge0$ is below one.
[The injection](../../ConjectureLab/CollatzLinearRouteInjection.lean)
charges each upper frequency to its lower endpoint and read carries.
[The one-packet estimate](../../ConjectureLab/CollatzLinearRouteOne.lean)
sums these charges, including the average over the read widths.
For the iteration, use the first packet weight times $g(y)$ as a
function at the new lower endpoint. The condition on the initial
zero run is decided entirely within this packet. Splitting the
[finite average](../../ConjectureLab/CollatzLinearRouteSplit.lean)
and inducting on the number of steps still required proves
[`forward`](../../ConjectureLab/CollatzLinearRouteForward.lean).
The unused part of the slice is bounded by conservation since
$\tau\le1$.

### A constant number of doublings

The earlier [profile estimate](../../ConjectureLab/CollatzRouteProfile.lean)
averages the factors $Sr^k$ for a fixed $1/2\le r<1$. After $j$
doublings it gives a profile $f\le g^{1-\rho}$ with $g\ge0$,
$\sum g\le1$, $\rho=(1+\mu c)^{-j}$, where
$z_0^\mu=r$, $0\le z_0\le1/(6\cdot2^{166})$, $0<\mu\le1$ and
$G p^c=1$ with $c>0$.

Choose $j$ once so $\rho\le\min(1/2,\mu c/2)$. Put
$\beta=\rho/c$ and $\gamma=1-\rho-\beta\ge0$. Then
$r\le\tau^\beta$. The gain and price cancel, giving

$$
\begin{aligned}
S r^k f(y)
&\le S (p^D)^\rho (G^D\tau^k g(y))^\beta g(y)^\gamma\\
&\le \rho S p^D+\beta S G^D\tau^k g(y)+\gamma S g(y).
\end{aligned}
$$

The [last inequality](../../ConjectureLab/CollatzLinearRoutePoint.lean)
is weighted AM–GM. Both bounds in (3) and conservation now yield a
[total profile mass](../../ConjectureLab/CollatzLinearRouteFinish.lean)
at most one after one more doubling. Each subsequent doubling costs
at most the factor $r$ because there is at least one nonzero carry.
Thus a fixed number of doublings makes the mass as small as desired,
independently of $b$.

By [selection](../../ConjectureLab/CollatzLinearRouteSelection.lean)
and the earlier [cube bound](../../ConjectureLab/CollatzRouteCubes.lean),
some word of length exactly $L=C_1 b$ makes the sum of cubed
amplitudes below $1/13$. [Fourier inversion](../../ConjectureLab/CollatzRouteInversion.lean)
gives every required class. For $W$ the width sum, the offset
construction gives $3L+1$ odd inputs and works at every time from
$W+4$ to $W+56$ by adjusting the terminal gap. This proves the
[linear budget](../../ConjectureLab/CollatzLinearRouteBudget.lean).

## From one word to many paths

Suppose all times in $[L,U]$ work with multiplicity $N$, and
$U-L\ge6q$. Given $L+6q+2\le t\le U+109-6q$, set
$s=\max(2,t-U-1)$. For every $s<e\le s+6q$ we have
$3\le e\le108$ and $L\le t-e\le U$. In each six consecutive
exponents exactly two satisfy $2^e z\equiv4$ or $7\bmod9$.
Each gives an odd unit predecessor. The [two-choice rule](../../ConjectureLab/CollatzInverseRule.lean)
selects both.

If two branches shared a start, it would reach odd endpoints at
two different times with the same number of odd inputs. Leaving
the first odd endpoint already increases that count. This proves
[disjointness](../../ConjectureLab/CollatzLinearRouteBand.lean)
and multiplies the guarantee by $2q$. The time band never shrinks for
$q\le8$. Starting with precision $128b$ and reducing to $b$ absorbs
the fixed lower cutoff. Iterating gives (2).

## From linear cost to every dyadic interval

First [synchronize](../../ConjectureLab/CollatzLinearSyncAppend.lean)
the initial block with its chosen low bits at cost proportional to $n$.
The inverse path places the resulting common endpoint in its required
ternary class, also at linear cost. The [allocation](../../ConjectureLab/CollatzLinearRouteWindows.lean)
now leaves enough odd inputs for the [branching tree](../../ConjectureLab/CollatzRouteTree.lean)
when $d\ge Cn$. The [localization bound](../../ConjectureLab/CollatzRouteWindows.lean)
then gives (1).

Choose $k$ by $2^{5k+3}z\le X<2^{5k+8}z$. At $d=12k$ take the
least $t$ with $2^t z/3^d\ge4X/3$. The ratio is below $8X/3$.
If it is at least $2X$, increase $t,d$ by one each, multiplying the
ratio by $2/3$. Now [the center](../../ConjectureLab/CollatzLinearRouteCenter.lean)
is in $[4X/3,2X)$. Because $2^{24}\le3^{12}2^5$, either choice
of $d$ gives $4\cdot2^{2d}z\le3^d X$. Consequently $t\ge2d$
and (1) puts every start [strictly inside](../../ConjectureLab/CollatzLinearRouteLocation.lean)
$(X,2X)$.

For $k\ge Cn$ the [explicit scale estimate](../../ConjectureLab/CollatzLinearRouteDyadic.lean)
gives $t+d\le37k+11$ and at least $2^{\lfloor k/14\rfloor}$
blocks for each residue. For fixed $z$ the 71st power of this count
exceeds $X$ for all sufficiently large $k$. Enlarging the multiplier
in $X\ge2^{C_z n}$ covers both requirements.

## Reproduction

From this directory, run

```sh
python3 -B verify_linear_route.py --route 1 2 7 5 275 8 2026
python3 -B verify_linear_route.py --center 1000000 1
python3 -B verify_linear_route.py --missed 2 1000 100 0
python3 -B -m unittest test_linear_route
```

The [script](verify_linear_route.py) uses a small independent seed at
$b=1,2$. For two odd inputs the offset is $3+2^j$ with
$2\le j\le108$ and $3\le t-j\le108$. The allowed range contains
a full period $H=2\cdot3^{b+1}$ modulo $3^{b+2}$ at every
$H+4\le t\le217-H$. For $b=2,d=5,q=8$ this gives times
208 through 346 and 4,096 choices in each residue. With $z=1$,
$r=7$, $t=275$, choice 2026 gives the inverse exponents
`(34, 61, 40, 55, 85)` in order from the target. The
[tests](test_linear_route.py) check all 4,096 distinct starts at
these parameters.

For $X=10^6,z=1$ the center calculation gives $k=3,d=37,t=79$
and integer window $[1321429,1342403]$. Computing the window alone
does not certify any particular block at small scales. At $n=2$,
$X=1000$, $r=0$, the missed count is 17 at ordinary deadline 100
and zero at 150. These finite checks do not settle the universal test.

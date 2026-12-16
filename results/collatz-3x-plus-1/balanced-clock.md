# When the bit length in base 4/3 predicts the whole delay

16 December 2026 · [First visits](delay.md) · [Inverse routing](linear-routing.md) · [Integer times](residue.md)

For a positive integer $x$, compute

$$
 b(x)=\min\{d\ge0:3^d x\le4^d\}=\lceil\log_{4/3}x\rceil .
$$

The proposed answer is **$3b(x)$ ordinary steps**. It is false in general.
For instance $b(2)=3$, whereas 2 takes one step. Here we give tests which
can certify the answer in parallel. Failure of a test says nothing about
convergence.

**Counting result (mathematical argument below).** Write $R=4/3$.
There are absolute constants $C,C_1>0$ such that for every sufficiently
large integer $d$, at least

$$
 R^d\exp(-C\sqrt{d\log d}) \tag{1}
$$

distinct positive integers $x$ have all of the following properties.

* $3\nmid x$, $3R^d/4<x\le R^d$, and $b(x)=d$.
* Their **first** arrival at 1 takes exactly $2d$ shortcuts with $d$
  odd inputs, hence $3d$ ordinary steps.
* The test in Section 2 with horizon $2d$ and jump limit
  $\lceil C_1\log(2+d)\rceil$ certifies the answer. The test has
  polynomial size and polylogarithmic parallel depth in the bit length of $x$.

In particular every sufficiently large $[X,2X)$ contains at least
$X\exp(-O(\sqrt{\log X\log\log X}))$ such inputs **at a single time**.
Choose the largest $d$ with $R^d<2X$. Then $R^d\ge3X/2$ and the whole
interval $(3R^d/4,R^d]$ is inside $[X,2X)$. This is a lower bound of the
form $X^{1-o(1)}$. It does not give a positive proportion.

The argument uses the published marginal mixing theorem of Tao, the
selection and residue counting ideas of El Jaouhari and the
[fixed-clock routing theorem](../../ConjectureLab/CollatzLinearRouteWindows.lean)
in this repository. The count and parallel complexity are arguments on
paper. They have not been checked in Lean. They require neither the
Collatz conjecture nor an assumption about verified starting values.
The constants are existence bounds. Small-scale examples have to be
checked separately.

## 1. The two clocks

Use $T(x)=x/2$ for even $x$, $(3x+1)/2$ for odd $x$.
Let $u_i$ count odd inputs before shortcut $i$. Put

$$
 W_i=3^{u_i}2^{-i},\qquad Z_i=T^i x-W_i x .
$$

The update multiplies $Z_i$ by $1/2$ or $3/2$ and adds 0 or $1/2$,
respectively. So $Z_i\ge0$. If $d=b(x)$, then
$0\le 1-x/R^d<1/4$, including $x=1$. Whenever $T^{2d}x=1$ and
$u_{2d}=d$, this is the final correction $Z_{2d}$. An earlier visit
to 1 would force a final $1,2,1$ in shortcut time and a correction of
at least $1/4$. The intermediate ordinary values omitted by shortcuts
are even and larger than 1. This proves first arrival on both clocks.

### An independent test at specified cuts

For $0=i_0<i_1<\cdots<i_m=d$ set
$Y_j=\lceil 3^{i_j}x/4^{i_j}\rceil$. All of these numbers can be
computed directly from $x$. At each cut take $a=i_{j+1}-i_j$ and test

$$
 4^aY_{j+1}-3^aY_j
 \ \in\ \left\{\sum_{k=1}^a 3^{a-k}2^{p_k}:
 0\le p_1<\cdots<p_a<2a\right\}. \tag{2}
$$

By the [parity word identity](../../ConjectureLab/CollatzDelayPositions.lean),
this gives exactly $2a$ shortcuts with $a$ odd inputs between those
endpoints. $Y_0=x$ and $Y_m=1$. In particular the test does not
require a trajectory supplied in advance. For a fixed maximum block
length the right sides are fixed finite sets. One can also test every
pair of nearby cuts and ask for a path from 0 to $d$. An efficient
universal choice of short cuts is unknown.

## 2. A parallel test with variable odd counts

Let $B=2b(x)$ and fix any positive integer jump bound $L$. This test
also works for an arbitrary horizon $B$ if one records the first visit
instead of testing the proposed time. At layer $i$, $0\le i\le B$,
list the states

$$
 (i,a,c),\qquad 0\le a\le i,\quad 0\le c\le L+1,\qquad
 y=\left\lfloor x3^a/2^i\right\rfloor+c .
$$

Discard $y=0$. The start is $(0,0,0)$. If $a=u_i$ then the correct
$c$ is $\lceil Z_i\rceil$. For each state in parallel, compute the
next at most $L$ shortcuts starting at $y$. Stop at the first 1, at
the horizon or at the first positive offset giving a listed state,
whichever occurs first. In a tie give priority to 1. The target
odd count is $a$ plus the odd count in this short piece. If there is
no continuation and no visit, report failure at that state. A current
1 is already a terminal. Each edge represents an exact segment. Follow
the links from the start by doubling pointers for
$\lceil\log_2(B+1)\rceil$ rounds, using terminal self-loops.
Accept for the proposed answer precisely at a first hit with layer
$2b(x)$ and count $b(x)$. Every acceptance is sound, for every $L$.

A sufficient condition for following the whole trajectory to the first
visit within the horizon is

$$
 W_{i+L}/W_i\le1/2\quad\text{for every available length-}L
 \text{ piece before or up to that visit}. \tag{3}
$$

Indeed, call $j$ a record when $W_j=\min_{s\le j}W_s$. Records
start at 0 and gaps up to the next record or the end are at most $L$.
At a record, for $s\le j$, peel off full intervals of length $L$
starting at $s$. The residual ratio ending at $j$ is at most 1. Thus

$$
 Z_j=\frac12\sum_{\substack{0\le i<j\\T^i x\text{ odd}}}
       W_j/W_{i+1}
 \ \le\ \frac12\sum_{r\ge0}L2^{-r}=L .
$$

All records are represented. A link from any reached state can
therefore continue at least to some listed state or to the end within
the jump bound. This proof needs no bound on the maximum numerical
value of $Z$ between the records.

For input bit length $n$ and $B=O(n)$, the list has
$O(B^2(L+2))$ entries. For $L=O(\log n)$ the arithmetic uses $O(n)$
bits. One can tabulate every possible low $L$-bit word in polynomial
size or perform $L$ local updates at all vertices in parallel. The
powers of three, products, shifts, comparisons, first admissible links
and pointer doubling use polynomial size and $O(\log^2(n+2))$ Boolean
depth with bounded fan-in, using balanced multiplication trees with
logarithmic-depth multiplication. An all-pairs lookup by equality and
OR suffices for each round. The count $b(x)$ is obtained by testing
$0\le d\le 3n$ in parallel, since $R^3>2$. The size bound counts the
whole computation, including construction of the lists. It is not
a claim of a smaller sequential running time than ordinary iteration.


## 3. Many inverse paths with uniform local control

This section proves the probabilistic input. Logarithms without a
subscript are natural. For a word of positive integers $w=(v_1,\ldots,v_j)$
in **reverse** time put $s_i=v_1+\cdots+v_i$, $s=s_j$,

$$
 \beta(w)=\sum_{i=1}^j3^{i-1}2^{-s_i},\qquad
 \omega(w)=3^j2^{-s},\qquad
 \Phi_w(z)=\beta(w)+\omega(w)z .
$$

An inverse letter sends $y$ to $(2^v y-1)/3$ when integral. This
predecessor is positive and odd for $y>0$. It takes $v$ shortcuts to
$y$, starting with one odd step and then $v-1$ even steps. The
condition $y\equiv\beta(w)\pmod {3^j}$ is equivalent to all $j$
successive inverse letters being integral. This follows by applying
$y\mapsto(2^{v_1}y-1)/3$ to the congruence and inducting. It also
explains the order $\Phi_{uv}=\Phi_u\circ\Phi_v$.

**Claim.** For every sufficiently large $j$ and every positive
$y$ prime to 3, there are at least
$R^j\exp(-O(\sqrt{j\log j}))$ distinct words of length $j$ such that

1. The inverse steps from $y$ are integral and end at a unit modulo 3.
2. $|s-2j|\le C_2\sqrt{j\log j}$ and $\beta(w)\le1/32$.
3. For some fixed $\lambda>\log_2 3$ and $C_3$, every interval of $r$
   letters has sum at least $\lambda r-C_3\log(j+2)$.

All constants in the claim are uniform in $y$.

### Mixing and a counting bound

Take independent $v_i$ with $\Pr(v_i=h)=2^{-h}$ for $h\ge1$.
On $G_k=\mathbb Z/3^k\mathbb Z$ use normalized counting measure.
Let $D_k(z)=3^k\Pr(\beta(v_1,\ldots,v_k)=z\bmod3^k)$.
When comparing different levels, lift the smaller one by projection.
The first $m$ letters determine the residue modulo $3^m$.
The fine-scale mixing theorem in [Tao, Proposition 1.14](https://doi.org/10.1017/fmp.2022.8)
therefore gives, for each fixed $A>0$,

$$
 \|D_n-D_m\|_1\ll_A m^{-A}\qquad(1\le m\le n). \tag{4}
$$

Here only the **marginal** law is used. In particular no estimate
conditioned on one prescribed sum of letters is assumed.

For a word of length $e$, transfer a function $h$ on $G_k$ to $G_{e+k}$
by placing $\omega(w)h(z)$ at $\Phi_w(z)$ and zero off the image.
Denote this operator by $\mathcal T_w$. Its definition is independent
of the representatives. Indeed the affine map is injective from $G_k$
onto its coset modulo $3^e$ at level $e+k$. The operator commutes with
lifting, has mean $2^{-s}\int h$ and composes by concatenation.
For unrestricted words of length $e$ the sum of $\mathcal T_wD_k$ is
$D_{e+k}$.

For words of common length $e$ with $\beta\le M$, $\omega\le\Omega$
and at most $J$ different sums $s$, one has

$$
 \left\|\sum_w\mathcal T_w h\right\|_\infty
 \le J(M+3^k\Omega)\|h\|_1 . \tag{5}
$$

For a fixed output representative $y$ and fixed $s$, the integers
$(y-\beta)/\omega$ coming from contributing words are distinct and
lie in an interval of length $M/\omega$. To see distinctness, the
integer $2^s\beta$ has 2-adic valuation $s-s_e=0$. Subtract its
last term $3^{e-1}$ and read off $s-s_{e-1}$ by the valuation.
Continue with the remaining terms to recover every $s_i$. For each
input residue there are at most $1+M/(3^k\omega)$ such integers.
Weighting by $\omega$ and summing proves (5). This is the weighted
residue estimate used in [El Jaouhari](https://doi.org/10.5281/zenodo.23377671),
also reproduced in [paper 10, Appendix A](https://rstation.ai/problems/collatz/papers/10).
We include the argument to specify which ingredients the count uses.

### Selection one letter at a time

Fix $\lambda=9/5$ and $f(i)=K\sqrt{i\log(i+2)}$. A prefix of length $m$
is retained if for every $i_0\le i\le m$ it satisfies
$$
 |s_i-2i|\le f(i),\qquad
 s_i-s_h\ge\lambda(i-h)-K\log(i+2)\quad(0\le h<i). \tag{6}
$$
Use $s_0=0$. Take $K$ sufficiently large, then $i_0$ sufficiently
large. Denote the retained set by $P_m$. Its probability is bounded
below by $1/2$ for all $m$. Indeed for a sum of $r$ independent
letters the centered tail at magnitude $u$ is at most
$2\exp(-c\min(u^2/r,u))$ with an absolute $c>0$. This follows by
bounding the logarithm of the centered moment generating function
$-\theta-\log(2-e^\theta)$ by $3\theta^2$ for $|\theta|\le1/4$
and optimizing in that interval. The first failure probability at
$i$ can be made $O(i^{-10})$. For the second inequality a fixed
interval of length $r$ would have a negative deviation exceeding
$r/5+K\log(i+2)$. The same bound gives exponential decay in $r$
and an arbitrarily high inverse power of $i$. Sum over $r$ and $i$.

For $w\in P_m$, $m\ge i_0$, one has
$\omega(w)\le(3/4)^m2^{f(m)}$, only $O(m)$ possible totals and
$\beta(w)\le M$ for a fixed constant $M$. For the last assertion
use $s_i\ge i$ before $i_0$ and $s_i\ge1.9i$ from $i_0$ onward,
increasing $i_0$ if necessary.

Write $k_m=\lfloor m/16\rfloor$ and on level $m+k_m$ define
$$
 g_m=\sum_{w\in P_m}\mathcal T_w D_{k_m}.
$$
Its mean is at least $1/2$. The functions, viewed on $\mathbb Z_3$,
converge **uniformly**. Here are the two estimates for one increment.

* Replace $D_{k_m}$ by $D_{1+k_{m+1}}$ before imposing the next
  constraint. By (4) and (5) this costs $O_A(m^{1-A})$ in supremum
  norm, since $3^{1+k_{m+1}}(3/4)^m2^{f(m)}$ decays exponentially.
* Put $D=m+1$ and $e=\lfloor9D/10\rfloor$. Drop the words which
  first fail at $D$. For any retained prefix of length $e$, a
  violation of the first inequality at $D$ requires
  $|(s_D-s_e)-2(D-e)|>f(D)-f(e)$. For all large $D$ this threshold
  is at least $K\sqrt{D\log(D+2)}/25$. A failure of the second
  inequality at an $h<e$ is impossible if the first inequality at
  $D$ holds. Indeed $D-h\ge D/10$, and the accumulated errors at
  both endpoints are $o(D)$, using $s_{i_0}\le2i_0+f(i_0)$ also
  for $h<i_0$. For $h\ge e$ a failure depends only on the tail.
  The union of these tail events has probability $O(D^{-10})$ by
  the preceding estimates with $K$ large enough. The density of
  the offset of $q=D-e+k_D$ tail letters restricted to this union
  is nonnegative with mean $O(D^{-10})$. Applying (5) to $P_e$
  bounds the discarded contribution by $O(D^{-9})$. In this use
  $3^q(3/4)^e2^{f(e)}$ decays exponentially because
  $(1/10+1/16)\log 3<(9/10)\log(4/3)$.

These bounds are summable. The continuous nonnegative limit has
positive integral, hence on a fixed residue class modulo $3^p$ it is
bounded below by a positive constant. We can take $p\ge1$ and the
class to consist of units. In particular, for every sufficiently
large $m$, $g_m$ has a common positive lower bound throughout that
class.

### Fixing the length and the target

We may replace $k_m$ by $k_m$ or $k_m+1$ at a cost $o(1)$ in the same
norm by (4) and (5). Thus the total number $j=m+k$ of letters can
be any sufficiently large integer. Impose also on the $k$ tail letters
a total within $f(j)$ of $2k$ and the interval bound in (6) with
$\log(j+2)$ for every subinterval of that tail. The rejected tail
density has mean $O(j^{-9})$ by a union bound. Estimate (5) with
$P_m$ makes the cost $o(1)$ uniformly. Across the join, add the two
interval inequalities. Short initial intervals before $i_0$ cost at
most a fixed additive constant. The combined words therefore satisfy
items 2 and 3 of the claim with a possibly larger bound $M'$ in place
of $1/32$ for $\beta$. Indeed
$\beta(uv)=\beta(u)+\omega(u)\beta(v)$ and $\beta(v)\le(3/2)^k$
for an arbitrary $k$-letter tail, so the extra term tends to zero.

For a unit $y$, choose a **single** integer $v$ in a fixed interval
$[V,V+2\cdot3^p)$ such that $z=(2^v y-1)/3$ is in the chosen
residue class modulo $3^p$. This is possible since 2 generates the
unit group modulo $3^{p+1}$. Equivalently solve
$2^v y\equiv1+3z\bmod3^{p+1}$, using the order
$2\cdot3^p$ from $v_3(4^r-1)=1+v_3(r)$. Choose $V$ large enough
that $(1+3M')2^{-V}\le1/32$.

At $z$ the retained words of length $j$ contribute a fixed positive
amount to $3^j$ times their probability. Each word has probability
at most $2^{-2j+O(\sqrt{j\log j})}$. There are therefore at least
$R^j\exp(-O(\sqrt{j\log j}))$ such words. Prepend $v$ in reverse
time and discard the last letter of each original word. The endpoint
of the remaining path is a unit, since the discarded inverse letter
was integral. Each resulting word has at most $O(j)$ preimages
by the total bound. Discarding that letter cannot upset the total
bound by more than $O(\sqrt{j\log j})$ **if its length is controlled**.
For this purpose impose at the tail selection above that the last
letter is at most $f(j)$ too. Its rejection probability is exponentially
small in $f(j)$ and is absorbed in the same estimate. The new offset
is at most $(1+3M')2^{-V}$, and the interval property persists.
This proves the claim.


## 4. Spending the slack without changing the prediction

We use one consequence of [linear routing](linear-routing.md).
For all sufficiently large $h$, every $t\ge\lfloor419h/210\rfloor$
and every unit target $z$, there exists a unit source mapping to $z$
in $t$ shortcuts with $h$ odd inputs. Indeed
[LinearRoute.windows](../../ConjectureLab/CollatzLinearRouteWindows.lean)
with $n=1$ provides two consecutive sources. At least one is a unit.
The threshold there is at most the one used here.

Fix a sufficiently large constant $h_0$. Any large $q$ can be
partitioned into integers $h\in[h_0,2h_0]$. For a total number of
shortcuts $s'$ in
$$
 (2-1/210)q\le s'\le3q
$$
give each piece an integer time between
$\lfloor419h/210\rfloor$ and $3h$ with the required sum. All
intermediate totals occur since the choices are integer intervals.
Route backwards through the pieces. For $h_0$ large, each complete
piece has forward multiplier at most $1/2$. Consequently, along
any subinterval of this part of the path the shortcut length $l$
and odd count $r$ satisfy $l\ge(9/5)r-O(1)$, by removing at most
two short end pieces and using the stronger inequality on complete
pieces.

Now take any large $d$ and choose
$q=\lceil K'\sqrt{d\log d}\rceil$, $j=d-q$. Starting at any unit
target $y$, apply the claim in Section 3 with $j$ letters. For each
resulting word, ending at $z$ with total $s$, set $s'=2d-s$.
It lies in the required interval for $q$ if $K'$ is sufficiently large.
Use the preceding routing to get a unit source $x$ of $z$. We have
constructed $2d$ shortcuts with $d$ odd inputs leading from $x$ to $y$.

The correction of the first $s'$ forward steps is at most
$(3/2)^q-1$, since even steps only decrease it. The following $s$
steps have correction at most $1/32$ and multiplier
$3^j2^{-s}=R^{-j}2^{O(\sqrt{j\log j})}$. Hence
$$
 0\le y-(3/4)^d x \le 1/16 \tag{7}
$$
for all sufficiently large $d$, uniformly in $y$. Distinct retained
words give distinct sources. From the deterministic forward path of
length $2d$ read its last $j$ odd inputs, beginning at the first of
these inputs. The distances between consecutive ones, and from the
last one to the target, recover the entire word in reverse order.
No choice of the added path can change this recovery.

Finally every interval of $l$ shortcuts with $r$ odd inputs satisfies
$$
 l\ge (9/5)r-O(\log(d+2)).
$$
In the part from Section 3, drop at most the last incomplete letter
in forward time and use the interval estimate for the complete
letters. For an interval crossing the join add the two estimates.
Since $9/5>\log_2 3$, any such interval with $l$ at least a suitable
constant times $\log(d+2)$ has $3^r/2^l\le1/2$. This is (3).
The count loses only $\exp(O(\sqrt{d\log d}))$ when $j$ is replaced
by $d$. Taking $y=1$ in (7) gives $b(x)=d$. Sections 1 and 2 now
give (1).

## 5. What is needed from earlier work

* The parity word identity and the fixed-clock routing statement
  are already proved in this repository. The logarithmic formula
  $D=\lceil\log_2(x6^d)\rceil$ alone still needs the odd count $d$.
* For the estimates on words we used the strategy of retaining
  typical prefixes and transferring a large density on a cylinder,
  as in [El Jaouhari](https://doi.org/10.5281/zenodo.23377671).
  The proof above enforces local bounds on **all** subintervals.
  The loss in (1) allows the sum of the letters to vary before
  routing. The mixing input is [Tao's published theorem](https://arxiv.org/abs/1909.03562).
  A joint mixing estimate at prescribed total valuation would be
  stronger. We have not used the claimed joint estimate from the
  recent manuscripts.
* Results on positive density of convergence or the number of
  ancestors have a different output. Here the **same pair of
  exact clocks** works across an interval of inputs, and a parallel
  test certifies those clocks. We make no claim of priority or of
  a proof for all starts.

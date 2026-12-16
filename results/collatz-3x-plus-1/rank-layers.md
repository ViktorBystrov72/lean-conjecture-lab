# Exact layers of inverse time and synchronization rank

[Inverse slopes](inverse-mass.md) · [Primitive classes](primitive.md) ·
[Routing](routing.md) · [Integer clocks](integer-clocks.md) ·
[All dates](all-dates.md)

## 1. What one layer counts

Let $T(2v)=v,\ T(2v+1)=3v+2$. A path of $s$ shortcuts has
$d$ odd inputs, excluding its endpoint. Its weight is $3^d2^{-s}$.
For a positive target $y$ prime to 3 let $C_d(y)$ be the least
such $s$ over all starts at this $d$, with $C_0(y)=0$.
Write
$$
  F(x)=3x+2^{\nu_2(x)},\qquad
  x\sim z\ \Longleftrightarrow\
             F^j(x)=F^j(z)\text{ for some }j\ge0,\qquad
  r(x)=\sup\{i\ge0:x\sim 2^i z\text{ for some }z\ge1\}.
$$
This is the rank of [Primitive classes](primitive.md), PC.
A component consists of all starts whose trajectories eventually
meet, allowing unequal times. Finiteness of rank is constant on
each component. All escaping components have finite rank, the
component of 1 has infinite rank, and PC leaves both possibilities
open for a hypothetical further cycle.

Denote the full visit measure at $y$ by $M_y$ in coordinate
$v=x3^d2^{-s}$, with $h(y)=\|M_y\|$, and the measure of first
visits by $\nu_y$. These are the measures of
[Integer clocks](integer-clocks.md), IC, and
[All dates](all-dates.md), AD, transported from $B$ by $v=y-B$.
Put $\gamma=\log_2 3$ and $\sigma=1-\gamma/2$. For the natural
density $A_y$ of starts ever reaching $y$,
$$
    \nu_y=M_y-\mathcal S_{w}M_y,\qquad
    A_y=\frac1{\sigma\ln2}\int\frac{\nu_y(dv)}v,\qquad
    \|\nu_y\|\asymp y A_y .                                    \tag{1}
$$
Here $\mathcal S_{w}M=w(v\mapsto wv)_*M$, and $w$ denotes the
weight of a least lap at $y$, taken as zero with a zero second
term when $y$ is nonperiodic. These facts follow from AD (2),
(3), (20) and §8. The comparison constants are absolute.

**Theorem 1.** Count every path starting at an odd integer and
ending at $y$ that has
$$
                         s=C_d(y)+L .
$$
For $d=0$ use just the empty path even if $y$ is even. The total
weight over **all** $d\ge0$, including multiplicities, satisfies
$$
  \sum_{\rm paths}3^d2^{-s}\ll h(y)
             \qquad\text{uniformly in }y,\ L\ge0 .             \tag{2}
$$
If only first visits are counted the upper bound is
$O(\|\nu_y\|)$. In particular
$$
       H(y)=\sum_{d\ge0}3^d2^{-C_d(y)}\ll h(y),                 \tag{3}
$$
where [Inverse slopes](inverse-mass.md) takes just one shortest
path per depth. The analogue of (2) at excess at most $L$ instead
of equal to $L$ costs at most a factor $L+1$ for integer $L$.
All excesses in this paper are integers.

There is also an asymptotic formula. Fix any sufficiently large
integer $m$, independent of $y$, and for $d\ge m$ put
$$
        c_{m,y}(d)=2-\frac{C_d(y)-C_{d-m}(y)}m .
$$
Use 1 for $d<m$. These numbers lie between a positive absolute
constant and 1. As $L\to\infty$ at fixed $y$, the measures
$$
        \sum_{\rm paths} c_{m,y}(d)3^d2^{-s}\delta_{x3^d2^{-s}}
                            \ \Longrightarrow\ M_y             \tag{4}
$$
converge weakly. On first visits the limit is $\nu_y$. Thus
(2) has the correct order at large $L$ for each fixed target.
We give no uniform starting threshold for (4).

**Theorem 2.** With the same convention on $m$, at finite rank put
$$
                 c_m(x)=2-\frac{r(F^m x)-r(x)}m .
$$
Again $c_m(x)$ lies between a positive absolute constant and 1.
For every union $A$ of finite-rank components we have
$$
 \boxed{\displaystyle
        \sum_{\substack{x\in A\\ r(x)=L}}\frac1x
                            \ll \operatorname{dens}(A),
     \qquad
        \lim_{L\to\infty}\sum_{\substack{x\in A\\r(x)=L}}
                \frac{c_m(x)}x
                      =\ln(4/3)\operatorname{dens}(A) .}       \tag{5}
$$
The upper bound is uniform in $A,L$. The convergence is uniform
over the choices of $A$ for fixed $m$. Restricting to odd $x$
halves the limit. There is a version retaining $xG(x)$ on
escaping components, where $G(x)=\lim_j3^j/F^j(x)$. See §7.

Thus a whole component of positive density has positive reciprocal
mass even on each sufficiently high **single** rank, with no
averaging over ranks. The expressions require the true rank.
They do not decide whether a given class has finite rank.

**Inputs.** In addition to PC and
[Routing, (3)](routing.md), we use IC (9)–(13), (17), (20),
(25) and §7.2, AD (2), (3), (20), and the component density
statement in [Rational restart, §6](rational-restart.md), RR.
The analytic input to IC includes
[Tao, Forum of Mathematics, Pi **10** (2022), e12](https://doi.org/10.1017/fmp.2022.8).
For background on worst-root inverse costs see the online
manuscripts of Lyapunov Weaver
[rStation 127](https://rstation.ai/problems/collatz/papers/127)
and [229](https://rstation.ai/problems/collatz/papers/229)
and the comparisons in Routing. The arguments below and the
project manuscripts are paper results unless a specific
formal statement is indicated. No priority claim is intended.

## 2. Moving the layer

The same estimate works for a more general sequence of integers
$b_0=0,b_1,b_2,\ldots$. Assume, for fixed constants $M,C,\rho$
with $1\le\rho<2$,
$$
  1\le b_{d+1}-b_d\le M,\qquad b_{d+k}-b_d\le\rho k+C
                      \qquad(d,k\ge0).                         \tag{6}
$$
A layer at $L\in\mathbb Z$ consists of paths with $s=b_d+L$.
We allow negative offsets as well. For $d\ge m$ set
$$
             c_m(d;b)=2-\frac{b_d-b_{d-m}}m ,
$$
and set it to 1 at smaller depths. Choosing $m$ with
$C/m\le(2-\rho)/2$ makes this at least $(2-\rho)/2$.

Here are the two sequences needed in the theorems.

* For $b_d=C_d(y)$ remove the first odd input and any resulting
  leading halvings to see strict increase. A shortest path at
  positive depth starts odd. If its start $x$ is divisible by 3,
  change it to $4x+1$, which is a unit, at cost two additional
  halvings since $3(4x+1)+1=4(3x+1)$. At depth zero $y$ itself
  is a unit. Prepending a shortest path with $k$ odd inputs to
  this unit proves $b_{d+k}\le b_d+2+W_k$, where $W_k$ is the
  worst cost over all unit targets. We have $W_1\le2$ and
  $W_k\le(419/210)k+O(1)$ by Routing (3), so (6) follows.
* For a finite-rank target $y$, take its primitive class after
  removing the rank, and go backwards $d$ edges in the
  permutation of PC. Let $g_d$ be the sum of their positive
  integer labels. Then $b_d=g_d$ satisfies the same (6) since
  every segment of $k$ edges has sum between $k$ and $W_k+2$
  by PC (1). On **any** path of parameters $(s,d)$ from $x$
  to $y$ one has
  $$
              r(x)=r(y)+s-g_d .                                \tag{7}
  $$
  Indeed $F^d x=2^s y$. Removing powers of two in the respective
  classes forces the primitive class at $x$ to be that unique
  predecessor and equates the exponents $r(x)+g_d=r(y)+s$.
  In particular at $d\ge m$ one has
  $r(F^m x)-r(x)=g_d-g_{d-m}$.

We prove (2), (4) with the generalized layer and $c_m(d;b)$.
Constants in the proof may depend on the fixed bounds in (6).
Besides unrestricted paths and first visits to $y$, we allow
first entry through $y$ into a pair $E$ of odd positive integers
containing $y$. In this version both $y$ and the other target are
odd. The limiting measure is $\nu_{E,y}$ from AD (2), and the
upper bound uses its mass. We always require $3\nmid y$.


## 3. A disjoint extension estimate

Use the legal inverse words of IC §2. Write their successive
positive gaps as $a_i$, total $S_i=\sum_{j\le i}a_j$ and
$$
  z_0=y,\quad z_i=(2^{a_i}z_{i-1}-1)/3,\quad
  w_i=3^i2^{-S_i},\quad B_i=\tfrac13\sum_{j\le i}w_j .
$$
Legality means each $z_i$ is an integer, automatically positive
and odd for $i>0$. The word ends at $z_d=x$ in reverse order,
with $x w_d=y-B_d$. Every odd-start path with $d>0$ has this
description, including when $y$ is even. For fixed $y,d$ the
words have total weight $\rho_d(y)$ in the notation of IC.
Use $\mu$ for whichever of $M_y,\nu_y,\nu_{E,y}$ is required.

At unrestricted depth $D$ (without a layer condition) the weak
limit of the corresponding word measures
$\sum w_D\delta_{y-B_D}$ is $\mu$. For full visits this is IC
(17), (25) and the truncation in IC §7. In detail, the weight
of words failing one of
$$
           |S_i-2i|\le K+i^{3/4}\quad(1\le i\le D)              \tag{8}
$$
tends to zero as $K\to\infty$ uniformly in $D$ at fixed $y$.
On the others the tail of $B_D$ after a fixed $j$ is bounded
by $\frac13\sum_{i>j}2^{K-(2-\gamma)i+i^{3/4}}$. Pass to the
limit on fixed prefixes, then let $j$ increase at fixed $K$.
For first entries, remove the paths through the last earlier
visit as in AD (2). For large $D$ each fixed segment from
that visit has been covered by the available odd count.
Prepending it in inverse order multiplies the remaining
weights and coordinates by its weight. This is the same
subtraction as AD (2), this time summing over all durations
at fixed odd depth. In the cases used here every nonempty
return segment has a positive odd count. The argument at a
multiple of three uses zero full mass at positive depths.

### 3.1. Extending a unit endpoint

Fix a word of the layer, satisfying the required visit condition,
with $z_d$ a unit. First consider the unrestricted case, or the
first-entry case with all targets odd. We append a gap $a$ in
a fixed bounded interval $[G,G+C_1]$ making $(2^a z_d-1)/3$
a unit. There are two choices per six consecutive integers by
the order of two modulo nine. In the first-entry case exclude
also every choice for which this gap can occur as the **last**
gap on a positive path from any of the forbidden targets to
$z_d$. There are at most two such gaps per target. In fact the
first occurrence of $z_d$ along that trajectory has just one
possible final gap, and all subsequent occurrences have the
final gap of its least lap. Here $z_d$ is odd. All intermediate
vertices inside a gap are even. Choosing $C_1$ sufficiently
large leaves an allowed gap. Every further continuation then
preserves first entry.

For a singleton even target $y$ the same construction works with
one exception. A forbidden earlier occurrence of $y$ inside
the new gap would require $y=2^j z_d$ for $j\ge1$. If $d=0$
this is impossible. If $d>0$ it fixes the start $z_d$ to be
the odd part of $y$. It gives at most one first-visit path in
total, and $y$ is periodic. Set this path aside. For the
remaining words one may exclude the at most two final gaps
of paths from $y$ containing an odd input before reaching
$z_d$, as above. At $d=0$ use the final gap to the possibly
even target $y$ itself, which is well-defined on its least lap
if it returns. This treats all possible earlier visits.

Append after the new letter an arbitrary sufficiently long
tail from IC (13), with its tests (8) using an absolute $K_*$.
It has total weight at least an absolute positive constant at
every such length, uniformly at the new unit. Including the
letter $a$ costs a bounded factor. We choose $G$ large enough
for every $k\ge1$ that
$$
    G+2(k-1)-K_*-(k-1)^{3/4}>\rho k+C.
$$
This is possible since $\rho<2$. On each such extension, at
every later depth $d+k$,
$$
             S_{d+k}-S_d>b_{d+k}-b_d .
$$
Consequently **no two selected words have intersecting
families of extensions**. At the shorter depth equality
$S_d-b_d=L$ holds, and every later difference is strictly
larger than $L$.

Take any finite collection of these words, of possibly different
depths, and extend them to a common sufficiently large depth
$D$. Their total extended weight is at least a fixed positive
constant times the sum of their original weights, and is
bounded by the full eligible weight at depth $D$. Letting
$D\to\infty$ and taking the supremum over finite collections
gives the bound $O(\|\mu\|)$ for the selected words. If only
words failing (8) have been selected, their extensions fail
the same tests. IC (17) now gives a bound tending to zero as
$K\to\infty$, uniformly in $L,b$ at fixed $y$.

The exceptional path for an even singleton has weight at most
$y/z_d$. This is $O(\|\nu_y\|)$. Indeed for any unit $z$,
$A_z\gg1/z$ by RR §7, (18), taking $H=2z/3$ for large $z$
and using (1) and positivity at the finitely many smaller
units. Since the exceptional $z_d$ reaches $y$, one has
$A_y\ge A_{z_d}$. Apply (1). For fixed $y$ the single exceptional
word meets (8) for sufficiently large $K$.

### 3.2. Removing the unit restriction

If $z_d$ is a nonunit, $d\ge1$ and $z_{d-1}$ is a unit.
Drop the final gap $a_d=j$. The shorter word has the same
eligibility and lies in a layer with offset
$$
               L'=L+(b_d-b_{d-1})-j .
$$
There are at most $M$ possibilities for $L'$ for fixed $L,j$.
The factor in the weight is $3\cdot2^{-j}$. Sum over $j$ to
obtain (2) in full. This works also for the first-entry versions,
with the empty word interpreted as stated. For the estimate on
bad words first discard all large $j$ using this summable bound.
For bounded $j$, a failure of (8) implies failure at the
shorter word with $K$ replaced by $K-|j-2|$, since
$(d-1)^{3/4}\le d^{3/4}$. We have proved in particular
$$
 \lim_{K\to\infty}\ \sup_{L,b}
   \sum_{\substack{\text{eligible words of the layer}\\
                            \text{failing (8)}}} w_d=0
                                      \quad(y\text{ fixed}).   \tag{9}
$$
This use of disjointness over all depths allows a single
offset rather than an interval of offsets. It also proves
(3) since a shortest path is among the words of offset zero.


## 4. Gaussian summation along a sequence of costs

Put $a(d)=2d-b_d$ and $\lambda_*=2-\rho>0$. We have
$$
 \lambda_* k-C\le a(d+k)-a(d)\le k.
$$
For $L\to\infty$ let $D$ be the first $d$ with $a(d)\ge L$.
Then $a(D)=L$ by integrality and the upper increment bound,
and $L\le D\le(L+C)/\lambda_*$. In particular the function
$a$ itself need not be monotone. Define
$$
   \varphi_D(t)=\frac1{\sqrt{4\pi D}}\exp(-t^2/(4D)),\qquad
   \pi_d(s)=2^{-s}\binom{s-1}{d-1}\quad(s\ge d\ge1),
$$
using zero off the support and $\pi_0(s)=\mathbf1_{\{s=0\}}$.
The following two estimates hold with $b$ allowed to vary
subject to (6), and $m$ fixed as in §2:
$$
 \begin{aligned}
    &\sum_{d\ge0} c_m(d;b)\varphi_D(a(d)-L)=1+o(1),\\
    &\lim_{J\to\infty}\limsup_{L\to\infty}
      \sum_{|d-D|>J\sqrt D}\varphi_D(a(d)-L)=0 .
 \end{aligned}                                                   \tag{10}
$$
Indeed on each progression modulo $m$, $a(d)$ increases
with increments between $\lambda_*m/2$ and $m$. The first sum
on $d\ge m$ is the average of the right endpoint quadratures
on these progressions for the Gaussian of integral 1. The error
per progression is bounded by $m\int|\varphi_D'|=O(m/\sqrt D)$,
besides the missing far left tail. The finitely many initial
terms have vanishing mass. The second assertion follows from
$|a(d)-L|\ge\lambda_*|d-D|-C$. The same proof works if $D$ in
the variance of the Gaussian is replaced throughout by any
$D'\asymp D$.

### 4.1. Controlling the remote depths of a layer

One needs the second assertion of (10) for the actual word
weights as well. First restrict to (8) with $K$ fixed, bounding
by full visits. At $s=b_d+L$, the condition
$|L-a(d)|\le K+d^{3/4}$ forces $d\asymp L$ for large $L$.
At this $s$ the total weight of words satisfying (8) is at most
$$
 C_K d^{-1/2}\exp(-c(s-2d)^2/d)+O_K(d^{-3}).                   \tag{11}
$$
Here is the use of the restricted local estimate in IC.
As in the proof of IC (12), take $l=\lfloor d^{1/4}\rfloor$.
Telescoping IC (9) replaces the restricted density $f_{d,s}$
by $\sum_t f_{l,t}\pi_{d-l}(s-t)$ with error $O_K(d^{-3})$,
using a sufficiently large exponent in (9). The coefficients
are nonnegative with bounded sum by IC (11), and
$|t-2l|\le K+l^{3/4}=o(\sqrt d)$. For $n=d-l$ and
$|u-2n|\le n/2$, Stirling's bounds or the binomial entropy
inequality with its Stirling prefactor give
$\pi_n(u)\ll n^{-1/2}\exp(-c_1(u-2n)^2/n)$.
The arguments $u=s-t$ meet this condition for large $d$.
The shift by $t-2l$ can be absorbed by decreasing $c_1$ and
increasing the constant. This proves (11).

Sum (11) over $|d-D|>J\sqrt D$ using the bound on
$|a(d)-L|$ in (10). The upper limit tends to zero as $J$
increases at fixed $K$. The discarded part has arbitrarily
small mass by (9), uniformly over the whole layer. Thus
$$
 \lim_{J\to\infty}\limsup_{L\to\infty}\sup_b
       \sum_{\substack{\text{eligible words of the layer}\\
                        |d-D|>J\sqrt D}}w_d=0 .                \tag{12}
$$
In particular, keeping a single offset has not required
summing an uncontrolled local error over unboundedly many
remote depths.

### 4.2. Retaining the real coordinate

For a continuous test $f$ on $[0,y]$ and
$|d-D|\le J\sqrt D$, $s=b_d+L$, the weighted sum at that
depth is
$$
 \sum_{\substack{\text{eligible words at }d\\ S_d=s}}
       w_d f(y-B_d)
     =\varphi_D(a(d)-L)\int f\,d\mu+o_{y,f,J}(D^{-1/2}).
                                                                   \tag{13}
$$
Indeed $|s-2d|=O_J(\sqrt d)$ by (6). For all visits use
IC (20), (24) and §7.2 with the odd-start normalization
$\pi_d(s)$. For first entries make the same finite subtractions
as at the beginning of §3. Each fixed return segment of time
$t$ and odd count $u$ has
$\pi_{d-u}(s-t)/\pi_d(s)\to1$ uniformly in this central region
by IC (24), giving exactly its weight and dilation in AD (2).
Replacing $d$ in the Gaussian variance by $D$ costs
$o_J(D^{-1/2})$ per summand.

Multiplying by $c_m(d;b)$ and using (10), (12) proves (4)
in all the stated versions. In fact for any bounded function
$k(d)$, $|k(d)|\le1$, one has uniformly in that function
$$
 \sum_{\text{eligible words of the layer}}
        k(d) w_d f(y-B_d)
       = \left(\int f\,d\mu\right)
          \sum_{d\ge0} k(d)\varphi_D(a(d)-L)+o_{y,f}(1).
                                                                   \tag{14}
$$
For the choice $k=1$ this gives a quantity bounded above
and away from zero when $f=1$ and $\|\mu\|>0$, but the
coefficient of $\|\mu\|$ may depend on the local behavior
of $a$. The factor in (4) removes that dependence. No
existence of a limiting slope for $C_d(y)$ is assumed.

## 5. From a target to a component

First consider odd starts, and an odd unit $y$ of finite rank.
For first visits to $y$, or for first entry into a pair of
odd targets through $y$, equation (7) selects the layer of
offset $L-r(y)$ for $b_d=g_d$ when $r(x)=L$. Every such start
occurs once at its first entrance. By (1) and AD §8 the
coordinate $v$ lies in $[c_0 y,y]$ with $c_0>0$ absolute. Since
$1/x=w_d/v$, the upper bound of §3 gives
$$
        \sum_{\substack{x\text{ odd},\ r(x)=L\\
                   \text{first entry through }y}}\frac1x
                     \ll A_{E,y},\qquad
        A_{E,y}=\frac1{\sigma\ln2}\int\frac{\nu_{E,y}(dv)}v.
                                                                   \tag{15}
$$
Use $E=\{y\}$ for a singleton. For $L\to\infty$ the sum in
(15) with extra weight $c_m(x)f(v)$ tends to
$$
                           \int f(v)\,\frac{\nu_{E,y}(dv)}v     \tag{16}
$$
for every continuous $f$. To apply (4), extend $f(v)/v$
continuously below $c_0y$. The choice of factor on $d<m$ is
immaterial by (12) for each fixed $m$. Above that threshold it
is exactly $c_m(x)$ by (7).

For a periodic component of finite rank take any odd point
of its cycle as $y$. It is a unit, and every start in this
component visits $y$. This proves the odd version of (5) there.
For an escaping component $\mathcal O$ take successive odd
unit vertices $y_i$ on one escaping tail. There are infinitely
many such vertices because a positive integer cannot be
halved forever, and units persist after the first odd step.
The sets $V_i$ of starts visiting $y_i$ increase to
$\mathcal O$. The density $A_{y_i}$ increases to
$e_{\mathcal O}=\operatorname{dens}(\mathcal O)$. To justify
this last exchange, fix a large $H$ and use RR §6 for the
component and for the record cut $Z$ of height $H$. The
component has density $\sum_{z\in\mathcal O}K_H(z)$. Whenever
$Z$ visits $y_i$, so does the original start. Therefore
$A_{y_i}\ge\sum_{z\in V_i}K_H(z)$ by RR (3), giving the limit.

For $j>i$ the difference $V_j\setminus V_i$ is exactly first
entry through $y_j$ into $\{y_i,y_j\}$ since the tail has no
repetitions. Applying (15) to this difference and letting $j$
increase bounds the odd rank-$L$ sum outside $V_i$ by
$O(e_{\mathcal O}-A_{y_i})$, independently of $L$. This justifies
passing from the single target to the escaping component and
proves both assertions for odd starts. We only use a fixed
number of forbidden targets even as the component is exhausted.

For all starts write $x=2^i x_0$ with $x_0$ odd. Then
$r(x)=r(x_0)+i$ and $c_m(x)=c_m(x_0)$ by commutation with
doubling and cancellation of powers of two on classes.
For the upper bound sum with factors $2^{-i}$, and for the
limit pass through this summable series using (15) and the
component bound. The factor is $2\sigma\ln2=\ln(4/3)$.
Finally all components have densities summing to 1 by RR §6,
using the exact component label on the countable cut. The
upper bound allows summation over any collection of finite-rank
components, with uniformly negligible tails. This proves (5).


## 6. Residues with exponentially growing modulus

The calibrated sums have another property. Here we additionally
use IC (32), with its input from [Mixed moduli](mixed-moduli.md).
In the layer of (4), retain the odd start $x$ modulo an even
integer $Q$. Ignore the empty word at an even target. Denote
the corresponding measure at residue $r$ by $\mu_{L,Q,r}$,
with the factor $c_m(d;b)$ as in §2. There is an absolute
$\kappa>0$ for the parameters of Theorems 1 and 2 such that
$$
 \boxed{\displaystyle
  \sup_{\substack{2\le Q\le\exp(\kappa L)\\2\mid Q}}
    \sum_{\substack{0\le r<Q\\r\ {\rm odd}}}
      \sup_I\left|\mu_{L,Q,r}(I)-\frac2Q\mu(I)\right|
                         \longrightarrow0 .}                  \tag{17}
$$
All real intervals $I$ are allowed. As before $y$ is fixed and
the convergence is uniform over $b$ subject to the fixed (6).
For odd moduli take twice the modulus and reduce. There is a
lower bound in each individual odd class with error $o(1/Q)$,
and a bound on the **sum** of the absolute errors. A matching
upper bound on the largest individual error of size $o(1/Q)$
does not follow from this proof.

**Proof.** Write $Q=2^p M_0$ with $M_0$ odd. Fix an odd
residue, writing its starts as $x=r_0+2^p z$ for $0<r_0<2^p$
and $z\equiv z_0\bmod M_0$. The first $p$ inputs contain
a fixed count $e$, and by IC (29)
$$
       x'=T^p x=v_0+3^e z,\qquad 0<v_0=T^p r_0<3^e .
$$
The positive possible $x'$ are exactly one class modulo
$M'=3^e M_0$. Define
$$
    L'=L+2e-p,\quad D_1=\min\{d:a(d)\ge L'\},\quad D'=D_1-e .
$$
For $\kappa$ sufficiently small, $p\le L/8$, $D_1\ge7L/8$,
$D'\asymp L$ and $M'\le\exp(\kappa_0(d-e))$ throughout
$|d-D_1|\le J\sqrt{D'}$ for any fixed $J$ and large $L$,
where $\kappa_0>0$ suffices in AD (1) and its fixed first-entry
variant. Indeed $\ln M'\le(1+\gamma)\ln Q$ and $d-e\ge L/2$
eventually. On these depths the remaining times
$$
     d'=d-e,\qquad s'=b_d+L-p,\qquad
                   s'-2d'=L'-a(d)
$$
are central for $d'$. The adjusted center $D_1$ may vary with
the residue by much more than $\sqrt L$.

The coordinate of the remaining path is $x'3^{d'}2^{-s'}$.
It differs from $x3^d2^{-s}$ by at most
$3^e\,3^{d'}2^{-s'}=O(2^{\gamma p-(2-\gamma)d'+O_J(\sqrt{d'})})$,
exponentially small after decreasing $\kappa$. For a first-entry
test on the remaining path, $x'$ is at least
$c_0y2^{s'-\gamma d'}$ by AD (3). Consequently all states before
$x'$ exceed the fixed forbidden targets for large $L$. For
example $T^i x+1\ge (x'+1)(2/3)^{p-i}$ for $i\le p$.
Thus the remaining first-entry paths yield valid first entries
on the original paths. Every contributing full visit likewise
lifts to a valid original full visit. We need only a lower bound.

Apply AD (1) and (2) to the remaining clocks at the above
modulus, with the interval on the coordinate. Uniform
continuity of the distribution function of the atomless
measure $\mu$ permits the coordinate error just proved.
Multiplication by the original weight gives, before the
calibration factor, a contribution at depth $d$ of
$$
    \frac1Q\,2^{-s'}\binom{s'}{d'}\big(\mu(I)+o_J(1)\big)
        =\frac2Q\,\varphi_{D'}(a(d)-L')\big(\mu(I)+o_J(1)\big).
$$
Indeed the original weight includes $3^e2^{-p}$, cancelling
the extra $3^e$ in $M'$, and
$2^{-s'}\binom{s'}{d'}=(s'/d')\pi_{d'}(s')$. All estimates
are uniform in the given residues and intervals. Sum with
$c_m(d;b)$, using (10) with center $D_1$ and variance
parameter $D'$. First take $L\to\infty$, then $J\to\infty$.
This proves the uniform lower bound
$$
                   Q\mu_{L,Q,r}(I)\ge2\mu(I)-o(1).
$$
For the reverse estimate at an interval, subtract the lower
bounds on the at most two complementary intervals from the
total mass of this residue. The sum of total masses tends to
$\|\mu\|$ by (4), and the negative errors on totals sum to
$o(1)$ by the lower bound. This proves (17).

## 7. The marked layer of an entire component

For a set $A$ of starts forming a union of components, use
the measures
$$
       \Xi_A=\lim_{X\to\infty}\frac1X
                \sum_{\substack{x\le X\\x\in A}}\delta_{xG(x)}
$$
in the weak topology on $[0,1]$. Such limits exist. In a bounded
component the measure is its density times $\delta_0$. In an
escaping component use $V_i,y_i$ from §5. For $x\in V_i$ with
parameters $(s,d)$ to $y_i$, the balance identity gives
$xG(x)=vG(y_i)$. By AD (20) with interval tests the limiting
measure on $V_i$ is
$$
        \Xi_{y_i}=(v\mapsto vG(y_i))_*
                 \frac{M_{y_i}(dv)}{\sigma\ln 2\,v}.           \tag{18}
$$
Here the first-visit measure is the full measure since the
target never repeats. The measures increase and their masses
increase to $e_{\mathcal O}$ by §5. This gives the weak limit
for $\mathcal O$ and convergence of (18) to that limit in total
variation. Sum over components using their summable densities.
For the scalar component weights see also the research manuscripts
of [Valbuena](https://doi.org/10.5281/zenodo.23025885)
and [rStation 176](https://rstation.ai/problems/collatz/papers/176).

**Theorem 3.** For some absolute $\kappa>0$ and every fixed
sufficiently large $m$, as $L\to\infty$ we have
$$
 \boxed{\displaystyle
   \sup_{\substack{A,\ 1\le Q\le\exp(\kappa L)}}
     \sum_{r\bmod Q}\sup_I\left|
          \sum_{\substack{x\in A,\ r(x)=L\\
                          x\equiv r\bmod Q,\ xG(x)\in I}}
                   \frac{c_m(x)}x
          -\frac{\ln(4/3)}Q\,\Xi_A(I)
                          \right|\longrightarrow0 .}           \tag{19}
$$
Here $A$ ranges over arbitrary unions of finite-rank components.
In particular if every component of $A$ escapes then (19)
needs no further rank assumption on $A$. The inner supremum
is over real intervals with arbitrary endpoint conventions.
This is total variation on the residues with interval discrepancy
on the real mark. For the odd starts alone and even $Q$, use
the same assertion on odd residues with $2\sigma\ln2/Q$ as
coefficient, equal to the displayed one.

**Proof.** First consider odd starts reaching a fixed odd
unit target of finite rank for the first time. Use (17) at
$L-r(y)$ with a slightly smaller exponential range, and
multiply by $1/v$ on $[c_0y,y]$. Integration of this bounded
monotone weight preserves the conclusion with interval tests,
by integrating its upper level intervals. Push forward by
$v\mapsto vG(y)$, which includes the case $G(y)=0$ of a
constant mark. This gives the stated odd-residue formula on
$V_i$ and on a whole finite-rank periodic component. For an
escaping component exhaust by $V_i$ using (15) exactly as
in §5. The bounds on both tails still apply after summing the
errors over all the residues, since the actual and comparison
masses are nonnegative. Thus the same argument handles any
collection of components, uniformly in the collection.

For arbitrary $x$ take the decomposition $2^j x_0$ of §5.
The mark is unchanged. By (15) and the component bound the
tail in $j$ has total mass $O(2^{-j_0})$ from $j\ge j_0$,
uniformly in all parameters. For each fixed $j$ apply the odd
conclusion to rank $L-j$ with a further fixed decrease of
$\kappa$, and push the uniform odd residues forward by
multiplication by $2^j$. Use $2Q$ if necessary. The mixture of
these odd distributions with probabilities $2^{-j-1}$ is
uniform modulo $Q$. Indeed at the binary part of $Q$ these
are the masses of the possible valuations, gathering all
valuations beyond the exponent at zero, and multiplication by
two is a permutation on the odd part. This proves (19).

If the odd-start assertion is restricted to odd moduli,
projection from twice the modulus gives coefficient
$\sigma\ln2/Q$ on each residue. For all statements involving
growing moduli we rely on the additional manuscript estimates
specified at the start of §6. The unmarked upper bounds,
(4), (5) and the mark alone do not require them.


### 7.1. A lower bound in every individual class

In fact, after reducing $\kappa$ if necessary, (19) has the
one-sided strengthening
$$
       Q\sum_{\substack{x\in A,\ r(x)=L\\
                       x\equiv r\bmod Q,\ xG(x)\in I}}
                \frac{c_m(x)}x
                    \ \ge\ \ln(4/3)\,\Xi_A(I)-o(1)             \tag{20}
$$
uniformly in $A,Q,r,I$. The proof uses the individual lower
bound at the end of §6. Multiplication by $1/v$ preserves
this one-sided bound on fixed targets, via the same positive
integrals of intervals. To pass to an escaping component keep
just one large fixed $V_i$, so the comparison loses at most
the missing density times the fixed normalization after
multiplication by $Q$. For arbitrary unions keep a fixed
finite list of components missing arbitrarily little total
density and discard the others on the left. Thus the odd-start
lower bounds hold uniformly over component unions.

Write $Q=2^p M_0$ with $M_0$ odd. If the given residue has
valuation $j<p$, use $x=2^j x_0$ and the single odd residue
at modulus $Q/2^j$ and rank $L-j$. The factor $2^{-j}$
in the reciprocal cancels the change of modulus. If the
residue is zero modulo $2^p$, sum over $p\le j\le p+J$ for
fixed $J$, using one residue modulo $M_0$ at each $j$. The
total coefficient after multiplication by $Q$ is then
$\ln(4/3)(1-2^{-J-1})$. Taking $\kappa$ small ensures
$L-j\ge L/2$ for all these choices at large $L$, and that
each modulus falls in the allowed exponential range at that
rank. First let $L$ grow and then $J$. This proves (20).

For a fixed nonempty union of finite-rank components the
density is positive. Each component contains a unit target
and (1) gives positive density of its visiting set. Thus at
every sufficiently large rank the union meets **every**
residue class for every modulus in this exponential range.
A single finite-rank synchronization class can satisfy a
very different restriction, as in
[Both binary ends](families.md). Here the starts vary over
the entire component at a prescribed growing rank.


## 8. Two specializations

**A finite-rank cycle.** Suppose a component has finite rank and
a cycle of least shortcut period $t$ with $u$ odd inputs. Then
$$
       \lim_{L\to\infty}\ \sum_{\substack{x\in\mathcal O\\r(x)=L}}
                 \frac1x
            =\frac{\ln(4/3)}{2-t/u}\, e_{\mathcal O}.            \tag{21}
$$
Indeed start at an odd cycle target. Its primitive class returns
in $u$ edges with exponent sum $t$, by $F^u y=2^t y$ and PC.
The backward labels repeat and $g_{d+u}=g_d+t$. By (6),
$t/u\le\rho<2$. Hence $a(d)=(2-t/u)d+O_{\mathcal O}(1)$.
In (14) with $k(d)=1$, replacing $a(d)$ by this linear
function costs $o(1)$ by Gaussian tails and the derivative
bound on a central window. The sum tends to $1/(2-t/u)$ by
ordinary quadrature. Use $1/v$ at first entry and sum over
initial halvings as in §5. Formula (21) has no implication for
an infinite-rank cycle.

**The target 1.** Let $p=A_1$ and let $P$ denote the conditional
limiting law of $x3^d2^{-s}$ at first arrival at 1. The following
are finite, positive approximations requiring only integer
identities for odd positions. For each $L\ge1$ take
$1\le d\le211L$ and $s=C_d(1)+L$. Keep the odd $x$ for which
$$
       3^d x+\sum_{j=1}^d3^{d-j}2^{i_j}=2^s,\qquad
                 0=i_1<\cdots<i_d<s-2 .
$$
The two omitted slots enforce first arrival as in
[Harmonic information, §3](harmonic-information.md).
Use the full cost $C_d(1)$, including paths with earlier visits,
when choosing $s$. It is obtained by the same equation without
the omitted slots, testing $s$ in increasing order. Every
depth admits a path by Routing, and a shortest positive-depth
path starts odd. Then
$$
      \sum_{\rm kept}\frac{c_{m,1}(d)}x\,\delta_{x3^d2^{-s}}
                           \ \Longrightarrow\ \sigma\ln2\,pP . \tag{22}
$$
In fact $D\le210L+O(1)$ by (6) with $\rho=419/210$, so (12)
justifies the finite cutoff. Apply (4) and (1). The limit
of the total mass is positive, so dividing by the actual
mass when positive gives approximations to $P$. At the
known component of 1 rank is infinite throughout. Here the
layer uses only the **finite-depth** saving from
[Savings, (2)](savings.md) at the specified visit. This
example says nothing about a convergence rate computable in
$L$ for (22), which would have decision consequences by
[Record information](record-information.md).

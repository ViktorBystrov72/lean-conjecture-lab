# How many bits of a quaternion product reveal a Collatz date?

Let $T(2i)=i$, $T(2i+1)=3i+2$. For a start reaching 1, let $t$ be
the first such shortcut time, $d$ the number of odd inputs along
those $t$ steps and $J=t+d$ the ordinary first-arrival date.
For fixed unit quaternions $U,V$, multiply $U$ on a zero and $V$
on a one in the word $\epsilon_i=T^i x\bmod2$, $0\le i<t$, placing
later factors to the right. Denote this product by $M(x)$.

There are dense rational pairs for which the denominator of the
single rational number $\operatorname{Re}M(x)$ in lowest terms
is **exactly $3^J$ for every path**. Yet for the very same pair,
even the first $c\log_2 X$ binary digits of this scalar, for some
$c>0$, have a power-saving effect at most on any date-prediction
probability on central moment cells. With sufficiently many digits,
still $O(\log X)$, exact recovery there succeeds with probability
$1-o(1)$. This gives an order of precision, with different constants
in the two directions.

The product is an observable of the word itself. Reading its
denominator is useful only if the observation is available. None
of these statements supplies the product from $x$.

## 1. A scalar with the exact date in its denominator

Let $p_0$ be an odd prime. Take integral quaternions $u,v$ of
squared norm $p_0$, with imaginary parts in linearly independent
directions, and assume
$$
              p_0\nmid\operatorname{Re}(u)
                       \operatorname{Re}(v)\operatorname{Re}(uv).
                                                               \tag{1}
$$
Use the unit quaternions
$$
                        U=u^2/p_0,\qquad V=v^4/p_0^2 .       \tag{2}
$$
Two choices are
$$
 \begin{array}{c|c|c}
 p_0 &u&v\\ \hline
 3&1+\mathbf i+\mathbf j&1-\mathbf i+\mathbf k\\
 5&1+2\mathbf i&1+2\mathbf j
 \end{array}
$$
In the first case $\operatorname{Re}(uv)=2$ and in the second
$\operatorname{Re}(uv)=1$.

For **any** binary word $w$ of length $t$ and weight $d$,
$$
                  \operatorname{den}(\operatorname{Re}M_w)
                                      =p_0^{t+d}.            \tag{3}
$$
Indeed the integer numerator before reduction is the scalar part
of a positive word in $u,v$ with $2(t-d)+4d=2(t+d)$ letters.
Modulo $p_0$,
$$
 \begin{aligned}
  u^2&=2\operatorname{Re}(u)u,\qquad
  v^2=2\operatorname{Re}(v)v,\\
  uvu&=2\operatorname{Re}(uv)u,\qquad
  vuv=2\operatorname{Re}(uv)v .
 \end{aligned}
$$
For example $uvu+|u|^2\bar v=(uv+\bar v\bar u)u$.
Successively delete a repeated pair or shorten an alternating triple.
The remaining word is $u,v,uv$ or $vu$, up to a scalar unit modulo
$p_0$. Its real part is nonzero modulo $p_0$ by (1). The empty
word gives 1 directly. This proves (3). More generally replacing
the exponents $2,4$ in (2) by $2a,2b$ with $a,b\ge1$ gives the
denominator $p_0^{a(t-d)+bd}$.

**Formal scope.** The Lean development starts with
[CollatzQuaternionWord](../../ConjectureLab/CollatzQuaternionWord.lean)
and [CollatzQuaternionIntegral](../../ConjectureLab/CollatzQuaternionIntegral.lean).
In the namespace `ConjectureLab.Collatz.QuaternionDate`,
`Code.product_den` proves (3) for arbitrary assigned natural
costs and `Code.unit_product` proves the unit norm.
[CollatzQuaternionDate](../../ConjectureLab/CollatzQuaternionDate.lean)
contains `ternary_date` for the concrete prime-three pair on an
ordinary first arrival and `Code.approx` for the rational grid
decoder under a given deadline, as in §4. The density argument
and the probabilistic estimates below are on paper.

The pair generates a dense subgroup of the unit quaternions,
identified with $\mathrm{SU}(2)$. Indeed twice the real part of
$u^2/p_0$ is $4\operatorname{Re}(u)^2/p_0-2$, a nonintegral rational.
A unit quaternion of finite order has twice its real part an
algebraic integer, by adding an eigenvalue and its inverse. Thus
the powers are dense in the circle on the axis of $u$. The same
holds for $v^2/p_0$ and its square. The two circle directions and
their Lie bracket span the three-dimensional Lie algebra, so the
closed group is all of $\mathrm{SU}(2)$.

## 2. A resolution theorem

Write $\mu$ for Haar probability on the unit sphere of quaternions,
identified with $S^3$. The following result applies to **every**
dense pair $U,V$ with algebraic coordinates, not just (2).
Use the range, progression, cut and size $Z=X/Q$ in
[Twisted products](twisted-products.md), abbreviated TP, (12).
In particular one can take any interval of length $X$, any one
progression $Q\le X^\kappa$ for sufficiently small fixed $\kappa>0$,
and a cut after a small fixed fraction of $\log_2 X$ shortcuts.
Only successful starts are counted. A record consists of the cut
count $k$, landing point $y$ and an arbitrary additive measurement
$\mathcal L$ as in TP (15), with no degree condition. Allow
$Z^{o(1)}$ possible outputs per fixed $k,y$ outside the early
exception $x\le2^p$, with $p$ the cut length. In particular we can
include all of any fixed number of exact position sums
$$
                    P_j=\sum_{i<t}\binom ij\epsilon_i ,
                    \qquad 1\le j\le r.                     \tag{4}
$$
We can also use the transcript of the adaptive trees of TP §4.
For each record $R$ and each axis-parallel box $C$ in $\mathbb R^4$,
write $N(R,C)$ for the count with $M(x)\in C$, and $N(R)$ for
its total.

**Theorem 1.** For some $\xi>0$,
$$
 \sup_C\sum_R\big|N(R,C)-\mu(C)N(R)\big|\ll Z^{1-\xi}.      \tag{5}
$$
Any convention on including the faces is allowed, using
$\mu(C)=\mu(C\cap S^3)$. The same assertion holds after any merging
of records and in particular for the record $(t,d,P)$ or $(J,P)$.
The constants can depend on the algebraic generators and the fixed
parameters of TP (12). The exponent also permits at most $Z^{\xi'}$
outputs or adaptive leaves for some sufficiently small $\xi'>0$,
after reducing $\xi$.

Consequently, resolution into a fixed partition with at most $Z^{\xi/2}$
boxes, allowed to depend on $X$, gives a total discrepancy
$O(Z^{1-\xi/2})$ summed over both the records and the boxes.
No positive density assumption enters these absolute estimates.

### The group input

The proof uses the published spectral gap theorem of
[Bourgain and Gamburd, JEMS 14 (2012)](https://doi.org/10.4171/JEMS/337),
[Theorem 1](https://arxiv.org/pdf/1108.6264#page=2). We specify how to
use the **symmetric** gap for words with only positive letters.
Let $\rho$ be a continuous unitary representation and put
$T_\rho=(\rho(U)+\rho(V))/2$. We first show that for representations
without invariant vectors
$$
                \|T_\rho^l\|\le C e^{-c l},                 \tag{6}
$$
uniformly in the representation. One cannot simply take a norm
gap for the one-step average. The one-step differences of two
letters generate only a cyclic group.

For $b\ge1$ consider
$$
 \mathcal S_b=\{M_w^{-1}M_{w'}: |w|=|w'|=b\},
 \qquad H_b=\overline{\langle\mathcal S_b\rangle}.
$$
The finite sets increase by adding a common prefix. Their union
contains the conjugates of $U^{-1}V$ by all positive words, by
adding common suffixes. Positive words are dense. The closed normal
subgroup generated by $U^{-1}V$ is all of $\mathrm{SU}(2)$, since
the quotient would be abelian and $\mathrm{SU}(2)$ is perfect.
Thus the union of $H_b$ is dense.

Some $H_b$ already equals $\mathrm{SU}(2)$. Otherwise, if they
were all finite, every element in the union would have bounded
order. Indeed the entries lie in one fixed number field $E$, so
a torsion eigenvalue is a root of unity of degree at most
$2[E:\mathbb Q]$. There are finitely many such roots. A common
power would be the identity on the dense union, which is impossible.
Once a compact Lie subgroup $H_b$ is infinite its identity component
has positive dimension. The dimensions eventually stabilize, so the
nested identity components are then equal, by connectedness and
equality of their Lie algebras. That common component is normal in
the closure of the union, since every sufficiently large $H_b$
normalizes it. The simplicity of the Lie algebra of $\mathrm{SU}(2)$
forces the component to be the full group.

Choose such a fixed $b$. The cited theorem gives a gap at the top
of the spectrum for the symmetric average on $\mathcal S_b$, whose
entries are algebraic. The formulation on mean-zero $L^2$ gives
the same bound in all nontrivial irreducible representations by
Peter–Weyl. Now $(T_\rho^b)^*T_\rho^b$ is a positive operator given
by an average with positive weights on precisely that finite set.
The gap persists by comparing the two weighted sums of
$\|\rho(g)v-v\|^2$ from below, for unit vectors $v$. This yields
$\|T_\rho^b\|\le c_0<1$ for every representation without an invariant
vector. Iteration proves (6).

### Uniform contraction despite the phases

For a nontrivial irreducible $\rho$ of dimension $a$, and unit
vectors $u_0,v_0$, the uniform word law of length $l$ satisfies
$$
 \mathbb E_w|\langle u_0,\rho(M_w)v_0\rangle|^2
                   \le a^{-1}+C e^{-c l}.                   \tag{7}
$$
Apply (6) in $\rho\otimes\bar\rho$ off its invariant subspace,
which consists of the scalar operators by Schur's lemma. The
rank-one projections of $u_0$ and $v_0$ have Hilbert–Schmidt norm
one and their components along the normalized identity have inner
product $1/a$.

Use $\Delta_l^{(\infty)}(\rho)$ from TP (3), evaluated on this
representation. A single count $k$ contributes at most
$$
        \sqrt{2^{-l}\binom lk}\,\sqrt{a^{-1}+C e^{-cl}}
$$
by Cauchy–Schwarz and (7), even if the maximizing vectors and
phases vary with the count. Hence the sum over $k$ is at most
$\sqrt{l+1}\sqrt{a^{-1}+C e^{-cl}}$. Fix a large enough $l$ and
then a large enough $a_0$ so that this bound is below $1/2$ for
$a\ge a_0$. This gives a common strict contraction in one block.
For the remaining dimensions there are only finitely many irreducibles
up to equivalence, by the usual classification of $\mathrm{SU}(2)$
representations as symmetric powers of the defining representation.
Each nontrivial image is perfect and cannot have abelian commutator
subgroup. Thus TP Theorem 1 supplies a strict contraction in some
block for each of them. Submultiplicativity gives, with new constants,
$$
               \Delta_l^{(\infty)}(\rho)\le C e^{-cl}
              \quad\text{for all nontrivial }\rho .          \tag{8}
$$
The phases in a single block were bounded using only their modulus.
For the iteration across blocks we use their separation in TP (3).

In TP (11) the only subsequent dimension cost is $\sqrt a$ from
the Hilbert–Schmidt norm. With (8) all exponents in TP (11)–(16)
are now uniform. Consequently
$$
 \left\|\sum_x f(R(x))\,\rho(M(x))\right\|
                              \ll \sqrt a\, Z^{1-c_1}          \tag{9}
$$
for some fixed $c_1>0$ and every scalar $|f|\le1$. Indeed the
number of measurements per $k,y$ or the number of leaves can be
absorbed in the original power saving of TP (16), using a smaller
positive $c_1$. This uses the **scalar weighted** version and incurs
no dimension cost for separately summing matrix entries. The early
starts are negligible by TP §4.

### From the matrix estimate to boxes

Let $P$ be a complex polynomial of total degree at most $D$ in the
four coordinates with $\|P\|_{L^2(\mu)}\le1$. Each coordinate is a
linear combination of entries of the defining representation. A
product of at most $D$ entries belongs to matrix coefficients of its
tensor powers through degree $D$. These involve only the irreducibles
of dimensions $a\le D+1$, by the tensor product rule for
$\mathrm{SU}(2)$, or by their weights on the diagonal circle.
There is one such irreducible for each dimension. The entries of
$\sqrt a\,\rho$ form the orthonormal coefficient basis in that
summand. By (9) the squared norm of the vector of the corresponding
sums is at most
$$
                 a\left\|\sum_x f(R(x))\rho(M(x))\right\|_{\rm HS}^2
                         \ll a^3 Z^{2-2c_1}.
$$
Summing over $2\le a\le D+1$ and applying Cauchy–Schwarz therefore
gives
$$
 \left|\sum_x f(R(x))\left(P(M(x))-\int P\,d\mu\right)\right|
                             \ll (D+1)^2 Z^{1-c_1}.          \tag{10}
$$

Approximate a box from above and below by functions on $[-1,1]^4$
between 0 and 1 with Lipschitz constants $O(1/h)$, using ramps
of width $h$ in each coordinate. The difference is supported within
$h$ of the face hyperplanes. Each coordinate of Haar probability
on $S^3$ has bounded density $(2/\pi)\sqrt{1-s^2}$ on $[-1,1]$,
so the integral of that difference is $O(h)$ uniformly in the box.
On rescaling the cube to $[0,1]^4$, the Bernstein polynomial of
order $D_1$ in each variable has uniform error
$O(1/(h\sqrt{D_1}))$ on either function and stays in $[0,1]$.
Indeed its value is the expectation at four independent binomial
proportions whose total mean squared displacement is $O(1/D_1)$.

For a nonnegative test $0\le f\le1$, apply (10) with both
polynomials and allow their uniform errors. This yields the
normalized error
$$
        O\left((D_1+1)^2 Z^{-c_1}+h+\frac1{h\sqrt{D_1}}\right).
$$
Take $D_1=\lfloor Z^{c_1/4}\rfloor$, $h=D_1^{-1/4}$.
The estimate holds also for signed tests by taking positive and
negative parts. Choose signs according to the discrepancies on the
individual records to obtain (5).

## 3. Date prediction at low precision

For concreteness, sample successful $x\le X$ in any one odd class
modulo $Q\le X^\kappa$ and condition on $P=v$ as in (4) with fixed
$r\ge1$. Use a fixed compact set for the normalized $w_v$ in
[Moment dates](moment-dates.md), abbreviated MD, (3), at shift zero.
The number of starts on the cell is bounded below by
$$
              c\, (X/Q) (\log X)^{-r(r+2)/2}
$$
by MD (6), with some $c>0$. This is the first place where the
analytic counting results of the project are required.

Set $n=\log_2 X$. Let $B_b$ be the index of
$\operatorname{Re}M(x)$ in a partition of $[-1,1]$ into $2^b$
equal intervals, with a fixed boundary convention. There are constants
$c_2,c_3>0$ such that for $0\le b\le c_2 n$ and **every** such bin $B$,
$$
 \sum_j\left|
   \Pr(J=j\mid P=v,\ B_b=B)-\Pr(J=j\mid P=v)\right|
                                                    \ll X^{-c_3}.
                                                               \tag{11}
$$
The same holds with $t$ or $(t,d)$ as the predicted variable.
Indeed each interval has Haar probability $\gg 2^{-3b/2}$ from
the scalar density, including the endpoint intervals. Apply (5)
with merged records $(J,P)$ at the chosen $v$ and the scalar
interval. The total error is $O(Z^{1-\xi})$. Divide by the
cell size times the Haar probability, choosing $c_2$ small
enough that this ratio has a power saving. The denominator for
the actual bin differs by at most the same absolute error, so is
positive and the division gives (11).

Thus the optimal exact-date probability on every such bin agrees
with MD (8) up to $o((\log X)^{-1/2})$. More generally the advantage
for any bounded-payoff prediction of these counts is power small.
For all four coordinates at the same resolution one obtains this
conclusion **averaged over the boxes** by taking $2^{4b}$ small
enough in (5). Some four-dimensional boxes miss the sphere or have
a very small intersection, so this last assertion is not uniform
over individual boxes. A partition of small enough power size works
also for average prediction with any of the records of Theorem 1,
whenever the population under consideration has the required mass
compared with the absolute error. In particular one may use an
arbitrary leaf-dependent decision rule after the fixed adaptive
tree of TP §4.

## 4. Accurate recovery

For the rational pair (2), suppose the ordinary date is bounded
by an integer $D\ge0$. An approximation to the scalar within
$\tfrac12 p_0^{-D}$, with strict inequality, yields the date
exactly. Round $p_0^D$ times that approximation to the nearest
integer $a_1$. By (3) it is nonzero and
$$
                              J=D-\nu_{p_0}(a_1).            \tag{12}
$$
For a bin in §3 its midpoint has error at most $2^{-b}$, so
$b>D\log_2 p_0+1$ suffices without knowing the exact date.

By MD (7) and its tightness conclusion on the same compact moment
cells, $J=3n/\lambda+O_{\mathbb P}(\sqrt n)$ uniformly, where
$\lambda=2-\log_2 3$. Consequently for any fixed $\epsilon>0$,
$$
                  b\ \ge\ (3\log_2 p_0/\lambda+\epsilon)n
                                                               \tag{13}
$$
permits success probability $1-o(1)$ using (12) with
$D=\lceil3n/\lambda+n^{2/3}\rceil$. This is a high-probability
upper bound, with no claim that all successful starts have
$J\le D$. Together (11) and (13) prove an order of $\log X$ for
the binary precision sufficient to change single-guess probability
from $O(1/\sqrt{\log X})$ to a positive constant on these cells.
We do not determine the sharp coefficient of $\log X$.

### A variant using all four coordinates

Use instead $U=u/\sqrt{p_0}$ and $V=v^2/p_0$ under (1).
The same density proof applies, and the scalar part is an integer
prime to $p_0$ divided by $p_0^{J/2}$. Its square therefore has
reduced denominator $p_0^J$. Theorem 1 and the low-precision result
remain valid. With all four coordinates available, one can decrease
the sufficient precision **per coordinate**.

For any fixed $\epsilon>0$ the unit points
$$
             q=A/p_0^{j/2},\qquad A\in\mathbb Z^4,\quad
             p_0\nmid A_0,\quad 0\le j\le D
$$
have pairwise distances
$$
             |q-q'|\gg_{\epsilon,p_0}p_0^{-(1+\epsilon)D/2}.
                                                               \tag{14}
$$
The index $j$ of each point is unique by the reduced denominator of
its scalar square. Indeed the inner product of two such points is
an integer $m$ divided by $p_0^{(j+j')/2}$. If $j+j'$ is even,
the gap below 1 for two distinct points is at least $p_0^{-D}$.
If $j+j'=2l+1$, use
$$
           |\sqrt{p_0}-m/p_0^l|\gg_{\epsilon,p_0}
                                      p_0^{-(1+\epsilon)l}.
$$
This is the restricted-denominator case of
[Ridout's theorem](https://doi.org/10.1112/S0025579300001339),
as stated in [Bilu's survey, p. 3](https://arxiv.org/pdf/0907.2098#page=3).
For $m/p_0^l$ in a bounded interval its height is $O_{p_0}(p_0^l)$
in the range relevant to the inner products. The finitely many
exceptional rational values cause no equality with the irrational
target and are absorbed by a positive constant. The distance squared
is twice the gap below 1, which proves (14).

With
$$
              b\ \ge\ (3\log_2 p_0/(2\lambda)+\epsilon)n
$$
bits per coordinate, take the same $D$ as in (13).
For large $n$ the observed box contains at most one such point,
using (14) with a sufficiently small exponent there. It contains
the true one whenever $J\le D$. One may test each $0\le j\le D$
by scaling the box midpoint by $p_0^{j/2}$, rounding to the nearest
integer vector and checking the defining norm, divisibility and
box conditions. The scaled coordinate error tends uniformly to zero
for $j\le D$. This recovers $J$ with probability $1-o(1)$.
The separation argument is ineffective in its starting threshold
because of the use of Ridout's theorem. The simpler scalar decoder
(12) for the rational pair has an explicit precision bound at any
given deadline.

## 5. Sources and scope

* Norm-prime quaternion words and their arithmetic have a substantial
  history, for example [Lubotzky, Phillips and Sarnak,
  Ramanujan graphs](https://doi.org/10.1007/BF02126799). The elementary
  scalar nondivisibility argument in §1 is provided in full. The
  choice of powers in (2) encodes precisely the two different costs
  of shortcut letters.
* The gap used in §2 is the symmetric algebraic-generator theorem
  cited there. See also [Bourgain and Gamburd on $\mathrm{SU}(2)$](https://doi.org/10.1007/s00222-007-0072-z).
  The passage through equal-length ratios is needed for a walk with
  only the prescribed positive letters. The passage through the
  tensor square gives a contraction in the presence of the position
  and numerator phases.
* TP and MD are project research manuscripts. TP supplies the
  representation-by-representation argument and the arithmetic
  transfer to input progressions. The MD analytic inputs are used
  for the size and date concentration of a cell, and for interpreting
  the leading success probability. The exact encoding is independent
  of them. These comparisons make no claim of exhaustive priority.

In particular fine rational precision and fixed-resolution observation
of a quaternion are different information assumptions. Access to the
exact denominator in (3) already entails information about the date.
The issue of computing that information from the initial integer
without generating its path remains open.

# Bounded rotation distance forces bounded rotation order in Collatz exponent words

Consider a primitive positive integer cycle on the odd inputs,
$$
      2^{e_i}x_{i+1}=3x_i+1,\qquad e_i\ge1,\quad i\bmod q .
$$
The number $q$ is the least period on odd inputs. For $0<h<q$ put
$$
 s(h)=\#\{i\bmod q:e_{i+h}\ne e_i\},\qquad r(h)=q/\gcd(q,h).
$$

**Theorem 1.** For every fixed $S$ the orders $r(h)$ of all shifts with
$s(h)\le S$ are bounded, uniformly over all such cycles. Equivalently,
if the orders of a sequence of shifts tend to infinity, their mismatch
counts tend to infinity as well. The lags can be a positive proportion
of the periods.

Here is a version with an explicit threshold on the order. For integers
$S\ge2$ define
$$
 \begin{gathered}
 c=2^{-S-2},\qquad \lambda_0=1,\\
 N_j=\left\lceil\frac{128}{c\lambda_{j-1}}\right\rceil,\quad
 B_j=2^{S N_j+2},\quad
 \lambda_j=\frac{1}{S N_j^2 B_j}\qquad(1\le j\le S+1),\\
 R(S)=N_{S+1}.
 \end{gathered}                                                \tag{1}
$$

**Theorem 2.** Only finitely many cycles, up to rotation, have a shift
with $s(h)\le S$ and $r(h)>R(S)$. The number of dyadic indices
$\lfloor\log_2 q\rfloor$ of those cycles is bounded by a computable
function of $S$.

The cutoff (1) is very large. The proof does not locate the last
exceptional period, so it gives no computable bound for the maximum
order in Theorem 1. It leaves the case of bounded orders, including
half-turns with arbitrarily many fixed mismatches, open. For example,
it proves finiteness at every fixed mismatch bound for shifts coprime
to $q$, since their order is $q$.

The elementary part of the proof constructs a sequence of points of
a single trajectory, immediately after selected large drops. One more
coordinate comes from the difference of two inputs with a long common
exponent prefix. The real errors between consecutive scaled points
are small enough **in product**, even if no single error suffices.
The powers of two appearing in the coordinates have large separate
gaps. This rules out every fixed exceptional hyperplane in the
Subspace Theorem.

## 1. Heights and two elementary consequences of agreement

Use
$$
 \alpha=\log_2 3,\qquad \beta=\alpha-1,\qquad
 p=\sum_i e_i,\qquad L(z)=\frac{\log_2 z}{q},\qquad
 m=\min_i x_i,\qquad \mu=L(m),\qquad
 \varepsilon=p/q-\alpha,\qquad \rho=\mu+\varepsilon .
$$
The cycle product gives $p\le2q$ and
$$
 0<\varepsilon=\frac1q\sum_i\log_2(1+1/(3x_i))
             \le\frac{1+\ln q}{3q\ln 2}.
$$
Here the odd inputs are distinct by primitivity. The
[uniform estimate for two logarithms](approximations.md) gives
$$
 \frac1{16p^{15}}\le p\ln 2-q\ln3\le \frac{q}{3m},
 \qquad m\le 2^{18} q^{16}.
$$
In particular $\rho\le(20+17\log_2 q)/q$ for $q\ge2$.
Write $b_i=(e_i-1)/q$. Then $\sum b_i=\beta+\varepsilon\le1$.
Over an interval $I$ of at most $q$ letters the change in $L$ is
$$
        \beta |I|/q-\sum_{i\in I}b_i+\xi_I,\qquad
                         0\le\xi_I\le\varepsilon .             \tag{2}
$$
Each log is at most $\beta+\rho$ by starting at the minimum.

Align the rows $(x_i)$ and $(x_{i+h})$. Zero mismatches would give
two distinct fixed points of the same affine map with multiplier
$3^q/2^p<1$. One mismatch contradicts equality of the two exponent
sums. Cut after every mismatch. In each block the exponents match
except at the last letter. If the block has length $qa$, smaller
exponent sum $qA$ and ordered starts $x<y$, the common additive
terms in its expansions cancel. Thus
$$
              y-x=2^{qA}g,\qquad g\text{ a positive odd integer},
              \qquad A\ge a.                                \tag{3}
$$
Indeed after multiplication by $3^{qa}$ the difference is a difference
of odd outputs times distinct powers of two. The order is preserved
through the last input of the block. Even for a portion of a block,
its length divided by $q$ is at most the larger of the two starting
logs, by the same divisibility, with oddness of the quotient unnecessary.

We work from now on with $s(h)\le S$ and $q$ sufficiently large
in terms of $S$. All size requirements before invoking the Subspace
Theorem are effective. Put $B_*=B_{S+1}$ and $M_*=2+\lceil1/\lambda_S\rceil$.
It suffices to take $q$ above a computable $q_0(S)$ such that
$$
 \rho\le \min(c/16,1/B_*),\qquad
 M_*\log_2(q+1)/q\le c/16 .                                 \tag{4}
$$
Use the displayed upper bound on $\rho$ and monotonicity for large $q$.

**A block with a surplus.** At least one block has
$$
                            A-L(x)>c .                       \tag{5}
$$
Otherwise start with the block containing the minimum in row one.
Its lower start leads to $m$, so $L(x)\le\mu+A-a$ by (2) applied
to the prefix ending there. Thus $a\le c+\mu$. After blocks of
total normalized length $u$ from the beginning of this block,
the next start on row one has log at most $\rho+\beta u$, measured
from the minimum. The next length is at most its log plus $c$.
Each successive partial length is therefore at most $2u+c+\rho$,
starting with $u=0$. This forces $1\le(2^S-1)(c+\rho)<1$.

**Separation of short multiples.** For a nonzero lag with normalized
circular distance $d$ and at most $T$ mismatches,
$$
                             d\ge2^{-T-1}-\rho .               \tag{6}
$$
Take the positive orientation of length $qd$ and start at $m$.
The larger initial log is at most $\rho+\beta d$. Split the lap
at the mismatches and at its start, making at most $T+1$ portions.
After total length $u$ the larger starting log is at most
$\rho+\beta(d+u)$. To see this for the second row, the distance
from $m$ reduced modulo $q$ is at most $q(d+u)$. By the length
bound following (3), partial lengths satisfy $u'\le2u+\rho+d$.
This gives (6).

## 2. Separating large jumps from the other letters

Suppose $r(h)>R(S)$. The shift by $h$ has orbits of length $r(h)$
on the positions. Call an orbit variable if its letters are not all
equal. There are at most $S$ distinct values of $b_i$ on all variable
orbits together. Indeed a variable cyclic list with $s'$ changes
has $s'$ constant runs, hence at most $s'$ distinct values. Summing
the changes over the orbits gives $s(h)$.

The $S+1$ disjoint intervals $(\lambda_j,\lambda_{j-1}]$ include
one containing no value from a variable orbit. Fix such a $j$ and
write
$$
       N=N_j,\quad B=B_j,\quad \lambda=\lambda_{j-1}.
$$
Select the positions on variable orbits with $b_i>\lambda$.
There are at most $1/\lambda$ selected positions. Set $w_i=0$
at these positions and $w_i=b_i$ elsewhere. Constant orbits cause
no differences. On variable orbits all retained values are at most
$\lambda_j$. Hence
$$
                       \sum_i |w_{i+h}-w_i|\le S\lambda_j .    \tag{7}
$$

We claim that on **every** cyclic interval $I$ of at most $q$ letters,
$$
        \sum_{i\in I} w_i
          \le (\beta+\varepsilon)|I|/q+5/N .                 \tag{8}
$$
Among $0,h,\ldots,Nh$ modulo $q$ there are two points of circular
distance at most $q/N$. These points are distinct since $r(h)>N$.
Their difference in a suitable orientation is $qd\equiv\pm kh$
with $1\le k\le N$ and $0<d\le1/N$. The lag $qd$ has at most
$kS$ mismatches by the triangle inequality. By (4), (6),
$$
                            d\ge1/B .
$$
Take $J=\lfloor1/d\rfloor\le B$. The $J$ points $0,d,\dots,(J-1)d$
on the unit circle are separated by at least $d$, including the
wraparound gap. By (7) the mass of $I$ differs from its mean over
the $J$ translations by these points by at most
$JNS\lambda_j\le1/N$. Writing $l=|I|/q$, every position belongs
to at most $l/d+1$ of the translated intervals. Its multiplicity
divided by $J$ is at most $(l+d)/(1-d)\le l+4/N$.
Since $\sum w_i\le\beta+\varepsilon\le1$, this proves (8).

By (2), on any interval of letters containing no selected position
the height $L$ drops by at most
$$
                           \eta=\varepsilon+5/N .             \tag{9}
$$
This includes every prefix of such an interval. Keeping entire
constant orbits in $w$ is important. Their sizes do not consume
any of the $S$ values used to choose the empty interval.

## 3. A product of linear forms

Take a block satisfying (5), with data as in (3). Write
$$
         X=L(x),\qquad Y=L(y),\qquad D=Y-X,\qquad Z=L(g).
$$
Then
$$
                  Z-D\le X-A<-c,\qquad D>c .                  \tag{10}
$$
Follow the row from $y=y_0$ through this block and onward to the
first occurrence $y_K=m$, where $qa\le K<q$. Before the end of
the block this row is strictly larger than its partner. Let $S_k$
be its exponent sum in the first $k$ letters, with $S_0=0$.
Put $u=S_{qa}/q-A\ge0$. The height of every input before the
block ends is at least $D-\varepsilon$ by (2) on the matching
prefixes. At its output,
$$
                         L(y_{qa})\ge D-u-\varepsilon ,       \tag{11}
$$
by subtracting the two log changes and using nonnegativity of the
other output log.

Retain the following times in increasing order $k_1<\cdots<k_J$.

* Retain $qa$ if $u>c/8$.
* For every selected letter after the block, up to and including
  the step leading to $y_K$, retain the time immediately following
  that letter. Explicitly these are $k$ with $qa<k\le K$ and
  the letter leading from $y_{k-1}$ to $y_k$ selected in §2.

If the list were empty, (9), (11) would give
$\mu\ge D-c/8-\varepsilon-\eta$, impossible by (1), (4), (10).
The last retained height $H_J=L(y_{k_J})$ satisfies
$H_J\le\mu+\eta$, by (9) on the remaining suffix. Write
$H_j=L(y_{k_j})$ and $H_0=D$.

Consider the integer vector of dimension $n=J+1\le 2+1/\lambda\le M_*$
with coordinates
$$
       W_0=3^q(y-x),\qquad
       W_j=3^{q-k_j}2^{S_{k_j}}y_{k_j}\quad(1\le j\le J).
                                                               \tag{12}
$$
Each is positive and at most $2^{5q}$ by (2) and $p\le2q$.
By (3) and oddness of all inputs, their 2-adic orders are
$qA,S_{k_1},\ldots,S_{k_J}$. Each successive gap is at least
$$
              q\theta,\qquad \theta=\min(c/8,\lambda_S)>0 .    \tag{13}
$$
The first gap either includes $qu>qc/8$ or includes the full
exponent of a selected letter after the block. Every later gap
includes such a letter.

At infinity use the forms $W_0,W_1-W_0,\ldots,W_J-W_{J-1}$.
At 2 and 3 use the coordinate forms, with $|p|_p=1/p$. These are
independent systems at each place. The coordinates strictly increase
because
$$
       3^{-k}2^{S_k}y_k
                  = y\prod_{l=0}^{k-1}(1+1/(3y_l)).
$$
Consequently, for $j\ge2$,
$$
             \frac{W_j-W_{j-1}}{W_j}
              \le(q+1)2^{-q(H_{j-1}-\eta)} .
$$
Indeed all inputs from $k_{j-1}$ up to $k_j-1$ have height at least
$H_{j-1}-\eta$. Even if the last step is selected, it is only its
**input** that enters the correction. Use
$1-\prod(1+z_l)^{-1}\le\sum z_l$ for $z_l\ge0$.
For $j=1$ the bound is
$$
              \frac{W_1-W_0}{W_1}
              \le(q+1)2^{-q(D-\eta-c/8-\varepsilon)} .
$$
Here one adds $x/y=2^{-qD}$ to the log-correction estimate.
Up to $qa-1$ use the prefix bound before (11). If $qa$ was
omitted, use $u\le c/8$ in (11) and then (9) up to the input of
the first selected step.

For an integer $w\ne0$ write $[w]=|w|\,|w|_2 |w|_3$. Let $\Pi$
denote the product of the absolute values of all the chosen forms
over the three places. Factoring out the coordinates at infinity
gives
$$
 \Pi=\prod_{j=0}^J[W_j]\prod_{j=1}^J\frac{W_j-W_{j-1}}{W_j}.
$$
Since $[W_0]\le g$ and $[W_j]\le y_{k_j}$ for $j>0$, the heights
telescope. In detail,
$$
 \begin{aligned}
 q^{-1}\log_2\Pi
 &\le Z+\sum_{j=1}^J H_j-\sum_{j=1}^J H_{j-1}
          +J\eta+c/8+\varepsilon+J\log_2(q+1)/q\\
 &\le Z-D+\rho+(J+1)\eta+c/8+J\log_2(q+1)/q\\
 &<-c/2 .
 \end{aligned}                                                 \tag{14}
$$
For the last line, $J+1\le 2+1/\lambda\le3/\lambda$,
$\varepsilon\le1/B_*\le1/N$, and $N\ge128/(c\lambda)$,
so $(J+1)\eta\le18c/128<c/4$. The other three costs are at most
$c/16+c/8+c/16$.

## 4. Excluding fixed subspaces

By (14), $\Pi<\|W\|_\infty^{-c/10}$, where the norm is the
maximum absolute coordinate. For each of the finitely many possible
dimensions the rational case of the $p$-adic Subspace Theorem puts
all these integer points in finitely many proper rational linear
subspaces. See [Schlickewei's theorem in Bilu, Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4).
Enlarge each subspace to a hyperplane with fixed integer equation
$\sum_j b_j'W_j=0$. At the first nonzero coefficient the 2-adic
valuation of the summand is strictly smaller than every later
valuation once $q\theta$ exceeds all the valuations of nonzero
coefficients. This contradicts (13). Thus only bounded $q$ can occur.

There are finitely many words at each $q$ since $p\le2q$, and each
determines at most one fixed point. This proves the finiteness
assertion of Theorem 2. Theorem 1 follows by adjoining the orders
of those finitely many exceptions to the range $r\le R(S)$.

## 5. Counting the exceptional scales

For completeness, we give a computable bound on the **number** of
dyadic indices. Its size is not optimized. We use [Evertse and
Ferretti, Theorem 2.1, pp. 519–520](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=7)
over $\mathbb Q$ for the systems of §3, with coordinate forms at
every other place. The full family has fewer than $2n$ distinct
forms. All local determinants have absolute value 1, so
$\Delta_{\mathcal L}=1$. Also $\mathcal H_{\mathcal L}\le n!$
by the determinant expansion and integrality. Set $R=2n$ in
that theorem.

For $v=\infty,2,3$ and each form round
$q^{-1}\log_2|L_{iv}(W)|_v$ **up** to a multiple $l_{iv}$ of
$\sigma=c/(16n)$. These logarithms before rounding belong to
$[-5,5]$, by positivity and integrality of the increasing coordinates
and their consecutive differences, all at most $2^{5q}$. Hence
there are at most $(2+10/\sigma)^{3n}$ rounded lists. By (14) their
sum is less than $-c/2+3n\sigma<-c/4$. Put
$$
   \bar l_v=\frac1n\sum_i l_{iv},\qquad
   c_{iv}=(l_{iv}-\bar l_v)/40,\qquad Q=2^{40q},\qquad
   \delta=\frac{c}{160n},
$$
and set the weights to zero elsewhere. They sum to zero at each
place and $\sum_v\max_i c_{iv}\le3(10+\sigma)/40<1$.
Integrality outside the three places gives the twisted-height bound
$$
 \mathcal H_{\mathcal L,\mathbf c,Q}(W)
     =\prod_v\max_i\big(|L_{iv}(W)|_v Q^{-c_{iv}}\big)
     \le2^{q\sum_v\bar l_v}<Q^{-\delta}.
$$
Increase the effective $q_0(S)$ in (4) to ensure
$2^{40q}\ge\max(n!,n^{1/\delta})$ for $2\le n\le M_*$.
The cited theorem then gives, for each rounded list, at most
$$
         T_n=10^6\, 4^n n^{10}\delta^{-3}
                 \ln(6n/\delta)\ln\big(\delta^{-1}\ln(6n)\big)
$$
proper rational subspaces covering these points. Here $\ln$ is
the natural logarithm.

For any one containing hyperplane, the minimum 2-adic valuation
of its nonzero summands has to occur twice. For a pair $i<j$
where this happens, the fixed integer
$V=v_2(b_i')-v_2(b_j')$ must satisfy
$$
                     \theta q\le V\le 2q .
$$
The upper bound uses $S_{k_j}\le p\le2q$. Thus for this pair
there are at most $2+\lceil\log_2(2/\theta)\rceil$ distinct
dyadic indices. Consequently a bound on the total number of
indices, including the small $q$, is
$$
 1+\lceil\log_2 q_0(S)\rceil+
 \sum_{n=2}^{M_*}
   (2+10/\sigma)^{3n}\lceil T_n\rceil\binom n2
   \left(2+\left\lceil\log_2(2/\theta)\right\rceil\right),
$$
where $\sigma,\delta$ are chosen for the respective $n$.
All the real upper bounds in this expression can be replaced by
larger elementary integer bounds. This proves the rest of Theorem 2.

## Sources and scope

* H. P. Schlickewei, *Die p-adische Verallgemeinerung des Satzes
  von Thue-Siegel-Roth-Schmidt*, J. Reine Angew. Math. **288**
  (1976), 86–105. The rational formulation used in §4 is
  [Bilu, Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4).
* J.-H. Evertse and R. G. Ferretti, [*A further improvement of the
  Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4),
  Annals of Mathematics **177** (2013), 513–590, Theorem 2.1.
  This published quantitative input is only needed for §5.
* [Two logarithms with a uniform constant](approximations.md)
  and its [Lean certificate](../../ConjectureLab/LogTwoThreeCertificate.lean)
  give the bound on $m$. The proof does not use a range of verified
  Collatz inputs.
* The [Armstrong research notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/questions/rotation-distance-finite-exceptions.md)
  asks for finiteness at every fixed mismatch count without an order
  restriction. Its [chain identity](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/mismatch-chain-ridout-criterion/README.md)
  motivates the use of the difference coordinate. These are
  AI-assisted notes. Here one vector tracks several jumps and
  uses all of their successive real errors.
* The related [short-lag theorem](odd-lag-growth.md) has an effective
  rate when the circular lag is small compared with the period.
  The argument here uses only (6) for those short lags. The paper
  proof above is pending independent review.

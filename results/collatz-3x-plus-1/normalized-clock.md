# What the normalized Collatz arrival profile determines

[Integer clocks](integer-clocks.md) ·
[All dates](all-dates.md) ·
[Real dilations](terminal-dilations.md) ·
[Circle clock](circle-clock.md) ·
[Rational restart](rational-restart.md) ·
[Record information](record-information.md)

## 1. A reduction using only the shape of a distribution

Write $T(2v)=v$, $T(2v+1)=3v+2$. Let $\mathcal A$ be the set of
positive integers whose trajectory visits 1. For $x\in\mathcal A$,
let $t(x)$ be the first shortcut time at 1, $d(x)$ the number of
odd inputs before that visit, and $D(x)=t(x)+d(x)$ the ordinary
time. For $x\notin\mathcal A$ put $D(x)=\infty$. On $\mathcal A$
set
$$
               V(x)=x\,3^{d(x)}2^{-t(x)}\in(1/2,1].
$$
Write $p$ for the natural density of $\mathcal A$, $P$ for the
limiting law of $V$ **conditional** on $x\in\mathcal A$, and
$e(s)=\exp(2\pi i s)$. The limit uses $x$ uniform up to $X$.
The same law holds on $[X,2X)$ by subtraction. Existence and
$p>0$ follow from [Integer clocks, (35)](integer-clocks.md), IC.

**Theorem 1.** Fix computable real numbers $\alpha,\beta$ with
$\alpha\ne0$ and any integer $N$. The following data are Turing equivalent.

* Membership in $\mathcal A$, or the entire table of $D$ with a
  distinguished symbol for infinity.
* The conditional distribution $P$.
* The following one-sided sequence, indexed by $n\ge N$,
  $$
         c_n=\int e\big((\alpha n+\beta)\ln y\big)\,P(dy).
                                                               \tag{1}
  $$
* The single real $p$, by [Record information, Theorem 1](record-information.md).

In particular one may omit the zero frequency and retain just the
tail of **any** arithmetic progression of the Fourier coefficients
of the mean-one arrival profile for either clock. The same is true of
the normalized coefficients $L_*(m)/L_*(0)$ of
[Circle clock, (2)](circle-clock.md). We give the conversions in §6.

A real or complex number is supplied by rational approximations
with any requested absolute error $2^{-k}$. Access to a sequence
is uniform in its index and $k$. A finite measure on a compact
interval or circle is supplied by integrals of rational piecewise
linear tests with the same accuracy convention. Bounded computable
continuous tests with a computable modulus can then be used by
uniform approximation. We mean reductions between these tasks,
with no information hidden in a particular choice of approximations.
The reductions use no value of $p$ when starting with (1).

**Theorem 2.** For the implication from (1) to the full table, it
even suffices to be given
$$
       b_n=\xi\, e(nu)c_n+\epsilon_n,\qquad n\ge N,\qquad
       |\xi|=1,\quad u\in\mathbb R,\quad
               \sum_{n\ge N}|\epsilon_n|^2\le A^2 ,             \tag{2}
$$
with a known rational bound $A\ge0$. The two phases and the errors
can be unknown. This is a one-way assertion when the perturbations
can carry extra information. It includes rounded data with a
square-summable error allowance. In particular an error decreasing
as $O(n^{-1/2-\delta})$ for any $\delta>0$ suffices with a bound
for the constant and the finite initial part.

Sections 8–11 give three refinements. The conditional probability
of a single computable compact event needs only $O(1/X)$ absolute
precision for the table through $X$. For (1)–(2) one can compute
a sufficient finite observation list before seeing the data.
With the additional geometric input of §11 even the real part
alone in (2) suffices, with both phases still unknown.

**Scope.** These are paper deductions from research manuscripts in this
project. They have no external review or Lean verification. In particular
we use the separation for **all real scales** in
[Real dilations, Theorems 1 and 2](terminal-dilations.md), abbreviated
RD, and the estimates [Expansion at a record, (7)](record-expansion.md),
RE, and [Rational restart, (3), (12)–(13), §7](rational-restart.md),
RR. The analytic inputs to those arguments include the published
work of T. Tao, [Forum of Mathematics, Pi **10** (2022), e12](https://doi.org/10.1017/fmp.2022.8),
in particular the nonnegative estimate of Proposition 7.3 used for
marked inverse words. The reductions below add a classical uniqueness
theorem for analytic measures, with a proof in §4. No priority claim
is made. These statements give neither a computable source for the
data in (1) nor a proof of convergence of all Collatz trajectories.

## 2. Computing the conditional law from membership

Use the variable $y=a-B$ of RD for the full measure $M_a$ of visits
to an integer $a$, and write $\eta$ for the measure of first visits
to 1. With $\mathcal S_s\mu=s(y\mapsto sy)_*\mu$, we have
$$
 \begin{gathered}
    \gamma=\log_2 3,\qquad \sigma_0=1-\gamma/2,\qquad
    \eta=\mathcal S_{1/4}M_4,\qquad
    P(dy)=\frac{\eta(dy)}{p\,\sigma_0\ln 2\,y}.
 \end{gathered}                                                  \tag{3}
$$
Indeed the path ends at $4,2,1$ apart from the two shortest
entrances. See [Circle clock, (4)](circle-clock.md) and IC (35),
using $2\sigma_0\ln 2=\ln(4/3)$. In particular $P$ and the
probability law $F_4$ in IC give each other computably. Weight $P$
by $y$, divide by its new mass and take $B=4(1-y)$ to get $F_4$.
Use the inverse change of variable and weight by $1/y$ for the
converse. Neither operation requires $h(4)=\|M_4\|$.

Here is a way to compute $pP$ from membership without assuming
computability of the unrestricted visit measures. For an integer
$H$ sufficiently large and $x$ uniform on $[X,2X)$, take the cut
of RR. Thus $J_i$ counts the odd inputs before time $i$,
$U_i=i-\gamma J_i$, and $a$ is the last upper record of
$U_i-i/16$ satisfying $U_a\le\log_2(X/H)$, including time zero.
Set $Z=T^a x$. By RE (4) and §4,
$$
 \begin{aligned}
  Z&=x3^{J_a}2^{-a}+B,\qquad 0\le B\le C,\qquad Z\ge H,\\
  C&=\frac1{3(2^{\gamma/15}-1)}<16.
 \end{aligned}
$$
It suffices to take $H>C/(1-2^{-1/16})$. Every earlier state
exceeds $Z$. Success is equivalent for $x$ and $Z$, and on
success $V(x)=V(Z)(1-B/Z)$. For any Lipschitz test $\varphi$
on $[1/2,1]$ this gives
$$
 \left|p\int\varphi\,dP-
       \sum_{z\ge H,\ z\in\mathcal A} K_H(z)\,\varphi(V(z))\right|
                \le \frac{C}{H}\operatorname{Lip}(\varphi).     \tag{4}
$$
Here $K_H(z)$ denotes the integer marginal in RR (1). To pass to
the limit take $X\to\infty$ at fixed $H$. The law of $Z$ converges
in the sum of absolute errors by RR (3), so the function applied
to the exact integer may include any membership labels.

For rational $H$ this marginal is computable by RR (13). Its
finite rational approximations converge in total variation with
error $O(h^{-1})$ at depth $h$, uniformly in $H$. As in
[Record information](record-information.md), the word computable
here has its classical existence meaning. One fixed integer upper
bound for the absolute constant can be built into a program. We
supply no numerical value for it. The same convention applies to
the uniform bound from RR (12) below. After selecting $H$ and a
finite approximation, query membership on its finite support and
enumerate first times for the successful entries as in §5. With
$\varphi=1$ the right side of (4) is zero, giving $p$. Division
by the positive computable-relative-to-membership number $p$ now
gives $P$. Computation of (1) from $P$ is immediate.

## 3. Folding the measure onto a circle

Let $\mathbb T=\mathbb R/\mathbb Z$, let $R_u$ act on measures by
translation through $+u$ and put
$$
 \pi(y)=\alpha\ln y\bmod 1,\qquad
 Q=\pi_*P,\qquad
 \mu=\pi_*\big(e(\beta\ln y)P(dy)\big).                          \tag{5}
$$
Then
$$
             Q\perp R_uQ\quad(u\ne0\bmod1),\qquad
             Q\perp ds,\qquad |\mu|=Q.                          \tag{6}
$$
Here $ds$ is normalized length. In particular $\|\mu\|=1$ even
when the map $\pi$ folds the support many times.

To see this, split the line into the strips
$j\le\alpha\ln y<j+1$, $j\in\mathbb Z$. The restriction of $\pi$
to each is a Borel isomorphism onto the circle. An overlap after
a translation through $u$ requires overlap on the line at one
of the scales
$$
                       s=\exp((u+\ell)/\alpha),\qquad
                            \ell\in\mathbb Z.                   \tag{7}
$$
Indeed one can split each strip once more where the addition of
$u$ wraps around, and compare each pair of pieces by the inverse
maps. Singularity of every pair implies singularity of the sums,
since only countably many pairs occur. This uses no simultaneous
choice of null set over uncountably many angles. By RD Theorem 1
and (3) every nonidentity scale separates $P$ from its dilate.
This gives the first assertion. Distinct strips at $u=0$ also
have mutually singular projections, since $\ell\ne0$ for such a
pair. On a single strip the twist has modulus one and the map is
injective. Summing the variations on the mutually singular pieces
proves $|\mu|=Q$.

Finally, if $Q$ had an absolutely continuous part with nonzero
density $f\ge0$, the common part of $f(s)\,ds$ and $f(s-u)\,ds$
would have positive mass for all sufficiently small $u$, by
continuity of translations in $L^1$. This contradicts the first
assertion in (6).

## 4. A one-sided formula for positive tests

We give the analytic step in a form that applies to any singular
complex measure $\zeta$ on $\mathbb T$ with $\|\zeta\|=1$.
Suppose
$$
          b_n=\int e(ns)\,d\zeta(s)+\epsilon_n\qquad(n\ge N),
              \qquad \|\epsilon\|_2\le A.
$$
For any continuous real function $f>0$ on the circle,
$$
 \boxed{\displaystyle
 \int f\,d|\zeta|
    =\sup_{\substack{F=\sum_{n\ge N}a_ne(n\,\cdot)\\
                     \text{finite},\ |F|<f}}
        \left(\operatorname{Re}\sum_{n\ge N}a_nb_n
                     -A\Big(\sum_{n\ge N}|a_n|^2\Big)^{1/2}\right).
 }                                                               \tag{8}
$$
The inequality $\ge$ follows from Cauchy–Schwarz. The standard
F. and M. Riesz theorem gives the reverse inequality, as follows.

**Analytic uniqueness used here.** If a finite complex measure
$\tau$ on $\mathbb T$ satisfies $\int e(ns)\,d\tau=0$ for all
$n\ge N$, then $\tau$ is absolutely continuous. Multiplying by
$e(Ns)$ reduces the assertion to $N=0$. For completeness, let
$E$ be a compact set of length zero. Choose smooth functions
$0\le h_j\le1$ equal to 1 in neighborhoods of $E$, supported
in the $1/j$ neighborhoods of $E$, with
$\int h_j\,ds\le 2^{-j}$. On the open unit disk form
$$
              H(z)=\sum_{j\ge1}\int
                    \frac{e(s)+z}{e(s)-z}h_j(s)\,ds .
$$
The terms have nonnegative real parts and extend continuously to
the closed disk, with boundary real parts $h_j$ by the Poisson
formula and smoothness. The series converges locally uniformly
on the closed disk off $E$ by the support and integral bounds.
Here we identify $s$ with $e(s)$. As $z$ approaches $E$ from
this domain, $\operatorname{Re}H(z)$ tends to infinity by
considering any finite initial sum. Thus
$G(z)=\exp(-1/(1+H(z)))$ extends continuously by 1 on $E$ and
has modulus strictly below 1 elsewhere. For each positive integer
$m$, $G^m$ is uniformly approximable by analytic polynomials on
the closed disk, first by radial contraction and then by Taylor
polynomials. The integral of $G^m$ against the shifted measure
vanishes, so dominated convergence gives zero measure to $E$.
This holds on every compact null set and implies absolute
continuity by regularity of the variation. This is a peak function
proof of the result of F. and M. Riesz, *Über die Randwerte einer
analytischen Funktion*, Fourth Congress of Scandinavian
Mathematicians, Stockholm (1916), 27–44.

**Duality.** Let $t$ be the right side of (8), which is finite
and nonnegative. Write $L(F)=\sum a_nb_n$. By multiplying by a
unit scalar and scaling, and taking a limit to allow equality,
$$
            |L(F)|\le t\,\|F/f\|_\infty+A\|F\|_2 .
$$
The $L^2$ norm is with respect to $ds$ and agrees with the
coefficient norm. Apply complex Hahn–Banach to the subspace
$(F,F)$ in $C(\mathbb T)\oplus L^2(\mathbb T)$ with dominating
seminorm $t\|F_1/f\|_\infty+A\|F_2\|_2$. Equivalently, first
quotient by the kernel if a coefficient is zero. By measure and
Hilbert space duality there are a finite measure $\tau$ and
$g\in L^2$ such that
$$
     L(F)=\int F\,d\tau+\int Fg\,ds,\qquad
              \int f\,d|\tau|\le t,\qquad \|g\|_2\le A.
$$
The weight in the first bound follows by testing $F_1=fG$.
There is also $g_0\in L^2$ with $\int e(ns)g_0(s)\,ds=\epsilon_n$
for $n\ge N$, by taking the $L^2$ sum of $\epsilon_n e(-ns)$.
The measure $\tau-\zeta+(g-g_0)\,ds$ annihilates all the stated
frequencies, so the uniqueness result makes it absolutely
continuous. Consequently the singular part of $\tau$ equals
$\zeta$, and $\int f\,d|\zeta|\le t$. This proves (8).

**Computation.** In (8) one can restrict the coefficients to
rational real and imaginary parts by the strict inequality and
density. For a rational piecewise linear $f>0$ this inequality
can be certified by sampling with an upper bound on the
Lipschitz constant, refining the grid. Running the searches in
parallel lists all valid polynomials. Every objective in (8) can
be approximated to arbitrary precision using the data. Thus we
can enumerate lower bounds tending to the integral. For $0<f<1$
apply the same rule to $1-f$. The two answers add to 1, giving
both upper and lower approximations with a terminating accuracy
test. An affine change reduces every real piecewise linear test to
this case. Bounds for the degrees needed are not required. The
norm-one hypothesis supplies the exact sum in this argument.

For (2) take $\zeta=\xi R_u\mu$. Equations (5)–(6) and (8) give
a method of computing $R_uQ$ with no knowledge of the two phases.

## 5. A finite witness in the case of nonarrival

It suffices to treat $x>32$ with $3\nmid x$. The two values 1
and 2 are immediate. For $3\mid x$ write $x=2^l v$ with $v$ odd,
and replace it by $z=(3v+1)/2\ge5$, a unit modulo 3. The skipped
values exceed 1 and the corrections to the two counts $(t,d)$
are $(l+1,1)$. For a unit $z\le32$ one can pass to $2^l z>32$
and subtract $(l,0)$ on success. Nonarrival is preserved.

**A computable positive part of the visit measure.** Use the
following finite list at $x$ and depth $h$. For positive integers
$g_1,\ldots,g_h$ set
$$
 S_i=\sum_{j\le i}g_j,\qquad W_i=3^i2^{-S_i},\qquad
 B_i=\sum_{j\le i}3^{j-1}2^{-S_j}.
$$
Form the measure $\sum W_h\delta_{x-B_h}$ over the tests
$$
    2^{15S_i}\ge 3^{16i}\quad(1\le i\le h),\qquad
    S_h\le20h,\qquad B_h\equiv x\bmod3^h .                      \tag{9}
$$
The dyadic denominators are inverted modulo $3^h$. By RE (7)
and RR (11)–(12), these measures converge to a measure $\rho_x$
on $[x-C,x]$ in interval discrepancy with error $O(h^{-1})$
uniform in $x$. This gives computable weak integrals, for example
by piecewise constant approximation and the bound on the mass.
By RR §7 the mass is strictly positive at every such $x$.

We have $\rho_x\le M_x$. In fact dropping the first two tests
in (9) gives the full legal-word measure at depth $h$ in IC §2.
Its weak limit is $M_x$ by IC (17), (25) and §7. To recall the
truncation, on the regular words $|S_i-2i|\le K+i^{3/4}$,
the tail of $\sum W_i$ beyond $j$ is at most
$\sum_{i>j}2^{K-(2-\gamma)i+i^{3/4}}$. This tends to zero at
fixed $K$. The mass lost off regular words is uniformly small
for large $K$ by IC (17), and (25) gives convergence at each
fixed prefix. The same estimates apply under the limiting
measure. Order passes to weak limits by testing nonnegative
continuous functions. No rate for the unrestricted measure is
used.

Now
$$
                   \lambda_x=\pi_*(\rho_x(dy)/y)               \tag{10}
$$
is a computable nonzero positive measure on the circle. Its
integrand is safe since $x-C>x/2$. The use of a restricted part
of $M_x$ is essential to this proof of computability.

**The test.** For any $Q'=R_uQ$, even when $u$ is unknown,
$$
 \boxed{\displaystyle
          x\in\mathcal A
          \quad\Longleftrightarrow\quad
          \exists\,\theta\in\mathbb T\quad
                         \lambda_x\le R_\theta Q' .}            \tag{11}
$$
If $x$ first arrives at $(t,d)$, write $s_*=2^t3^{-d}$.
By RD (19), $M_x\le\mathcal S_{s_*}\eta$. Weight by $1/y$
to cancel the dilation factor and project. By (3),
$$
  \lambda_x\le p\,\sigma_0\ln 2\,R_{\pi(s_*)}Q
                   \le R_{\pi(s_*)}Q ,
$$
since $p\le1$ and $\sigma_0\ln 2<1$. In the other case RD
Theorem 2 gives $M_x\perp\mathcal S_s\eta$ for every real $s>0$.
The countable lifting argument of §3 therefore gives
$\lambda_x\perp R_\theta Q'$ for each $\theta$. A nonzero
measure cannot be both singular to and dominated by the same
measure. This proves (11). In the positive case (6) even gives
uniqueness of the angle, namely $\pi(s_*)-u$. For $\alpha=1/\ln6$
and $u=0$ it equals $D(x)\log_6 2\bmod1$. A shrinking interval
for this angle by itself supplies no stopping rule for identifying
an unbounded integer $D$.

Nonarrival has a finite certificate **relative to the given
approximations**. For each fixed angle where domination fails,
some nonnegative rational piecewise linear $f$ satisfies
$$
               \int f\,d\lambda_x>
                       \int f(s+\theta)\,dQ'(s).               \tag{12}
$$
This follows by regularity and uniform approximation. The right
side has Lipschitz constant at most $\operatorname{Lip}(f)$ as
a function of $\theta$. Enumerate such tests, rational centers
$r$ and positive rational radii $a$. Certify the open arc of
center $r$ and radius $a$ whenever (12) at $r$ holds with excess
strictly greater than $a\operatorname{Lip}(f)$. All strictly
valid certificates are eventually found by parallel searches
at increasing accuracy. The arcs cover every point of failure.
A finite family covering the circle is decidable by rational
endpoint comparisons including the endpoints themselves. Search
for such a family. By compactness this search terminates exactly
in the case of nonarrival.

In parallel, enumerate $t\ge0$ in increasing order. For each $t$
test all subsets $0\le i_1<\cdots<i_d<t$, including the empty
one, for
$$
                3^d x+\sum_{j=1}^d3^{d-j}2^{i_j}=2^t .         \tag{13}
$$
This is the [position criterion](positions.md). For clarity,
a length-$t$ parity word specifies one residue class modulo
$2^t$. At each extension the two lifts of an existing class
give next states differing by the odd integer $3^d$ and hence
opposite parities. The class satisfies the congruence obtained
from (13) modulo $2^t$, which has a unique solution since $3^d$
is odd. Thus (13) really gives a visit with these positions.
The first successful $t$ gives both counts and $D=t+d$.
The two searches together decide every input from the data
of (2), without forward simulation of the specified start.
There is no time bound for these searches, and the direct
implementation of (13) enumerates exponentially many subsets.
This proves Theorems 1 and 2.

## 6. Reading either normalized profile

For [Circle clock](circle-clock.md) use its negative sign
convention. By (3) and its (5),
$$
       \frac{L_*(qn+r)}{L_*(0)}
           =\int e\left(-\frac{qn+r}{\ln6}\ln y\right)\,P(dy).
                                                               \tag{14}
$$
For [All dates, §14.1](all-dates.md) use the profile $\Omega_1$
of mean 1, $c=2,3$ and $L=\gamma+c-2$. The conditional phase is
$-\log_2 y\bmod L$. Its formula (32) gives
$$
 \widehat\Omega_1(k)=
       \frac{\ln 2}{\ln 2-2\pi i k/L}
           \int e\left(\frac{k}{L\ln2}\ln y\right)\,P(dy).
                                                               \tag{15}
$$
Thus $k=qn+r$ with arbitrary integers $q\ne0,r$ gives precisely
(1) after dividing by the known nonvanishing factor. Any fixed
initial part may be omitted. The noise allowance in (2) applies
**after** this division. For instance errors bounded by
$C(1+n)^{-3/2-\delta}$ on the profile coefficients for $n\ge1$
suffice with given positive rational $C,\delta$.

A consequence independent of the phases is that the squared
moduli of (1) have divergent sum on every such tail. Otherwise
an $L^2$ density would match all those coefficients of $\mu$,
and the analytic uniqueness result in §4 would make $\mu$
absolutely continuous, contrary to (6). This gives the same
assertion for (14) and for the coefficients in (15) after
removing their explicit factor.

[Record information](record-information.md) uses the mass
$L_*(0)=p\sigma_0\ln2$ and proves a quantitative precision
bound for that one number. Here the mass has been divided out.
Section 10 gives computable finite lists of frequencies and
precisions. We have no comparable asymptotic estimate for them.
For example a computable
rate for the convergence of the normalized finite tables in
[Circle clock, (2)](circle-clock.md) at an arithmetic progression
of frequencies, uniform as an algorithm in frequency and precision,
would suffice to decide $\mathcal A$. The finite sums alone do
not give such a rate. The singularity comparison on all real
scales, the effective positive part (9), and the analytic recovery
(8) play separate roles in this conclusion.


## 7. One real observation per frequency

There is a further reduction when $\beta=0$, with no restriction
on the nonzero frequency spacing $\alpha$. To see the point of
the choice of projection, a cosine measurement alone identifies
a probability with its reflection. A fixed sum of cosine and
sine avoids that ambiguity for arbitrary singular probabilities.
Section 11 also handles a cosine alone for the specific measure
here using an additional intersection theorem.

**Theorem 3.** In Theorem 1 with $\beta=0$ it is enough to give
the single real sequence
$$
       m_n=\operatorname{Re} c_n+\operatorname{Im} c_n
                           \qquad(n\ge N).                      \tag{16}
$$
More generally for the deduction of the full table one can use
$$
       b_n=\int h_n(s)\,dQ'(s)+\epsilon_n,\qquad
       h_n(s)=\cos(2\pi ns)+\sin(2\pi ns),
       \qquad Q'=R_uQ,\qquad
       \sum_{n\ge N}\epsilon_n^2\le A^2,
$$
where $u$ is arbitrary and unknown, the errors are real and $A$
is a known rational bound. In the absence of errors and with
$u=0$ this applies to any progression $m=qn$ through zero in
(14), and to the same progressions in (15) after dividing by
the displayed complex factor. The data need not include $n=0$.

**Uniqueness among probabilities.** For a real measure $S$ on
the circle let $JS$ be its image under $s\mapsto-s$ and form
$$
            \tau(S)=\frac{1-i}{2}S+\frac{1+i}{2}JS .
$$
Then $\int e(ns)\,d\tau(S)=\int h_n\,dS$. If a probability
$S$ also fits the observed sequence with squared error at most
$A^2$, the coefficients of $\tau(S)-\tau(Q')$ on $n\ge N$ are
square-summable. Subtract an $L^2$ density matching them, then
use §4 to see that the difference is absolutely continuous.
In particular
$$
                  \frac{S+JS}2-\frac{Q'+JQ'}2
$$
is absolutely continuous. The second probability is singular,
so it is exactly the singular part of the first. Its mass is
already 1. Consequently $(S+JS)/2$ is singular and so is $S$
by positivity. Both $\tau(S)$ and $\tau(Q')$ are then singular,
forcing equality. Since $S=\operatorname{Re}\tau(S)-
\operatorname{Im}\tau(S)$, this proves $S=Q'$.

**Finite lower bounds.** For every real continuous $f$ one has
$$
 \boxed{\displaystyle
  \int f\,dQ'=
   \sup_{a}\left\{\sum_{n\ge N}a_n b_n-A\|a\|_2
          +\min_{s\in\mathbb T}\left(f(s)-\sum_{n\ge N}a_nh_n(s)\right)
         \right\},}                                             \tag{17}
$$
where $a$ ranges over finite rational sequences. The right side
is bounded above by the integral by testing $Q'$. Conversely take
$r<\int f\,dQ'$. For some $M\ge N$ the point
$((b_n)_{N\le n\le M},r)$ lies outside the compact convex set
$$
   \left\{\left(
    \left(\int h_n\,dS+v_n\right)_{N\le n\le M},\ \int f\,dS
        \right):
           S\text{ a probability},\quad\sum_{n=N}^Mv_n^2\le A^2
          \right\}.
$$
Otherwise, by weak compactness of probabilities on the circle
and the nested constraints, some $S$ would fit at all $M$ and
give $\int f\,dS=r$, contrary to uniqueness. Strictly separate
the point from the compact convex set, with the functional
smaller at the point. The coefficient of the last coordinate
is positive, since the set contains the same first coordinates
and the larger last coordinate $\int f\,dQ'$. Normalize that
coefficient to 1 and write the others as $-a_n$. Taking the
infimum over $S$ and $v$ gives a value on the right of (17)
strictly greater than $r$. Approximate the $a_n$ by rationals
to keep the strict inequality. This proves the formula.

For a piecewise linear $f$ the minimum is computable by a grid
and the Lipschitz bound. Using (17) on $f$ and $-f$ therefore
computes $Q'$. Apply §5 to finish the proof. Any fixed computable
linear combination $a\cos(2\pi ns)+b\sin(2\pi ns)$ with $ab\ne0$
works the same way. In the uniqueness proof use
$\tau(S)=a(S+JS)/2+ib(JS-S)/2$ and rescale the real and imaginary
parts by the corresponding nonzero constants.


## 8. One compact event in the normalized law

We now give a scalar version with the precision order of
[Record information](record-information.md), and then strengthen
the previous reductions by choosing their finite observation
lists **before querying the data**. These refinements also use
the exact carrier and almost sure uniqueness results in
[Closed inverse sets, Theorem 1](terminal-carrier.md), CI.
The status of this input is the same as for RD.

Start at $v_0=4$ and follow all infinite inverse sequences
$T v_l=v_{l-1}$ of positive integers, including those eventually
using only doublings. Set
$$
    q_l=\#\{1\le i\le l:v_i\text{ odd}\},\qquad
    W_l=3^{q_l}2^{-l},\qquad Y_l=v_l W_l .
$$
Here $l$ indexes individual shortcuts. Our fixed event is the set
$$
 \boxed{\displaystyle
     E=\left\{\frac14\lim_{l\to\infty}Y_l:
                   W_l\le2^{-l/16}\text{ for every } l\ge1\right\}
                  \ \subseteq[1/2,1].}                         \tag{18}
$$
For the interval assertion, the forward path from each $v_l$
to 4 continues by $4,2,1$ to its first visit to 1. Neither 1
nor 2 can lead to 4. Thus $Y_l/4=V(v_l)$. Also
$$
         Y_l-Y_{l+1}=\tfrac12 W_l\mathbf1_{\{v_{l+1}\text{ odd}\}} .
$$
Any admissible finite path extends by doublings forever. The
finite rational sets of $Y_l/4$ at level $l$ therefore lie in
$E$, and their Hausdorff distance from $E$ is at most
$2^{-l/16}/(8(1-2^{-1/16}))$. The tests are integer comparisons
after raising to a power. Finite branching and the uniform tail
bound prove compactness. In particular $E$ is a computable compact
set. It has length zero by CI (1), since it lies in $K_4/4$
which has finite measure for the gauge
$\psi(r)=r\sqrt{n\ln\ln n}$, $n=\log_2(1/r)$, at small $r$.

Write $\nu_z$ for the restricted measure in **the $B$ coordinate**
in RE (7). Its image under $B\mapsto z-B$ was denoted by $\rho_z$
in §5. Define
$$
     \kappa=(B\mapsto 1-B/4)_*
               \left(\frac{\nu_4(dB)}{\sigma_0\ln 2\,(4-B)}\right),
       \qquad c_*=\|\kappa\| .                                  \tag{19}
$$

**Theorem 4.** The finite measure $\kappa$ is computable and
nonzero. We have
$$
 \boxed{\displaystyle
       (pP)|_E=\kappa,\qquad
       pP(E)=c_*=K_1(4)+K_2(4),\qquad p=\frac{c_*}{P(E)}.}       \tag{20}
$$
Moreover the actual relative frequency of $V(x)\in E$ among
successful starts tends to $P(E)$, both up to $X$ and on $[X,2X)$.
One rational approximation to the scalar $P(E)$ with error at most
$c_1/X$ for a suitable absolute rational $c_1>0$ suffices to recover
all $D(x)$ for $1\le x\le X$, including nonarrivals.

**Restriction on the inverse sequence.** In the unnormalized
inverse law of IC §7 at 4 the successive odd ancestors occur at
individual times $S_i$. The test in (18) at these times suffices
for all intermediate times, as a doubling decreases $W_l$ by a
factor of two. Hence the event on words is precisely
$$
                S_i\ge(16\gamma/15)i\qquad(i\ge1).              \tag{21}
$$
The inverse law restricted to this event has $B$-image $\nu_4$.
Here it is important to pass from finite to infinite tests without
losing mass. For fixed $K$ the inequalities
$|S_i-2i|\le K+i^{3/4}$ imply (21) for all $i$ sufficiently large
depending only on $K$, since $16\gamma/15<2$. By IC (17) the
mass violating these regularity tests can be made arbitrarily
small uniformly in depth. The same holds on infinite words by
convergence on finite prefixes and monotone convergence. Thus we
may first impose just a fixed initial number of tests (21),
passing to infinite depth by IC (25) and the truncation in §5,
and then let the number of tests increase. Imposing all tests
at each finite depth has the same limit. The additional cutoff
$S_h\le20h$ costs a vanishing mass by RE §2. This proves the
claim using RE (7).

By CI Theorem 1, $M_4$-almost every real coordinate has only
one representing inverse sequence, including comparison with
possible eventually even representations. Thus taking the image
of this restriction agrees with restricting the image to $4E$.
The last statement uses uniqueness against **all** representing
sequences. Uniqueness merely on a subset of full inverse probability
would not by itself justify it. Now (3) proves the first identity
in (20). The mass is positive by RR §7 and computable by (9) at
4 since $4-B\ge2$ on the restricted words. For $y=4-B\in[2,4]$
one has $\omega(4)=1/2$ and
$$
 \sum_{H=1,2}\frac1H
       \left[\min(1,2H/y)-\max(1/2,H/y)\right]_+
             =\left(2/y-1/2\right)+\tfrac12(1-2/y)=1/y .
$$
Applying RR (1) with $H=1,2$ proves the other identities.

**Empirical frequencies.** The strictly positive limiting mass
on the boundary of $E$ calls for a separate argument. Let
$\mathcal B$ be the positive integers reaching 4 at an upper
record of $U_i-i/16$. There is at most one visit to 4. For
$x\in\mathcal B$ the reversed segment to 4 satisfies (18) at
all its steps, by the record inequality on every suffix. Extend
by doublings to obtain $V(x)\in E$. Conversely we do not require
every finite start with $V(x)\in E$ to have this property.

Take $x\in[X,2X)$ reaching 4 at a record $j$. Its next record is
$j+1$ since 4 is even. With $y=x2^{-U_j}=4V(x)$ put
$r=X2^{-U_j}=Xy/x\in(1,4]$. The RR cut of height $H$ selects
this visit precisely for $H\le r<2H$. Thus the cuts $H=1$ and
$H=2$ count $\mathcal B$ disjointly up to at most the single
exception $r=4$ requiring $x=X$. By RR (3) the density of
$\mathcal B$ on the octave tends to $c_*$. This is a lower
bound for the limiting frequency, among all starts, of success
with $V(x)\in E$. The upper bound is $pP(E)=c_*$ by weak
convergence in IC (35) and closedness. The same density up to $X$
follows by adding successive octaves with a negligible lower tail,
allowing integer rounding at their edges. Divide by the limiting
success density $p$.

Membership in $\mathcal B$ is a bounded test, since at the
specified record $j/16\le U_j=\log_2(x/(4V(x)))\le\log_2(x/2)$.
It can be implemented with parity positions as in (13) and a
right side $4\cdot2^j$. The proof gives an asymptotically exact
proxy for the compact event on successful starts.

**Precision.** Since $p\le1$, we have $P(E)\ge c_*>0$ with a
computable positive lower bound. The map $q\mapsto c_*/q$ has
bounded derivative on $[c_*/2,2]$. Therefore the single specified
approximation, with a sufficiently small absolute rational $c_1$
and an independent computation of $c_*$ to sufficient precision,
gives the input required by Record information, Theorem 1.
The arithmetic decoding there applies unchanged. This also gives
Turing equivalence of the scalar $P(E)$ and the table, by (20).
The scalar is right computably enumerable since $p$ is left
computably enumerable. The probabilities in (20) refer to a
fixed set, with no normalizing mass supplied as additional data.


## 9. An effective neighborhood bound without the arrival oracle

Fix a computable $\alpha\ne0$ and put $\mathcal E=\pi(E)$ on
$\mathbb T$. This is a computable compact set of length zero
since $\pi$ is Lipschitz on $[1/2,1]$. Use $F^{[r]}$ for the closed
$r$-neighborhood of a compact set in the circle metric. Set
$$
              \Gamma=pP-\kappa,\qquad Q_{\rm rem}=\pi_*\Gamma .
$$
Although $\Gamma$ need not be known computably, one can find for
every rational $\epsilon>0$ a rational $r>0$ such that
$$
 \boxed{\displaystyle
       \sup_{u\in\mathbb T} Q_{\rm rem}\big(u+\mathcal E^{[r]}\big)
                                  <\epsilon .}                 \tag{22}
$$
The computation is independent of any membership or Fourier data.
The quantifier over **all rotations** is useful even if only one
projection is being observed.

### 9.1. A decomposition with known component measures

Fix an integer $H>C/(1-2^{-1/16})$ with $H>32$. Write $y=z-B$
and define $\Lambda_z$ for $z\ge H$ as the image in $y$ of
$$
         \frac1{\sigma_0\ln 2}
          \left[\min(1/H,2/y)-\max(\omega(z)/H,1/y)\right]_+
                               \nu_z(dB).                      \tag{23}
$$
As in RR, $\omega(z)$ is $2^{-U_l(z)}$ at the first positive
record $l$ or zero if none exists. Each measure is computable
uniformly in $z$. Indeed ignoring $l>16h$ changes $\omega$ by
at most $2^{-h}$, while RR (12) applies to $\nu_z$ and $y\ge z-C$.
The masses equal $K_H(z)$ by RR (1), giving a computable probability
vector with computable tail bounds by RR (13). Also
$\Lambda_z\le(\sigma_0 H\ln 2)^{-1}M_z$ by (9)–(10).

For $z\in\mathcal A$ write $s_z=2^{t(z)}3^{-d(z)}$. Then
$$
 \begin{aligned}
      pP&=\sum_{z\ge H,\ z\in\mathcal A}
                        (y\mapsto y/s_z)_*\Lambda_z,\\
      \kappa&=\sum_{z\ge H,\ z\in\mathcal B}
                        (y\mapsto y/s_z)_*\Lambda_z .
 \end{aligned}                                                   \tag{24}
$$
To justify the marked limit in the first equality, retain the
real correction $B$ at the cut of §2. The unnormalized law on
$Z=z$ of $y=z-B$ converges weakly to (23). Indeed, adding a
test $B\in I$ in RE (8) replaces $I_{a,b,z}$ by
$I_{a,b,z}\cap I$. RE (5), (11) are uniform for these intervals
and the summation region in RE §4 can only shrink. This gives
the same leading approximation, now integrating over $B\in I$.
In RR §4 the averaging over the lattice phases, (9)–(10), is
performed at fixed $B$ before integration. Integrating over
$B\in I$ gives RR (1) with the extra restriction, and integrating
out the phase gives (23). Tightness on the integer coordinate
is unchanged by RR (3). On success the exact observation is
$y/s_z$. This proves the first equality.

To see the second equality, note that all states before $Z$
exceed $Z\ge H$, by the choice of $H$. After the cut, the record
times are precisely the cut time plus the local record times
from $Z$. Thus $x\in\mathcal B$ exactly when $Z\in\mathcal B$.
The limiting submeasure for this event is the second sum. It
is supported on $E$ and dominated by $pP$, and has total mass
$c_*$ by §8. This proves equality by (20). In particular the
two sums in (24) use the same component at each shared index.

### 9.2. No other component charges a rotated copy

For every $z\ge H$ outside the **decidable** set $\mathcal B$,
we claim
$$
           (\pi_*\Lambda_z)(u+\mathcal E)=0
                                  \qquad(u\in\mathbb T).        \tag{25}
$$
This assertion does not use knowledge of whether $z$ succeeds.

First work on the positive line. For every $s>0$ except the
possible arrival scale $s_z$, RD Theorem 2 gives
$M_z\perp\mathcal S_s\eta$. By CI (1), $M_z$ is a fixed multiple
of $\mathcal H^\psi$ on $K_z$, and $\mathcal S_s\eta$ is the
same multiple on $sC_{\{1\},1}$. Here the gauge measure scales
by the factor $s$ as in RD §6. Since $E\subset C_{\{1\},1}$,
this gives $M_z(sE)=0$. Mere singularity without the carrier
identity would not imply this assertion on the specified set.

If $z$ succeeds, consider also $s=s_z$. For any inverse sequence
from $z$ concatenate its beginning with the reversed path from
$z$ to 1, starting now at 1. This is an inverse sequence without
another visit to 1. In fact an inverse ancestor equal to 1 would
require 1 to reach $z>2$. Its coordinate is the old one divided
by $s_z$. Between 1 and 4 it uses the two doublings. The reversed
part from 4 to $z$ violates (18), since the forward visit to 4
is not a record. Hence any resulting coordinate in $E$ has at
least two representations on $C_{\{1\},1}$. Such points are
$\eta$-null by CI Theorem 1. The measure
$(y\mapsto y/s_z)_*M_z$ is dominated by $s_z\eta$ by RD (19),
and $M_z$ is carried by the represented values. It follows that
$M_z(s_z E)=0$ as well. This handles the only remaining scale.
Use (23) and the countably many lifts (7) to obtain (25).

### 9.3. Choosing the neighborhood

For a fixed finite measure $S$ with $S(u+\mathcal E)=0$ at
every $u$, compactness of the circle gives
$$
          \lim_{r\downarrow0}\sup_u S(u+\mathcal E^{[r]})=0 .
$$
Otherwise extract a convergent subsequence of offending angles
and use continuity of the measure from above at the limiting
compact set. For $S=\pi_*\Lambda_z$ in (25) an admissible $r$
at any desired positive tolerance is **searchable**. Use the
continuous function
$$
  f_r(s)=\max\big(0,\min(1,2-\operatorname{dist}(s,\mathcal E)/r)\big).
                                                               \tag{26}
$$
It is 1 on $\mathcal E^{[r]}$, vanishes outside
$\mathcal E^{[2r]}$, and is computable with Lipschitz bound
$1/r$. The supremum over $u$ of $\int f_r(s-u)\,dS(s)$ is
computable by a grid, so one can certify strict upper bounds.
Run the accuracy searches for dyadic $r$ in parallel.

Now omit a computably chosen tail in (24) of mass below
$\epsilon/2$, and keep every remaining $z\notin\mathcal B$,
whether successful or not. Use (25) and the preceding search
to find a common radius for which the **sum** of these finitely
many suprema is below $\epsilon/2$. Passing from $y$ to $y/s_z$
only changes the angle. This proves (22). The use of suprema
before summation removes any need to know the true angles.


## 10. A finite observation list chosen in advance

**Theorem 5.** Fix any of the observation rules in Theorems 1–3
and its parameters, including the error bound where applicable.
For every $X\ge1$ one can compute in advance a finite list of
indices and absolute precisions sufficient to determine every
$D(x)$ for $x\le X$. With a weak measure oracle use finitely
many piecewise linear tests and precisions. The list requires
neither answers to earlier queries nor any input about arrivals.
For frequency data an arbitrary lower index cutoff can be imposed
in the construction. Even the noisy versions have this property.

More precisely, the list suffices to estimate $c_*/p$ within
any prescribed positive rational tolerance. The length of
the computation extracting the dates after the observations
is still subject to the qualification in Record information.
Computable bounds for the sizes of the queries should not be
confused with practical estimates. The proof involves searches
over polynomials and the convention about absolute constants
in §2.

**Weak observations.** For $Q'=R_uQ$, (20) and (22) give
$$
     c_*\le p\max_v\int f_r(s-v)\,dQ'(s)\le c_*+\epsilon          \tag{27}
$$
when $2r$ is admissible in (22). At $v=u$ the whole known part
is counted. At every $v$ the other part has mass below
$\epsilon$ on the support of the test. The maximum can be
estimated with any prescribed accuracy using finite grids
and uniform piecewise linear approximations, known before
querying $Q'$ or $P$. Since $p\ge c_*$, (27) gives the assertion
for weak observations.

**Complex observations.** Use (1) or (2) and introduce the known
complex measure
$$
           \kappa_\beta=\pi_*\big(e(\beta\ln y)\kappa(dy)\big).
$$
It is computable, supported on $\mathcal E$, singular to length
and of variation norm exactly $c_*$ by (6) and $\kappa\le pP$.
Indeed restricting the positive measure before folding preserves
singularity between distinct strips. We have
$$
          p\mu=\kappa_\beta+\Gamma_\beta,\qquad
                       |\Gamma_\beta|\le Q_{\rm rem}.
$$
Take a positive rational $\epsilon<c_*/4$ and choose $r$ as
in (27), decreasing it further if needed. Choose a small positive
rational $b<1$ and set $f=b+(1-b)f_r$. We may require
$$
                b<\epsilon,\qquad (1+A)\|f\|_2<\epsilon.        \tag{28}
$$
Indeed $\mathcal E$ has length zero, the integral of $f^2$ for
fixed $r,b$ is computable, and these strict tests can be searched.
Take $N$ at least 1 by discarding terms.

By (8) for $\kappa_\beta$ with zero errors one can search for a
finite polynomial $F=\sum_{n\ge N}a_ne(n\,\cdot)$ with rational
complex coefficients satisfying
$$
               |F|<f,\qquad
          \operatorname{Re}\int F\,d\kappa_\beta>c_*-\epsilon . \tag{29}
$$
The proof of the supremum identity works for every mass, or
one can apply it after normalization. Only the construction of
both upper and lower estimates in §4 needed a known mass.
All strict tests in (29) can be certified without using the
observations. In particular $\|a\|_2<\epsilon/(1+A)$ by (28).

Form the single expression
$$
                  Z=\max_{v\in\mathbb T}
                       \left|\sum_n a_ne(-nv)b_n\right|.        \tag{30}
$$
Its error due to the unknown $\epsilon_n$ is at most $\epsilon$.
In the error-free part the test acts on $\mu$ as $F(s+u-v)$,
with a common scalar of modulus one. For the known term its
absolute integral is at most $c_*$ before dividing by $p$,
and exceeds $c_*-\epsilon$ at $v=u$. For the other term the
absolute integral is at most $\epsilon+b<2\epsilon$ by (22)
and (29), uniformly in $v$. Since $p\le1$,
$$
                     |pZ-c_*|\le4\epsilon.                     \tag{31}
$$
When phases are known one may simply align them and take the
real part as in (29). The finite list in (30) suffices to
compute $Z$ within another $\epsilon$. Indeed $|b_n|\le1+A$,
so a grid with Lipschitz bound $2\pi(1+A)\sum n|a_n|$ and
input errors of size at most $\epsilon/(2+2\sum|a_n|)$ suffices,
with the grid chosen for error below $\epsilon/2$. All these
choices precede any queries. Division of the error bound by
$c_*\le p$ proves the desired estimate for $c_*/p$.

**Real observations.** We include the details because (16)
permits one real number per frequency. Work with
$h_n=a\cos(2\pi n\,\cdot)+b\sin(2\pi n\,\cdot)$ for fixed
computable $ab\ne0$ and $n\ge N\ge1$. For a singular finite
positive measure $S$ and $f>0$ continuous, real duality gives
$$
     \sup_{\substack{G=\sum_n t_n h_n\ \text{finite}\\
                t_n\in\mathbb Q,\ |G|<f}}
                         \int G\,dS=\int f\,dS .                \tag{32}
$$
Indeed a real signed measure annihilating this span is absolutely
continuous. Apply analytic uniqueness to its complex measure
$\tau$ from §7 and recover the measure from the two parts of
$\tau$. Now extend the functional from the span with norm
$\|G/f\|_\infty$ as in §4. The extension must have singular
part $S$, proving the lower bound. The upper bound is immediate.

Let $S=\pi_*\kappa$. Choose $r$ as in (27) and take the test $f$
of (28), calling its small baseline $b_0$ to avoid conflict with
the sine coefficient. Strengthen the second test there to
$$
           \left(1+A\sqrt{2/(a^2+b^2)}\right)\|f\|_2<\epsilon .
$$
For every $v$ apply (32) to $R_v S$ with envelope $f(s-v)$.
Thus there is $G$ as in (32) with
$$
            |G(s)|< f(s-v),\qquad
                         \int G\,d(R_v S)>c_*-\epsilon .
$$
Both strict inequalities persist on a neighborhood of $v$.
We can compute a finite family of such polynomials covering all
angles. Enumerate rational centers and polynomials, certifying
a positive rational margin in both inequalities at the center.
For the first inequality use the uniform Lipschitz bound on $f$
under translation and for the second use $c_*\operatorname{Lip}(G)$.
Enumerate the resulting rational subarcs of validity until a
finite cover is obtained. Every angle is covered since each
chosen strict margin at a real angle remains positive at nearby
rational centers, with the same polynomial. Compactness gives
termination.

For each listed $G$ use $\sum t_n b_n$, where $b_n$ now denotes
the real observation of §7 for this choice of $h_n$. The noise
contributes at most $\epsilon$ since
$\|t\|_2=\sqrt{2/(a^2+b^2)}\|G\|_2$ by orthogonality. The
maximum of these real sums satisfies (31) as well. At least
one of the polynomials has the required large integral for the
true angle $u$. For every polynomial the integral against
$R_uS$ is at most $c_*$, and the integral against the rotated
remainder has absolute value below $2\epsilon$ since its
envelope is localized at some center. Finite rational input
precisions follow as for (30). This proves Theorem 5 by §8.

**Sparse subsequences.** A consequence for (1) is that there
exists a computable increasing sequence $n_j$ with
$n_{j+1}-n_j\to\infty$ such that the observations on just these
indices still determine all dates. The noiseless sequence has
the same degree as $\mathcal A$. This also holds for (16).
At stage $k$ use the construction for accuracy $2^{-k}$ for
$c_*/p$, with frequency spacing $k\alpha$ and the original
$\beta$. Use the resulting finite list on indices divisible
by $k$ in the original sequence. Start sufficiently far out
that the gap from all earlier indices is at least $k$. The
restricted errors still have norm at most $A$, and $e(nu)$
on this progression just changes the angle. The new spacing
is legitimate for (16) since there $\beta=0$. Sort each list
in increasing order, discard duplicates and include a dummy
index in an empty stage if necessary. This is a computable
subsequence of density zero. No preassigned rate of gap growth
or degree bound for (29) is asserted.


## 11. A cosine alone and superposed observations

A further geometric input removes the restrictions on the
projection in §7. It is the theorem on
[Exceptional slopes](terminal-slopes.md), ES, specifically
its consequence for the maps $y\mapsto s y^v$, $s>0$,
$v\notin\{0,1\}$. It has the same manuscript status as RD.
The proof in this section can use just §§2–4 and 8–10.

**Theorem 6.** For arbitrary computable reals $\alpha\ne0,\beta$,
one real observation per frequency of the form
$$
      b_n=\operatorname{Re}\big(\xi e(nu)c_n\big)+\epsilon_n,
       \qquad n\ge N,\quad |\xi|=1,\quad
                   \sum_{n\ge N}|\epsilon_n|^2\le A^2           \tag{33}
$$
suffices for the full table with the finite lists of Theorem 5.
Here $u$ and $\xi$ may both be unknown and $A$ is the known
rational bound as before. In particular the noiseless cosine
sequence with $u=0,\xi=1$ and the noiseless sine sequence have
the degree of the table. The sparse subsequence assertion also
holds for (33).

More generally let $\alpha_0=\alpha,\alpha_1,\ldots,\alpha_m$
be a fixed finite list of distinct nonzero computable reals. Put
$\pi_j(y)=\alpha_j\ln y\bmod1$. Consider complex observations
$$
       d_n=\xi e(nu)c_n+
             \sum_{j=1}^m e(nu_j)\int e(n\pi_j(y))\,dS_j(y)
                               +\epsilon_n ,                  \tag{34}
$$
where $u_j$ are arbitrary, $S_j$ are unknown complex measures
with $|S_j|\le B_j P$ for known nonnegative rational $B_j$,
and the same bound on the complex errors holds. The conclusion
on determination with finite lists still holds. In fact we
only need $\alpha_j\ne\alpha$ for $j\ge1$. The nuisance terms
need no given twist or phase.

**Separating different spacings.** For every $j\ge1$ and every
$z\ge H$ of §9, we have
$$
       ((\pi_j)_*\Lambda_z)(v+\mathcal E)=0
                                   \quad(v\in\mathbb T).         \tag{35}
$$
Here $\mathcal E=\pi_0(E)$. Indeed $\pi_j(y)=v+\pi_0(r)$
requires $r=s y^{\alpha_j/\alpha}$ for one of countably many
$s>0$. The image of $M_z$ under each such map on any compact
positive interval is singular to $\eta$ by ES since the
exponent is neither 0 nor 1. The image on this interval is
absolutely continuous with respect to $\mathcal H^\psi$ by CI
and bi-Lipschitz invariance of null sets for this gauge. For
the latter, each fixed Lipschitz factor $C>0$ satisfies
$\psi(Ct)/\psi(t)\to C$. Since $\eta$ is a positive constant
times the restriction of this gauge measure to a set containing
$E$, the singular image gives zero mass to $E$. This proves
(35) by (23). The same argument works for the full $P$ and its
submeasures.

Apply the effective procedure of §9.3 to **all** indices $z$
in (24), including $\mathcal B$, for each of the finitely many
new spacings. The map $y\mapsto y/s_z$ before applying $\pi_j$
again gives just a rotation. For every rational $\epsilon>0$
we can thus choose $r>0$ in advance so that (22) holds with
radius $2r$ and in addition
$$
       \sum_{j=1}^m B_j\sup_v
            ((\pi_j)_*(pP))(v+\mathcal E^{[2r]})<\epsilon .
                                                                    \tag{36}
$$
The computable mass tail used here is unchanged. One may
divide the error budget by $1+\sum B_j$ before the finite
search.

**Recovery.** Choose the baseline $b$ of (28) also small enough
that $b(1+\sum B_j)<\epsilon$. The extra terms in (34) change
the expression under the absolute value in (30), after
multiplication by $p$, by less than $2\epsilon$ for every $v$,
by (36) and the envelope in (29). Consequently the bound in
(31) becomes $6\epsilon$ with $d_n$ as input. Use
$1+A+\sum B_j$ in the grid bound. This proves the general case.

For (33) take $d_n=2b_n$. The additional term has spacing
$-\alpha$, rotation $-u$ and measure
$\overline{\xi}\,e(-\beta\ln y)P(dy)$, with bound 1. The error
bound doubles. All the choices still precede the data. The last
construction of §10 works with simultaneous multiplication of
all spacings by $k$, retaining the original twists. This proves
the sparse assertion. The use of a known coefficient modulus
in the main term matters in (30), where it fixes the recovered
normalization.

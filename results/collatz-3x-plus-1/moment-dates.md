# Predicting an exact Collatz date from the odd positions' moments

Let $T(2x)=x$, $T(2x+1)=3x+2$. Stop at the **first** attainment of
the global minimum $m(x)=\min_{i\ge0}T^i x$, at shortcut time $t$.
For positive integral inputs these quantities always exist. Write
$\epsilon_i=T^i x\bmod 2$, $u_i=\sum_{l<i}\epsilon_l$ and $d=u_t$.
Use either of the two dates
$$
                    J_c=t+(c-2)d,\qquad c=2,3 .
$$
On restricting to $m(x)=1$, these are the shortcut and ordinary
first arrivals at 1. For any fixed integer $r\ge1$, observe the
moments
$$
 P^{(b)}_j=\sum_{i<t}\binom{b+i}{j}\epsilon_i,\qquad
                      1\le j\le r .                         \tag{1}
$$
The shift $b$ is a nonnegative integer, usually zero. It lets us
account for a separately supplied prefix. The count $d$ is omitted.
The predictor sees the statistics (1). The available data in each
version are specified below.
No method of computing these statistics from $x$ is assumed.

## 1. The probability laws

Choose $x$ uniformly from $[1,X]\cap\mathbb Z$ in a single class
$x\equiv a\bmod Q$ for odd $Q\le X^\kappa$. In this paper one may
use either all such inputs or restrict to a fixed minimum $m_0$
with $m(m_0)=m_0$ and $3\nmid m_0$, in particular to $m_0=1$.
Write $\mathcal A$ for the chosen minimum condition. Put
$$
 \begin{gathered}
 \gamma=\log_2 3,\quad \lambda=2-\gamma,\quad L=c-\lambda,\quad
 n=\log_2 X,\quad D_0=n/\lambda,\quad N=2D_0,\quad
 z_j=\frac{\lambda j-cn}{L\sqrt N},\\
 D_N=\operatorname{diag}(N^{k+1/2})_{k=1}^r,\quad
 V_N=\det D_N=N^{r(r+2)/2},\qquad \beta=b/N .
 \end{gathered}                                             \tag{2}
$$
We allow $0\le\beta\le B_0$ with any fixed $B_0$. The smooth
center and the coordinate of an observed integer vector $v$ are
$$
 M_k(b,N)=\tfrac12\left(\binom{b+N}{k+1}-\binom b{k+1}\right),
 \qquad w_v=D_N^{-1}(v-M(b,N)).
 \tag{3}
$$
The binomials are polynomials also for real $N$.

Use a standard Brownian motion $B$ on $[0,1]$, its endpoint
$Z=B(1)$ and its independent bridge $\mathbb B(s)=B(s)-sZ$.
Define
$$
 H_k(s)=\frac{(\beta+s)^k}{2k!},\qquad
 \bar H_k=\int_0^1 H_k(s)\,ds,\qquad
 A_k=\bar H_k+\frac{\gamma}{\lambda}H_k(1),
$$
$$
 \begin{aligned}
 G_k&=\int_0^1 (H_k-\bar H_k)\,dB,\\
 \Sigma_{kl}&=\int_0^1 (H_k-\bar H_k)(H_l-\bar H_l)\,ds,\qquad
 \Omega=\Sigma+AA^T .
 \end{aligned}                                             \tag{4}
$$
The matrix $\Sigma$ is positive definite by polynomial independence
modulo constants. $G$ is independent of $Z$. These parameters depend
on $\beta$, and remain uniformly nondegenerate for $\beta$ in a
compact interval. Write $g_S$ for a centered normal density with
covariance $S$, also in dimension one.

Let $\Phi$ be the continuous positive $L$-periodic date profile
in [Minimum local time](minimum-local-time.md), abbreviated ML,
(3) and (21), appropriate to the minimum condition. Use its mean
$\bar\Phi=L^{-1}\int_0^L\Phi(s)\,ds$ and let
$\rho=2L\bar\Phi/\lambda$. This is the limiting probability of
$\mathcal A$ among the starts in the class, by ML (26)–(28).
In particular $\rho=1$ when all minima are allowed.

### Theorem 1. A joint local limit

Write $\#(j,v)$ for the number of starts satisfying the input
conditions, $\mathcal A$, $J_c=j$ and $P^{(b)}=v$. Write $\#(v)$
for the count with the date unrestricted. For a sufficiently small
$\kappa>0$,
$$
 \frac{Q\sqrt{\pi D_0}\,V_N}{X}\#(j,v)
       =\Phi(j-n)e^{-z_j^2/2}\,g_\Sigma(w_v-Az_j)+o(1),
 \tag{5}
$$
$$
 \frac{Q V_N}{X}\#(v)=\rho\, g_\Omega(w_v)+o(1).
 \tag{6}
$$
Both errors are absolute and uniform in all integer $j,v$,
the input classes, moduli and indicated shifts. The assertions
use $X\to\infty$ with fixed $r,B_0,\mathcal A,c$.

### Theorem 2. The best date guess in one cell

For $w_v$ in any fixed compact set, the exact cell is eventually
nonempty. Put
$$
 \tau^2=(1+A^T\Sigma^{-1}A)^{-1},\qquad
 \mu_v=\tau^2 A^T\Sigma^{-1}w_v .
$$
Uniformly on such cells and in the other parameters of Theorem 1,
$$
 \Pr(J_c=j\mid P^{(b)}=v,\mathcal A)
   =\frac{\lambda}{L\sqrt N}\frac{\Phi(j-n)}{\bar\Phi}
                          g_{\tau^2}(z_j-\mu_v)+o(N^{-1/2}).
 \tag{7}
$$
The class and range of $x$ are understood in all the probabilities.
The distribution of $z_{J_c}$ in the cell thus approaches the normal
law with mean $\mu_v$ and variance $\tau^2$ in distribution-function
distance. The maximum success probability of **one** guess of the
integer date, even allowing randomization independent of $x$, is
$$
 \boxed{\displaystyle
 \frac{\lambda}{L\sqrt{2\pi N}\,\tau}
           \frac{\max \Phi}{\bar\Phi}+o(N^{-1/2}).}
 \tag{8}
$$
For lists of at most $o(\sqrt N)$ guesses the probability tends
to zero. The lists may be arbitrary functions of the given data.
The latter vanishing conclusion also holds after averaging over
all cells by tightness. We assert the precise equivalent (8) on
compact normalized cells, without multiplying uncontrolled tail
errors by $\sqrt N$.

For the ordinary Legendre polynomials $\mathcal L_j$ normalized
by $\mathcal L_j(1)=1$, the variance obeys
$$
 \tau^{-2}=\frac{1}{\lambda^2}
 \sum_{j=0}^r (2j+1)\big(\gamma-2\mathcal L_j(-1-2\beta)\big)^2 .
 \tag{9}
$$
In particular for unshifted positions,
$$
 \tau^{-2}=
 \frac{(\gamma^2+4)(r+1)^2-4\gamma(-1)^r(r+1)}{\lambda^2}.
 \tag{10}
$$
At each fixed $r$, the width in dates is still of order
$\sqrt{\log X}$. The estimates do not assert uniformity as
$r\to\infty$. See [Moment recovery](moment-recovery.md) for
deterministic results when the number of moments grows.

Section 6 treats a known binary residue, including an arbitrary
prescribed prefix of a sufficiently small linear length.
Section 7 gives the distribution of the whole prefix on a central
date and moment cell.

### Inputs

These are paper deductions from research manuscripts of this project.

* ML (3), (4), (6), (25) and (28) supply a date upper bound on
  every odd progression in the stated range, the unmarked and
  path limits, and concentration of the additional clock count
  near its deterministic date-dependent center.
* [Polynomial positions](polynomial-positions.md), abbreviated PP,
  §2 and (13), supplies a uniform cancellation estimate for finite
  binary words grouped by an affine residue. Its analytic part
  uses the unweighted estimates in [Integer clocks](integer-clocks.md),
  (7), (34), via [the scalar position sum](odd-positions-law.md), §4.
* [All dates](all-dates.md), §§10–11, develops the single-guess
  calculation and the initial word comparison **before** prescribing
  the exact moments. The periodic factor in (8) is essential even
  though it disappears in the conditional weak limit.

The cited manuscripts use, among other results,
[Tao's published work](https://doi.org/10.1017/fmp.2022.8).
We do not derive the required analytic inputs from that paper alone
and have not independently established all the inputs here. The
Gaussian projection and the new local estimates below are on paper.


## 2. Cancellation with information from an entire suffix

Write $e(z)=\exp(2\pi i z)$, $\|\theta\|$ for distance to the nearest
integer and
$$
 {\cal M}(\theta)=\max_{1\le l\le r} N^{l+1/2}\|\theta_l\| .
$$
In the sums below use $1\le x\le X$, $x\equiv a\bmod Q$ and
$\mathcal A$. We may impose $J_c=j$ or leave the date unrestricted.
Use the corresponding normalizing factor
$$
      b_X=Q\sqrt{\pi D_0}/X \quad\text{or}\quad b_X=Q/X.
$$
The mass after multiplication by $b_X$ is bounded in both cases.

**Lemma 3.** Fix $B_1>0$. For a sufficiently small constant $\delta>0$
let $p=\lfloor\delta n\rfloor$. With a sufficiently small
$\kappa>0$,
$$
 \left|b_X\sum_x f(x)e(\theta\cdot P^{(b)}(x))\right|
             \ll (1+{\cal M}(\theta))^{-B_1}
 \tag{11}
$$
in either of the following cases.

1. $|f|\le1$ is any function of $u_p,T^p x$. Thus the entire
   future after the cut can be used. We can also multiply by
   $e(\sum_{i<p}l_i\epsilon_i)$ where the real sequence $l_i$
   is constant on a bounded number of consecutive intervals.
2. $|f|\le1$ is any function of the first $2p$ bits alone.

The implicit constant can depend on the number of intervals in
case 1. The allowed $\kappa,\delta$ can be chosen independently of
that number. In particular they can be fixed for all the separate
finite-dimensional tests in a path convergence proof.

### Early minima

Except for $O(X^{1-\eta})$ inputs for some absolute $\eta>0$, the
first minimum is strictly after $2p$. We justify this elementary
assertion before using any condition on the dates. At
$q=\lfloor n/2\rfloor$ the first $q$ bits of a random start are
uniform up to total variation $O(2^q/X)$ by the binary parity
bijection. The affine formula reads
$$
 T^q x=3^{u_q}2^{-q}x+C_w/2^q,\qquad
 C_w=\sum_{i:w_i=1}2^i 3^{\sum_{l>i}w_l}.
$$
Under fair bits $\mathbb E(C_w/2^q)=q/4$ by the update of the
correction, and $u_q\le (1/2+\eta_0)q$ outside exponentially
small probability for any fixed $\eta_0>0$.
Choose $\eta_0$ with $\gamma(1/2+\eta_0)<1$. The binomial tail
and Markov's inequality give $T^q x\le X^{1-\eta_1}$ outside a
power-saving exceptional set for some $\eta_1>0$. If
$x>X^{1-\eta_1/3}$ and $2p\le\eta_1 n/3$, then
$T^i x\ge2^{-i}x>X^{1-\eta_1}$ through time $2p$.
This proves the claim, discarding $x\le X^{1-\eta_1/3}$.
The cost remains a power saving with either normalization in (11)
on choosing $\kappa$ small. All such errors can be absorbed in (11)
since $\mathcal M(\theta)$ is polynomially bounded in $n$.

### Proof for a suffix test

Fix a word $w$ of length $p$, its count $k$ and $y=T^p x$. Then
$$
        2^p y=3^k x+C_w,\qquad
        2^p y\equiv 3^k a+C_w\pmod{3^k Q}.               \tag{12}
$$
An integer solution has exactly this word by peeling the identity
one step at a time. A positive $y$ forces a positive initial integer,
since nonpositive integers stay nonpositive. Replace $x\le X$ by
$y\le X_k=3^k 2^{-p}X$ at a total cost $O(2^p)$, using
$0\le C_w<3^k2^p$ and uniqueness of the word for each input.
Outside the early exception, the minimum condition becomes the
same condition on $y$, the date becomes
$J_c(y)=j-p-(c-2)k$ if a date was prescribed, and the moment
vector is the sum of the prefix vector and $P^{(b+p)}(y)$.
We can use these tests on all candidate $y$, at the stated cost
for any erroneous early minimum. Indeed the discarded upper endpoint
shift could only have reduced the set of actual starts.

For fixed $k$ and $C_w\bmod 3^k Q$, the admissible $y$ belong to
one class modulo $3^k Q$. The date upper bound ML (3) applied at
$X_k$ therefore gives
$$
 \#\{y\}\ll \frac{X_k}{3^k Q\sqrt n}
                   =\frac{X}{2^p Q\sqrt n}              \tag{13}
$$
when a date is imposed. The constants are uniform since
$\log X_k\asymp n$ and $3^k Q\le X_k^{\kappa_0}$ for the exponent
$\kappa_0$ of ML on choosing $\delta,\kappa$ small. Without a date
the trivial bound $X/(2^p Q)+1$ suffices. The other weights and the
suffix phase are fixed at given $k,y$. By grouping the prefix words
at their count and residue, the left side of (11) is bounded, up
to the power-saving errors, by a constant times
$$
 \sum_{k=0}^p\sum_{a'\bmod3^k Q}
   \left|2^{-p}\!
       \sum_{\substack{|w|=p,\ \sum w_i=k\\C_w\equiv a'\bmod3^kQ}}
             e\left(\sum_{i<p}\left(l_i+
                     \sum_{j=1}^r\theta_j\binom{b+i}j\right)w_i\right)
       \right|.                                          \tag{14}
$$
For $b=0,l_i=0$ this is PP (13), with $p\asymp N$.

We specify the changes to PP (13) in the general case.
On a segment starting at $s$ the new coefficients of degree $k\ge1$
in local binomial coordinates are
$\theta'_k=\sum_{j=k}^r\binom{b+s}{j-k}\theta_j$.
The inverse matrix has $-b-s$ in place of $b+s$. Both are integral,
and $b+s=O(N)$. Thus on a segment of length $\gg N$ the quantity
$\max l^{k+1/2}\|\theta'_k\|$, with $l$ its length and maximum
over $1\le k\le r$, is comparable to $\mathcal M(\theta)$.
The constant term is harmless at fixed weight.

In the short initial interval of length $\lfloor\epsilon p\rfloor$
used in the proof of PP (13), one of the constant pieces of the
additional phase has length $\gg N$. Submultiplicativity from
PP §2 lets us apply PP (7) there and bound all other factors by one.
This still gives $\exp(-c{\cal M}^{1/(r+1/2)})$ up to a constant.
The positive suffix estimate and the Plancherel step in PP §3
are unchanged. In particular the modulus range comes from the
unweighted positive estimate, with its error order and $\epsilon$
chosen before the constant $c$ for contraction is used. A smaller
cutoff constant in the spatial depth there accommodates any fixed
number of pieces. Taking $\kappa$ sufficiently small that
$Q\le e^{\kappa_1 p}$ for the resulting PP exponent proves (11).

### Proof for an initial word test

First establish the preceding bound without the extra test for
general input size and for shifts in a fixed larger compact ratio
range, with some positive exponent for the odd modulus. Now choose
$\delta$ small enough to use this bound after fixing any word of
length $2p$. This order of choices avoids circularity. In this
second application the internal cut in the proof of the preceding
bound can use its own fixed fraction.

Use (12) with length $2p$ and its corresponding change of upper
endpoint. For each word, apply the preceding result to the
remaining sum with $X_k'=3^k2^{-2p}X$, modulus $3^k Q$, shift
$b+2p$ and the corresponding date or free date. Indeed
$3^k Q\le (X_k')^{\kappa_2}$ for the already chosen exponent
$\kappa_2$ if $\delta,\kappa$ are small, and the new length scale
is comparable to $N$. The resulting bound in the original
normalization is
$$
          O\!\left(2^{-2p}(1+{\cal M}(\theta))^{-B_1}\right)
$$
per word, before the endpoint and early-minimum errors which
are already bounded in aggregate. Sum over the words, with
arbitrary weights of modulus at most one. This proves Lemma 3.

### A useful consequence

Choose $B_1>2r$ and keep the corresponding $\delta,\kappa$. Let $E$
be an event of either type in Lemma 3 without the extra phases.
Write $m(E)=b_X\#E$ with the same date and minimum restrictions.
For all $v$,
$$
            V_N b_X\,\#\{E,\ P^{(b)}=v\}
                      \ll m(E)^{1/2}.                    \tag{15}
$$
Indeed in Fourier inversion take the geometric mean of the trivial
bound $m(E)$ and (11). In the variable $u=D_N\theta$ on the
centered fundamental box the resulting majorant
$C m(E)^{1/2}(1+|u|)^{-B_1/2}$ is integrable, and the change of
variables costs $1/V_N$. Events described by the suffix only
outside the exceptional set of early minima can be used with an
additional error $O(X^{-\eta'})$ in (15) for some $\eta'>0$,
after decreasing the exponent for $Q$ as needed.


## 3. Proof of Theorem 1

Consider any sequence with $z_j\to z$ finite and
$\beta\to\beta_0$ in the prescribed range. In limit formulas
evaluate (4) at $\beta_0$. On this date, ML (4) gives the path
limit $\mathbb B(s)+sz$ in uniform topology for the interpolated
values $(2u_i-i)/\sqrt t$ at $i/t$. We also have
$$
 d=(j-n)/L+O_{\mathbb P}(1),\qquad
 \frac{t-N}{\sqrt N}\ \longrightarrow\ \frac{\gamma}{\lambda}z
             \quad\text{in probability}.                 \tag{16}
$$
Indeed ML (25) permits truncation to finitely many minima and,
for each, finitely many offsets in its geometric series (21).
Its error is summed over all the counts. The profile is bounded
away from zero on central dates. This proves the first assertion,
and $t=j-(c-2)d$ gives the second. Without a prescribed date the
corresponding joint limits are Brownian motion $B$ and
$\gamma Z/\lambda$ by ML (6) and the relations following (28).

Write $S_i=2u_i-i$. For the moment coordinate $k$ we have
$$
 P_k^{(b)}-M_k(b,t)
                   =\tfrac12\sum_{i<t}\binom{b+i}k(S_{i+1}-S_i).
$$
After division by $N^{k+1/2}$ this tends on the given date to
$\int_0^1 H_k(s)\,d(\mathbb B(s)+sz)=G_k+z\bar H_k$.
Indeed summation by parts gives the endpoint term and a Riemann
sum against the derivative of the deterministic polynomial weight.
The weights $\binom{b+ts}k/(2N^k)$ and their first derivatives
converge uniformly in probability to $H_k,H_k'$ by $t/N\to1$.
The factor $\sqrt{t/N}$ also tends to one. This argument only
uses continuous-path convergence, with the integral interpreted
by integration by parts. Further,
$$
 \frac{M_k(b,t)-M_k(b,N)}{N^{k+1/2}}
     =H_k(1)\frac{t-N}{\sqrt N}+o_{\mathbb P}(1)
$$
by expansion of the binomial polynomial. This gives $G+Az$
for the centered and scaled observed vector on a date.
The same calculation without a prescribed date gives $G+AZ$,
of covariance $\Omega$. The convergences are joint with the paths.

For either choice of date restriction, take the Fourier transform
of the measure placing mass $b_X$ at the normalized moment vector
for each allowed start. Lemma 3 with $B_1>2r$ bounds it by
$C(1+|u|)^{-B_1}$ in the centered box
$D_N[-1/2,1/2]^r$. Extend by zero outside this box.
With no prescribed date the mass tends to $\rho$. With a date
we may also take a subsequence where $j-n$ converges modulo $L$,
so the mass tends to the corresponding limit of
$\Phi(j-n)e^{-z_j^2/2}$ by ML (3). Dominated convergence gives
$L^1$ convergence of the transforms. The change of variables
$u=D_N\theta$ in inversion on the integer lattice proves (5)
and (6) uniformly in the target vector. Gaussian densities here
depend continuously in sup norm on the indicated compact parameter
sets, justifying replacement of the limits by their current
parameters. If $|z_j|\to\infty$, the total normalized mass tends
to zero by ML (3). Apply (15) to the whole event, giving uniform
convergence to zero on the left of (5) as well.
The subsequence argument proves all the stated uniformities.

## 4. Proof of Theorem 2

The joint density of $Z,G+AZ$ at $(z,w)$ satisfies
$$
 g_1(z)g_\Sigma(w-Az)
     =g_\Omega(w)\,g_{\tau^2}(z-\tau^2 A^T\Sigma^{-1}w).
 \tag{17}
$$
This follows by completing a square in the exponent and integrating
in $z$. Divide (5) by (6), using the positive lower bound for
$g_\Omega$ on each prescribed compact set and
$\rho=2L\bar\Phi/\lambda$. This proves (7).

The spacing of $z_j$ is $\lambda/(L\sqrt N)$. In any fixed compact
interval, sum (7) in successive blocks of $\lfloor N^{1/4}\rfloor$
integers $j$. The Gaussian changes by $o(1)$ within each such
block, and the mean of $\Phi(j-n)$ tends to $\bar\Phi$ uniformly
in the initial phase since $1/L$ is irrational. For a proof,
approximate by a trigonometric polynomial and sum each nonconstant
mode geometrically. Thus the sum in a compact interval is the
corresponding Gaussian probability up to $o(1)$. The Gaussian
means stay bounded and the variances range over a compact subset
of $(0,\infty)$, so increasing compact intervals gives tightness
and convergence in distribution-function distance.

The two separate maxima in (7) give the upper bound in (8).
Use a block of $\lfloor N^{1/4}\rfloor$ dates around the nearest
one to $\mu_v$ in the rescaled coordinate. The Gaussian is uniformly
within $o(1)$ of its maximum there. The same irrational-rotation
argument, applied to a continuous nonnegative function supported
where $\Phi$ is near its maximum, gives the matching lower bound.
Randomization is a convex combination of the single-date probabilities.
A union bound proves the list statement on compact sets. Tightness
of $w_v$ follows from the weak limit in §3, so for $o(\sqrt N)$
guesses the conclusion persists after averaging without a compact
restriction.

## 5. Evaluation by Legendre polynomials

The functions $q_k=H_k-\bar H_k$, $1\le k\le r$, form a basis for
the mean-zero polynomials of degree at most $r$, with Gram matrix
$\Sigma$ in $L^2[0,1]$. Since $H_k(-\beta)=0$, (4) gives
$$
                    A_k=\frac{\gamma q_k(1)-2q_k(-\beta)}{\lambda}.
$$
Thus $A^T\Sigma^{-1}A$ is the squared norm of this evaluation
functional in the dual of that polynomial space. Indeed if a
polynomial has coefficient vector $c'$, its squared norm is
$(c')^T\Sigma c'$ and its image is $(c')^T A$.
An orthonormal basis is
$\sqrt{2j+1}\,\mathcal L_j(2s-1)$, $1\le j\le r$, by Legendre
orthogonality. The square of the functional on the missing constant
polynomial equals 1, so including that term gives
$1+A^T\Sigma^{-1}A$. This is (9). At $\beta=0$ use
$\mathcal L_j(-1)=(-1)^j$ and
$\sum_{j=0}^r(-1)^j(2j+1)=(-1)^r(r+1)$ to get (10).


## 6. Arbitrary binary classes of short linear length

Consider the unshifted moments and prescribe, in addition to the
odd class, a word $\omega$ of length $l$ at the beginning.
Use the iterated shortcut map for these $l$ bits, including beyond
any early minimum. This is one class modulo $2^l$. Assume
$2^l Q\le X^{\kappa'}$ for a sufficiently small fixed $\kappa'>0$.
Let $k=\sum\omega_i$ and put
$$
 \begin{gathered}
 X'=3^k2^{-l}X,\quad n'=n-l+\gamma k,\quad
 N'=2n'/\lambda,\quad Q'=3^k Q,\quad \beta'=l/N',\\
 j'=j-l-(c-2)k,\qquad
 v'_q=v_q-\sum_{i<l}\binom iq\omega_i .
 \end{gathered}                                          \tag{18}
$$
Use (2)–(4) at the primed size with shift $b'=l$. In particular
$w'=D_{N'}^{-1}(v'-M(l,N'))$ and
$$
 z'=\frac{\lambda j'-cn'}{L\sqrt{N'}}
       =\frac{\sqrt N z_j-(2k-l)}{\sqrt{N'}},
 \qquad \Phi(j'-n')=\Phi(j-n).                           \tag{19}
$$
The last equality is exact since $j'-n'=j-n-Lk$.

Let $\#_\omega(j,v)$ and $\#_\omega(v)$ include this word restriction.
Then (5) and (6) hold for these counts with all normalizations and
right sides replaced by the primed ones. In particular
$Q'/X'=2^l Q/X$. In (7) and (8) use the primed parameters and
require $w'$ to lie in a fixed compact set. The estimate is uniform
even when the prescribed initial word is very atypical under fair
bits.

Indeed cut at $l$ as in (12). The resulting $y$ lie in one class
modulo $Q'$, admissible for Theorem 1 at $X'$ for small enough
$\kappa'$. Their remaining data are exactly $j',v'$ at shift $l$
outside the early-minimum and endpoint errors. With
$2^l Q\le X^{\kappa'}$ the total errors $O(X^{1-\eta}+2^l)$
from §2 are negligible even after multiplication by the largest
primed normalization, by taking $\kappa'$ smaller than a fixed
positive fraction of $\eta$. This proves the assertion.

For a single octave $X/2<x\le X$ the same results (5)–(8) and
their primed versions hold with the range size $X$ in the
denominators of the normalized counts replaced by $X/2$, and
with $\Phi$ replaced by
$$
                 \Psi(v)=2\Phi(v)-\Phi(v+1).
$$
Here $n$ and the parameters in (2) still use the upper endpoint.
Subtract the two results at $X$ and $X/2$. On compact normalized
sets the smooth variables change by $o(1)$, and off compact sets
the approximating densities are uniformly small. Indeed the
normalized variables for the two endpoints differ by an affine
map tending to the identity, with uniformly bounded inverse.
The primed version has the same property. The continuous
profile $\Psi$ is nonnegative by the count formula and irrational
rotation on a central block, and has mean $\bar\Phi>0$.
The maxima argument requires only the positive mean. Some dates
can have vanishing leading term in an octave. We will use $[1,X]$
for the next conditional statement.

## 7. The initial parity word on a date and a moment cell

Return to $b=0$ and condition on $\mathcal A$, $J_c=j$ and
$P^{(0)}=v$ with $z_j,w_v$ in fixed compact sets. For $2^lQ$
as in §6, write $R(\omega)$ for the probability of an initial
word divided by $2^{-l}$. Dividing the two formulas (5) and using
(19) gives
$$
 R(\omega)=
 \left(\frac{N}{N'}\right)^{(r+1)^2/2}
 e^{(z_j^2-(z')^2)/2}
 \frac{g_{\Sigma'}(w'-A'z')}{g_\Sigma(w_v-Az_j)}
 +o(1).                                                   \tag{20}
$$
Here $A',\Sigma'$ use the shift $\beta'$. The absolute error is
uniform over **all** words. In particular the ratios are uniformly
bounded, since $N'\asymp N$ and the unprimed denominator is
bounded below. Thus any event defined by the prefix has conditional
probability at most a constant times its fair-word probability. The cancellation of the periodic factor uses its exact
phase in (19).

**Corollary.** The total variation distance of the first $l$ bits
from independent fair bits tends to zero exactly when $l=o(n)$.
For $l$ beyond the range of §6, the necessary direction follows by
projection to a shorter prefix, assuming $Q\le X^{\kappa''}$ with
$\kappa''<\kappa'$ to leave room for a short linear length.

To prove the claim we describe the transition. Pass to any sequence
with $z_j\to z$, $w_v\to w$ and $l/N\to a_0$ in the range of (20).
Here $0\le a_0<1$ by the choice of $\kappa'$. Under a fair word,
$$
 S=\frac{2k-l}{\sqrt N},\qquad
 U_q=N^{-q-1/2}\sum_{i<l}\binom iq(\omega_i-\tfrac12)
$$
converge jointly to $B(a_0)$ and
$\int_0^{a_0}s^q\,dB(s)/(2q!)$. For example, every linear
combination is a sum of independent centered bounded signs with
maximum coefficient $O(N^{-1/2})$. Its variance is a Riemann sum
for that of the stated limit, and expansion of the product of
cosines proves the assertion, including variance zero.
Under the same law,
$$
 \begin{gathered}
 N'=N-l+\frac{\gamma}{\lambda}\sqrt N S,\qquad
 \beta'\longrightarrow\frac{a_0}{1-a_0},\\
 w'_q=\left(\frac N{N'}\right)^{q+1/2}
     \left((w_v)_q-U_q-\frac{\gamma S}{2\lambda q!}
                 +o_{\mathbb P}(1)\right).
 \end{gathered}                                           \tag{21}
$$
The last equality follows by subtracting
$\binom l{q+1}/2+M_q(l,N')=\binom{l+N'}{q+1}/2$
from the unprimed center in (3).

For $a_0=0$, (19)–(21) give $R\to1$ in fair probability and
hence in $L^1$ by boundedness. In general the limiting ratio is
the conditional density of $(Z,G+AZ)$ at $(z,w)$ given $B$ up to
$a_0$, divided by its unconditional density there. To check it,
write
$$
 (G+AZ)_q=\frac1{2q!}
       \left(\int_0^1 s^q\,dB(s)+\frac{\gamma}{\lambda}Z\right).
$$
The contribution of the observed segment is the limiting pair
$S,U_q+\gamma S/(2\lambda q!)$. Rescale the remaining Brownian
increments to $[0,1]$. The remaining endpoint gets the factor
$\sqrt{1-a_0}$ and coordinate $q$ the factor $(1-a_0)^{q+1/2}$,
with shift $a_0/(1-a_0)$ in (4). The density change contributes
the determinant factor in (20). This verifies the ratio.

Write $\Lambda$ for this limiting density ratio. The limiting
variation distance is $\tfrac12\mathbb E|\Lambda-1|$, by
boundedness of (20). For $a_0>0$ it is strictly positive.
Indeed under this conditional Gaussian law the variance of
$B(a_0)$ is at most $a_0(1-a_0)$ by conditioning on the endpoint
and then additional linear coordinates, whereas its unconditional
variance is $a_0$. The limiting density ratio therefore cannot
be constant. It is strictly positive, so the limit is also less
than one. Projection and subsequence compactness prove the claimed
criterion, with the stated room for the odd modulus.

## 8. Scope

The order $\sqrt{\log X}$ for the uncertainty in one date before
observing the moments and the extremization of a periodic profile
were already present in [All dates](all-dates.md). Here the data
include exact integer values of several moments with a growing
number of possible outcomes. A list bound based only on that
number of outcomes would be insufficient. Equations (5), (7),
(9) and (20) quantify the additional information in the specified
statistics. They do not settle the first visit of an arbitrary
integer. See [Conditional paths](moment-bridges.md) for the path
and local-time consequences of the same Fourier bounds.

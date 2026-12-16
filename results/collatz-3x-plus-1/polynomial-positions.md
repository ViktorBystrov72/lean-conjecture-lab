# Polynomial moments of Collatz odd positions and simultaneous congruences

Write $T(2k)=k$, $T(2k+1)=3k+2$. A successful positive input $x$ first
reaches 1 at shortcut time $t$ after $d$ odd inputs. Put
$\epsilon_i=T^i(x)\bmod2$. For any fixed $r\ge1$ define the integer vector
$$
 P(x)=(P_1,\ldots,P_r),\qquad
 P_j=\sum_{i=0}^{t-1}\binom ij\epsilon_i .
$$
The missing zeroth coordinate is $d$. These are the first Taylor
coefficients at $1$ of the parity polynomial $\sum_i\epsilon_i z^i$.
Binomial coefficients give coordinates with no extra divisibility
conditions from changing the polynomial basis. For example
$\sum_i i^2\epsilon_i=2P_2+P_1$ always has the parity of $P_1$.

## 1. Results

### A fixed pair of clocks

Let $d\to\infty$, $|t-2d|\le C\sqrt d$, $Y=2^t/3^d$.
Take a uniform positive start with these exact first-visit clocks.
One can restrict $x/Y$ to a fixed interval of positive limiting mass,
and $x$ to any one class of an odd modulus $Q\le\exp(\kappa d)$.
Use the following center, scale and covariance:
$$
 m_j(t,d)=\frac dt\binom{t}{j+1},\qquad
 D_t=\operatorname{diag}(t^{j+1/2})_{j=1}^r,\qquad
 \Sigma_{ij}=\frac{1}{4i!j!}
       \left(\frac1{i+j+1}-\frac1{(i+1)(j+1)}\right).
 \tag{1}
$$
Let $g_\Sigma$ be the density of the centered Gaussian of covariance
$\Sigma$. This matrix is positive definite since the variance of a
nonconstant real polynomial on $[0,1]$ is positive.

**Theorem 1.** For a sufficiently small $\kappa>0$, uniformly over the
indicated clocks and progressions, with $V_t=\det D_t=t^{r(r+2)/2}$,
$$
 \sup_{z\in\mathbb Z^r}
 \left|V_t\Pr(P=z)-g_\Sigma(D_t^{-1}(z-m(t,d)))\right|\to0,
 \tag{2}
$$
$$
 \sum_{z\in\mathbb Z^r}
 \left|\Pr(P=z)-V_t^{-1}g_\Sigma(D_t^{-1}(z-m(t,d)))\right|\to0 .
 \tag{3}
$$
For any varying finite-index subgroup $\Gamma\subseteq\mathbb Z^r$
of index $M$ define
$$
 \sigma_t=\min_{0\ne\xi\in\Gamma^*}|D_t\xi|,\qquad
 \Gamma^*=\{\xi:\xi\cdot w\in\mathbb Z\ \text{for all }w\in\Gamma\}.
$$
The law of $P\bmod\Gamma$ tends to uniform probability in total variation
exactly when $\sigma_t\to\infty$. For every $B>0$, on possibly decreasing
$\kappa$ depending on $B$,
$$
 \max_{c\in\mathbb Z^r/\Gamma}
       |M\Pr(P\in c)-1|\ll_B \sigma_t^{-B}\qquad(\sigma_t\ge1).
 \tag{4}
$$
The implicit constant can also depend on $r,C$ and the fixed interval.
For separate congruences $P_j\bmod m_j'$ the criterion is just
$m_j'=o(t^{j+1/2})$ for every $j$.

### Clock and position congruences together

Now take $1\le x\le N$, with no congruence condition on $x$.
Give each successful input mass $1/N$ and each other input zero mass.
Write $p_N$ for the total mass. Put
$$
 \ell=\log_2 N,\quad K=\sqrt\ell,\quad \gamma=\log_2 3,\quad
 \alpha=1/\gamma,\quad\lambda=2-\gamma,\quad t_*=2\ell/\lambda.
$$
For any varying subgroup $\Gamma\subseteq\mathbb Z^{2+r}$ of finite index
let $\pi_{N,\Gamma}$ be the measure induced by $(t,d,P)\bmod\Gamma$,
and let $U_\Gamma$ be uniform probability on the quotient.
For $\xi=(a,b,\theta)\in\mathbb R^{2+r}$ define
$$
 \sigma_N=\min_{0\ne\xi\in\Gamma^*}
  \sqrt{K^2(a+\alpha b)^2+b^2+\sum_{j=1}^r t_*^{2j+1}\theta_j^2}.
 \tag{5}
$$

**Theorem 2.** With total variation defined by half the $\ell^1$ distance,
$$
 \|\pi_{N,\Gamma}-p_N U_\Gamma\|_{\rm TV}\to0
       \quad\Longleftrightarrow\quad \sigma_N\to\infty.
 \tag{6}
$$
Moreover $p_N$ has a positive limit under the stated inputs below, and
if $\sigma_N\to0$ the distance is $p_N-o(1)$.
Equation (18) gives an approximation uniform in the lattice even through
the transition. Formula (5) allows congruences mixing clocks and
moments with coefficients depending on $N$.

### Dependencies

This paper extends the argument for
[the first moment](odd-positions-law.md) and
[the threshold for the two clocks](clock-threshold.md).
Theorem 1 uses the following research inputs from this project.

* [Exact dates, paths and local times at the first minimum](minimum-local-time.md)
  (ML), (15) with minimum 1, supplies the weak bridge law and denominator
  at all the stated central pairs. In particular the limiting mass of an
  interval above refers to its mass for the measure $\mu_1$ in ML (15).
* The positive suffix estimate in [the first-moment proof, §4](odd-positions-law.md#4-removing-the-loss-at-small-frequencies)
  uses [Integer clocks](integer-clocks.md) (IC), (7) and (34), including
  [Mixed moduli](mixed-moduli.md). The upper bound (15) in that proof
  uses [the full clock law](full-clock-law.md), §3, (9) and (10).
* Theorem 2 also uses the unmarked clock law and tightness in
  [the clock threshold, §4](clock-threshold.md#4-the-analytic-input-and-the-limiting-law-on-the-plane).
  The necessity in (6) uses the singularity input from
  [All dates](all-dates.md), §15.2.

The estimates in §2 below and the elementary version of §3 are independent
of these inputs. The other results are paper deductions using the listed
analytic arguments, which have not been independently established here.
The input on paths is important. The unconditional law of a short
initial parity word does not imply the same law after a first visit has
been fixed.

## 2. A uniform polynomial phase estimate

Use $e(x)=\exp(2\pi i x)$ and $\|x\|=\operatorname{dist}(x,\mathbb Z)$.
For a binary word $w$ write $j(w)=\sum_i w_i$ and
$$
 C_w=\sum_{i:w_i=1}2^i3^{\sum_{l>i}w_l},\qquad
 P_j(w)=\sum_i\binom ijw_i .
$$
For $\theta\in\mathbb R^r$ define
$$
 R(i)=\sum_{j=1}^r\theta_j\binom ij,\quad
 M_p=\max_{1\le j\le r}p^{j+1/2}\|\theta_j\|,\quad
 \beta=1/(r+1/2).
$$
For any real sequence $R$ on the $p$ positions set
$$
 \Delta_p(R)=\sum_{k=0}^p\sup_{\omega\in\mathbb R}
       \left|2^{-p}\sum_{|w|=p,\ j(w)=k}
             e\left(\sum_{i<p}R(i)w_i+\omega C_w\right)\right|.
$$
For the polynomial above we will prove
$$
 \boxed{\ \Delta_p(R)\le C_r\exp(-c_r M_p^\beta).\ }     \tag{7}
$$
The additive frequency $\omega$ may depend on the count. Adding a
constant to all $R(i)$ has no effect. Because
$C_{uv}=3^{j(v)}C_u+2^{|u|}C_v$, splitting into consecutive intervals
bounds $\Delta_p(R)$ by the product of the analogous quantities for
the restricted sequences, each indexed from zero. We keep the original
values of $R$ on those intervals.

### Removing the affine frequency on one interval

For a sequence $R$ on $n+1$ positions put
$H(i)=2R(i)-R(i+1)$, $0\le i<n$. Let
$$
 A_n(H)=\sum_k\left|2^{-n}\sum_{|v|=n,\ j(v)=k}
                       e\left(\sum_i H(i)v_i\right)\right|.
$$
Then
$$
 1-A_n(H)\le20(1-\Delta_{n+1}(R)).                       \tag{8}
$$
Indeed choose for each count a maximizing frequency and the unit direction
of the resulting mean. The mean squared distance from the chosen direction
is $2(1-\Delta_{n+1})$. For a uniform word $v$ of length $n$ the phases
of $v0$ and $0v$, denoted by $A,B$, use the same frequency.
Since $C_{v0}=C_v$ and $C_{0v}=2C_v$,
$A^2\overline B=e(\sum_i H(i)v_i)$. If their comparison direction is $a$,
then $|A^2\overline B-a|^2\le5(|A-a|^2+|B-a|^2)$.
Each term on the right conditioned on its end bit costs at most twice
the original expectation. Optimizing the direction for $H$ gives (8).

For any matching $\mathcal M$ of positions, condition on the pair sums
and all singletons. These data determine the count. Averaging the two
possible orientations of each mixed pair gives
$$
 A_n(H)\le\prod_{\{i,j\}\in\mathcal M}
      \frac{1+|\cos(\pi(H(i)-H(j)))|}{2}
 \le\exp\left(-c\sum_{\{i,j\}\in\mathcal M}\|H(i)-H(j)\|^2\right).
 \tag{9}
$$
In particular if $1-\Delta_{n+1}(R)\le\eta$ for a sufficiently small
$\eta>0$, the sum in (9) is $O(\eta)$ for every matching.
Average over uniformly random matchings of maximum size.
Each pair is present with probability $1/(n-1)$ for even $n$ and $1/n$
for odd $n$, when $n\ge2$. Thus for some $a\in\mathbb R$,
$$
 \sum_{i<n}\|H(i)-a\|^2\ll\eta .                         \tag{10}
$$
One may take $a=H(j)$ for a suitable $j$ by averaging over $j$.

### Recovering the polynomial coefficients

Suppose the interval starts at $s\ge0$, has length $n+1\ge r+2$,
and $R$ on this interval is the restriction of the polynomial above.
Regard $H(i)=2R(s+i)-R(s+i+1)$ as a real polynomial in $i$.
Under (10) choose representatives $h_i$ of $H(i)-a$ modulo one
with $\sum_i h_i^2\ll\eta$. Any forward difference of order $r+1$
of these representatives at consecutive indices is an integer,
because the same difference of the polynomial is zero.
Its absolute value is at most $2^{r+1}\max_i|h_i|<1$ if $\eta$ is
sufficiently small in terms of $r$. Hence all these differences vanish.
It follows from the Newton expansion that
$$
 h_i=\sum_{j=0}^r b_j\binom ij,\qquad
 |b_j|\ll_r \sqrt\eta\, n^{-j-1/2}.                     \tag{11}
$$
For the bound consider the normalized Gram matrix on $0\le i<n$
of the $r+1$ functions $n^{-j}\binom ij$, with inner product divided
by $n$. It tends to the positive definite Gram matrix of $x^j/j!$
on $[0,1]$. It is positive definite at every $n\ge r+1$ by linear
independence there. Its least eigenvalue is therefore bounded below
by a positive constant depending only on $r$, proving (11).

Write $R(s+i)=\sum_{j=0}^r a_j(s)\binom ij$.
For $j\ge1$ the coefficient of $H$ is $a_j(s)-a_{j+1}(s)$ with
$a_{r+1}(s)=0$. Its difference from $b_j$ is an integer by taking
forward differences at zero. Summing from $j$ to $r$ in (11) gives
$$
 \|a_j(s)\|\ll_r n^{-j-1/2}\qquad(j\ge1).
$$
Translate back to the original origin by Vandermonde's identity,
using $\binom{-s}{k}\in\mathbb Z$:
$$
 \theta_j=\sum_{k=j}^r\binom{-s}{k-j}a_k(s).
$$
Since $s\le p$, existence of even one interval with
$\Delta_{n+1}>1-\eta$ forces
$$
 M_p\ll_r(p/n)^{r+1/2}.                                 \tag{12}
$$

For large $M_p$ take $B=\lfloor c_r' M_p^\beta\rfloor$, with
$c_r'>0$ small enough, and divide the first $B\lfloor p/B\rfloor$
positions into $B$ equal intervals. Since $M_p\le p^{r+1/2}/2$ we
can ensure $n+1=\lfloor p/B\rfloor\ge r+2$ and $n\ge p/(2B)$.
Choosing $c_r'$ still smaller makes (12) impossible for any interval.
The product bound is at most $(1-\eta)^B$. Increasing the leading
constant for bounded $M_p$ proves (7).


## 3. Passing to a first visit at specified clocks

Take $Q$ odd and let
$$
 \mathcal E_p(\theta,Q)=\sum_{k=0}^p\sum_{a\bmod 3^kQ}
   \left|2^{-p}\sum_{\substack{|w|=p,\ j(w)=k\\C_w\equiv a\bmod 3^kQ}}
              e(\theta\cdot P(w))\right|.
$$
For every $B>0$ and a sufficiently small $\kappa_B>0$,
$$
 \mathcal E_p(\theta,Q)\ll_{r,B}(1+M_p)^{-B}
       \qquad(1\le Q\le e^{\kappa_B p}).                 \tag{13}
$$
Here are the details of adaptation from
[the first moment](odd-positions-law.md), abbreviated OP.
Split at $l=\lfloor\epsilon p\rfloor$, $n=p-l$, for a small fixed
$\epsilon>0$. The prefix phase uses the original polynomial and the
suffix phase uses $R(l+i)$. This translation affects none of the
positive mass estimates. For prefix count $i$ and suffix count $k$
the modulus is $q=3^{i+k}Q$. Equation (8) of OP bounds the
$\ell^1$ norm at fixed counts by the supremum of the prefix Fourier
coefficient times $(q\sum_a P_k(a;q)^2)^{1/2}$, where $P_k$ here
denotes positive suffix mass as in OP, with the binomial moment
notation reserved for $P_k(w)$.

Use OP (12) with spatial depth
$b_0=\lfloor c M_p^\beta\rfloor$ for large $M_p$ and with error order
$A>B/\beta$. Take $c$ small enough that $1\le b_0\le n/3$ in this range.
Omit suffix counts outside $[n/3,2n/3]$ at exponential cost. Restrict
each remaining positive suffix class to mass at most
$3^{b_0}\pi_n(k)/q$ by retaining the same proportion of each word in
that class. The total deleted mass after convolution is
$O_{r,A}(b_0^{-A})$ as in OP §4. The sum over all counts of the retained
terms is bounded by $3^{b_0/2}\Delta_l(R)$. Since
$M_l\gg_{r,\epsilon}M_p$ for large $p$, (7) gives exponential decay
in $M_p^\beta$ if $c$ is small enough. This proves (13).
The choices are in the order $A$, then $\epsilon,\kappa_B$ for the
positive suffix estimate, then $c$ for contraction.

For each interval $I$ and residue $a\bmod Q$, the consequence at the
central clocks of §1 is
$$
 \left|\sum_{\substack{x\in I,\ (t(x),d(x))=(t,d)\\x\equiv a\bmod Q}}
          e(\theta\cdot P(x))\right|
     \ll_{r,B,C}
       \frac{Y}{Q\sqrt d}\left(1+\max_j t^{j+1/2}\|\theta_j\|\right)^{-B}
 \tag{14}
$$
for $Q\le e^{\kappa d}$ with a sufficiently small $\kappa>0$.
Use $p=\lfloor\epsilon' d\rfloor$ with a small fixed $\epsilon'>0$.
The argument of OP §5 applies to all polynomial phases. In detail,
if $w$ is the prefix, $k=j(w)$ and $y=T^p x$, then
$$
 2^p y\equiv3^k a+C_w\pmod{3^kQ}.
$$
The suffix phase is determined by $y$ using its shift by $p$.
Replacing $x\in I$ by $2^p y/3^k\in I$ costs $O(2^p)$ as in OP.
There are $O(Y/(2^p Q\sqrt d))$ possible $y$ at each $k$ and residue
by OP (15), since $t-p,d-k$ are in its range and $3^kQ$ is sufficiently
small. Group the prefix words by $k,C_w\bmod 3^k Q$ and use (13).
Here $p\asymp t$, and the endpoint error is exponentially small on
the scale in (14) if $\epsilon',\kappa$ are small enough.

**Elementary version.** Without any analytic input one still has
$$
 \mathcal E_p(\theta,Q)\ll_r (p+1)\exp(-c_r M_p^\beta)
$$
for $Q\le e^{\kappa p}$ with a sufficiently small fixed $\kappa>0$.
In OP (7) replace the cutoff on the real correction by
$\exp(c' M_p^\beta)$ with sufficiently small $c'$, using (7) here
for the prefix. This uses only distinctness of numerators at fixed
count and the first moment of the real correction. The trivial bound
$Y/(2^p Q)+1$ on possible $y$ then gives the upper bound
$$
 \frac{C_rY}{Q}(d+1)
 \exp\left(-c_r\Big(\max_j t^{j+1/2}\|\theta_j\|\Big)^\beta\right)
$$
for the left side of (14) in the same central range.
For any fixed nonzero $\theta\bmod\mathbb Z^r$ one even gets
$O_{r,\theta}((Y/Q)e^{-c_{r,\theta}d})$ by applying (7) at the
highest index with nonintegral coefficient. Integer coefficients at
higher indices have no effect.

## 4. The local law and its congruence consequence

Let $u_k=\sum_{i<k}\epsilon_i$. In ML (15) the interpolated path with
values $(2u_k-k)/\sqrt t$ at $k/t$ converges to
$\mathbb B(s)+zs$ along any sequence with $(2d-t)/\sqrt t\to z$.
Subtract its endpoint times $s$. This gives the path
$$
 W_t(k/t)=\frac2{\sqrt t}\left(u_k-\frac{kd}{t}\right)
$$
with limit $\mathbb B$, a standard Brownian bridge. Its two endpoints
are zero. The convergence holds for all the central pairs in §1 by
subsequence compactness of the scaled endpoint. ML gives the same
conclusion after the indicated interval and progression restrictions,
and a denominator bounded below by a positive constant times
$Y/(Q\sqrt d)$.

Summation by parts and $\sum_{i<t}\binom ij=\binom t{j+1}$ give exactly
$$
 \frac{P_j-m_j(t,d)}{t^{j+1/2}}
   =-\frac1{2t^j}\sum_{k=1}^{t-1}\binom{k-1}{j-1}W_t(k/t).
$$
Thus the joint limit consists of
$-\int_0^1 s^{j-1}\mathbb B(s)\,ds/(2(j-1)!)$ for $1\le j\le r$.
The convergence follows from uniform topology and the Riemann sums,
whose linear maps are uniformly bounded in that topology. The limit
is centered Gaussian with covariance (1), by integrating the kernel
$\min(s,t)-st$ against the two polynomial weights. Equivalently,
using $\mathbb B(s)=B(s)-sB(1)$ for Brownian motion $B$, the $j$th
coordinate has kernel $(s^j-1/(j+1))/(2j!)$ in its integral against $dB$.

On the Fourier box $\prod_j[-t^{j+1/2}/2,t^{j+1/2}/2]$ the characteristic
function of $D_t^{-1}(P-m(t,d))$, using $e(\cdot)$, is bounded by
$C_B(1+|u|)^{-B}$ at argument $u$, by (14) and the denominator.
Take $B>r$ and extend by zero off the box.
Dominated convergence gives $L^1$ convergence to
$\exp(-2\pi^2 u^T\Sigma u)$. Invert on the integer lattice to obtain
(2). The uniformity follows by applying the argument to every sequence
of admissible choices. There are $O(V_t)$ points in a bounded rescaled
box. Summing (2) there and then using tightness and Gaussian Riemann
sums outside gives (3).

For (4) choose representatives of $\Gamma^*/\mathbb Z^r$ in the
half-open unit cube centered at zero. The nonzero representatives
give all the nontrivial characters of the finite quotient.
After applying $D_t$ they have length at least $\sigma_t$ and mutual
distance at least $\sigma_t$. At radii between $2^k\sigma_t$ and
$2^{k+1}\sigma_t$ there are at most $O_r(2^{rk})$ by disjoint balls.
For an exponent $B'>\max(B,r)$, (14) and finite Fourier inversion bound
the left side of (4) by
$$
 C\sum_{k\ge0}2^{rk}(1+2^k\sigma_t)^{-B'}\ll \sigma_t^{-B}
 \qquad(\sigma_t\ge1).
$$
If $\sigma_t$ does not diverge, choose a subsequence with shortest
vectors $D_t\xi_t$ converging to a finite $u$, possibly zero.
The characters are nontrivial eventually because the shortest length
in $D_t\mathbb Z^r$ diverges. Their absolute expectations converge
to $\exp(-2\pi^2 u^T\Sigma u)>0$ by the weak limit and tightness.
This proves necessity even for total variation. No common choice of
$\kappa$ for unbounded error orders is assumed.


## 5. The joint density for unrestricted successful inputs

Use the notation of [the clock threshold](clock-threshold.md), abbreviated
CT. The two normalized clock coordinates are
$$
 z=(t-t_*)/K,\qquad y=\alpha(t-\gamma d-\ell).
$$
Write $d_*=t_*/2$ and evaluate the polynomials $m_j(t,d)$ from (1) at
real arguments by using
$$
 m_j(t,d)=\frac{d}{(j+1)!}\prod_{i=1}^j(t-i).
$$
Normalize the moment coordinates **linearly** about this fixed center by
$w=D_{t_*}^{-1}(P-m(t_*,d_*))$.
On compact sets of $(z,y)$ we have $t-t_*=Kz$ and $d-d_*=\alpha Kz-y$,
whence
$$
 D_{t_*}^{-1}\big(m(t,d)-m(t_*,d_*)\big)=a z+o(1),
 \qquad a_j=\sqrt{\lambda/2}\,
                \frac{j/2+\alpha}{(j+1)!}.              \tag{15}
$$
Indeed the top homogeneous term is $dt^j/(j+1)!$ and
$K/\sqrt{t_*}=\sqrt{\lambda/2}$. The quadratic and lower-degree
remainders are $o(t_*^{j+1/2})$. Also $D_tD_{t_*}^{-1}\to I$ uniformly
on these compact sets.

Let $f(z,y)$ be the density in CT (8), of mass $p>0$. The limiting
density on the enlarged space is
$$
 F(z,y,w)=f(z,y)g_\Sigma(w-a z).                         \tag{16}
$$
More precisely on compacta the mass of any individual integer
$(t,d,P)$ through $N$, with denominator $N$, is
$$
 \frac1{K V_{t_*}}\big(F(z,y,w)+o(1)\big).              \tag{17}
$$
To see this, use the **full** positive pair of clocks with no $x\le N$
cutoff as a probability space at first. Its mass with denominator $N$
is $O(1/K)$ on the stated compact sets by ML (15). The test $x\le N$
is an interval in $x/Y$, since $Y/N=2^{y/\alpha}$. On any converging
sequence of $(z,y)$, the limiting interval has a well-defined mass by
atomlessness. By ML (15), the weak Gaussian limit in §4 on the full
pair, restricted by that test, is multiplied by the limiting fraction
of the pair passing the test. This holds also when that fraction is
zero, by working with subprobabilities. The Fourier bound (14) for
this interval still holds after division by the **full** denominator.
Inversion as in §4 therefore gives the single-point approximation with
this same multiplier and an absolute $o(1)/V_t$ error.
CT (9) supplies the actual pair mass through $N$,
$(f(z,y)+o(1))/K$. Equations (15) and $V_t/V_{t_*}\to1$ now prove (17)
along each such sequence, so the statement is uniform on compact sets.

Write
$$
 B_N(t,d,P)=(t/K,\alpha t-d,D_{t_*}^{-1}P).
$$
The centered points $(z,y,w)$ are a common translate of the base
lattice $B_N\mathbb Z^{2+r}$. Its fundamental volume is $1/(K V_{t_*})$.
By CT §4 the first two coordinates have fundamental parallelograms
of diameter tending to zero. Take products with the centered half-open
boxes for the other coordinates. Spread each mass uniformly over its
translated base cell, placing zero mass at unattained points.
The resulting densities $F_N$ tend uniformly on compacta to $F$ by
(17) and continuity. Their total masses are $p_N\to p=\int F$ by
CT (10). These facts imply $\|F_N-F\|_1\to0$. For example, dominated
convergence applies to $\min(F_N,F)$, and the two masses converge.
The original point measures converge weakly to $F$ as well.

## 6. Lattices and the transition

Let $\Lambda_N=B_N\Gamma$ and write $v_N$ for its fundamental volume.
The Euclidean minimum of $\Lambda_N^*=B_N^{-T}\Gamma^*$ is (5).
For any measurable fundamental domain $E_N$ of $\Lambda_N$,
$$
 \boxed{\displaystyle
 \|\pi_{N,\Gamma}-p_N U_\Gamma\|_{\rm TV}
 =\frac12\int_{E_N}\left|\sum_{v\in\Lambda_N}F(x+v)
                  -\frac p{v_N}\right|\,dx+o(1).
 }                                                        \tag{18}
$$
The error is uniform over all finite-index $\Gamma$. Indeed replacing
$F,p$ on the right by $F_N,p_N$ gives an identity by grouping translated
base cells according to their cosets. Periodization is contractive
in $L^1$, so this replacement changes the right side by at most
$(\|F_N-F\|_1+|p_N-p|)/2$. This also proves the analogous formula
for Theorem 1 using (3) and rescaled Gaussian cells.

If $\sigma_N\to\infty$, approximate $F$ in $L^1$ by a Schwartz function
with compactly supported Fourier transform. One may cut off $F$ on a
large ball and convolve with a Schwartz approximate identity whose
Fourier transform is smooth, compactly supported and one at zero.
For each such approximation and all sufficiently large $N$ its
periodization on $\Lambda_N$ is constant. Indeed every nonzero dual
vector is outside the Fourier support, and the Fourier coefficient
on the torus at a dual vector equals the Euclidean Fourier transform
there divided by $v_N$. The same $L^1$ contraction as in (18) gives
the sufficient direction.

If $\sigma_N$ does not tend to infinity, choose a subsequence with
shortest nonzero dual vectors converging to $(u,v,\theta)$.
Each fixed nonzero integer multiple of those vectors gives a nontrivial
character of the quotient for all sufficiently large indices. Otherwise
there would be a bounded nonzero vector in $B_N^{-T}\mathbb Z^{2+r}$.
The minimum there diverges by CT §4 in the first two coordinates
and by the powers of $t_*$ in the others.

Under $F/p$, the random vector has the form $(Z,Y_0,G+aZ)$ with $G$
centered Gaussian of covariance $\Sigma$ independent of $(Z,Y_0)$.
By CT §4, $Z$ is a nondegenerate Gaussian independent of
$Y_0=\alpha(\log_2 U-\log_2 V_*)$, with $U$ uniform on $(0,1)$ and
$V_*$ independent of $U$, supported on $[1/2,1]$ with a singular law.
Thus the absolute expectation on the point measures of the character
from the $k$th multiple converges to
$$
 p\,|\mathbb E e(k(u+\theta\cdot a)Z)|\,
     |\mathbb E e(k vY_0)|\,\exp(-2\pi^2 k^2\theta^T\Sigma\theta).
$$
Centering changes only a unit phase. The convergence follows from weak
convergence and uniform convergence of the varying characters on compacta.
For $v=0$ take $k=1$. For $v\ne0$, the law of
$-v\alpha\log_2 V_*\bmod1$ is singular since the map before reduction
is Lipschitz and projection to the circle preserves carrying null sets.
It cannot be uniform, so some fixed nonzero integer Fourier coefficient
is nonzero. For that $k$, the factor from $U$ is nonzero as well,
being the reciprocal of $1+2\pi i k v\alpha/\log2$ in complex form.
This gives a nonzero limit against a character whose uniform average
is zero. The necessary direction of (6) follows.

Finally if $\sigma_N\to0$, choose a shortest dual vector. Its character
on the finite quotient has order $b_N\to\infty$, since $b_N\sigma_N$
is at least the diverging minimum of the base dual lattice.
On any fixed ball the phases occupy an arc of length $O(\sigma_N)$
in turns, thus at most $O(1+b_N\sigma_N)$ of the $b_N$ roots.
All roots have the same number of preimages under the character.
Consequently the residue cells met by the ball have uniform measure
$O(1/b_N+\sigma_N)=o(1)$. Tightness and the arbitrary size of the ball
give distance $p_N-o(1)$.

## 7. Relation to previous work

The first position sum has the scalar proof in
[the odd-position law](odd-positions-law.md). Fixed-modulus versions
can be studied by finite-dimensional matrix products, as in
[ordered products](ordered-products.md). Formula (8) extends the
two-shift comparison in the scalar odd-position law (5). The use of
arbitrary matchings and the binomial translation in (9)–(12) treats
several simultaneous phases with possibly different scales.
[Hidden parities](hidden-parities.md) addresses linear combinations
over the binary field with a different objective. Its analysis can
reveal linearly many bits with exponential accuracy for suitably
chosen combinations.

The results use published and manuscript inputs with different review
status as detailed in §1. The proofs supplied here concern frequencies,
local probabilities and a lattice criterion for the additional
coordinates. They neither prove the cited bridge and density results
independently nor decide the first visit of an arbitrary integer.

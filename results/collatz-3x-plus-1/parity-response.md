# Initial parity correlations at an exact Collatz date

## 1. A signed local law

Use $T(2x)=x$, $T(2x+1)=3x+2$. For a uniform positive integer
$v\le H$, optionally in one specified class modulo an odd $Q$,
put
$$
 B_i=T^iv\bmod 2,\qquad \epsilon_i=2B_i-1,\qquad
 u_t=\sum_{i<t}B_i,\qquad S_t=2u_t-t .
$$
Write $a=m(v)$ for the global minimum, $s$ for the first
shortcut time at this minimum, $d=u_s$, and $j=J_c(v)=s+(c-2)d$
for its date with $c=2$ or $3$. The latter choice counts
ordinary steps. Every orbit has such a first minimum. We use
$$
 \nu=\log_2 3,\quad \lambda=2-\nu,\quad \ell_c=c-\lambda,\quad
 N=\log_2 H,\quad M=2N/\lambda,\quad
 z_j=\frac{\lambda j-cN}{\ell_c\sqrt M}.
$$
Let $P_H(j,d,a)$ be the probability mass function, suppressing
the chosen class. For a set $I$ of $r$ distinct nonnegative
integers let $P_{H,I}$ be the signed mass function on the same
triples obtained by weighting every observation by
$\prod_{i\in I}\epsilon_i$. We use the probabilists' Hermite
polynomials given by
$$
            e^{zx-x^2/2}=\sum_{r\ge0}\mathrm{He}_r(z)x^r/r! .
$$

Recall from [Minimum local time](minimum-local-time.md),
abbreviated ML, the set $\mathcal A$ of positive $a$ with
$m(a)=a$ and $3\nmid a$, the measure $\mu_a$ of ML (15)
on $[1/2,1]$ for $a\in\mathcal A$, and the kernels
$$
 K_a(w)=2^w\mu_a\{v:av\le2^{-w}\},\qquad
 \Pi_H(j,d,a)=\sqrt{\frac{2}{\pi M}}\,
      e^{-z_j^2/2}K_a(j-N-\ell_c d).
$$
Set $K_a=0$ for $a\notin\mathcal A$. The sum of $K_a(j-N-\ell_c d)$
over all positive $a$ and $d\in\mathbb Z$ is uniformly bounded
and bounded away from zero. This follows from ML (21), (24).
As in ML (25), actual masses at impossible triples are zero.

**Theorem 1.** For every fixed $r\ge1$ there are $\delta_r,\kappa_r>0$
such that uniformly for $I\subset[0,\delta_r N)$ of size $r$,
odd $Q\le H^{\kappa_r}$ and all classes,
$$
 \sup_{j\in\mathbb Z}
 \sum_{d,a}\left|P_{H,I}(j,d,a)-
  M^{-r/2}\mathrm{He}_r(z_j)\Pi_H(j,d,a)\right|
                             =o(N^{-(r+1)/2}).
 \tag{1}
$$
For $|z_j|\le C$ one may replace $\Pi_H$ by $P_H$ in (1).
In particular, for every fixed set $B$ of minima meeting
$\mathcal A$,
$$
 \mathbb E_H\left[\prod_{i\in I}\epsilon_i
                  \ \middle|\ J_c=j,\ m(v)\in B\right]
       =M^{-r/2}\mathrm{He}_r(z_j)+o(N^{-r/2})
                         \qquad (|z_j|\le C).
 \tag{2}
$$
This includes $B=\{1\}$, so the date can be a first arrival
at 1. For two distinct positions in a common sufficiently
short initial fraction the conditional covariance of their
signs is $-1/M+o(1/N)$, uniformly in that central band.

The comparison of initial words with bridge prefixes in
[All dates](all-dates.md), §§11–12, controls errors at scale
$o(1)$ in conditional densities relative to fair signs. To
resolve the smaller quantities in (2) we first remove the
dependence on the order of the initial signs with arbitrary
inverse power accuracy. Only then will we apply an asymptotic
local limit estimate.

## 2. An estimate uniform in the prescribed word

We use the following consequence of
[Integer clocks](integer-clocks.md), IC (34a). Let $A>0$
be fixed, $m_0=\lfloor N/8\rfloor$, and
$t=\lfloor\delta N\rfloor$ with $\delta>0$ sufficiently small
depending on $A$. Assume $Q\le H^\kappa$ with $\kappa>0$
also sufficiently small. At the cut retain
$$
                  R_{m_0}(v)=(u_{m_0},T^{m_0}v).
$$
All future iterates are functions of this pair. For a fixed
$t$-bit word $w$ with $U$ ones put
$$
 p=m_0-t,\qquad H_U=H3^U2^{-t},\qquad N_U=\log_2 H_U.
$$

**Lemma 2.** Conditional on the word $w$ and the chosen odd
class, the law of $R_{m_0}$ differs in sum of absolute errors
by $O_A(N^{-A})$ from the law
$$
            (U+u_p(y),T^p y),\qquad 1\le y\le H_U
                               \text{ uniform}.
 \tag{3}
$$
One can simultaneously retain the full triple $(j,d,a)$ if the
model in (3) uses
$$
          \big(t+(c-2)U+J_c(y),\,U+D(y),\,m(y)\big),
 \tag{4}
$$
where $D(y)$ counts odd inputs before the first minimum of $y$.
The estimates hold for **each** word, without any factor $2^t$ in
the inverse power error. The marginal distribution of the word
differs from $2^{-t}$ by a relative $O(Q2^t/H)$ uniformly.

**Proof.** The parity bijection fixes one class modulo $2^t$.
On that class $y=T^t v=3^U2^{-t}v+\beta_w$, where
$0\le\beta_w\le(3/2)^t$ by the affine recursion. As $v$ varies
with both congruences, $y$ runs through one class modulo
$D'=3^U Q$ in $(\beta_w,\beta_w+H_U]$. This uses integer steps
of size $D'$ and works also when $3\mid Q$. The expected
number $H_U/D'=H/(Q2^t)$ of points differs from the true
number by at most one, proving the marginal assertion. Replacing
the interval by $(0,H_U]$ costs
$O((\beta_w+D')/H_U)$ in relative mass, exponentially small
in $N$ for the indicated choices.

Apply IC (34a) to this last interval with length $H_U$ and
$p$ shortcuts. We can ensure $3^t Q\le \exp(c_A p)$ by taking
$\delta,\kappa$ small. The error after normalization is
$$
          O_A\big(p^{-A}+D'2^p/H_U\big)
           =O_A\big(N^{-A}+Q2^{m_0}/H\big).
$$
The test may be any bounded function of the displayed pair.
Duality gives (3).

To include (4), [Record cuts](record-cuts.md), RC §4.2,
bounds the unrestricted probability of a global minimum above
$Y\ge2$ by $O(Y^{-\eta})$ for some $\eta>0$. Indeed such a
minimum is itself a strict record failing the test RC (8),
with the initial value allowed as the first record. For
$v>H^{1/2}$ each value through $m_0$ exceeds $H^{1/4}$,
since each step is at least a halving. The exceptional starts
with $v\le H^{1/2}$ or $m(v)>H^{1/4}$ still have exponentially
small relative mass in the word and class after paying
$O(Q2^t)$, by decreasing $\delta,\kappa$. For the model
$y\le H_U$ the same argument applies with $p$ in place of
$m_0$, since $N_U\ge (1-\delta)N$ and $p<N_U/4$.
On both good sets the true triple is the same deterministic
function of $R_{m_0}$. Namely one adds $m_0$ shortcuts and
the accumulated odd count to the clocks from its second
coordinate, keeping that coordinate's minimum. This proves
the lemma. $\square$

The conditional estimate also applies after prescribing just
part of the word or an arbitrary nonempty set of words. One
averages the individual bounds with the corresponding fair
conditional probabilities. In particular for a complex weight
$F$ on $t$ signs write $\overline F(U)$ for its uniform mean
over words with $U$ ones, and $\mathbb E_0$ for fair independent
signs. On the full law of $(R_{m_0},j,d,a)$, replacing $F$ by
$\overline F(u_t)$ has sum of absolute errors at most
$$
                  O_A(N^{-A})\,\mathbb E_0 |F|.
 \tag{5}
$$
This follows by replacing the law at every word by (3), (4)
and using $|\overline F|\le\overline{|F|}$. The unweighted
reference distribution of $U$ is $\operatorname{Bin}(t,1/2)$.

## 3. Averaging the local law

Apply ML (25) to (4) with the unrestricted bound $H_U$.
The phase is exactly invariant under this change. Indeed
$$
 \begin{split}
 j'&=j-t-(c-2)U,\qquad d'=d-U,\\
 j'-N_U-\ell_c d'&=j-N-\ell_c d,\\
 M_U&=2N_U/\lambda=M-t+(\nu/\lambda)S_t,\qquad
 (\lambda j'-cN_U)/\ell_c=\sqrt M z_j-S_t .
 \end{split}
 \tag{6}
$$
Consequently the model mass at $(j,d,a)$ for a given word is
$$
   \sqrt{\frac{2}{\pi M}} K_a(j-N-\ell_c d)\,G_N(U,z_j)
                     +\mathcal E_{U,j,d,a},
 \qquad
 G_N(U,z)=\sqrt{\frac M{M_U}}\,
     \exp\left(-\frac{(\sqrt M z-S_t)^2}{2M_U}\right).
 \tag{7}
$$
Here $\sup_{U,j}\sum_{d,a}|\mathcal E_{U,j,d,a}|=o(N^{-1/2})$
because $N_U\asymp N$. In particular the mass of any one date
in the model is at most $C/\sqrt N$, uniformly in the word.

For $r\le t$ define the Krawtchouk polynomial in our sign
convention by
$$
 C_r(t,U)=[x^r](1+x)^U(1-x)^{t-U}.
$$
It is the sum of all products of $r$ distinct signs indexed
by unordered subsets. The mean at fixed $U$ of any one such
product is $C_r(t,U)/\binom tr$. Orthogonality of sign products
gives
$$
  \mathbb E_0 C_i(t,U)C_j(t,U)
       =\mathbf1_{i=j}\binom ti,\qquad
  \mathbb E_0\left|\frac{C_r(t,U)}{\binom tr}\right|
                             \le \binom tr^{-1/2}.
 \tag{8}
$$
Take $A>(r+1)/2$. Using the model before applying (7), the
error from its local limit estimate in the signed law is at most
$o(N^{-1/2})\binom tr^{-1/2}=o(N^{-(r+1)/2})$ at each date.
The cost of entering the model was $O_A(N^{-A})$ on all dates
combined. We can take $\delta_r$ slightly smaller than $\delta$
so that all positions of $I$ are included.

For the main term put $Z_t=S_t/\sqrt t$ and
$\theta=\lim t/M=\delta\lambda/2\in(0,1)$. For fixed $r$,
$$
              t^{r/2}\frac{C_r(t,U)}{\binom tr}
                        \longrightarrow \mathrm{He}_r(Z_t)
 \tag{9}
$$
coefficientwise as polynomials in $Z_t$. To see this, take
the formal logarithm of the generating function at $x/\sqrt t$.
Its coefficients through degree $r$ converge as polynomials in
$Z_t$ to those of $Z_t x-x^2/2$. Exponentiate and use
$\binom tr\sim t^r/r!$. The normalized polynomials in (9) also
have uniformly bounded second moments by (8).

Under fair signs $Z_t$ tends in law to a standard normal $G$.
On compact sets of $Z_t,z$, $G_N(U,z)$ converges uniformly to
$$
                g_\theta(Z_t,z)
      =(1-\theta)^{-1/2}
           \exp\left(-\frac{(z-\sqrt\theta Z_t)^2}{2(1-\theta)}\right).
$$
It is uniformly bounded everywhere. Truncation by (8) and the
central limit theorem therefore give
$$
 \begin{split}
 \mathbb E_0\left[t^{r/2}\frac{C_r(t,U)}{\binom tr}G_N(U,z)\right]
     &=\mathbb E[\mathrm{He}_r(G)g_\theta(G,z)]+o(1)\\
     &=\theta^{r/2}\mathrm{He}_r(z)e^{-z^2/2}+o(1).
 \end{split}
 \tag{10}
$$
The errors are uniform on compact $z$ by subsequences and also
for $|z|\to\infty$ by first restricting $Z_t$ to a compact set.
The second equality follows by multiplying the two Gaussian
densities. After extracting $e^{-z^2/2}$ the remaining normal
law has mean $\sqrt\theta z$ and variance $1-\theta$. Its
Hermite expectation follows from the generating function.
Now $t^{-r/2}\theta^{r/2}\sim M^{-r/2}$. Equations (7)–(10)
and the bounded sum of the kernels prove (1). On bounded $z_j$
use ML (25) once more to replace $\Pi_H$ by $P_H$. The positive
lower bound from any fixed $a\in B\cap\mathcal A$ gives (2).
The covariance formula follows from $\mathrm{He}_1(z)=z$ and
$\mathrm{He}_2(z)=z^2-1$.

## 4. A pair of clocks and an integrated norm

Fix $a\in\mathcal A$ and take the entire sample of first minima
at $a$ with clocks $s,d$ satisfying $|s-2d|\le C\sqrt s$.
This sample lies in $[1,H]$ for $H=a2^s3^{-d}$. Then
$$
 \mathbb E\left[\prod_{i\in I}\epsilon_i
        \ \middle|\ s,d,a\right]
   =s^{-r/2}\mathrm{He}_r\left(\frac{2d-s}{\sqrt s}\right)
                           +o(s^{-r/2}).
 \tag{11}
$$
The same class and position ranges apply with this $H$.
Indeed $j-N-\ell_c d=-\log_2 a$ and
$K_a(-\log_2 a)=\|\mu_a\|/a>0$. Also $M=s+O(\sqrt s)$
and $\sqrt M z_j=2d-s-(c/\ell_c)\log_2 a$. Divide (1)
by the unweighted estimate. The proof also permits a fixed
interval restriction on $v\,3^d2^{-s}/a$ retaining positive
$\mu_a$ mass. Apply (1) at the two constant multiples of $H$
given by the interval endpoints in $[1/2,1]$, multiply by
the corresponding class sizes, and subtract. Endpoints have
exponentially small cost and ML (15) gives the denominator.
Use a common slightly decreased position and modulus range.

For $B\subseteq\mathbb N$ fixed let
$\xi(B)=\sum_{a\in B}\xi_a([1/2,1])$, with $\xi_a$ given by
ML (26). For a signed measure $\mathcal P$ write
$\|\mathcal P\|_{\rm TV}=\tfrac12\sum|\mathcal P|$, including
when its mass is nonzero. Then
$$
 \begin{split}
 M^{r/2}\big\|\mathbf1_{a\in B}P_{H,I}\big\|_{\rm TV}
        &\longrightarrow \tfrac12\xi(B)\,\mathbb E|\mathrm{He}_r(G)|,\\
 M^{r/2}\sum_{j,d}\sum_{a\in B} P_{H,I}(j,d,a)
        &\longrightarrow 0 .
 \end{split}
 \tag{12}
$$
The first limit still holds on retaining only $j$, that is,
summing over $d$ and $a\in B$ before taking the absolute value.

For the tails, for any set $E$ of triples, (5), (8) and
Cauchy–Schwarz give
$$
 \sum_{(j,d,a)\in E}|P_{H,I}(j,d,a)|
       \ll_r N^{-r/2}\sqrt{P_H(E)}+O_A(N^{-A}).
 \tag{13}
$$
Indeed the second moment of $C_r(t,u_t)/\binom tr$ in the
integer sample is at most $(1+O(Q2^t/H))/\binom tr$.
For $|z_j|\le C$ sum (1) with $P_H$ in place of $\Pi_H$ over
$O_C(\sqrt N)$ dates. The leading sign is common over $d,a$
at each date. By ML (28) and tightness, $z_j$ tends to $G$
independently of the minimum, also on sets $B$ by truncation
of its discrete limiting law. Use (13) on $|z_j|>C$ and then
send $C$ to infinity. This proves (12), using
$\mathbb E\mathrm{He}_r(G)=0$ for $r\ge1$.

## 5. Scope and inputs

The all-date approximation (1) uses the explicit Gaussian
factor of ML. We have not multiplied a uniform little-oh
estimate by an unbounded polynomial in a remote date.
The proof of (12) needs no moment bound on such dates.
The signed local law measures very small correlations of
fixed order. It does not determine an individual clock from
the early signs.

The Collatz inputs are manuscript results [IC](integer-clocks.md)
§10.2, [RC](record-cuts.md) §4.2, [ML](minimum-local-time.md)
§§4–5 and their stated dependencies, in particular
[Mixed moduli](mixed-moduli.md). For the published ancestor
of the mixing estimates see [T. Tao, *Almost all orbits of the
Collatz map attain almost bounded values*](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12, and
[arXiv v7](https://arxiv.org/abs/1909.03562v7), Propositions
1.14 and 7.3. The polynomial identities and limiting Gaussian
calculation are included above. An application to restarting
after a finite descent test is given in
[Restart clocks](restart-clocks.md).

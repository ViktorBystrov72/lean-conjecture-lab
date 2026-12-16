# An everywhere trace and a local law on the ternary integers

[Integer clocks](integer-clocks.md) ·
[Record expansion](record-expansion.md) ·
[Local dimensions](ternary-spectrum.md)

## 1. Statement and prior work

Let $\lambda$ denote Haar probability on $\mathbb Z_3$. Use independent
letters $\Pr(g_i=l)=2^{-l}$ for $l\ge1$, and put
$$
 S_d=\sum_{i=1}^d g_i,\qquad W_d=3^d2^{-S_d},\qquad
 B_d=\tfrac13\sum_{i=1}^d W_i,\qquad \pi_d(s)=\Pr(S_d=s).
$$
Take $S_0=B_0=0,\ W_0=1$. The law $\mu$ of the ternary limit of
$B_d$ is the stationary Syracuse law. For $x\in\mathbb Z_3$ a word
of length $d$ is legal if $B_d\equiv x\bmod 3^d$. It then has
$z_i=(x-B_i)/W_i\in\mathbb Z_3$ at all prefixes, with
$3z_i+1=2^{g_i}z_{i-1}$. Use the same dyadic numbers in $\mathbb R$
to keep the real mark $B_d$. Write
$$
 \begin{aligned}
 P_{d,s}(x,I)&=\sum_{\substack{\text{legal at }x,\ |w|=d\\
                           S_d=s,\ B_d\in I}}W_d,\qquad
 P_d(x,I)=\sum_s P_{d,s}(x,I),\\
 \rho_d(x)&=P_d(x,\mathbb R)=3^d\mu(x+3^d\mathbb Z_3).
 \end{aligned}
$$
Here $I$ is any real interval, with any endpoint convention.
For a family of interval functions use the norm
$\|f\|=\sum_s\sup_I|f_s(I)|$. Convolution below is in $s$ only.

**Theorem 1.** On every ternary unit $x$ and for every $N\ge1$,
$$
  1+\sum_{n=1}^N\|P_{n,\cdot}(x)-\pi_1*P_{n-1,\cdot}(x)\|
        \ll \rho_N(x).                                           \tag{1}
$$
At **every** $x\in\mathbb Z_3$ the sequence $\rho_n(x)$ has a
limit $E(x)\in[0,\infty]$. It is the greatest nonnegative lower
semicontinuous density of $\mu$ with respect to $\lambda$. At every
point of finite limit there is an atomless measure $P_x$ of mass
$E(x)$ such that
$$
      \sum_s\sup_I|P_{n,s}(x,I)-\pi_n(s)P_x(I)|\longrightarrow0 .  \tag{2}
$$
In particular $P_n(x,\cdot)\to P_x$ uniformly on intervals. On the
nonunits $P_n=0$ for all $n\ge1$ and $E=0$.

**Theorem 2.** With fixed $C,H>0$, restrict to
$|s-2n|\le C\sqrt n$, $0\le q\le H\log(n+2)$ and any
$b\bmod 3^q$. In the defining sum of $P_{n,s}$ impose also
$z_n\equiv b\bmod 3^q$, and call this restricted sum $P_{n,s}^{q,b}$.
At each fixed $x$ with $E(x)<\infty$,
$$
     \frac{3^q P_{n,s}^{q,b}(x,I)}{\pi_n(s)}
          \longrightarrow P_x(I) .                              \tag{3}
$$
The convergence is uniform over the indicated $s,q,b$ and all $I$.
At every point with $E(x)=\infty$ the left side for $I=\mathbb R$
tends to infinity uniformly over $s,q,b$. No rate uniform in $x$
is asserted.

The scalar trace and its arithmetic meaning at positive integers
have close precedents. Lucas Valbuena's manuscripts
[Collatz basin densities and canonical traces](https://doi.org/10.5281/zenodo.23025885)
and [A positive semicontinuous density for the Syracuse stationary law](https://github.com/x1xhlol/collatz-two-coordinate-obstruction/blob/main/paper/positive-stationary-envelope.tex)
give the Cesàro trace, the greatest representative, its arithmetic
values and the uniform positive floor on units. The latter text
also shows that its infinite set is dense in the units.
[rStation 176, Theorem 2](https://rstation.ai/problems/collatz/papers/176)
gives ordinary scalar convergence at odd integers.
[Integer clocks](integer-clocks.md), abbreviated IC, gives the local
law at positive integers. For related real localization and
finite-level moments see [rStation 9](https://rstation.ai/problems/collatz/papers/9)
and [rStation 146](https://rstation.ai/problems/collatz/papers/146).
These recent texts are research manuscripts. The statements here
treat all ternary arguments, including exceptional points. The proof
gives an explicit positive series and a pointwise variation bound.

The analytic input enters in the restricted comparison in §2 and
its extra-digit version in §4. It comes from the nonnegative estimate
in [Tao, Proposition 7.3](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12. We use its consequences
in [Tilted records](tilted-records.md), [Record expansion](record-expansion.md)
and [The integrated record law](rational-restart.md), abbreviated TR,
RE and RR. This is a paper argument.

## 2. A record tail with a free last letter

Put $\gamma=\log_2 3$ and $\beta=16\gamma/15$. Equally one may
take $\beta=\gamma/(1-\sigma)$ with fixed rational
$0<\sigma<1-\gamma/2$. Thus $\gamma<\beta<2$ and $\beta$ is
irrational. Put
$$
       R_k=\{S_i>\beta i\ (1\le i\le k)\}.
$$
Let $f_{k,s}(z,I)$ be $P_{k,s}(z,I)$ restricted to $R_k$, and
$F_{k,s}(z,I)$ the same sum restricted to $R_{k-1}$, for $k\ge1$.
By RE (5)–(7), with $\pi_1$ convolution in the total,
$$
 a_{0,\cdot}=f_{0,\cdot},\qquad
 a_{j,\cdot}=f_{j,\cdot}-\pi_1*f_{j-1,\cdot}\quad(j\ge1),
 \qquad
 \sum_{j,l}(1+l)^A\sup_{z,I}|a_{j,l}(z,I)|<\infty                 \tag{4}
$$
for each $A>0$. All estimates on finite congruence classes
hold verbatim on $\mathbb Z_3$. In particular
$$
 f_{k,s}(z,I)=\sum_{j\le k,l}a_{j,l}(z,I)\pi_{k-j}(s-l),\qquad
 \nu_z(I)=\sum_{j,l}a_{j,l}(z,I).
$$
The $\nu_z$ are finite atomless measures supported on
$[0,C_\beta]$, where $C_\beta=\tfrac13\sum_{i\ge1}2^{-(\beta-\gamma)i}$.
The function $h_\beta(z)=\|\nu_z\|_{\rm mass}$ is continuous,
zero off the units and bounded above and away from zero on them
by RR §7. To recall the lower bound, its Haar mean is
$\Pr(R_k\ \forall k)>0$ by positive drift and a large first letter.
From any unit a single sufficiently large letter in a fixed finite
range reaches a cylinder of positive lower bound, since 2 generates
the units modulo $3^j$. Such a letter preserves the record tests.

Here are the details needed when freeing the last letter. For
any fixed $\epsilon>0$,
$$
 \sup_z\sum_{|s-2k|\ge\epsilon k}f_{k,s}(z,\mathbb R)
                    \ll_{A,\epsilon}(1+k)^{-A}.                 \tag{5}
$$
Indeed for $l\le\epsilon k/4$ we have $j\le l$ and
$|l-2j|\le l$. A deviation of the remaining geometric sum by
at least $\epsilon k/2$ has exponentially small probability by
Chernoff's inequality, uniformly in the remaining length $\le k$.
Larger $l$ cost every inverse power by (4). A word satisfying
$R_{k-1}$ and violating $R_k$ has $S_{k-1}<\beta k$. Given
a legal prefix its total extension weight is at most three
times its own weight. Hence
$$
 \sup_z\|F_{k,\cdot}(z)-f_{k,\cdot}(z)\|
                         \ll_A(1+k)^{-A}.                        \tag{6}
$$
Positivity of the difference allows the whole real line in this
estimate. In particular, with $F_{0,\cdot}=0$,
$$
 \sum_{k\ge1}\sup_z\|F_{k,\cdot}(z)-\pi_1*F_{k-1,\cdot}(z)\|<\infty,
 \qquad
 \sum_s F_{k,s}(z,\mathbb R)\asymp1 \quad(k\ge1,\ z\text{ a unit}).
                                                                    \tag{7}
$$
The lower bound for large $k$ follows from $h_\beta$ and (4).
At the finitely many remaining levels one may choose legal letters
from a fixed finite range above $\beta$ while keeping the inverse
state a unit, using the order of 2 modulo 9. This explains the
uniform constant also at those levels.


## 3. A positive series at every point

For a fixed $x$ let $\mathcal D(x)$ consist of the legal prefixes
$w$ of lengths $d\ge0$ with
$$
 z_d\text{ a unit},\qquad
 S_d-\beta d<S_i-\beta i\quad(0\le i<d).                         \tag{8}
$$
Include the empty word at units. There are finitely many such
prefixes at each depth since $S_d<\beta d$ when $d>0$.
For a real interval $I$ put $I_w=(I-B_d)/W_d$. We have for $n\ge1$
$$
 P_{n,s}(x,I)=\sum_{\substack{w\in\mathcal D(x)\\d<n}}
       W_d F_{n-d,s-S_d}(z_d,I_w).                               \tag{9}
$$
Indeed minimize $S_i-\beta i$ on $0\le i\le n-1$. The minimum
is unique, the part following it satisfies the record inequalities
up to the penultimate letter, and the remaining nonempty word
forces $z_d$ to be a unit. Conversely these conditions select
exactly that minimum. The mark uses
$B_n=B_d+W_d B'_{n-d}$ for the tail series $B'$.

Combining (7) and (9) yields
$$
    \rho_N(x)\asymp
       \sum_{\substack{w\in\mathcal D(x)\\d<N}}W_d
           \qquad(N\ge1,\ x\text{ a unit}).                     \tag{10}
$$
For $n\ge2$, subtract the convolution of (9) at $n-1$ from (9)
at $n$ and take the norm. Summing over $n\le N$ costs at most
the right side of (10) times the first bound in (7). The term
at $n=1$ costs at most $1+\rho_1(x)\le4$. This proves (1).
In particular (1) controls the ordinary absolute variation of
the cylinder densities and that of their interval-marked versions.

Define the positive series
$$
  E(x)=\sum_{w\in\mathcal D(x)}W_d h_\beta(z_d),\qquad
  P_x(I)=\sum_{w\in\mathcal D(x)}W_d\nu_{z_d}(I_w).               \tag{11}
$$
When $E(x)<\infty$, (4), (6), (7) and dominated convergence
in (9) give $\rho_n(x)\to E(x)$ and uniform convergence on
intervals to the atomless measure $P_x$. If $E(x)=\infty$ then
(10) gives $\rho_n(x)\to\infty$. At nonunits the empty sum is zero.

For (2), first fix $j,l$. The $\ell^1$ distance of
$\pi_{k-j}(\cdot-l)$ from $\pi_k$ goes to zero. Indeed a unit
shift of the unimodal negative binomial probabilities costs
twice their maximum, $O((1+k-j)^{-1/2})$ for fixed $j$, and
$\pi_k=\pi_{k-j}*\pi_j$. Thus (4) and a truncation in $j,l$
give $\|f_{k,\cdot}(z)-\pi_k\nu_z\|\to0$ uniformly in $z$.
Use (6) and apply the same shift argument for each fixed $w$
in (9). The uniform bound in (7) permits truncation of the
summable outer weights. This proves (2).

It remains to identify the density everywhere. The series for
$E$ is lower semicontinuous by the clopen tests in (8) and
continuity of the summands on their domains. For a fixed prefix
$w$ satisfying the strict inequalities in (8), integration
over its legal cylinder replaces $z_d$ by Haar measure and
contributes $2^{-S_d}\int h_\beta\,d\lambda$. The unit restriction
can be dropped here since $h_\beta$ vanishes off the units.
Consequently
$$
 \int E\,d\lambda=\sum_{d\ge0}\Pr\!\left(
       \arg\min_{i\ge0}(S_i-\beta i)=d\right)=1.                 \tag{12}
$$
The walk tends to positive infinity almost surely and its future
increments after each deterministic $d$ are independent of the
prefix. Since $\int\rho_n\,d\lambda=1$, the pointwise convergence
and (12) imply $L^1$ convergence. Thus $E\lambda=\mu$, by testing
cylinders. For any nonnegative lower semicontinuous representative
$h$, the averages over shrinking cylinders have lower limit
at least $h(x)$ at every $x$, and those averages are $\rho_n(x)$.
This proves maximality. The identical cylinder test with the real
mark gives the disintegration $P_x\,\lambda(dx)$ of the joint law
of the ternary and real limits. For instance one can start with
bounded continuous tests of the mark, using $L^1$ convergence
of $\rho_n$ and almost sure real convergence by $S_n/n\to2$.

One also gets the pointwise harmonic equation, including infinite
values,
$$
   E(x)=\sum_{\substack{g\ge1\\2^g x\equiv1\bmod3}}
           3\,2^{-g}E((2^g x-1)/3).                              \tag{13}
$$
Fatou applied to the finite-depth recursion gives the inequality
$\ge$. If the right side is finite, (10)–(11) give a summable
majorant since $\rho_n\ll E$ for all $n\ge1$. This proves equality
by dominated convergence. When $E(x)<\infty$ the same argument
gives the marked identity with each child measure pushed forward
under $b\mapsto 2^{-g}(1+3b)$. On positive integers $y$, IC
identifies $E(y)=h(y)$ and the image of $P_y$ by $b\mapsto y-b$
is the full terminal measure in [All dates](all-dates.md).

## 4. Exact totals and the last ternary digits

We spell out the extra-digit comparison on the record tail.
Write $f_{k,s}^{q,b},F_{k,s}^{q,b}$ for the additional restriction
on $z_k$. For $q\le H\log(k+2)$,
$$
  \sup_{z,b}\sum_s\sup_I
       |3^q f_{k,s}^{q,b}(z,I)-f_{k,s}(z,I)|
                       \ll_{A,H}(1+k)^{-A}.                      \tag{14}
$$
Here are details connecting the marked comparison with IC (7).
For a fixed total $s$, the lifted density at
$z-3^k2^{-s}b\bmod 3^{k+q}$ is exactly $3^q f_{k,s}^{q,b}$.
Replace the real mark by its first $\lfloor k/2\rfloor$ terms.
By RE (4) the error in the mark is exponentially small. At total
$s$ and fixed residue the numerators $2^s B_k$ are distinct,
in one class modulo $3^k$, and have weight $3^k2^{-s}$ each.
The interval boundary loss is therefore exponentially small for
$s\le20k$, since $s>\beta k$. Even the factor $3^q$ is harmless.
The tail $s>20k$ has exponentially small cost by the geometric
exponential moment. This replacement works with all interval
endpoints.

Next use the cuts $m=\lfloor(1-\epsilon)k\rfloor$ and
$e=\lfloor(1-2\epsilon)k\rfloor$ from TR §3.2, choosing $\epsilon$
so small that $e>k/2$ and $3^{k+q-i}W_i\le1$ on $R_i$ for
$i=e,m$ and large $k$. Relax the record restriction to $R_m$.
A violation at $m<i\le k$ after $R_e$ requires
$S_i-S_e<\beta(i-e)$, an event on the remaining letters with
exponentially small probability. Transport at $e$ by TR (9)
costs $O(k)$ times this probability, including the lifted
comparison. In the relaxed sum the mark test depends only on the
prefix through $m$. Apply IC (7) to the last $k-m$ letters to
replace the modulus $3^{k-m+q}$ by $3^{k-m}$ at the same exact
tail total. Transport at $m$ by TR (9) again costs $O(k)$.
Taking absolute values before summing over prefixes permits
the interval supremum. If the lift of the output residue depends
on $s$, bound each of the $O(k)$ retained totals separately.
All polynomial factors are absorbed by the arbitrary power in
IC (7). This proves (14), which holds for $F$ as well by (6)
even after multiplication of that error by $3^q$.

From (4), uniformly in $z$ and on $|v-2k|\le C'\sqrt k$,
$$
       f_{k,v}(z,I)/\pi_k(v)=\nu_z(I)+o(1).                     \tag{15}
$$
For fixed $j,l$ the ratio $\pi_{k-j}(v-l)/\pi_k(v)$ tends to
one uniformly there by Stirling's formula. For $j\le k/2$ it
is bounded uniformly by the maximum point bound and
$\pi_k(v)\gg_{C'}1/\sqrt k$. For $j>k/2$ use (4) with a spare
power. The same proof without division gives
$\sup_{z,v} f_{k,v}(z,\mathbb R)\ll(1+k)^{-1/2}$. By (6)
and (14) these conclusions hold also with $3^q F_{k,v}^{q,b}$.

In (9) retain the terminal class in each tail and multiply
by $3^q/\pi_n(s)$. For $d\le n/2$ the resulting summand is
$O_{C,H}(W_d)$, since $k=n-d\ge n/2$. Each fixed prefix has limit
$W_d\nu_{z_d}(I_w)$ uniformly over the tests by (15) and
$\pi_{n-d}(s-S_d)/\pi_n(s)\to1$.
For $d>n/2$,
$$
      s-S_d\ge 2(n-d)+(2-\beta)d-C\sqrt n
               \ge 2k+c n
$$
for a fixed $c>0$ and large $n$. The $F_{k,\cdot}$ mass above
$2k+cn$ is $O_A(n^{-A})$ uniformly for $1\le k\le n$. Indeed
the first $k-1$ letters obey the comparison (4) and the argument
of (5) with a deviation $cn/2$ in place of $\epsilon k$.
The last letter costs at most three in total weight, with an
exponentially small tail above $cn/2$. This bound absorbs
$3^q/\pi_n(s)$. Hence for finite $E$ the summability in (11)
gives (3). For infinite $E$ keep an arbitrary finite set of
prefixes and take $I=\mathbb R$. Their total limiting mass
can be arbitrarily large, proving the uniform divergence.

Formula (11) and the comparison with $h(y)$ at positive integers
do not supply a computable modulus of convergence uniform in $y$.
In particular, pointwise access through finite residues alone
does not give a stopping algorithm for all positive starts.

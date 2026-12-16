# The critical window of the ternary Syracuse density

[Everywhere trace](ternary-envelope.md) ·
[Local dimensions and higher moments](ternary-spectrum.md)

## 1. Results and inputs

On $\mathbb Z_3$ write $\lambda$ for Haar probability and $\mu$
for the Syracuse law, the ternary distribution of
$$
 X=\sum_{j\ge1}3^{j-1}2^{-S_j},\quad S_j=g_1+\cdots+g_j,\quad
 \Pr(g=j)=2^{-j}\quad(j\ge1)
$$
with independent gaps. Write $W_j=3^j2^{-S_j}$, $W_0=1$,
$\rho_n(x)=3^n\mu(x+3^n\mathbb Z_3)$ and
$E(x)=\lim_n\rho_n(x)$. All logarithms below are natural. Put
$$
   v=\ln3-\tfrac43\ln2,\qquad \sigma=\tfrac23\ln2,\qquad
   H_n=\int\rho_n^2\,d\lambda .
$$
The constants $v,\sigma$ are the mean and standard deviation of
$\ln(3\cdot2^{-g})$ under $\Pr_*(g=j)=3/4^j$.
Use $\Phi$ for the standard normal distribution function, including
its limits at infinity.

**Theorem 1.** There is a constant $0<D<\infty$ defined by (4)
below. With $\kappa=D/(2v)$ one has
$$
        H_{n+1}-H_n\longrightarrow D,\qquad H_n\sim Dn .          \tag{1}
$$
As $t\to\infty$, $n\to\infty$, for every extended real $s$,
$$
 \frac{vn-\ln t}{\sigma\sqrt n}\longrightarrow s
       \quad\Longrightarrow\quad
       t^2\lambda\{\rho_n>t\}\longrightarrow\kappa\Phi(s).
                                                                    \tag{2}
$$
Equivalently the error after subtracting
$\kappa\Phi((vn-\ln t)/(\sigma\sqrt n))$ tends to zero jointly,
without restricting the relative rates.

**Theorem 2.** Draw a point under $\lambda$ conditional on $E>t$.
At finitely many depths $n_i$ satisfying the scaling in (2) with
limits $s_i$, the joint limit is
$$
     \left(E/t,\,(\rho_{n_i}/E)_i\right)
       \ \Longrightarrow\
     \left(Y,\,(\mathbf1_{\{Z\le s_i\}})_i\right),                \tag{3}
$$
where $Z$ is standard normal, independent of $Y$, and
$\Pr(Y>y)=y^{-2}$ for $y\ge1$. Under $\mu$ conditional on $E>t$
the same conclusion holds with $\Pr(Y>y)=y^{-1}$. In either
case the first and last threshold times, taken as the first
depth with $\rho_n>t$ and the first depth after which all values
exceed $t$ including that depth, have the same normal limit
jointly. The centering is $(\ln t)/v$ and the scale is
$\sigma\sqrt{\ln t}/v^{3/2}$.

**Inputs and priority.** [Lyapunov Weaver, rStation 146](https://rstation.ai/problems/collatz/papers/146)
proves a linear upper bound on $H_n$, the finiteness of the
interaction integral below and the exact *limiting-density* tail
$t^2\lambda\{E>t\}\to\kappa$. See especially equations (19)–(25)
and the discussion after (25) on individual increments.
[rStation 9, Theorem 1](https://rstation.ai/problems/collatz/papers/9)
has the same transition scale for conditioning on a large **real
series** and observing the ternary cell. Here the threshold applies
to the density of a ternary cylinder or its limiting value.
Both sources are online research manuscripts. We use the finiteness
part of the first result, specifically its (21), as an external
input. The limiting-density tail may
either be imported from that source or recovered from (2).
[Everywhere trace](ternary-envelope.md), abbreviated ET, gives
the bound $\rho_n\ll E$ at every point for $n\ge1$ and the exact
harmonic equation. Those arguments use the nonnegative estimate
of [Tao, Proposition 7.3](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12. These are paper proofs.

## 2. Convergence of the individual energy increments

Let $a_g=3\cdot 2^{-g}$, $F_g(x)=2^{-g}(1+3x)$ and
$b_g(x)=a_g E(F_g^{-1}x)$ on $F_g\mathbb Z_3$, zero elsewhere.
Use $b_{g,n}$ for the same expression with $\rho_n$. Put
$$
 \begin{aligned}
 I(x)&=\sum_{g\ne h} b_g(x)b_h(x),\qquad
 D=\int I\,d\lambda,\\
 I_n(x)&=\sum_{g\ne h}b_{g,n}(x)b_{h,n}(x).
 \end{aligned}                                                    \tag{4}
$$
We work off the Haar-null set of infinite values when taking
products. Since $\sum_g b_{g,n}=\rho_{n+1}$ and
$\sum_g a_g^2/3=1$, one has $\int I_n\,d\lambda=H_{n+1}-H_n$.
The linear upper bound on $H_n$ and Fatou give $D<\infty$.
It is positive, since the branches $1,3$ both have unit inverse
arguments on $x=F_1(y)$ with $y\equiv1\bmod3$. Their arguments
are $y$ and $4y+1$.

By ET (10)–(11), for all $n\ge1$, $b_{g,n}\le C b_g$.
These functions converge almost everywhere to $b_g$. Thus
dominated convergence on the product with the counting measure
on ordered pairs gives
$$
            \|I_n-I\|_1\longrightarrow0 .
$$
This proves (1). It also yields $L^1$ convergence before summing
over the pairs, which will be useful for collisions.

## 3. An integrable renewal equation at finite depth

For $t=e^z$ define
$$
 Q_n(z)=t\int(\rho_n-t)_+\,d\lambda,\qquad
 g_n(z)=t\int\left((\rho_{n+1}-t)_+-
                       \sum_j(b_{j,n}-t)_+\right)d\lambda .
$$
Let $\nu$ be the law of $\ln a_g$ under $\Pr_*$. The transfer
identity is
$$
          Q_{n+1}(z)=g_n(z)+(\nu*Q_n)(z).                        \tag{5}
$$
Indeed a branch has support of measure $1/3$ and changes the
threshold to $t/a_j$, giving weight $a_j^2/3$. All remainders
are nonnegative. For a nonnegative summable family $(c_j)$
with sum $S$ the difference $(S-t)_+-\sum_j(c_j-t)_+$ is
nonnegative, vanishes if $S\le t$, and is bounded by
$\sum_{j\ne i}c_j$ for any chosen $i$.

Choose $i$ maximizing the *limiting* $b_i$ at each point where
$0<E<\infty$. Then
$E\sum_{j\ne i}b_j\le E^2-\sum_j b_j^2=I$. Consequently
$$
  0\le g_n(z)\le C e^z
       \int_{\{E>e^z/C\}}\frac{I}{E}\,d\lambda
       =: U(z)\qquad(n\ge1).                                   \tag{6}
$$
Here the integral excludes the null set of infinite values.
The same bound holds for $g$ defined by the limiting branches
and $E$. In particular
$\sum_{k\in\mathbb Z}\sup_{k\le z\le k+1}U(z)<\infty$, by summing
the geometric series in $e^k/E$ inside the integral of $I$.
The separate functions $Q_0$ and $g_0$ also have a summable
supremum on unit intervals, by boundedness of the depth-one
density and exponential decay as $z\to-\infty$.

Since $\rho_n\to E$ in $L^1$ and
$\sum_j\|b_{j,n}-b_j\|_1=\|\rho_n-E\|_1$, the positive part
is Lipschitz and $g_n\to g$ uniformly on compact sets.
All these functions are continuous. In the norm
$\|h\|_\#=\sum_{k\in\mathbb Z}\sup_{[k,k+1]}|h|$,
$$
 \left\|\sup_{n\ge m}|g_n-g|\right\|_\#\longrightarrow0,\qquad
                   \int_\mathbb R g(z)\,dz=D/2 .                \tag{7}
$$
For the integral change variables to $t=e^z$, use nonnegativity,
and integrate the difference of the positive parts pointwise.
This gives $(E^2-\sum b_j^2)/2$ wherever $E<\infty$.
No difference of divergent global square integrals is taken.


## 4. The truncated renewal sum

For $R_j$ the sum of $j$ independent variables of law $\nu$,
$R_0=0$, we use
$$
   \sum_{j=0}^{n-1}\mathbb E_* g(z-R_j)
        \longrightarrow \frac{\Phi(s)}v\int g
    \quad\left(z,n\to\infty,\quad
                  \frac{vn-z}{\sigma\sqrt n}\to s\right).       \tag{8}
$$
For clarity the following proof covers the translated lattice of
each individual sum. The renewal measure has bounded mass on
any unit interval, uniformly in the location. After the first
visit, returning after $k$ further steps requires an independent
increment sum at most one, with probability exponentially small
in $k$ by positive drift and a small negative exponential moment.
This proves the bound by summing over $k$. Thus it suffices to
prove (8) for a continuous compactly supported test by (7).

Write $b=\ln2$ and $a=\ln3$. The law of $R_j=ja-bS_j$ comes
from geometric letters of parameter $3/4$. For fixed support
radius $K$ the point probabilities on $|ja-bm-z|\le K$ satisfy
$$
 \Pr_*(S_j=m)
   \ll_K j^{-1/2}\exp\{-c\min((z-vj)^2/j,\,|z-vj|)\}
                 \qquad(j\ge1).
$$
This follows from $\binom{m-1}{j-1}3^j4^{-m}$ and Stirling's
formula on a compact neighborhood of $m/j=4/3$. Outside such
a neighborhood Chernoff's inequality gives exponential decay
in $j+|m-4j/3|$, absorbing the prefactor. Only $O_K(1)$ values
of $m$ occur. Thus the part with $|j-z/v|>A\sqrt z$ has a
bound tending to zero as $A\to\infty$ after $z\to\infty$,
uniformly in the truncation. In the retained range Stirling's
formula gives, uniformly,
$$
 \mathbb E_*g(z-R_j)=
 \frac{b}{\sigma\sqrt j}\,
 \varphi\!\left(\frac{z-vj}{\sigma\sqrt j}\right)
    \sum_{m\in\mathbb Z}g(z-ja+bm)+o_A(z^{-1/2}),
$$
where $\varphi$ is the standard normal density. The periodic
sum is continuous of period $b$ and has mean $(\int g)/b$.
Its averages over long consecutive blocks of $j$ converge to
this mean uniformly in the initial phase, by trigonometric
approximation and $a/b$ irrational. Split into blocks of length
$\lfloor z^{1/4}\rfloor$ and freeze the smooth weight in each.
Its variation over a block is $O_A(z^{-3/4})$ and the two
incomplete blocks cost $O_A(z^{-1/4})$. After averaging, use the
Riemann sum in $(j-z/v)v/(\sigma\sqrt{z/v})$.
The upper endpoint tends to $s$ for finite $s$, and to the
corresponding infinity otherwise. This proves (8).

Iterating (5) gives $\mathbb E_* Q_0(z-R_n)$ plus the sum of
$\mathbb E_*g_{n-1-j}(z-R_j)$ over $0\le j<n$. The initial
term and any fixed number of terms at the high end of $j$ tend
to zero by the $O(n^{-1/2})$ maximum point mass and the finite
$\|\cdot\|_\#$ norms. On the remainder, replace $g_{n-1-j}$ by $g$
using (7) and the uniform renewal bound. Thus
$$
                  Q_n(\ln t)\longrightarrow \kappa\Phi(s).
$$
Let $L_n(t)=\int(\rho_n-t)_+\,d\lambda$. For $h>1$,
$$
 \frac{L_n(t)-L_n(ht)}{(h-1)t}
     \le\lambda\{\rho_n>t\}
     \le\frac{L_n(t/h)-L_n(t)}{(1-1/h)t}.
$$
Shifting $\ln t$ by $\pm\ln h$ preserves $s$. Multiply by $t^2$
and let $h\downarrow1$. This proves (2). In particular, taking
$n$ arbitrarily large at each $t$ and using the $L^1$ convergence
in the positive parts recovers $t\int(E-t)_+\to\kappa$ and
$t^2\lambda\{E>t\}\to\kappa$. It follows that
$$
   u\mu\{E>u\}\longrightarrow 2\kappa,\qquad
   t\mu\{\rho_n>t\}\longrightarrow 2\kappa\Phi(s).               \tag{9}
$$
For the second statement use
$\mu\{\rho_n>t\}=\int_{\rho_n>t}\rho_n\,d\lambda$.

## 5. Conditioning on a high value of the limiting density

Use the product law of the gaps under which $X$ has distribution
$\mu$. Let $X^{(k)}$ be encoded by the remaining letters after
the first $k$. Set
$$
   A=(\ln t)^B,\qquad
   \tau=\inf\{j:W_j>t/A\}
$$
for large $t$, with $B$ a sufficiently large fixed constant as
specified below. At a crossing $t/A<W_\tau\le3t/(2A)$.
The law $\Pr_*$ on a prefix $w$ has weight $W_{|w|}(w)\Pr(w)$.
It is a probability law on the stopped prefixes since the walk
has positive drift under $\Pr_*$.

By ET (13), $E(X)\ge W_\tau E(X^{(\tau)})$ on finite crossings.
For any fixed $u>0$ and any event $C$ of stopped prefixes, with
$C$ taken empty at $\tau=\infty$,
$$
 \begin{aligned}
 &t\Pr(C,\ W_\tau E(X^{(\tau)})>ut)\\
 &\quad=\mathbb E_*\!\left[
      \mathbf1_C\,\frac{t}{W_\tau}
             \mu\{E>ut/W_\tau\}\right]
      =\frac{2\kappa}{u}\Pr_*(C)+o(1).                           \tag{10}
 \end{aligned}
$$
The error is uniform in $C$ by (9) since $t/W_\tau\ge2A/3$.
Taking all finite crossings in (10) already accounts for
$t\Pr(E(X)>ut)$ up to $o(1)$. Hence (10) holds with $E(X)$
in place of the lower bound, and under $E(X)>ut$ the entire
stopped prefix is asymptotically distributed as under $\Pr_*$
in total variation.

At a time $n$ as in (2), $\Pr_*(\tau\le n)\to\Phi(s)$.
Indeed $\ln W_n$ has mean $vn$ and standard deviation
$\sigma\sqrt n$, and its drawdown from the running maximum
has a uniform exponential tail by reversal and Chernoff's
inequality. For finite $s$, $\ln A=o(\sqrt n)$. At either
infinite endpoint the same conclusion follows by comparison
with fixed finite normal coordinates and monotonicity of $\tau$.
This proves the joint convergence of $E/t$ and all
$\mathbf1_{\{\tau\le n_i\}}$ under $\mu$ conditional on $E>t$,
with the independence and the Pareto exponent stated in (3).

We compare $\tau$ to the actual observed densities. Apply
[Local dimensions, (2)–(3)](ternary-spectrum.md) with $p=3/4$.
Choose a fixed large $C_0$ and $N=\lceil C_0\ln t\rceil$.
Under $\Pr_*$ one has $\tau\le N$ with probability tending
to one. With the same probability, for every $1\le k\le\tau$
the maximum gain of all legal words through depth $k$ is at
most $(N+1)^4$ times the maximum sampled gain through that depth,
by (3) there with $u=4\log_2(N+1)$.
The bound (2) there therefore gives
$$
             \max_{0\le k\le\tau}\rho_k(X)
                  \ll (N+1)^6 t/A = o(t)
$$
on this event, on choosing $B>6$. Everything in this assertion
up to $\tau$ is fixed by the stopped prefix. By (10),
for any fixed $u,\delta>0$,
$$
     t\Pr\{ E(X)>ut,\ \max_{0\le k\le\tau}\rho_k(X)>\delta t\}
                         \longrightarrow0.                     \tag{11}
$$
Include the exceptional case $\tau=\infty$ in the error.
Since $\rho_n\ll E$, (11) also gives
$t\Pr\{\rho_n(X)>\delta t,\ \tau>n\}\to0$ for any $n\ge1$.


## 6. Recovering the actual threshold times

For this proof lift Haar measure on the units to the gap space
by $d\widetilde\lambda=d\Pr/E(X)$. Its pushforward is
$\lambda|_U$ since $E>0$ on the units. We may ignore the nonunits
as all positive thresholds exclude them at times $n\ge1$.
Write $E,\rho_n$ for the functions evaluated at $X$. For fixed
$u>0$, (10) and (9) give
$$
 t\int_{\tau\le n}(E-ut)_+\,d\widetilde\lambda
       \longrightarrow \frac{\kappa}{u}\Phi(s).
$$
Indeed this is an integral under $t\,d\Pr$ of
$(1-ut/E)_+$ on $\{\tau\le n\}$, using the tail convergence
in (10). The same limit holds for
$t\int(\rho_n-ut)_+\,d\widetilde\lambda$ by §4.
Since $\rho_n$ averages $E$ on its cells,
$$
   \int(\rho_n-ut)_+\,d\widetilde\lambda
     =\int_{\rho_n>ut}(E-ut)\,d\widetilde\lambda .
$$
Subtract the last two quantities on the scale $t$. The part with
$\tau>n$ and $\rho_n>ut$ has positive-part cost $o(1)$ by (11).
Thus both nonnegative terms
$$
 t\int_{\tau\le n,\ \rho_n\le ut}(E-ut)_+\,d\widetilde\lambda,
 \qquad
 t\int_{\rho_n>ut}(ut-E)_+\,d\widetilde\lambda                    \tag{12}
$$
tend to zero. This identifies the joint limit, as we detail next.

On $\{E>t,\ \tau\le n\}$ the event
$|\rho_n-E|>\epsilon t$ has probability $o(1/t)$ under $\Pr$.
First cut off $E>Kt$ at cost $O(1/(Kt))$ and use
$\rho_n\le C E$. In the remaining bounded range of scaled heights,
a finite grid of positive $u$ with mesh below $\epsilon/4$ puts
$ut$ between the two values at distance at least $\epsilon t/4$
from each. Formula (12) bounds the lifted Haar measure by
$o(t^{-2})$, hence the probability by $o(1/t)$ for fixed $K$.
Then let $K\to\infty$. On $\{E>t,\tau>n\}$ use (11). This
proves (3) under $\mu$ by (10) and a finite union. The change
to conditional Haar measure uses the bounded weight $t/E$
on $\{E>t\}$ and the ratio of the normalizing masses in (9).
It changes the Pareto exponent from one to two.

For every fixed $c>0$ we also have
$$
             t\int_{\rho_n>ct}|\rho_n-E|\,d\lambda\to0.          \tag{13}
$$
On this event $E\ge ct/C$ and the preceding grid proof applies
with this lower threshold. On the part with $\tau>n$ use (11);
the upper tail $E>Kt$ costs $O(1/K)$ in the scaled integral.
For $k\ge n$, $\rho_k-\rho_n$ is the projection of $E-\rho_n$
at depth $k$. The weak $(1,1)$ maximal inequality on the union
of cells $\{\rho_n>ct\}$ bounds the Haar mass there of
$\sup_{k\ge n}|\rho_k-\rho_n|>\epsilon t$ by $o(t^{-2})$.
One can prove the inequality by summing over disjoint first
crossing cells. Its $\mu$-mass is $o(1/t)$ by
$\int_G E\,d\lambda\ll\lambda(G)^{1/2}$, a consequence of the
limiting tail bound.

Define $L_t=\inf\{k:\rho_k>t\}$ and
$U_t=\inf\{k:\rho_j>t\ \forall j\ge k\}$. Both are finite
on $\{E>t\}$. On this event (11) places $L_t$ after $\tau$
up to vanishing conditional error. On $\{\tau\le n\}$
the probability of $U_t>n$ tends to zero in the same conditional
sense. Indeed exclude $E\le(1+2\epsilon)t$, use (12) to get
$\rho_n>(1+\epsilon)t$, then (13) and the maximal inequality,
and finally send $\epsilon\downarrow0$. The statements hold in
either conditional measure by the bounded change of weight.
Consequently the normalized $L_t$ and $U_t$ tend jointly to
$(Z,Z)$, independently of $Y$, as claimed.

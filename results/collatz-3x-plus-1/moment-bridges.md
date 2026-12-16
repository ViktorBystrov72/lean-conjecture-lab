# Paths and exact cuts on one date with prescribed position sums

Let $T(2u)=u$, $T(2u+1)=3u+2$. Use the first date $t$ of the
global minimum, $u_i=\sum_{j<i}(T^jx\bmod 2)$, $d=u_t$,
$S_i=2u_i-i$ and $J_c=t+(c-2)d$, $c=2,3$. The main application
restricts to minimum 1, when $J_3$ is the ordinary first-arrival
time. The position statistics, omitting $d$, are
$$
       P_k=\sum_{i<t}\binom ik(T^i x\bmod2),\qquad 1\le k\le r .
$$

This paper uses [Moment dates](moment-dates.md), abbreviated MD,
and its stated research inputs. In particular the estimates from
[Minimum local time](minimum-local-time.md), abbreviated ML, and
[Local time and exact cuts](local-time.md), abbreviated LT, are
used **before** imposing the extra equalities $P_k=v_k$.
The assertion below after imposing them needs additional control,
since their joint probability tends to zero. Section 5 also uses
[All dates](all-dates.md), abbreviated AD, §6, and the one-sided
circuit of [Carry graph](carry-graph.md), abbreviated CG. These
are project research manuscripts. The deductions below are paper
proofs using the indicated inputs.

## 1. The limiting process

Use the notation of MD (2)–(4) at shift zero, in particular
$$
 \gamma=\log_2 3,\quad\lambda=2-\gamma,\quad L=c-\lambda,\quad
 n=\log_2 X,\quad N=2n/\lambda,\quad
 z_j=\frac{\lambda j-cn}{L\sqrt N},
 \qquad w_v=D_N^{-1}\big(v-M(0,N)\big).
$$
Here $(D_N)_{kk}=N^{k+1/2}$ and $M_k(0,N)=\binom N{k+1}/2$.
Use $x\le X$ in a single odd progression $x\equiv a\bmod Q$,
$1\le Q\le X^\kappa$ for sufficiently small fixed $\kappa>0$.
Allow all minima or prescribe one fixed minimum as in MD, including 1.

For a path of $t$ steps define $A_x$ and its local-time field by
linear interpolation, separately in both variables for the field:
$$
 A_x(i/t)=S_i/\sqrt t,\qquad
 L_x(j/t,h/\sqrt t)=t^{-1/2}\#\{i<j:S_i=h\}.
$$
Take both zero at $t=0$. Let $B$ be standard Brownian motion,
$Z=B(1)$, $\mathbb B(s)=B(s)-sZ$ and $G,\Sigma,A$ as in MD (4)
with shift zero. In particular
$$
 G_k=\int_0^1\frac{s^k-1/(k+1)}{2k!}\,dB(s),\qquad
 A_k=\frac{1+\gamma k/2}{\lambda(k+1)!}.
$$
For each $z\in\mathbb R$, $w\in\mathbb R^r$ put
$$
 h_k(s)=\mathbb E[\mathbb B(s)G_k]
       =\frac{s^{k+1}-s}{2(k+1)!},\quad
 B_{z,w}(s)=sz+\mathbb B(s)+h(s)^T\Sigma^{-1}(w-Az-G).
 \tag{1}
$$
This is the regression law of Brownian motion at
$Z=z$, $G+AZ=w$. Formula (1) defines it for every specified value
without a choice of conditional version on a null set.

**Theorem 1.** Suppose $r$ is fixed and condition on
$J_c=j$, $P=v$ with $z_j\to z$ and $w_v\to w$ finite. Then
$$
       (A_x,L_x)\ \Longrightarrow\ (B_{z,w},L^{z,w}),       \tag{2}
$$
with uniform topologies on the path and on $[0,1]\times\mathbb R$
for the field. Here $L^{z,w}$ is the continuous occupation density
of $B_{z,w}$, with the normalization
$$
 \int f(a)L^{z,w}(u,a)\,da=\int_0^u f(B_{z,w}(s))\,ds .
$$
The events conditioned on are eventually nonempty by MD (5).
The convergence holds along all sequences of admissible classes
and moduli.

Let $Z_i=T^i x-3^{u_i}2^{-i}x$ be the additive correction.
For an interval $I$ of inputs in $[0,t)$, let $C_I(h)$ count
visits of $S_i$ to $h$ and let $C_I(h,v')$ also impose $Z_i<v'$.
Write $F$ for the stationary correction distribution in LT (6).
On the same samples,
$$
 \sup_{I,h,v'}|C_I(h,v')-F(v')C_I(h)|
                         =O_{\mathbb P}(t^{1/4}\log(t+2)).
 \tag{3}
$$
Thus in the weak topology of finite measures, jointly with (2),
$$
 \frac1{\sqrt t}\sum_{\substack{0\le i<t\\ S_i=0,\ Z_i<1}}
                   \delta_{i/t}
       \ \Longrightarrow\ F(1)\,dL^{z,w}(\cdot,0).          \tag{4}
$$
Such times are precisely $i=2l<t$ with $u_i=l$ and
$T^ix=\lceil x(3/4)^l\rceil$. In particular the limit in (4)
has strictly positive total mass almost surely. The unconditioned
bridge formula for the distribution of the final local time cannot
simply be reused after fixing the extra linear functionals.

## 2. Transfer to a single vector of integer moments

Use $p=\lfloor\delta n\rfloor$ from MD Lemma 3, with
$B_1>2r$ there. Write $\Pr_j$ for the date law with the other input
restrictions but without the moment equalities, and $\Pr_{j,v}$
for the further conditional law. In any fixed compact band for
$z_j,w_v$, MD (5), (15) give
$$
 \Pr_{j,v}(E)\le C\Pr_j(E)^{1/2}+o(1)                    \tag{5}
$$
uniformly for each event of either of the following types.

* It depends on the first $2p$ input parities.
* It depends on $u_p,T^px$, including any function of the subsequent
  trajectory. It can use $t,d$ and the values $S_i$ for $i\ge p$,
  except on the early-minimum event of MD §2.

That exceptional event remains negligible under both laws, by its
power saving before the normalizations. This transfer applies also
to the tails of quantities bounded in probability, by first fixing
the tail cutoff and then increasing it. It does not give (5) for
arbitrary events using both sides simultaneously.

In particular $t/N\to1$ under both laws, by MD (16) and the second
type of event. The path and field are tight under $\Pr_j$ by
ML (4). We explain how to transfer their joint tightness in view of
the restrictions on (5).

Use a deterministic external scale $N$, interpolate at times $i/N$
and levels $h/\sqrt N$, divide by $\sqrt N$, and extend constantly
in time beyond $t/N$. Work on $[0,2]$ and all real levels. Under
$\Pr_j$ this change preserves tightness by $t/N\to1$.
On the interval $[0,2p/N]$ both processes on this scale are given
by the first $2p$ bits, except on an event of negligible probability.
On $[p/N,2]$ the path and the field **increment from time $p/N$**
are given by $u_p,T^px$ with the same qualification. In the field
increment all visits before $p$ cancel. Bounds for the sup norm,
the spatial tails and the moduli of continuity on these pieces
therefore pass by (5). One can add back the field at $p/N$ using
the first piece. The overlap has length bounded below, so small
time differences are covered by the pieces. This gives joint
tightness on the whole domain under $\Pr_{j,v}$. Returning to
the actual time and space scales preserves it, since $t/N\to1$
also under this law.


## 3. Characteristic functions with path observations

Take any finite list of times $s_l\in[0,1]$ with real frequencies
$a_l$. At deterministic scale use the test
$$
 f(x)=e\left(\sum_l a_l S_{\min(\lfloor Ns_l\rfloor,t)}/\sqrt N\right),
                   \qquad e(u)=\exp(2\pi i u).
$$
For indices strictly before $p$ this is a phase linear in the
initial parities, with coefficients constant on a bounded number
of pieces, times a constant. The remaining observations are
determined by $u_p,T^p x$ outside the early exception. Thus MD (11)
bounds the Fourier transform in the rescaled moment variable with
this extra test by $C(1+|u|)^{-B_1}$ inside the inversion box.
The exceptional set contributes only a power saving, absorbed
in this bound. As shown in MD §2, the exponent for $Q$ is common
to all finite lists. This point allows observations arbitrarily
close to zero.

Under $\Pr_j$, MD §3 and ML (4) give the joint weak limit of
the path observations and the normalized moment vector as the
corresponding observations of $sz+\mathbb B(s)$ and $G+Az$.
The deterministic scale makes no difference by tightness and
$t/N\to1$. Fourier inversion at $v$ works with the bounded
factor $f$ by the integrable majorant. More explicitly, with
$V_N=\det D_N$,
$$
 V_N\,\mathbb E_j[f\,{\bf1}_{P=v}]
       \ \longrightarrow\
    g_\Sigma(w-Az)\,
          \mathbb E e\left(\sum_l a_l B_{z,w}(s_l)\right).  \tag{6}
$$
Indeed the limiting Fourier transform is the transform of the
density $g_\Sigma(w'-Az)$ times the continuous conditional test
from (1) at $w'$. This identification follows because
$\mathbb B-h^T\Sigma^{-1}G$ is jointly Gaussian with $G$ and
has zero covariance with it. The transform is integrable by
the same bound. The phase for the lattice location converges
at each fixed frequency by $w_v\to w$.

Divide by (6) with $f=1$. This proves all finite-dimensional
limits under $\Pr_{j,v}$. Tightness identifies the path limit
as (1). To identify the field, for a compactly supported continuous
test function $f_0$ the difference
$$
 \int f_0(a)L_x(u,a)\,da-\int_0^u f_0(A_x(s))\,ds
$$
is at most twice its modulus of continuity at $t^{-1/2}$ in
absolute value for $t\ge1$. Each visit gives a triangular density
of mass $1/t$ and a fractional last step gives the corresponding
fraction. Use a countable dense set of tests and rational times,
then continuity. Every subsequential field is therefore an
occupation density of the limiting path. Its continuous version
is unique and determined measurably by the path, by convolution
of the occupation measure with continuous approximate identities
as in LT §6. This proves (2), including existence of a continuous
field for each $z,w$ occurring in the statement. Every real
$z,w$ is attainable as a limit of such lattice coordinates by
rounding $j,v$ and using MD (5).

## 4. Corrections and the exact cuts

The marks $Z_i$ use the whole past. A transfer argument that treated
them as functions of a suffix would fail. For $i\ge p$ instead set
$$
 Z_i'=T^i x-3^{u_i-u_p}2^{p-i}T^p x .
$$
This is the correction obtained by starting the affine recursion
at zero at the cut. It uses only the suffix. Under either probability
law, tightness gives $t\asymp N$ and
$\max_{i\le t}|S_i|=O_{\mathbb P}(\sqrt N)$ in the sense that
$t/N\to1$ and the indicated bound holds. For $0\le s\le i\le t$,
$$
 \log_2(3^{u_i-u_s}2^{s-i})
       =-\tfrac{\lambda}{2}(i-s)
                         +\tfrac\gamma2(S_i-S_s).
$$
In particular the expansion of $Z_p$ as the sum of contributions
of at most $p$ odd steps gives $Z_p\le p\,2^{O_{\mathbb P}(\sqrt N)}$.
For a small fixed $c_0>0$, with probability tending to one under
either law,
$$
 0\le Z_i-Z_i'=3^{u_i-u_p}2^{p-i}Z_p\le 2^{-c_0 N}
                         \qquad(2p\le i\le t).             \tag{7}
$$

Under $\Pr_j$ the original mark estimate (3) holds by ML §1 and
§4.1. It holds with $Z_i'$ on all intervals in $[2p,t)$ as well.
Indeed bracket each test by the original tests shifted by
$\pm2^{-c_0N}$ on (7). The distribution $F$ satisfies the uniform
power bound LT (8), so the resulting change in the main term is
$o(1)$ even after multiplying by $t$. The estimate with the
modified marks is now a suffix event, after replacing $t$ by
the comparable $N$ in the error scale. Apply (5) and use (7)
again to return to the original marks under $\Pr_{j,v}$.
For $[0,2p)$ the original correction is a function of the initial
parities, so transfer directly with scale $N$. Splitting one
interval at $2p$ proves (3).

At level zero the discrepancy in (3) with threshold 1 is
$o_{\mathbb P}(\sqrt t)$ uniformly over initial intervals.
By (2) the unmarked cumulative counts converge to a continuous
function of time. This proves (4). To see that its limiting mass
is positive, restrict (1) to any $[0,a_0]$ with $0<a_0<1$.
Its law there is absolutely continuous with respect to Brownian
motion. Indeed the independent remaining increments give a
nonsingular joint density of $(Z,G+AZ)$ conditional on this
initial piece, by independence of the constant and powers
$s^j$, $1\le j\le r$, on $[a_0,1]$. Divide that density at
$(z,w)$ by the positive unconditional density. This gives the
regression law (1) for each fixed $z,w$, by Gaussian conditioning
on finite path evaluations and continuity. Brownian motion has
strictly positive local time at zero up to $a_0$ almost surely,
for example by scaling the law following ML (29).
The occupation density there is a measurable function of the
restricted path. Finally $F(1)>0$ by LT §2.

There are thus many individual exact cuts on these cells. They
cannot generally be used as a chain with all gaps $o(t)$.
Indeed almost surely (1) is nonzero somewhere in $(0,1)$, by
the same absolute continuity. By continuity there is a positive
length closed interval on which its absolute value stays strictly
positive. For every $\varepsilon>0$ one can choose a fixed small
length and fixed positive threshold so that existence of such an
interval with strict inequalities has probability above
$1-\varepsilon$. This is an open path condition. It transfers
by weak convergence and rules out any zero-level cuts in that
interval. Thus the probability of covering the trajectory by
exact cuts of maximal gap $o(t)$ tends to zero, also allowing
the endpoints. This uses only the order of the gap. For more
on the unconditioned excursion and cut distributions see LT §8.


## 5. Parallel recovery after moment conditioning

For minimum 1 use CG §2 with its original parameters. Let
$n_x=\lfloor\log_2 x\rfloor+1$ and $h_x=\lceil\log_2(2n_x)\rceil$.
The circuit has horizon $5n_x$, discrepancy width
$\lceil\sqrt{n_x}\rceil h_x$, jump limit $4096h_x$ and correction
cap $4096h_x+8$. Its input is the binary integer $x$. It has
one-sided correctness for every $x$.

**Corollary.** With $Q$ odd as in §1,
$$
 \sup_{j,v}
 \#\{x\le X:x\equiv a\bmod Q,\ m(x)=1,\ J_c=j,\ P=v,\
                                       \text{CG fails}\}
           =o\left(\frac{X}{Q\sqrt n V_N}\right).           \tag{8}
$$
In particular on each central date and central moment cell the
fraction of failures goes to zero. The circuit uses neither the
date nor the moments as auxiliary inputs.

Here are details of transfer. We need only the case $z_j,w_v$
bounded. Otherwise the entire normalized count tends to zero
along subsequences escaping every compact set by MD (5).
AD §6, proof for odd moduli, gives under $\Pr_j$ the bound
$$
 R_0=\max_{0\le s\le i\le t}
       \big(\gamma(u_i-u_s)-(1-1/256)(i-s)\big)
               \le 13h_x+O(1)                             \tag{9}
$$
with probability tending to one on central dates. This uses the
intermediate estimate in that proof. The conclusion about overall
circuit failure alone would not establish (9).

Since $h_x\le\log_2 n+O(1)$, the event that an interval contained
in $[0,2p]$ gives $R_0>14\log_2 n$ has probability tending to
zero. The same holds for an interval contained in $[p,t]$.
Apply (5) separately to those events. The remaining intervals
have length at least $p$, so under $\Pr_{j,v}$ their values are
negative with probability tending to one by path tightness and
$\lambda/2>1/256$. Thus $R_0\le14\log_2 n$ also under this law
with probability tending to one.

We have $n_x/n\to1$ in conditional probability. For every fixed
$\epsilon>0$, starts through $X^{1-\epsilon}$ number at most
$X^{1-\epsilon}/Q+1$, negligible relative to the cell denominator
from MD (5). Hence $t/N\to1$ and $2/\lambda<5$ give the horizon
condition. Path tightness gives the width condition. Finally
every available window of length $4096h_x$ has multiplier at
most $2^{14\log_2 n-16 h_x}\le1/2$ with probability tending to
one. These are the sufficient conditions in CG §2. The compact
subsequence argument now gives the uniform absolute bound (8).

The same proof gives the conclusion for an exact central pair
and moments as explained next. The odd-modulus restriction is
important for (8) with the original circuit. AD §6 describes a
failure when an excessively long initial run is prescribed.

## 6. A fixed pair of clocks instead of one date

Take the first arrival at 1 with $d\to\infty$,
$|t-2d|\le C\sqrt d$, $(2d-t)/\sqrt t\to z$,
$X=2^t/3^d$ and $Q$ odd, $Q\le\exp(\kappa_0 d)$ for sufficiently
small $\kappa_0>0$. We may restrict $x/X$ to a fixed interval
retaining positive limiting mass in ML (15). Require
$$
 D_t^{-1}(v-m(t,d))\longrightarrow u,\qquad
           m_k(t,d)=\frac dt\binom{t}{k+1}.
$$
Then (2)–(4) hold with the limiting path
$$
       sz+\mathbb B(s)+h(s)^T\Sigma^{-1}(u-G).
 \tag{10}
$$
The relative failure probability in §5 again tends to zero.

Indeed the entire pair lies below $X$ by the affine formula.
Here $n=t-\gamma d$, $t/N\to1$ and the corresponding date has
$z_j=(2d-t)/\sqrt N\to z$. Expanding the polynomial center gives
$w_v\to u+Az$, since $t-N=\gamma(2d-t)/\lambda$ and
$d-N/2=(2d-t)/\lambda$. The paired sample with the restriction
and the prescribed moment vector has size comparable to
$X/(Q\sqrt n V_N)$ by ML (15) and
[Polynomial positions](polynomial-positions.md), Theorem 1.
It is therefore a positive fraction of the corresponding
date-and-moment sample in Theorem 1 here. Tightness, (3) and the
circuit conclusion pass by this domination. The identification of
the process requires the following additional step.

For (6) before fixing moments we now use the pair path limit
ML (15), with its interval restriction. The Fourier bound in §3
remains true. At the cut $p$ the remaining condition on $d$ is
a suffix condition given $u_p$. An interval condition on $x$
can be inserted in MD (12) by replacing both endpoints using
$2^p y/3^k$ in place of $x$, costing $O(2^p)$ starts in total.
This has a power saving after normalization. The upper bound (13)
there still applies, since the candidate landing set only
decreases. The denominator before fixing moments is comparable
to $X/(Q\sqrt n)$ by ML (15). Inversion as in (6) now gives
(10). This finishes the conditional law including the occupation
density. The argument makes no assertion about a single input
whose membership in a first-arrival layer is unknown.

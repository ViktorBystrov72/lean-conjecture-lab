# Fixed lists and several distinct first Collatz clocks

16 December 2026 · Research manuscript

Let $T(2x)=x,\ T(2x+1)=3x+2$, and let $u_m(x)$ count odd inputs in the first $m$ shortcuts. A successful start first reaches 1 at shortcut time $t$ with odd count $d=u_t(x)$ and ordinary time $D=t+d$. Fix a label $\ell$ equal to any one of $(t,d),d,t,D$. All nonarrivals can be given a common additional symbol $\partial$.

Put
$$
 \beta_b=b(b-1)/4\qquad (b\ge2).
$$
We use independent completions of one observed prefix, as well as an entire block of completions. They have different transition scales and the same power exponent.

**Theorem 1 (lists).** Choose $x$ uniformly in $[2^N,2^{N+1})$ and reveal $P=\lfloor x/2^r\rfloor$. Under either the full law with symbol $\partial$ or the law conditioned on success, write $R_k(N,r)$ for the optimal probability of missing the actual label with a list of at most $k$ guesses using just $P$. There is no computational restriction, and independent randomization is allowed. For each fixed $k\ge1$ there is an integer $r_k$ such that for every $\epsilon>0$, for all sufficiently large $N$ and $r_k\le r\le N$,
$$
 \boxed{\displaystyle
 c_{k,\epsilon}(r/N)^{\beta_{k+1}+\epsilon}
 \le R_k(N,r)\le C_{k,\epsilon}(r/N)^{\beta_{k+1}-\epsilon}.}       \tag{1}
$$
The upper bound holds for $1\le r\le N$. One may take $r_1=1,\ r_2=2$. In particular for $2\le r=o(N)$ the optimal **two-guess** error is $(r/N)^{3/2+o(1)}$. For one guess [Prefix error](prefix-error.md) (PE) gives the stronger comparison $R_1\asymp\sqrt{r/N}$. We do not claim exact multiplicative constants in (1).

**Theorem 2 (whole blocks).** Take $2^r$ consecutive starts with left endpoint $x$ uniform in the same octave. Alternatively take an aligned block with $x=2^r P$, $P$ uniform in $[2^{N-r},2^{N+1-r})$. Write $\nu$ for the number of distinct labels among successful members. Put $\Lambda=\min(1,r^2/N)$. For each fixed $b\ge2$ there are $r'_b$ and $c_b>0$ such that for every $\epsilon>0$, uniformly for $r'_b\le r\le N$,
$$
 \begin{split}
 c_{b,\epsilon}\Lambda^{\beta_b+\epsilon}
 &\le \Pr\{\text{there are }b\text{ successful members with pairwise}\\[-2pt]
 &\hspace{50pt}\text{separations at least }c_b\sqrt N
                   \text{ in each of }d,t,D\}\\
 &\le \Pr(\nu\ge b)\le C_{b,\epsilon}\Lambda^{\beta_b-\epsilon}.
 \end{split}                                                     \tag{2}
$$
Here $N$ is sufficiently large, the upper bound holds from $r=1$, and $r'_3=2$ is possible. Adding $\partial$ as one more label preserves the upper bound. In the range $r^2=o(N)$, for every fixed $p>0$,
$$
 \mathbb E(\nu-b+1)_+^p
      =(r^2/N)^{\beta_b+o(1)} \qquad(r\ge r'_b).                    \tag{3}
$$
For $b=2$ the probability and first-moment estimates already follow in sharper form from [Clock multiplicity](clock-multiplicity.md) (CM) in this range. In (2) one may take $r'_2=1$.

**Corollary (three neighbours).** For uniform $x\in[2^N,2^{N+1})$,
$$
 \Pr\{x,x+1,x+2\text{ all reach 1 with pairwise differences }
                 \ge c\sqrt N\text{ in each of }d,t,D\}
       =N^{-3/2+o(1)} .                                         \tag{4}
$$
The same order holds for the probability that the three finite labels $(u_N,T^N)$ are distinct, and for any of the separate first clocks to be distinct on three successful neighbours. In the finite-label assertion one can use the exact Haar law, or equivalently a uniform residue modulo $2^N$.

**Relation to earlier work.** Leen's preprint [Late synchronization and the geometry of Collatz families](https://doi.org/10.5281/zenodo.23268753), “A fixed triple and the two surviving classes”, proves that the first merger time of any fixed triple has all moments of order below one. Its proof uses the product of the two ordered gaps in a strict sector. Here the finite first-merger tail of a fixed triple is $O_\epsilon(n^{-3/2+\epsilon})$, with a lower bound $n^{-3/2-\epsilon}$ up to a constant for three consecutive starts. Thus for those three the moment threshold is $3/2$ away from the endpoint. The power comes from the classical exponent for independent one-dimensional walks killed at their first collision. We prove the necessary approximation for the common binary driver. No independence of separate Collatz orbits is assumed.

**Inputs.** We use the Fourier estimate [A Fourier estimate for the clock of a Collatz pair](shift-spectrum.md), SP (1), and [Synchronization](synchronization.md), SY (1). The first-clock lower bounds additionally use the scalar supply PE (2a) and the row argument of PE §§2 and 4, including the comparisons in [Leading bits](leading-bits.md), LB §2. CM (4) is used only for whole blocks. The specialized published analytic input for first clocks is [Tao, Proposition 1.14](https://doi.org/10.1017/fmp.2022.8) through that scalar supply. The finite-label upper estimates need no convergence or density input. This manuscript is a paper proof without external review or formal verification.

## 1. A Brownian approximation until a count tie

We first prove the finite statements. At a given time start $b$ branches with integer counts $a_i\ge0$ and positions
$$
                  3^{a_i}X+c_i,\qquad 1\le i\le b,
$$
where $X$ has uniform low binary digits and $c_i$ are arbitrary integers. We allow $T$ on all integers. Each future time has the same representation with a common fresh variable, since $T^l(2^l z+y)=3^{u_l(y)}z+T^l y$. Thus at every stopping time the next parity of each branch is fair given the past. Let $C_i(t)$ be the counts including $a_i$, and let
$$
 M_i(t)=2(C_i(t)-a_i)-t .
$$
Each $M_i$ has independent fair signs as increments in its own marginal law, and is a martingale in the common filtration. The type of a step for a pair, active when the parities differ, is known before its sign. Its two signs have product $1-2A^{ij}_t$, where $A^{ij}_t$ is this predictable indicator.

Let $\tau$ be the first time two counts are equal, including time zero. From time $\tau$ onward replace **future** increments of the $M_i$ by fresh independent fair signs, independent also across branches. Call these continued martingales $\widetilde M_i$. Their first count tie is unchanged. For each fixed time interval $[0,L]$, as $m\to\infty$, uniformly over $\max_{i,j}|a_i-a_j|\le m^2$ and all offsets,
$$
 (\widetilde M_i(\lfloor ms\rfloor)/\sqrt m)_{1\le i\le b}
             \ \Longrightarrow\ (B_i(s))_{1\le i\le b}            \tag{5}
$$
with linear interpolation and independent standard Brownian motions. Uniformity means convergence along every allowed sequence. Indeed the predictable cross variation for $i\ne j$ through time $t$ is
$$
 \sum_{v<t\wedge\tau}(1-2A_v^{ij}) .
$$
Every gap in this sum is positive in absolute value. Apply SP (1) to the original pair before replacement, at horizon $\lceil (L+1)m\rceil$ with a fixed height exponent at least two. Its maximal estimate makes every such sum $o_{\mathbb P}(m)$ uniformly through $Lm$. The diagonal variation is exactly $t$.

For completeness, on any fixed partition take a deterministic vector $v_t$ constant on each successive interval of indices. For an increment vector $\xi_t$ with conditional covariance $\Sigma_t$, the conditional characteristic factor at $v_t/\sqrt m$ equals
$$
 \phi_t=1-v_t^{\mathsf T}\Sigma_t v_t/(2m)+O(m^{-3/2}).
$$
For bounded $v_t$ these factors stay away from zero. The product through $\lfloor Lm\rfloor$ converges in probability to the deterministic Gaussian characteristic function by the covariance estimates. The exponential of the accumulated imaginary phase divided by the successive product is a complex martingale of expectation one and uniformly bounded modulus. This proves convergence of the finite-dimensional laws by taking expectations. Tightness follows from the usual fourth moment $O(l^2)$ for a sum of $l$ signs in each marginal, also for the continued processes. For linear interpolation the fourth moment of a scaled increment is $O(|s-s'|^2)$ by splitting off the partial mesh intervals. This proves (5).

Before a tie, order is preserved because each count difference changes by at most one. Thus the probabilities of strict order over a fixed positive time interval and terminal counts in fixed open boxes converge to their Brownian counterparts when the starting coordinates after centering and scaling converge to a strictly ordered vector. The same holds for continuous terminal weights of polynomial growth, by the uniform Gaussian tails of the marginal increments. For the path event use that a Brownian difference hitting zero before the endpoint crosses immediately, and hitting at the endpoint has probability zero. A limiting initial tie gives probability zero of keeping strict order over any fixed positive interval, by the same crossing property at zero. These claims follow from (5) applied to the continuous interpolations.

## 2. Estimates in the ordered region

Write
$$
 \mathcal W=\{y_1<\cdots<y_b\},\qquad
 V(y)=\prod_{i<j}(y_j-y_i),\qquad
 W_m(a)=\prod_{i<j}(1+|a_j-a_i|/\sqrt m).
$$
Here $V$ is the Vandermonde product. We use independent Brownian motions with variance per unit time $1/4$, since the centered counts equal half the sign sums. For these motions $Y$ killed on leaving $\mathcal W$, take an integer $A\ge2$. We need
$$
 \mathbb E_x\!\left[{\bf1}_{\text{survive to } A-1}
                 W_A(Y(A-1))\right]\le C_b A^{-\beta_b} V(x)
                    \qquad(x\in\mathcal W).                     \tag{6}
$$
The constant is independent of $A,x$. Also fix any product box $U$ of bounded open intervals of positive length whose closure is contained in $\mathcal W$. Uniformly for $x\in\overline U$, for all sufficiently large $A$,
$$
 \Pr_x\{\text{survive to }A-1,\ Y(A-1)/\sqrt A\in U\}
                    \ge c_{b,U} A^{-\beta_b}.                  \tag{7}
$$

Here are proofs including the uniformity for large and small spacings. Rescale space by $\sqrt A$. The starting vector becomes $u=x/\sqrt A$, and the independent Gaussian increments have variance $v=(1-1/A)/4\in[1/8,1/4]$. Writing $p_v$ for that normal density, the killed transition density at $z\in\mathcal W$ is
$$
                       \det[p_v(z_j-u_i)]_{i,j=1}^b .             \tag{8}
$$
This is the reflection principle. In the signed sum over endpoint permutations, paths with a collision cancel by exchanging two continuations after the first collision. One can choose the first tied pair in a fixed order. Paths without a collision retain the input order. This proves the formula, also known as the Karlin–McGregor determinant.

Partition the ordered indices of $u$ into clusters by cutting at adjacent gaps greater than one. In each cluster replace the rows by successive divided differences on the initial segments of its nodes, extracting the product of all within-cluster gaps. Indeed the coefficient of the last row of each such initial segment is the reciprocal product of its gaps to the preceding nodes. Each entry of the transformed matrix is bounded by $C_b e^{-c_b(z_j-u_i)^2}$, by the derivative formula for divided differences and the cluster diameter at most $b$. Integrating the absolute determinant times $W_1(z)$ gives at most
$$
 C_b\prod_{\rm within}(u_j-u_i)\prod_{i<j}(1+|u_j-u_i|).
$$
To see this, expand into permutations, extend the integrals to all of $\mathbb R^b$, and use the Gaussian moments of the displacements from the permuted nodes. The within-cluster factors in the second product are bounded. Cross-cluster factors are at most twice their gaps. The result is at most $C_bV(u)=C_b A^{-\beta_b}V(x)$, proving (6).

For (7), as the nodes $u_i\to0$ the determinant divided by $V(u)$ converges uniformly for $z$ in a closed box of positive volume inside $U$ and for $v\in[1/8,1/4]$ to
$$
 \left(\prod_j p_v(z_j)\right)
       V(z)\prod_{l=0}^{b-1}\frac{v^{-l}}{l!}>0.
$$
Factor the exponentials in (8) and use divided differences of $e^{u z_j/v}$, or expand at zero. The limit on this compact set is bounded below. Also $V(x)$ is bounded below on $\overline U$. Integration proves (7). More generally, for times in any compact interval in $(0,\infty)$ and starting and target boxes in compact subsets of strict order with target widths bounded below, the killed transition probability to the target box is bounded below by a positive constant. This follows for instance by Brownian paths staying in a narrow tube about the segment joining the starting point to the center of the target box. Positivity on each such tube follows from the positive Gaussian densities and the Brownian bridge small-ball probability, and compactness gives uniformity.


## 3. Uniform upper bound for a fixed number of finite labels

Let $\mathcal D_t$ be the event that all $b$ finite labels (count and position) at time $t$ are distinct. This event decreases with $t$. For a pair with ordered counts $a\le a+j$ and positions $X',Y'$, define
$$
             Z=|Y'3^{-j}-X'| .
$$
The common high part cancels. The definition is symmetric at equal counts. In particular $Z$ is known at the current history. In the notation for the scalar pair this is $|R|/3^j$. For every pair
$$
 \mathbb E(\sqrt{Z_{t+1}}\mid\mathcal F_t)
       \le\vartheta\sqrt{Z_t}+1,\qquad
              \vartheta=(1+\sqrt3)/(2\sqrt2)<1.                 \tag{9}
$$
Indeed the next normalized difference in absolute value is at most the old one multiplied by $1/2$ or $3/2$ according to the lower-count parity, plus $1/2$. At a tie with opposite parities both outgoing multipliers are $1/2$. Equivalently use the scalar recurrence in [Universal return law](shift-entrance.md) §1.1. For convenience set $Z^{\max}_t=\max_{i<j}Z^{ij}_t$.

### 3.1. One step between scales

Start at time $m$ with count vector $a\in[0,m]^b$ and arbitrary integer offsets with
$$
                         Z^{\max}_m\le 2^{m^{1/4}} .             \tag{10}
$$
For each integer $A\ge2$, for all sufficiently large $m$ depending on $A,b$, we claim
$$
 \mathbb E[{\bf1}_{\mathcal D_{Am}}W_{Am}(C(Am))\mid\mathcal F_m]
       \le C_b A^{-\beta_b}{\bf1}_{\mathcal D_m}W_m(a).          \tag{11}
$$
Here $C_b$ can be chosen independently of $A$. Given the history, take fresh future digits with the affine representation of §1.

First, a count tie before the last $\epsilon_0 m$ steps costs $o(1)$ probability of surviving with distinct labels, for any fixed $0<\epsilon_0<A-1$. To see this, by (9), (10) and a union bound, with probability $1-o(1)$ all normalized differences throughout the interval are at most $2^{2m^{1/4}}$. At the first tie of two counts their integer position difference has this magnitude bound except on that exceptional event. Condition on the actual tie history and use SY (1) for the two positions with the interval between them, enlarging it to a binary length if needed. Their still uniform binary coordinate has odd multiplier. The probability of failure to fuse within the remaining $\epsilon_0 m$ steps is $O_{\epsilon_0}(m^{-1/4})$, uniformly for such offsets. We impose the magnitude bound only at the stopping time. There is no conditioning on future magnitudes. The ratio $W_{Am}(C(Am))/W_m(a)$ has bounded second moment for fixed $A,b$, by the marginal sign tail for the count increments. Thus paths with these early ties have vanishing contribution to the ratio in (11).

For the remaining limit take an arbitrary sequence of starts satisfying (10) and $\mathcal D_m$. Sort the counts and pass to a subsequence on which each adjacent gap divided by $\sqrt m$ converges in $[0,\infty]$. Partition into successive clusters by cutting at each infinite limit. Within each cluster center the starting counts at its first one, and subtract the common deterministic increment of half a count per step. After scaling by $\sqrt m$, the cluster starting vectors converge to finite ordered vectors $x^{(l)}$, possibly with ties. Cross-cluster collisions have probability $o(1)$ by the maximal inequality. For each cross-cluster pair the corresponding ratio of the weight factors tends to $A^{-1/2}$ in probability. Until the first tie, (5) gives independent Brownian motions jointly for all clusters. The probability of a first tie in the last $\epsilon_0 m$ steps has limsup tending to zero as $\epsilon_0\downarrow0$. Indeed compare the probabilities of strict order to $A-1-\epsilon_0$ and to $A-1$ for the continued martingales of §1. The limiting Brownian survival probabilities are continuous at positive times, also for a limiting initial tie where both vanish. The first-tie event is the same in the continued and original systems. Uniform integrability handles the weight on these late events.

On paths without ties the continued and actual vectors agree. If $q$ is the number of cross-cluster pairs and $b_l$ the cluster sizes, the limiting ratio of the expectation to $W_m(a)$ is therefore at most
$$
 A^{-q/2}\prod_l
 \frac{\mathbb E_{x^{(l)}}[{\bf1}_{\text{survive to }A-1}
                          W_A(Y(A-1))]}{W_1(x^{(l)})}
 \le C'_b A^{-q/2-\sum_l\beta_{b_l}}
 = C'_b A^{-\beta_b}.                                      \tag{12}
$$
A singleton contributes one and $\beta_1=0$. A limiting initial tie gives zero. For the inequality use (6) and $V(x)\le W_1(x)$. Only finitely many cluster sizes are involved. The subsequence argument proves (11) with $C_b>C'_b$. If $\mathcal D_m$ fails there is nothing to prove.

### 3.2. Iteration and arbitrary offsets at the first date

Fix $0<\xi<\beta_b$. Choose a sufficiently large integer $A=A(b,\xi)$ that $C_b A^{-\beta_b}\le A^{-\beta_b+\xi}$. Suppose at $m$ the known state satisfies (10) and the count bounds of §3.1. For every $n\ge m$ and all sufficiently large $m$,
$$
 \Pr(\mathcal D_n\mid\mathcal F_m)
           \le C_{b,\xi} W_m(C(m))(m/n)^{\beta_b-\xi}.          \tag{13}
$$
At every later scale $l=A^j m,\ j\ge1$, iteration of (9) from $m$ gives a bounded mean for every $\sqrt{Z_l^{ij}}$, since $\vartheta^{l-m}2^{m^{1/4}/2}$ is bounded. Failure of (10) at $l$ has probability $O_b(2^{-l^{1/4}/2})$ conditional on the starting state at $m$. On such a failure bound $W_{Al}$ deterministically by $C_{A,b}l^{\beta_b}$ since all counts are between zero and $Al$. In the recurrence for the expectation of ${\bf1}_{\mathcal D_l}W_l$, this adds at most $C_{A,b}l^{\beta_b}2^{-l^{1/4}/2}$. Iterating (11) with factor $A^{-\beta_b+\xi}$ absorbs the sum of these errors into a constant times the initial weight. In detail, after division by the geometric factor to the last date, their total is bounded by
$\sum_{j\ge0} C_{A,b} A^{(j+1)(\beta_b-\xi)}(A^j m)^{\beta_b}2^{-(A^j m)^{1/4}/2}=O_{A,b}(1)$.
Stop at the last scale at most $n$ and use persistence of fusion. This proves (13).

We record a version used for independent completions. Let $1\le r\le n$, take $b$ independent uniform offsets $b_i\in[0,2^r)$ and a common high part $P$ uniform modulo $2^{n-r}$. The starts are $2^rP+b_i$. Then
$$
              \Pr(\mathcal D_n)\ll_{b,\xi}(r/n)^{\beta_b-\xi}.    \tag{14}
$$
At $r$ all normalized differences are $O(3^r)$, using the bound on $T^r b_i$ and the cancellation of the common high part. At $m=\lceil C r\rceil$ with $C$ sufficiently large depending on $b,\xi$, (9) bounds the mean square roots by a constant. If $m>n$ the result follows by increasing the constant. The same erroneous-scale sum as for (13), now including the initial scale $m$, applies. The expected initial weight is bounded because each marginal centered count has the ordinary binomial law, and the scaled count differences have bounded moments of all fixed orders. The proof uses no independence among the high parts. It applies, with constants depending on the offsets, to any fixed finite collection $x+d_i$ with uniform $x\bmod2^n$ by starting the iteration at a sufficiently large fixed scale, since the normalized offsets at zero are fixed. In particular it gives the fixed-triple upper estimate quoted in the introduction.

## 4. The upper bound for lists

Take $b=k+1$ for the desired list. A direct use of (14) with this value and an inequality for the conditional masses would lose a factor $k$ in the exponent. Instead we make a longer intermediate list and merge its members over the remaining digits.

Write $R=N/r$. Choose $0<\zeta<1$ small. Put $m=\lceil r R^\zeta\rceil$, and assume $R$ sufficiently large depending on the fixed parameters. Bounded $R$ is trivial for the upper bound. First expose just the low $m-r$ bits of $P$, denoting this information by $\mathcal G$. For each of the $2^r$ possible completions, two finite labels at $m$ agree precisely when their counts and their affine constant terms agree. Hence the partition of completions into classes of equal labels is already determined by $\mathcal G$. Let $z_K$ be the fraction outside the $K$ most numerous classes, taking all if fewer.

For $K+1$ independent uniform completions with this fixed prefix, the chance of distinct finite labels at $m$ is at least $z_K^K$. At each successive draw the classes already seen have mass no greater than the $K$ largest. Integrate and apply (14) with $K+1$ branches and a fixed small loss, say $1/4$. Jensen gives
$$
 \mathbb E z_K\ll_K (r/m)^{(\beta_{K+1}-1/4)/K}.             \tag{15}
$$
The completion used in this calculation is uniform on the whole block. An upper bound for missed successful starts transfers by dividing by the positive successful fraction of PE (2a).

We discard also completions for which
$$
 |u_m-m/2|>D\sqrt{m\log R}
 \quad\text{or}\quad
 e=T^m x-\lfloor 3^{u_m}2^{-m}x_0\rfloor>2^{m^{1/4}}/4,
 \qquad x_0=2^rP.                                         \tag{16}
$$
Both tests are $\mathcal G$-measurable for each completion. Under the full law the discarded mass has expectation $O_{b,\zeta}(R^{-2\beta_b})$ for large enough $D$. For the count use the binomial tail. For $e$, the affine correction and shift give $0\le e\le1+Z_m(x)+2^r3^{u_m}2^{-m}$, where in this expression only $Z_m(x)=T^m x-3^{u_m}2^{-m}x$ is the **single-branch** correction. Its square-root mean is bounded by the geometric sum in LB §2.1. The last term has square-root mean $2^{r/2}\vartheta^m\le1$ for large $R$. Markov's bound is sufficient since $m\ge R^\zeta$.

From each retained class choose one representative that passes (16), if any. Choices use only $\mathcal G$. All resulting pairs satisfy (10), since subtracting the common term $3^{u_m}x_0/2^m$ on each branch leaves errors at most $e+1$, and dividing the higher-count error by a power of three cannot increase it. The weights $W_m$ for every $b$-tuple are $O_{b,D}((1+\log R)^{\beta_b})$. Conditional on $\mathcal G$, use (13) on each of the at most $\binom Kb$ possible $b$-tuples with the fresh digits. Except for probability
$$
 \ll_{K,b,\xi,D}(1+\log R)^{\beta_b}(m/N)^{\beta_b-\xi},      \tag{17}
$$
at most $k$ distinct labels survive among the representatives at $N$.

The predictor knows all of $P$. On the good event it can list the eventual labels of these at most $k$ classes, since no start can reach 1 before $N$. This is an existence assertion about a finite table. The comparison does not require a decision procedure for nonarrival. All completions in the same finite class have the same eventual label. The total missed probability is bounded by (15), the expected loss in (16) and (17). For any small $\epsilon>0$ choose $\zeta,\xi>0$ so small that $(1-\zeta)(\beta_b-\xi)>\beta_b-\epsilon$, then $K$ so large that $\zeta(\beta_{K+1}-1/4)/K>\beta_b$. This proves the upper bound in (1) under both laws.


## 5. Lower bound up to an early time

We describe how to obtain $b$ separated count windows at a time $q$ that is a fixed small fraction of $N$. The transfer to successful first clocks will follow in §6. Let $U\subset\mathcal W$ be a fixed product of bounded open intervals with disjoint ordered closures. Say a state at time $m$ is in $U$ when
$$
              ((C_i(m)-m/2)/\sqrt m)_{i=1}^b\in U .
$$
Suppose we have reached such a state, fixing the low $m$ bits of a common root and the offsets. All subsequent probability estimates can be made conditional on this history.

**Lemma.** Fix a finite collection of bounded target boxes in $\mathcal W$ with disjoint ordered coordinate closures and positive widths. For all sufficiently large $m$ depending only on $b,U$, all sufficiently large $q$ with $m\le q/A_\xi$ and each target box, the probability of reaching it in normalized coordinates at $q$, without a count tie in the intervening time, is
$$
                       \gg_{b,U,\xi,\mathrm{targets}}
                            (m/q)^{\beta_b+\xi}.                \tag{18}
$$
Here $\xi>0$ is arbitrary, and $A_\xi$ is a sufficiently large fixed integer depending also on the indicated parameters. The threshold on $q$ can depend on all parameters.

**Proof.** Choose a sufficiently large integer $A$ so that (7) and then (5) imply
$$
 \Pr(\text{stay strictly ordered and return to }U
       \text{ at }Al\mid\mathcal F_l)\ge A^{-\beta_b-\xi}
$$
uniformly from $U$ at any sufficiently large $l$. The constant $c_{b,U}$ of (7) is independent of $A$, so half of it absorbs $A^{-\xi}$. For the last step, if $q/l\in[A,A^2]$, the probability of entering the desired target at $q$ and keeping order is bounded below by a positive constant by (5) and the compact-interval assertion following (8). These uniform statements follow by subsequences in the compact closures of the starting boxes and rates $q/l$.

To make the starting threshold independent of $\xi$, first use a fixed scale factor two. By the same compact-interval argument there is an $l_0=l_0(b,U)$ and a positive probability uniformly for $l\ge l_0$ of returning to $U$ at $2l$ in strict order. Use a bounded number of such doublings when $m$ lies below the threshold for $A$, with a constant loss depending on $\xi$. Take $q$ large enough to accommodate them. Iterate the factor $A$ until the last time $l\le q/A$ on this geometric sequence. Then $q/l\in[A,A^2)$. Multiplying the conditional lower bounds proves (18), with $A_\xi$ chosen at least $A$. $\square$

Here are three ways to start this construction.

* **Independent completions.** At $m=r$, the counts of independent uniform low residues are independent $\operatorname{Bin}(r,1/2)$. Thus the probability of being in $U$ is bounded below for all $r$ above a threshold depending only on $b,U$. The unrevealed bits of the common high part are still uniform. Formula (18) applies with $m=r$.
* **Whole blocks.** Fix the starting residue modulo $2^r$ in an ordinary block. Each member has the form $2^rP+b_i$, with known $0\le b_i<2^{r+1}$ allowing a carry and the same uniform $P$. In an aligned block there is no carry. The first $r$ parity letters run through all words once, so choose residues giving $b$ counts near $r(1/4+i/(2(b+1)))$, $1\le i\le b$, rounded to integers. At time $r$ they are separated by order $r$. In coordinates centered by $r/2$ and divided by $r$ their limiting vector is strictly ordered. Apply (5) from $r$ up to $m=r^2$, scaled in time by $r^2$, with duration tending to one. With probability bounded below they remain ordered and enter $U$ at $m$, uniformly in the starting residue for all large $r$. Use (18) with $m=r^2$.
* **Three consecutive neighbours.** A fixed finite cylinder puts three starts into the required separated regime. Use the three integer representatives $-37,-38,-39$ in increasing order of their eventual odd frequencies. For clarity the paths to their cycles are
$$
 \begin{split}
 -37&\mapsto-55\mapsto-82\mapsto-41\mapsto-61\mapsto-91
                     \mapsto-136\mapsto-68\mapsto-34\mapsto-17,\\
 -38&\mapsto-19\mapsto-28\mapsto-14\mapsto-7\mapsto-10\mapsto-5,\\
 -39&\mapsto-58\mapsto-29\mapsto-43\mapsto-64\mapsto-32
                   \mapsto-16\mapsto-8\mapsto-4\mapsto-2\mapsto-1 .
 \end{split}
$$
The first cycle closes by $-17\mapsto-25\mapsto-37$, the second by $-5\mapsto-7$, and $-1$ is fixed. The frequencies are $7/11,2/3,1$. For $x,x+1,x+2$ prescribe $x\equiv-39\bmod2^l$ for a large **fixed** $l$. The first $l$ parities of each positive start agree with those of the corresponding representative. Hence the counts at $l$, centered and divided by $l$, have strictly ordered limits as $l$ increases. Just as for the whole block, for a sufficiently large choice of $l$ there is positive probability of entry into $U$ at $m=l^2$. The law of the subsequent fresh digits remains unchanged. The negative cycles are used solely to prescribe these finitely many parity letters.

For aligned blocks of length four the three representatives lie in $[-40,-36)$. They are obtained from $P\equiv-10\bmod2^{l-2}$ and the three low residues $1,2,3$. For two-guess prediction with $r=2$, three independent completions select these residues in the required order with fixed positive probability. For bounded $r\ge2$ the same construction works using the larger aligned block containing $[-40,-36)$, with the corresponding prefix residue and three low residues, taking $l>r$. Only finitely many such $r$ below the general threshold have to be covered. For larger $r$ the preceding first two constructions apply.

## 6. Transferring the separation to actual first visits

We give the details to ensure the relative order in (18) is preserved, even when it is a small power of $N^{-1}$. Write
$$
 \gamma=\log_2 3,\quad\lambda=2-\gamma,\quad \sigma=1-\gamma/2,
 \qquad s=\lfloor\kappa N\rfloor,\quad q=\lfloor\theta\kappa N\rfloor ,
$$
where $0<\theta<\sigma/2$ and $\kappa>0$ is sufficiently small. All lower constructions have starts $x_i=x_0+b_i,\ x_0=2^r P$ with $0\le b_i<2^{r+1}$. For unaligned neighbours take, for example, $r=2$ and include the fixed initial carry. The high part $P$ is uniform on the prefix octave before revealing bits past $r$. In the cylinder construction its further conditions are part of the event revealed by $q$. Assume $r\le\eta N$ for a sufficiently small $\eta$.

By PE (2a) there are $c_0,C_0>0$ such that in every sufficiently large real octave $[Y,2Y)$, at least $c_0Y$ integers reach 1 with odd count in $\log_2Y/\lambda\pm C_0\sqrt{\log_2 Y}$. Take $J$ so large that $J c_0>b$, and fix separated constants $1\le A_1<\cdots<A_J$. At time $l=q,s$ put
$$
 a_i(l)=\lfloor l/2+A_i\sqrt N\rfloor,\quad a_i=a_i(s),\qquad
 Y_i=3^{a_i}2^{N-s},\quad y_i=\lfloor3^{a_i}x_0/2^s\rfloor .
$$
Let $E_i$ be the event that $y_i$ reaches 1 and $a_i+d(y_i)$ belongs to the interval
$$
                I_i=(N-s+2a_i)/\lambda\ \pm\ 2C_0\sqrt N .
$$
Choose the $A_i$ so that these intervals have mutual distance at least $c_b'\sqrt N$ for some fixed $c_b'>0$.

For a uniform integer $y_J\in[Y_J,2Y_J)$, its successive quotients $y_i=\lfloor y_J/3^{a_J-a_i}\rfloor$ are uniform on their respective octaves. Thus each $E_i$ has probability at least $c_0$. If $Z$ is the number of these events occurring, then $\binom Zb\ge Z-(b-1)$. Consequently some fixed indices $i_1<\cdots<i_b$ have intersection probability at least $1/\binom Jb$. Now condition on the low $q-r$ bits of $P$ and the offsets. As in PE (6), each $y_J$ has conditional probability
$$
 (1+O(\Delta))/Y_J,\qquad \Delta=3^{a_J}2^{q-s}\ll 2^{-cN}.
$$
Indeed $x_0=2^qH+B_0,\ 0\le B_0<2^q$, with $H$ uniform on the remaining octave of integers. The preimage of one $y_J$ is an interval of length $1/\Delta$ up to endpoint rounding. The relative estimate is uniform on every subset. Therefore
$$
 \Pr(E_{i_1}\cap\cdots\cap E_{i_b}\mid\mathcal F_q)\ge c_1>0       \tag{19}
$$
with $c_1=1/(2\binom Jb)$. The indices can be fixed before the low words are sampled. This last point permits the lower construction in §5 to aim at their prescribed counts.

Let $A_0\in\mathcal F_q$ be the event of reaching
$$
              |C_j(q)-a_{i_j}(q)|\le\varepsilon_0\sqrt N/3
                    \quad(1\le j\le b)
$$
by §5, including any prescribed earlier restrictions. To apply (18), use a smaller fixed box inside the corresponding normalized windows at $q$. There are only finitely many possible tuples of indices, the centers converge in the normalized coordinates and their limiting gaps are positive. For any fixed small $\varepsilon_0>0$,
$$
 \Pr(A_0)\gg_{b,\xi}
 \begin{cases}
   (r/N)^{\beta_b+\xi} &\text{for independent completions},\\
   (r^2/N)^{\beta_b+\xi} &\text{for the whole block},\\
   N^{-3/2-\xi} &\text{for three consecutive neighbours}.
 \end{cases}                                                   \tag{20}
$$
These estimates apply for $r\le c_{b,\xi}'N$ or $r^2\le c_{b,\xi}'N$, respectively, with a sufficiently small fixed coefficient to accommodate (18). The constants allow for the earlier choices of the fixed windows and $\kappa,\theta$. The initial lower thresholds on $r$ depend just on $b$ and the initial box $U$.

Given $\mathcal F_q$, each count increment through $s$ is marginally $\operatorname{Bin}(s-q,1/2)$. By Chebyshev and a union bound the cost on $A_0$ of missing the corresponding windows of radius $\varepsilon_0\sqrt N$ at $s$ is at most $C_b(\kappa/\varepsilon_0^2)\Pr(A_0)$. At $s$, compare each actual position to the row $\lfloor3^a x_0/2^s\rfloor$ at its actual count $a$, then along the row to the corresponding $a_{i_j}$. The initial displacement is at most
$$
          1+Z_s(x_j)+2^{r+1}3^a2^{-s},
 \qquad Z_s(x_j)=T^s x_j-3^a2^{-s}x_j .
$$
The last term is at most one on the retained windows for $\eta$ small. The event that some $Z_s(x_j)>2^{N^{1/4}}$ costs $O_b(2^{-N^{1/4}/2})$ before any conditioning on $A_0$. Indeed (7) of LB holds uniformly at fixed offsets since $s$ is a sufficiently large multiple of $r$, also allowing a carry. For the cylinder choose the residues from the already specified low $r$ bits before imposing the longer fixed word. Thus this error is negligible relative to every probability in (20).

Given $\mathcal F_s$, on the retained restrictions, failure of at least one finite comparison at $N$ has probability at most
$$
          C_b(1+N^{1/4}+\varepsilon_0\sqrt N)/\sqrt{N-s+1}
$$
by the same row argument as PE §4. Choose $\varepsilon_0$ small enough in terms of $c_1,b$, then $\kappa$ small, then $\eta$ small to make the two relative losses each at most $c_1/4$. Use (19) on $A_0$, and subtract the losses by integrating the comparison bound on the good $\mathcal F_s$-histories **without** conditioning it on the successful row events. We retain probability $\gg_b\Pr(A_0)$. The starts are at least $2^N$, and $y_i\ge2^{N-s}$. None of the branches can reach 1 before global time $N$. Equality at that time thus transfers the successful first clocks in the separated windows.

All starts under consideration are less than $2^{N+2}$. By LB (11), or the project first-arrival identity in [residue.md](residue.md), one has
$$
       N\le t-\gamma d<N+3,\qquad N\le D-(1+\gamma)d<N+3 .
$$
Consequently all three separations are at least $c_b\sqrt N$ with a fixed $c_b>0$ independent of $\xi$. This establishes the lower probability for $b$ distinct successful labels. For $b=k+1$ independent completions, the same list of $k$ guesses, with any independent randomness shared, misses at least one successful outcome on this event. The union bound over the $b$ completions proves the lower bound of (1) on both laws, dividing the successful miss probability by the successful fraction if applicable. For larger $r$ than the range in (20), use monotonicity of the optimal list error with the number of hidden bits, reducing to a small fixed fraction of $N$. For $k=1$ use PE, and for $k=2,\ r=2$ use the cylinder of §5. This proves Theorem 1.

For the whole block, if $r^2$ exceeds the range in (20), use a subblock of length $2^{\lfloor c\sqrt N\rfloor}$ with sufficiently small fixed $c>0$. In an ordinary block use its first such subblock. In an aligned block use a uniformly selected aligned subblock, whose unconditional position has the required uniform law. This proves the lower bound of (2), with $b=2$ also covered directly by CM (1). For three consecutive neighbours (20), (14) in its fixed-offset version and persistence of label equality prove (4) and all the stated variants.


## 7. Whole blocks and all fixed moments

For a whole block of width $2^r$ let $K_m$ be the number of finite labels at $m$ and $H_m$ the range of their counts. We continue to use either a uniform starting point in the octave or the aligned law. Denote the left endpoint by $x$. Put
$$
 E_m=\max_{0\le i<2^r}\left(
 T^m(x+i)-\left\lfloor3^{u_m(x+i)}2^{-m}x\right\rfloor\right).
$$
The three quantities are known from the low $m$ bits when $m\ge r$, including all carries. Throughout this section $m\le N$.

### 7.1. Bounds at a time of order at least $r^2$

We first claim that for $m\ge C r^2,\ r\ge1$,
$$
 \mathbb E K_m\ll1,\qquad
 \Pr(H_m>y\sqrt m)\ll e^{-c y^2}\quad (y\ge1),\qquad
 \mathbb E\sqrt{E_m}\ll1.                                     \tag{21}
$$
The first is CM (4), which more generally gives $\mathbb E K_s\le1+C r/\sqrt s$ for $s\ge400r$. It applies with $b=0$ or $b=r$ fixed bits and scale $2r$ in the notation there.

For the range, make cuts $m_i=\lfloor m/2^i\rfloor$ down to a last value in $[400r,800r]$, possible by increasing $C$. At the earliest cut the range is bounded deterministically by $800r$. On an interval from $m_{i+1}$ to $m_i$, condition on the earlier cut and choose one representative of each finite class. All other members of that class make the same increments. Each representative's centered count increment has the binomial tail for at most $2^{-i}m$ steps. Consequently the probability that the range increases by more than $y\sqrt m\,2^{-i/4}$ is at most
$$
 C\mathbb E K_{m_{i+1}}\, e^{-c y^2 2^{i/2}}
       \ll (1+2^{i/2})e^{-c y^2 2^{i/2}}.
$$
Sum over $i$. The thresholds sum to $O(y\sqrt m)$. Changing constants gives (21).

For the third bound fix a small absolute $a_0>0$, and condition at $l=\lfloor a_0m\rfloor$, which is at least $400r$ for large enough $C$. Again use one representative per class at $l$. Every member of a class gives the same displaced value in the maximum defining $E_m$. For any representative the individual displacement is between zero and
$$
 1+\left(T^m(x+i)-3^{u_m(x+i)}2^{-m}(x+i)\right)
         +2^r 3^{u_m(x+i)}2^{-m}.
$$
Conditionally at $l$, its square-root mean is at most
$$
 C+C\,2^{r/2}(3/2)^{l/2}\vartheta^{m-l}.
$$
Indeed the first $l$ steps contribute at most $(3/2)^l$ to either the multiplier or the correction, and the later marginal parities are independent fair bits. Sum the resulting geometric series as in LB §2.1. Choose $a_0$ small, then $C$ in $m\ge Cr^2$ large, so this bound is $O(1)$. Sum over the representatives, using $\mathbb E K_l=O(1)$. This proves (21).

For every fixed $p>0$ there is $C_p$ such that
$$
                   \mathbb E K_m^p\ll_p1
                  \qquad(C_pr^2\le m\le N).                 \tag{22}
$$
For $l=\lfloor m/2\rfloor$ define $G_l$ by $m-l\ge200\lceil\log_2(1+E_l)\rceil$. On $G_l$ we have
$$
 \mathbb E[K_m-1\mid\mathcal F_l]
       \ll\frac{(1+H_l)\log(2+E_l)}{\sqrt m}.                \tag{23}
$$
To prove this, include every count from the minimum to the maximum at time $l$. At count $a$ include the row points from $\lfloor3^a2^{-l}x\rfloor$ through its translate by $E_l$. These contain all actual branch states. With the unused high digits each base point is uniform modulo $2^{m-l}$. For a fixed count, the expected excess of different labels beyond its base label is $O(\log(2+E_l)/\sqrt m)$ when $m-l\ge200\lceil\log_2(1+E_l)\rceil$, by CM (4). Between successive counts the expected cost of a change of base label is $O(m^{-1/2})$ by LB §2.1. For $E_l=0$ each count uses a single point. These comparisons prove (23) on $G_l$. On $G_l^c$ we use only $K_m-1\le 2^r$.

By (21) the complement of $G_l$ has probability $O(e^{-c m})$. For each fixed $p$, on increasing $C_p$ in (22) the contribution $2^{rp}\Pr(G_l^c)$ is bounded. On $G_l$ the right side of (23) has bounded moments of every fixed order by (21) and Hölder. Set $B_m=K_m-1$. It is nonincreasing in $m$, so for $p>1$
$$
 \mathbb E[{\bf1}_{G_l}B_m^p]\le
   \mathbb E[B_l^{p-1}{\bf1}_{G_l}\mathbb E(B_m\mid\mathcal F_l)]
   \ll_p (\mathbb E B_l^{p-1/2})^{(p-1)/(p-1/2)} .
$$
Start with (21) for $p\le1$ and iterate in increments of $1/2$. This proves (22).

### 7.2. Counting all distinct tuples

Take $m=\lceil C_{b,p,\xi}r^2\rceil$ large enough for (21)–(22) at all fixed orders used below and for (11). If $m>N$, the probability bound in (2) follows by enlarging the constant, and this case is absent eventually in (3). At $m$ select one representative of each finite class, based only on the bits exposed so far. Keep the selection fixed. At each later time $l$ put
$$
 Z_l^* = K_m^p
 \sum_{\substack{\text{unordered sets of }b\\
                  \text{selected representatives}}}
        {\bf1}_{\mathcal D_l}\,W_l(C(l)),
$$
using the corresponding count vector and distinctness event for each tuple. Empty sums are zero. For $p=0$ the weight $K_m^p$ is one. The moments (21)–(22) give
$$
 \mathbb E Z_m^*\le
   \mathbb E[K_m^{p+b}(1+H_m/\sqrt m)^{2\beta_b}]\ll_{b,p}1.
$$
At any scale $l\ge m$, the bound $E_l\le2^{l^{1/4}}/4$ implies (10) simultaneously for all tuples, as in (16). Its failure probability is $O(2^{-l^{1/4}/2})$ by (21). Apply (11) on this good event. On the other event use the deterministic bound $Z_{Al}^*\le C_{A,b} l^{\beta_b} K_m^{p+b}$ and Cauchy–Schwarz with (22) at order $2(p+b)$. Thus at successive geometric scales,
$$
 \mathbb E Z_{Al}^*\le A^{-\beta_b+\xi}\mathbb E Z_l^*
                      +C_{A,b,p}l^{\beta_b}2^{-l^{1/4}/4}.
$$
The same sum as in §3.2 gives
$$
        \mathbb E[K_m^p {\bf1}_{K_N\ge b}]
               \ll_{b,p,\xi}(r^2/N)^{\beta_b-\xi} .
$$
Indeed if at least $b$ classes survive at $N$, some selected tuple was still distinct at the last geometric scale before $N$. All starts in the block are at least $2^N$. Different first labels, including the possible nonarrival symbol, require different finite labels at $N$. For $p=0$ this proves the upper bound of (2). For $p>0$ the left side dominates $\mathbb E(\nu-b+1)_+^p$. The matching lower exponent follows from (2). This completes Theorem 2. $\square$

## 8. Scope

The assertions identify exponents as the displayed ratios tend to zero. The notation $x^{\beta+o(1)}$ in this regime describes the limit of the logarithm of the probability divided by $\log x$. The proof does not bound the factor left after removing the exact power. It does not decide whether the first-merger moment of order $3/2$ is finite for three neighbours. The multiple-window event concerns actual first visits to 1, with no hypothesis of universal convergence. No claim is made about the trajectory of a specified start.

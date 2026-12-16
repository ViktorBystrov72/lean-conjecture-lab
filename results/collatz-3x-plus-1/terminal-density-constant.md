# The density constant at the exact Hausdorff gauge for Collatz corrections

16 December 2026 · Research manuscript

Let $T(2x)=x,\ T(2x+1)=3x+2$, and write $u_k$ for the number of odd inputs before shortcut time $k$. Use
$$
 \gamma=\log_2 3,\qquad \sigma=1-\gamma/2,\qquad
 n(t)=\log_2(1/t),\qquad \psi(t)=t\sqrt{n(t)\ln\ln n(t)}
$$
for sufficiently small $t>0$. Hausdorff measure uses the gauge of the **diameter**, with no extra factor.

Use the measures of [Real correction measures](terminal-density.md), TD. For a finite set $E$ of positive integers and $a\in E$ write $\nu=\nu_{E,a}$ for its first-entry measure in $y=a-B$. On a first visit through $a$ with date $k$ and count $d$ the corresponding real coordinate is $Y(x)=x3^d2^{-k}$. The full visit measure $M_a$ has mass $h(a)$. The probability $F_a$ is its reflection to $B=a-y$ followed by division by $h(a)$. Only nonzero measures are considered.

**Theorem.** For $\mu=\nu_{E,a}$ or $M_a$ put $c_\mu=1/\sqrt\sigma$, and for $\mu=F_a$ put $c_\mu=1/(h(a)\sqrt\sigma)$. At $\mu$-almost every $y$,
$$
 \boxed{\displaystyle
  \limsup_{\substack{I\ni y\\ |I|\downarrow0}}\frac{\mu(I)}{\psi(|I|)}
   =\limsup_{t\downarrow0}\frac{\mu([y-t,y+t])}{\psi(2t)}
   =\limsup_{n\to\infty}\frac{\mu(I_n(y))}{\psi(2^{-n})}
   =c_\mu ,}                                                     \tag{1}
$$
where the first limsup is over all intervals and $I_n(y)$ is the dyadic cell of length $2^{-n}$ containing $y$. In the centered convention with denominator $\psi(t)$ the answer is $2c_\mu$. There is a Borel carrier $D$ of full measure such that
$$
                \boxed{\mu=c_\mu\,\mathcal H^\psi|_D.}            \tag{2}
$$
In particular such a carrier for $F_a$ has Hausdorff measure $\sqrt\sigma\,h(a)$. The assertion alone leaves open the Hausdorff measure of the rest of a closed support. [Closed inverse sets](terminal-carrier.md) uses (2) to prove the corresponding identity on the entire closed support.

**Method.** The lower estimate uses the meeting of two extreme counts almost all the way to the clock scale. For the upper estimate, a large atom must contain two well-separated input counts. The probability that their final clocks coincide is bounded by a Gaussian tail with the same exponent as in the lower estimate. We first do this for paths whose time after the first passage to a growing threshold is small. A fixed restriction on the inverse word supplies these bounds eventually at every scale and such restrictions exhaust the measure. This avoids any assumption on the time to reach $a$ from an arbitrary small input.

We use [Exact gauge](terminal-gauge-exact.md), TGE §§1–3, [Short prefixes](short-prefix.md), SH §§2, 7, and the quantitative bounds of [Joint integer flow](integer-flow.md), IF (1)–(4), [Pair activity](shift-collisions.md), CL (16), [Joint projection](joint-projection.md), JP (2), (3), and [Entrance densities](density-rate.md), DR §4.1. The scalar first-entry laws used here are [All dates](all-dates.md), AD (2), (20), and the inverse word law is [Integer clocks](integer-clocks.md), IC §7. These are recent paper proofs in the project without external review or formal verification. We use no hypothesis of universal arrival at one. The upper estimate with its constant does not use the absolute continuity conclusion for the larger gauge in [Terminal gauge](terminal-gauge.md).

## 1. Prefix comparisons and the auxiliary threshold

In this paper the large integer $n$ denotes a resolution. Put
$$
              B=n^{3/4},\qquad V=2^{n^{1/4}},\qquad
              \tau_V(x)=\min\{i\ge0:T^i x\le V\}.
$$
Use $\infty$ for nonentry. The letter $B$ in the proof now denotes the cut parameter, separate from the correction coordinate in the introduction. First take a uniform integer $x$ in $[2^N,2^{N+1})$, let $N\to\infty$ at each fixed $n$, then let $n\to\infty$. Write $r=N-n$, $\theta=\sqrt{n/N}$ and $P=\lfloor x/2^r\rfloor$. Define the normalized time
$$
                 G(k)=\frac{2\sigma^{3/2}}{\gamma\sqrt N}
                                      (k-N/\sigma).
$$

### 1.1. Windows

We will use disjoint windows for $G(\tau_V)$, each centered at $g_j\in[-1,1]$. Give a window an input half-width $L$ in units of $\theta$, with $1\le L\le(\ln n)^5$. The output half-width will be specified separately. Use the cut and count set
$$
 \begin{split}
 S &=\left\lfloor
  \frac{r+\gamma\sqrt N\,g_j/(2\sqrt\sigma)-B}{\sigma}\right\rfloor,\qquad
 \alpha_j=S/2+\sqrt N\,g_j/(2\sqrt\sigma),\\
 \mathcal I_j&=\{u\in\mathbb Z: |2\sqrt\sigma(u-\alpha_j)|\le L\sqrt n\},\\
 L_u&=2^{r-S}3^u,\qquad H_u=n+\log_2 L_u=N-S+\gamma u .
 \end{split}                                                     \tag{3}
$$
For $\pi_j(u)=2^{-S}\binom S u$ and $m_j=\sum_{u\in\mathcal I_j}\pi_j(u)$, the binomial estimates give, with $\varphi$ the standard normal density,
$$
 \begin{split}
 \pi_j(u)&=\frac{2\sqrt\sigma}{\sqrt N}
                           (\varphi(g_j)+o_N(1)),\\
 m_j/\theta&=2L\varphi(g_j)+O(n^{-1/2})+o_N(1),\qquad
             H_u=n+B+O(1+L\sqrt n).
 \end{split}                                                     \tag{4}
$$
Throughout, $o_N(1)$ tends to zero at fixed $n$ uniformly in the windows and counts. Implicit constants in power bounds in $n$ can depend on fixed tolerances and on $E,a$.

For fixed $P$ give each $u\in\mathcal I_j$ mass $\pi_j(u)$, with starting position $X_u$ uniform on the integers in $[P L_u,(P+1)L_u)$ at date $S$ and count $u$. Continue from that position and report the first threshold triple consisting of the position, total time and total odd count at first passage to $[1,V]$. Report it only for $\tau_V$ in the chosen output window, adding the elapsed time in the experiment. Denote the resulting modeled and true masses on triples by $\widetilde w_{j,D}$ and $w_{j,D}$ respectively. The true masses use the entire conditional sample at $P$. By the proof of TGE (7),
$$
             \sum_D(\widetilde w_{j,D}-w_{j,D})_+
                          \ll_A\theta n^{-A}\qquad(A>0).         \tag{5}
$$
The proof is unchanged for the present range of $L$, since $L\sqrt n=o(B)$ in SH (12)–(16). The output window is just a test of the triple.

After averaging over $P$, $X_u$ is uniform in the real octave at height $H_u$ up to total variation error $O(1/L_u)$ by the consecutive intervals. For several counts draw the positions independently given $P$ unless they are explicitly chosen as references. For the smallest count $u$ use $X=X_u$. For a larger or equal count $v$ replace $X_v$ by $3^{v-u}X$ to observe labels beginning at $\lfloor n/4\rfloor$ further steps. The chance of a different label (count and position) at that time is $O(n^{-1/8})$ by SH §3.1 or TGE (9). Indeed the extra integer offset is bounded by $L_v$, each offset has conditional probability at most $2/L_v$, and JP (3) for each fixed offset over the unrestricted $X$ costs $O(\sqrt{B/n})$. The first $\lfloor n/4\rfloor$ positions are above $V$ by halving.

### 1.2. Two time estimates

For a uniform position on a real octave at height $H\asymp n$, TGE (3) gives
$$
             \Pr(|\tau_V-H/\sigma|>C w\sqrt n)\ll e^{-c w^2}
                 \qquad(1\le w\le n^{1/16}).                    \tag{6}
$$
Here and below $H$ may be nonintegral. We will also use the following version at a smaller height $h\asymp n^{3/4}$. On any real octave at that height, including a prescribed odd progression of modulus $\exp(O(n^{3/5}))$, for every fixed $A>0$,
$$
             \Pr(|\tau_V-h/\sigma|>C\sqrt h\ln n)\ll_A n^{-A}.  \tag{7}
$$
For the unrestricted octave repeat TGE §1.1 down to log size $n^{1/4}$. The passage levels are $h(1.001)^{-i}$ and the imbalance allowances are $\sqrt h\ln n$ times $(1.001)^{-i/3}$. Their summed failure after transfer to records is $O(\exp(-c(\ln n)^2)+\exp(-c n^{1/4}))$. The center shift from $\log_2 V=n^{1/4}$ is absorbed by the allowance. For the progression take $\lfloor h/8\rfloor$ initial steps, before which no passage is possible by halving. Thus the event is a test of the final position at this cut. IC (34a) removes the modulus with error smaller than any prescribed power of $n^{-1}$, since its logarithm is $o(h)$ and the octave is long enough. A translation of the octave by $O(2^{C n^{3/5}})$ costs exponentially little here.

### 1.3. A fixed-resolution law

Use any fixed collection of first entrants $b\le V$ into $[1,V]$ at this resolution such that the subsequent path from $b$ enters $E$ through $a$, with elapsed time $k_b$ and odd count $d_b$. A time zero entry is allowed. For a collection $\mathcal B$ of these entrants set
$$
    w_b=3^{d_b}2^{-k_b},\qquad
    \nu^{\mathcal B}=\sum_{b\in\mathcal B}\mathcal S_{w_b}
                                   \nu_{[1,V],b},\qquad
    \mathcal S_w\rho=w(y\mapsto wy)_*\rho .
$$
The notation $[1,V]$ as an entry set means its positive integers. For all the eligible entrants together this gives $\nu$ by counting first passages and then using AD (20) with interval tests. Indeed the final coordinate is $w_b$ times the coordinate at $b$, and for each bounded measurable $f$ the change of measure obeys
$$
             \int f(y)\frac{(\mathcal S_w\rho)(dy)}{y}
                         =\int f(wy)\frac{\rho(dy)}{y}.
$$
No entry into $E$ is possible before the passage since $E\subseteq[1,V]$.

Write $\rho=\nu^{\mathcal B}$ and let $w^\rho_{k,d}(P)$ be the fraction of all completions in this collection having entry clocks $k,d$ at $a$. The following is the unnormalized version of SH (28). With the law restricted to the indicated collection on the left, we have weak convergence of finite measures
$$
 \left(Y(x),G(k),w^\rho_{k,d}(P)/\theta\right)
       \ \Longrightarrow\
 \left(Y,Z,2\sqrt\sigma\,\varphi(Z)
                    \frac{D_n(\rho;Y,U)}{\sqrt n}\right),        \tag{8}
$$
where the right side uses the product of the finite measure $\rho(dy)/(\sigma\ln2\,y)$, the standard normal law of $Z$ and uniform $U$ on $[1,2)$. Here
$$
 \begin{split}
 J_n(y,U)&=(y/U)2^{-n}
                [\lfloor2^n U\rfloor,\lfloor2^n U\rfloor+1),\\
 D_n(\rho;y,U)&=\rho(J_n(y,U))/|J_n(y,U)|.
 \end{split}                                                     \tag{9}
$$
For clarity, at fixed $n$ the set of $b$ is finite. For each $b$ the shifts of the pair to the final clocks are the fixed $k_b,d_b$. In SH (31) this changes the Gaussian variable by $O_b(N^{-1/2})$ and replaces its interval density at $s=k-\gamma d-N$ by that of $\mathcal S_{w_b}\nu_{[1,V],b}$ at $s$, by TD (4). In fact the earlier argument is $s+\log_2 w_b$. Sum these estimates over $b$ before the averaging of SH §7.1. This gives exactly (8), including for the mark $Y(x)$ after multiplication by $w_b$. No rate in $N$ uniform in $n$ is needed.

## 2. The lower constant for intervals containing the point

Put $\lambda(dy)=\nu(dy)/(\sigma\ln2\,y)$, a finite nonzero measure of mass at most one. Write $c_*=1/\sqrt\sigma$. Take $0<\epsilon<1/20$ fixed. We prove, for some $\eta,\delta>0$ depending on $\epsilon$, every $1\le z\le\sqrt{\ln n}$, and every $0\le g\le1$ on $[0,a]$ with Lipschitz constant at most $2^{\eta n}$,
$$
 \begin{split}
 \int g(y)\Pr_U\{D_n(\nu;y,U)
              \ge (1-\epsilon)c_* z\sqrt n\}\,\lambda(dy)
  \ \ge\ &c_{\epsilon,K} e^{-(1+\epsilon)z^2}\int g\,d\lambda\\
      &-C_{\epsilon,K}\big(n^{-\delta}+e^{-c K^2 z^2}\big).
 \end{split}                                                     \tag{10}
$$
This holds for each sufficiently large fixed $K$, with $c>0$ independent of $K$.

### 2.1. Comparison almost to the end of the clock

Use (3) with $L=z$ and output half-width $Kz\theta$. Take contiguous disjoint windows inside $[-d_0,d_0]$ where $d_0>0$ is fixed so small that $\varphi(g_j)\ge(1-\epsilon/10)\varphi(0)$. They have total count comparable to $d_0/(Kz\theta)$. Write $a_-,a_+$ for the extreme counts, $X=X_{a_-}$ as before, $H=H_{a_-}$. Use the reference positions $3^{u-a_-}X$ with starting counts $u-a_-$ after subtracting the common count. The largest initial exponent is $O(\sqrt n\ln n)$. Choose $0<\alpha<1/8$ so small that $(1-\alpha)^{-1}<1+\epsilon/3$ and set
$$
       t=\lfloor(1-\alpha)H/\sigma\rfloor,\qquad
       h_t=H-\sigma t,\qquad f=\lfloor h_t/4\rfloor .
$$

We use IF (1) for two or three reference positions at this earlier date. We recall why the change of date is allowed. In IF §2 set the initial date to zero, the size parameter to $H$ and use the present $t$, so $h_t\asymp_\alpha n$ in place of a quantity of order $n^{3/4}$. The maximal sign and affine-correction bounds IF (2) use only $t=O(n)$. For the cuts at $s<t$ one still has $h_s=h_t+\sigma(t-s)$ and the inequalities IF (3), with comparison lengths $\gg_\alpha n$. Each application of JP (1) on a good state has logarithmic offset sizes and relative counts $O(n^{3/5})$, and a sufficiently small cut fraction fits the odd modulus. There are $O_\alpha(\ln n)$ comparisons. Thus the joint law of the relative state at $t$ and all full labels from $t+f$ onwards differs by $O_\alpha(n^{-\delta_0})$ for some $\delta_0>0$ from the experiment of fair bits until $t$ followed by a fresh uniform integer at the minimum count there. No individual absolute position at $t$ is kept. For the left input $X$, with probability $1-O_A(n^{-A})$ for each $A$, all values through $t+f$ exceed $2^{h_t/2}$ by the proof of IF (4). In that proof the scalar projection at any date $l\le t+f$ has remaining log size $H-\sigma l\gg_\alpha n$ and the binomial deviation $O(n^{3/5})$ suffices. All these comparisons allow real octave heights by counting integer points in their real intervals.

For the fair-bit experiment the chance that two of the reference counts at initial distance $j$ have a tie by $t$ is
$$
                 \operatorname{erfc}(j/\sqrt t)+O(n^{-1/16})
$$
by CL (16) with $\delta=1/16$ and $0<\lambda_{\rm CL}<1/4$. The case $j=0$ here starts with identical positions. The chance of a tie by $t$ without full equality of labels at $t$ is $O(n^{-1/16})$, uniformly. Indeed ties first occurring in the last $\lceil t^{3/4}\rceil$ steps cost this much by taking the difference of the two CL estimates and using boundedness of $x e^{-x^2}$ for $x\ge0$. At an earlier first tie the position difference is at most $2^{n^{1/4}}$ up to an exponentially small exception by the correction bound JP (2) and a union bound as in TGE §2. The common linear part cancels there. Conditional on the history through this tie, JP (3) bounds the chance of disagreement at $t$ by $O(n^{-1/4})$ using the fresh remaining bits.

Let $\mathcal C$ now be **full equality** of the extreme reference labels at $t$, an observation of the relative state. The estimate just proved gives, under fair bits,
$$
       \Pr_{\rm bits}(\mathcal C)
                  \ge c_\epsilon e^{-(1+\epsilon)z^2}-C n^{-1/16}.
                                                                    \tag{11}
$$
Indeed $(a_+-a_-)^2/t\le(1+\epsilon/2)z^2$ for large $n$, by (3), (4) and the choice of $\alpha$. The bound $\operatorname{erfc}(x)\gg e^{-x^2}/(1+x)$ follows by integrating on $[x,x+(1+x)^{-1}]$. Absorb the denominator into the extra exponential allowance. For a third reference at any fixed count in the window, the probability of $\mathcal C$ and failure to have the same full label at $t$ is $O(n^{-1/16})$. Indeed by a tie of the extremes the middle count must meet at least one extreme, and the preceding pair estimates apply before restricting to $\mathcal C$.

Given $P,X$, let $r_X$ be the probability for a modeled draw with count conditioned on $\mathcal I_j$ to have the same total count and position as the left reference at $t$, and to have stayed above $V$ through $t$. This refers to times since the cut $S$. The comparison by IF for the three references, the offset replacement of §1.1 and (6) for each sampled $X_u$ show that in the integer experiment
$$
               \mathbb E[{\bf1}_{\mathcal C}(1-r_X)]
                         \ll_\epsilon n^{-\delta_1}             \tag{12}
$$
for some $\delta_1>0$. In (6), $H_u/\sigma-t\gg_\alpha n$ for every such $u$, so we may use $w=\ln n$. The event of an early passage is charged in the marginal distribution, irrespective of the other branches. In particular on $\mathcal C$ we may require $r_X\ge1-\epsilon/10$ at this cost up to a constant.

### 2.2. Testing a coarse terminal weight

As in TGE §3 put $G_0(X)={\bf1}_{\mathcal A(X)}g(Y(X))$, where $\mathcal A$ denotes first entry through $a$. Take $\eta>0$ sufficiently small in terms of $\alpha$, for instance $\eta=\alpha/10$. Then
$$
         \mathbb E[{\bf1}_{\mathcal C}G_0(X)]
             =\Pr_{\rm bits}(\mathcal C)\int g\,d\lambda
                                          +O_\epsilon(n^{-\delta_2})
                                                                    \tag{13}
$$
for some $\delta_2>0$.

To prove this, on the integer side read the entrance and compute the terminal coordinate from the absolute position at $t+f$. Outside the small exception from IF (4) above, the entrance is later and the change in the coordinate is $O_a(n2^{-h_t/2})$ by multiplying the odd-step factors $1+1/(3x)$. Even after applying $g$ the error is exponentially small. Apply IF to the relative event and this delayed test. Conditional on any good relative state in IF (2), the fresh left position at $t$ is uniform on an odd progression in a translated octave. The octave has log size $h_t+O(n^{3/5})$, the modulus has logarithm $O(n^{3/5})$, and the translation is at most $2^{O(n^{3/5})}$. Removing the translation costs exponentially little. Its next $f$ steps remain above $2^{h_t/2}$ by halving, so the same delayed test may now be read directly from that position, at exponentially small cost. The marked progression estimate DR §4.1 for the test $v\mapsto g(av)$, with $A=C_{E,a}2^{\eta n}$ and $\beta=1/32$, applies since the remaining log gap above $A$ is $\gg_\alpha n$. It gives mean $\int g\,d\lambda+O_\epsilon(n^{-1/32})$ uniformly on these states. This proves (13), using the unconditional total variation error from prefix sampling at the beginning.

Require also that $S+\tau_V(X)$ lie in the output window. Equation (6) bounds the cost by $O(e^{-c K^2 z^2})$, as $G(S+H/\sigma)$ differs from $g_j$ by at most $z\theta$. Throughout this window $\tau_V(X)>t$, since $H/\sigma-t\gg_\alpha n$ and the displacement from $H/\sigma$ is $O_K(\sqrt n\ln n)$. All the preceding restrictions together leave the right side of (11) multiplied by $\int g\,d\lambda$, up to $O_{\epsilon,K}(n^{-\delta}+e^{-c K^2 z^2})$ for some $\delta>0$.

On this event, for $X$ entering through $a$ the modeled first threshold triple of $X$ with the elapsed counts and time restored has mass at least $(1-\epsilon/10)m_j$. By (5) its true mass is at least $(1-\epsilon/5)m_j$ for large $n$. All its true completions have the same pair $k,d$ at $a$ and their terminal coordinates differ from $Y(X)$ by at most $a2^{-n}$, since $x$ and $X2^S3^{-a_-}$ belong to the same prefix interval. By (4) this pair mass is at least
$$
                    2(1-\epsilon)\varphi(0) z\theta .
$$
As in TGE (12) we may charge $(1-\epsilon/5)m_j$ times the weight at $X$, with the exponentially small Lipschitz error, in the true weighted mass of such pairs in this threshold window. This lower bound holds for each auxiliary $X$ at $P$, so we may average in $X$ and then $P$. Summing windows uses disjoint threshold events and $\sum_jm_j\asymp_\epsilon 1/K$. Finally use (8) for $\rho=\nu$ and the closed mass condition. The limiting mass is $2\sqrt\sigma\,\varphi(Z) D_n(\nu;Y,U)/\sqrt n$ after division by $\theta$. Since $\varphi(Z)\le\varphi(0)$, upper semicontinuity for the weighted closed event yields (10).

### 2.3. Repeated large intervals

Choose $0<\beta<1/\sqrt{1+\epsilon}$ and put $n_i=Q^i$, $z_i=\beta\sqrt{\ln i}$ with integer $Q>4/\eta$. Take $K$ so large that $c K^2\beta^2>2$ in (10). Every interval (9) has length $b2^{-n}$ for $b\in[b_1,b_2]=[c_0 a/2,a]$ by AD §8. Choose a Lipschitz function $0\le\chi\le1$ equal to one on $[0,1]$ and supported on $[-\epsilon,1+\epsilon]$. Set
$$
       U_n(y)=\sup_{\substack{0\le v\le1\\ b_1\le b\le b_2}}
            \frac{1}{b2^{-n}\sqrt n}
            \int \chi\big((x-y)/(b2^{-n})+v\big)\,\nu(dx).
$$
This function has Lipschitz constant $O_\epsilon(2^{2n})$ and dominates $D_n(\nu;y,U)/\sqrt n$ for every $U$. Let $F_i(y)$ rise linearly from zero to one as $U_{n_i}(y)$ goes from $(1-2\epsilon)c_*z_i$ to $(1-\epsilon)c_*z_i$, clipped to $[0,1]$.

Starting at any large $i_0$, use $g_i=\prod_{i_0\le j<i}(1-F_j)$ in (10). Its Lipschitz constant is at most $C_\epsilon\sum_{j<i}2^{2n_j}\le 2^{\eta n_i}$. The left side of (10) is bounded above by $\int g_i F_i\,d\lambda$. For $a_i=\int g_i\,d\lambda$ this gives
$$
        a_{i+1}\le (1-c_{\epsilon,K}i^{-(1+\epsilon)\beta^2})a_i
                     +O_{\epsilon,K}(n_i^{-\delta}+i^{-c K^2\beta^2}).
$$
The errors are summable and the coefficients removed from one have divergent sum. Thus $a_i\to0$ by monotonicity. For $\lambda$-almost every $y$ there are infinitely many $i$ with $F_i(y)>0$, by using all $i_0$. Each such value supplies an interval containing $y$ of length $(1+2\epsilon)b2^{-n_i}$ with mass at least $(1-2\epsilon)c_* z_i b2^{-n_i}\sqrt{n_i}$. Here $\ln\ln n_i=\ln i+O(1)$. The uncentered limsup is therefore at least $c_* \beta(1-2\epsilon)/(1+2\epsilon)$. Taking a countable sequence of $\epsilon\downarrow0$ with $\beta\uparrow1$ gives the required lower bound for $\nu$, since $\lambda$ and $\nu$ are equivalent.

## 3. A sharp upper tail with a restriction on the last part of the path

For this section let
$$
     \mathcal B_n=\{b\le V:\mathcal A(b),\ k_b\le n^{1/3}\},
              \qquad \rho_n=\nu^{\mathcal B_n}.
$$
For each fixed $0<\epsilon<1/20$ and $1\le z\le\sqrt{\ln n}$ we claim
$$
 \boxed{\displaystyle
    \int\Pr_U\{D_n(\rho_n;y,U)>(1+\epsilon)c_*z\sqrt n\}
                        \,\rho_n(dy)
          \ll_\epsilon e^{-z^2}+(\ln n)^{-4}.}                 \tag{14}
$$
The threshold on the duration will be removed by a measure argument in §4.

### 3.1. Recovering all window masses at the threshold

Take $L=(\ln n)^5$ and output half-width $L\theta$ as well. Use a consecutive set of disjoint half-open windows of width $2L\theta$ inside $[-1,1]$, leaving at most $2L\theta$ at each end. For the **entire** distributions on first threshold triples in §1.1,
$$
          \limsup_{N\to\infty}
          \mathbb E_P\sum_{j,D}|w_{j,D}-\widetilde w_{j,D}|
                                         \ll(\ln n)^{-4}.        \tag{15}
$$
In fact (5) gives $O_A(n^{-A})$ for the averaged sum of modeled positive excesses. The total true mass has limsup at most $\int_{-1}^1\varphi(s)\,ds$ by AD §4.4 for the fixed entry set $[1,V]$, summed over the finitely many entrants. Nonentry contributes nothing. On the model side, for every count with
$$
                  |2\sqrt\sigma(u-\alpha_j)|\le (L-\ln n)\sqrt n
$$
the probability, after averaging over $P$, of missing its output window is $O_A(n^{-A})$. Indeed $G(S+H_u/\sigma)=g_j+2\sqrt\sigma(u-\alpha_j)/\sqrt N$, so (6) applies with $w$ a small fixed multiple of $\ln n$. The remaining counts cost $O((\ln n)/L)$ after summing (4) over the windows, with an additional $o_N(1)$. By (4) and the Riemann sum on the window centers, $\sum_jm_j$ differs from $\int_{-1}^1\varphi(s)\,ds$ by $O(1/(L\sqrt n))+o_N(1)$. Subtracting the two total masses and adding twice the positive excess proves (15).

Use only final pair labels $\ell=(k,d)$ on the collection $\mathcal B_n$ with $|G(k)|<1/2$. Drop the dates $k$ within $n^{1/3}+1$ **steps** of any window boundary. The total true mass thereby dropped is
$$
                     O\big((n^{1/3}+1)/(L\sqrt n)\big)+o_N(1).
                                                                    \tag{16}
$$
Indeed the event at such a date is contained in first entry through the fixed $a$ in $E$, with mass $O_{E,a}(1/\sqrt N)$ by AD at one date, by subtraction at the octave endpoints. The number of boundaries is $O(1/(L\theta))$. This estimate does not require a uniform date law with targets up to $V$.

For each remaining label, every admissible first passage to $V$ occurs in the same window as its final date, since $0\le k-\tau_V\le n^{1/3}$. Thus applying the deterministic continuation from a threshold triple and the indicated restrictions sends the true masses to precisely $p_\ell=w^{\rho_n}_{k,d}(P)$ on these labels. Denote the corresponding modeled masses by $\widetilde p_\ell$. Each has a single window $j$. The expected sum of the absolute differences has the same bound as (15) by contraction. This step uses the time restriction only after recovering the whole distribution at the threshold.

### 3.2. A collision bound at fixed counts

Fix $u\le v$ in $\mathcal I_j$. In two modeled draws given $P$ with these counts, averaged over $P$, the probability of a common remaining label as specified above is at most
$$
          \exp\big(-(1-o_n(1))\,\sigma (v-u)^2/n\big)
                                   +O(n^{-\delta_3})             \tag{17}
$$
with some $\delta_3>0$, uniformly for $N$ sufficiently large at each $n$.

Replace the positions by $X,3^{v-u}X$ as in §1.1, at cost $O(n^{-1/8})$. Here $H=H_u$, the initial counts after common subtraction are $0,v-u$, and we use the original IF date
$$
             t=\lfloor H/\sigma-H^{3/4}\rfloor,\qquad
             h_t=H-\sigma t,\qquad f=\lfloor h_t/4\rfloor .
$$
The initial gap is $O((\ln n)^5\sqrt n)=o(H^{3/5})$. For both draws in the event of (17), first passage to $V$ occurs after date $S+t+f$. Indeed the window and (3) imply
$$
             |\tau_V-S-H/\sigma|\ll L\sqrt n=o(H^{3/4}),
$$
while $H/\sigma-t-f\gg H^{3/4}$. The two passage dates differ by at most $n^{1/3}$ because their final date is common. Thus the event implies that the two first passages **read from** $t+f$ on the replacement paths have dates differing by at most $n^{1/3}$. This last event can be tested on the observation of IF (1) without asserting that earlier passages can be detected there.

Apply IF (1) with two branches. Conditional on a good relative state at $t$ from IF (2), each fresh position is uniform on an odd progression in a translated octave. If $a_i$ is its count at $t$ with the initial gap included, its nominal log size is
$$
                  h_i=h_t+\gamma(a_i-t/2)\asymp n^{3/4}.
$$
The logarithms of the moduli and the log sizes of the offsets are $O(n^{3/5})$. The first $f$ steps remain above $V$ by halving. By (7) their passage dates relative to $t$ are within $O(n^{3/8}\ln n)$ of $h_i/\sigma$, with error smaller than every power of $n^{-1}$ in probability. Separate marginal bounds suffice. Since $|h_1-h_2|=\gamma|a_1-a_2|$, we may now require
$$
                            |a_1-a_2|\le n^{7/16}
$$
up to the power error from IF and the preceding exceptions.

For the fair-bit pair continue to $t'=t+\lceil n^{15/16}\rceil$. On the last event at $t$, the conditional probability of no count tie on $[t,t']$ is $O(n^{-1/32})$ by CL (16), since the distance divided by the square root of the extra duration is at most $n^{-1/32}$. At zero the tie has occurred already. Applying CL (16) also at the original start, the probability of the last event is at most
$$
       \Pr_{\rm bits}(\text{tie by }t')+O(n^{-1/32})
           \le \operatorname{erfc}((v-u)/\sqrt{t'})+O(n^{-1/32}).
$$
This includes $u=v$ by the trivial bound. Now $t'=(1+o_n(1))n/\sigma$ uniformly in the windows. Use $\operatorname{erfc}(x)\le e^{-x^2}$ for $x\ge0$ to obtain (17).

### 3.3. Paying for a large atom by two separated counts

Define
$$
        \pi_0=\frac{2\sqrt\sigma\,\varphi(0)}{\sqrt N},\qquad
        D_0=z\sqrt{n/\sigma},\qquad
        T_1=(1+3\epsilon/4)\pi_0 D_0,\qquad
        T_2=(1+\epsilon/2)\pi_0 D_0.
$$
On the remaining labels in §3.1,
$$
 \sum_\ell p_\ell{\bf1}_{p_\ell>T_1}
      \le \sum_\ell\widetilde p_\ell{\bf1}_{\widetilde p_\ell>T_2}
                               +C_\epsilon\sum_\ell|p_\ell-\widetilde p_\ell|.
                                                                    \tag{18}
$$
For labels counted on the left but below the second cutoff the absolute difference is at least a fixed positive fraction of the true mass. This proves the inequality.

At fixed $P$ decompose $\widetilde p_\ell=\sum_u p_{\ell,u}$ by the input count in its window. Each $p_{\ell,u}\le\pi_j(u)\le(1+o_N(1))\pi_0$. If $\widetilde p_\ell>T_2$, take the first and last $\epsilon/32$ fractions of this mass in increasing order of $u$, splitting boundary atoms as needed. For any count in the first fraction and any in the last, the intervening inclusive count interval holds mass at least $(1-\epsilon/16)\widetilde p_\ell$. It thus contains at least $(1-\epsilon/16)(1+\epsilon/2)D_0/(1+o_N(1))$ integers. For large $n$ and then large $N$ the distance between the counts is at least $(1+\epsilon/4)D_0$. Consequently
$$
    \widetilde p_\ell{\bf1}_{\widetilde p_\ell>T_2}
      \le \frac{C_\epsilon}{T_2}
            \sum_{|u-v|\ge(1+\epsilon/4)D_0}p_{\ell,u}p_{\ell,v}. \tag{19}
$$

Sum (19) over labels and average over $P$. The inner sum over labels of the products at fixed counts in window $j$ equals, after averaging, $\pi_j(u)\pi_j(v)$ times the probability in (17). For each fixed $u$, summing first in $v$ with the separation in (19) gives
$$
 \sum_{\substack{v\in\mathcal I_j\\|u-v|\ge(1+\epsilon/4)D_0}}
        \pi_j(v)\left(e^{-(1-o_n(1))\sigma (v-u)^2/n}
                                 +O(n^{-\delta_3})\right)
          \ll_\epsilon \theta\big(e^{-z^2}+L n^{-\delta_3}\big).
$$
Indeed the extra separation permits factoring out $e^{-z^2}$ while retaining a Gaussian $e^{-c_\epsilon (v-u)^2/n}$ of sum $O_\epsilon(\sqrt n)$. This summation avoids a factor $L$ on the main tail. Now $\sum_j\sum_{u\in\mathcal I_j}\pi_j(u)\ll1$ and $T_2\gg z\theta$. Equations (15), (16), (18), (19) prove
$$
 \limsup_{N\to\infty}
    \mathbb E_P\sum_{k,d} w^{\rho_n}_{k,d}(P)\,
       {\bf1}_{|G(k)|<1/2,\ w^{\rho_n}_{k,d}(P)>T_1}
                        \ll_\epsilon e^{-z^2}+(\ln n)^{-4}.      \tag{20}
$$

Finally choose $0<d_1<1/2$ so small that
$(1+\epsilon)\varphi(d_1)>(1+3\epsilon/4)\varphi(0)$. In (8) the event $|Z|<d_1$ together with the strict inequality in (14) implies the open event in (20) after dividing the mass cutoff by $\theta$. Its probability under the limiting finite measure is bounded above by the liminf in (20). The variable $Z$ is independent of $Y,U$ and the positive factor $\Pr(|Z|<d_1)$ can be divided out. The weight $1/(\sigma\ln2\,y)$ is bounded below on the support. This proves (14).

## 4. Removing the restriction and controlling every interval

### 4.1. Fixed submeasures that are eventually included

There are finite measures $\eta_K\uparrow\nu$ as $K\to\infty$ through positive integers such that
$$
                        \eta_K\le\rho_n
               \quad\text{for all }n\ge n_0(K).                 \tag{21}
$$
We give the argument because there is no available uniform bound on the time from every $b\le V$ to its first entry.

Under the unnormalized inverse word law at $a$ of IC §7, of mass $h(a)$, write $S_i$ for the total of the first $i$ letters counted from $a$. The image on the terminal coordinate is $M_a$. Let $\xi_K$ be the image of the part of that law where
$$
                    |S_i-2i|>K+i^{3/4}
                       \quad\text{for at least one }i\ge1 .
$$
Then $\xi_K\downarrow0$ in mass by IC (17), (25). We show $\nu-\rho_n\le\xi_K$ for all sufficiently large $n$ at each fixed $K$.

In §1.3 consider one of the omitted terms through $b$ with $k=k_b>n^{1/3}$, $d=d_b$ and $w=w_b$. Its terminal measure is supported in $[c_0 a,a]$ since it is dominated by $\nu$, and also in $(0,w b]$ by the construction. Thus for a nonzero term
$$
                         c_0 a\le wb\le 2^{n^{1/4}+\gamma d-k}.
                                                                    \tag{22}
$$
In particular $d\ge1$ for all sufficiently large $n$. Let $l$ be the number of initial even steps in this segment, $v=T^l b$ the resulting odd integer. Then the segment from $v$ to $a$ gives a legal inverse prefix of $d$ letters with $S_d=k-l$. By TD (1) on the initial even steps and the cylinder identity in TD §2,
$$
        \mathcal S_w\nu_{[1,V],b}
               \le\mathcal S_w M_b
               \le\mathcal S_{3^d2^{-(k-l)}}M_v ,
$$
where the last expression is exactly the image of the prefix cylinder in the inverse law at $a$. If $2d\le S_d+K+d^{3/4}$, then
$$
      n^{1/4}+\gamma d-k
         \le n^{1/4}-\sigma k+(\gamma/2)(K+k^{3/4})
                  \longrightarrow-\infty
$$
uniformly for $k>n^{1/3}$ at fixed $K$. This contradicts (22). Hence the whole cylinder lies in the bad part defining $\xi_K$.

The omitted terms for different $b$ are mutually singular by TD (6) with the common set $[1,V]$, since every ratio of multipliers has the form $2^j3^{-e}$ with integer exponents. Each term is dominated by $\xi_K$, so their sum is too, by restricting to disjoint carriers. We have proved the desired domination. Put $\eta_K=(\nu-\xi_K)_+$, the positive part of a signed measure. These measures increase to $\nu$ by the mass bound, and $\nu-\xi_K\le\rho_n$ implies $\eta_K\le\rho_n$ by positivity of $\rho_n$. This proves (21).

### 4.2. A maximal bound on the nested mesh

Fix $K$ with $\eta=\eta_K\ne0$. Both the event and the integrating measure in (14) are monotone in $\rho_n$, so that bound holds with $\eta$ at all sufficiently large $n$. Use a random point $Y$ of law proportional to $\eta(dy)/y$ and independent uniform $U$ on $[1,2)$. This changes the bound by a fixed factor only. Put $D_n=D_n(\eta;Y,U)$ from (9). With $s=\log_2(U/Y)$ the mesh is nested, consisting of $2^{-s}$ times the dyadic subcells of $[1,2)$. Given $s$ the distribution of $Y$ is $\eta$ restricted and normalized on $2^{-s}[1,2)$, by the Jacobian $(\ln2)2^s y$ in $U$ as in TD §3. In particular $R_n=1/D_n$ is a nonnegative supermartingale for the filtration of $s$ and the occupied cell. Given a parent, the conditional expectation of $R_{n+1}$ is the sum of the lengths of the positive-mass children divided by the parent mass, at most $R_n$. Zero-mass cells have probability zero.

For integrability, $s$ has density proportional to $2^s\eta(2^{-s}[1,2))$ with compact support, and $R_0=2^{-s}/\eta(2^{-s}[1,2))$ wherever this density is positive. Their product is bounded there, so $R_0$ is integrable. The conditional inequality gives integrability at every later time.

Write $A_n=\sqrt{n\ln\ln n}$ for large $n$. For any $0<\epsilon<1/20$ and fixed $\beta>1$, equation (14) at $z=\beta\sqrt{\ln\ln n}$ gives
$$
         \Pr\{D_n>(1+\epsilon)\beta c_* A_n\}
                  \ll_{K,\epsilon,\beta}
                    (\ln n)^{-\beta^2}+(\ln n)^{-4}.            \tag{23}
$$
This is summable at $n_i=\lfloor q^i\rfloor$ for every fixed $q>1$. Choose $q$ so close to one that $A_{n_{i+1}}/A_{n_i}<1+\epsilon$ eventually. If $D_n$ exceeds $(1+\epsilon)^3\beta c_* A_n$ for some $n_i\le n\le n_{i+1}$, stop at the first such date. Then $D_n$ is greater than $(1+\epsilon)$ times the endpoint cutoff $(1+\epsilon)\beta c_* A_{n_{i+1}}$. Conditional on the stopping history, Markov's inequality for $R_{n_{i+1}}$ and optional sampling give probability at least $\epsilon/(1+\epsilon)$ to exceed that endpoint cutoff at $n_{i+1}$. Thus the probabilities of these block events are summable as well. Borel–Cantelli and a countable sequence with $\beta\downarrow1,\epsilon\downarrow0$ give
$$
        \limsup_n D_n(\eta;Y,U)/A_n\le c_*
                           \quad\text{almost surely}.           \tag{24}
$$
Since $|J_n(Y,U)|=(Y/U)2^{-n}$ and $c_0a\le Y\le a$, the corresponding upper bound for $\eta(J_n)/\psi(|J_n|)$ follows.

### 4.3. Arbitrary intervals

For any fixed $y>0$, any $0<\epsilon<1/10$ and every sufficiently short interval $I\ni y$ of length $l$, the probability in $U$ that **some** $J_n(y,U)$ contains $I$ and has length at most $(1+\epsilon)l$ is at least $c\epsilon^2$. To see this, write $I$ with endpoints $y-vl$ and $y+(1-v)l$. Require
$$
            1+\epsilon/2\le r=\frac{y2^{-n}}{U l}\le1+\epsilon .
$$
As $U$ traverses $[1,2)$ the ranges of $r$ for consecutive $n$ tile the positive line. The indicated short interval of ratios meets at most two such ranges in positive length. One of them gives an interval of $U$ of length $\gg\epsilon$ since $|dU/dr|=U/r$. Within it require the fractional part of $2^n U$ to be strictly between $v/(1+\epsilon/2)$ and $1-(1-v)/(1+\epsilon/2)$. This is a fixed interval of length $\gg\epsilon$, and it ensures containment for every allowed ratio. As $l\downarrow0$ the associated $n$ tends to infinity, so counting full periods proves the probability bound.

By (24), for $\eta$-almost every fixed $y$ the upper bound holds for almost every $U$. If such a $y$ admits a sequence of shrinking intervals with a strictly larger limiting ratio, choose $\epsilon$ sufficiently small. With probability at least $c\epsilon^2$ infinitely many of those intervals admit the stated containment, by taking the limsup of the events in $U$. Because $\psi((1+\epsilon)l)/\psi(l)\to1+\epsilon$, this contradicts (24). We conclude that the uncentered upper bound holds at $\eta_K$-almost every point.

Finally let $f_K=d\eta_K/d\nu$. These densities increase to one $\nu$-almost everywhere. At almost every $y$ with $f_K(y)>0$, the upper bound for $\eta_K$ holds and centered differentiation gives
$$
   \int_{[y-l,y+l]} |f_K(x)-f_K(y)|\,\nu(dx)
                                 =o(\nu([y-l,y+l])) .
$$
Moreover $\nu([y-l,y+l])=O_{K,y}(\psi(l))$ by the same differentiation and the upper bound for $\eta_K$. For all intervals $I\ni y$ of length $l$ this proves
$\eta_K(I)=f_K(y)\nu(I)+o(\psi(l))$ uniformly. Thus the uncentered limsup for $\nu$ is at most $c_*/f_K(y)$ there. Let $K\to\infty$ through the countable sequence and combine with §2. This proves the first equality with $c_\mu$ in (1) for $\nu$.

## 5. Visits, centered intervals and the mass of a carrier

### 5.1. Full visit measures

By TD (7) at $E=\{a\}$ the measure $M_a$ is a countable sum of mutually singular measures of the form $\mathcal S_w\nu_{\{a\},a}$, using visits from $a$ to itself. Each has uncentered upper density $c_*$ almost everywhere in the sense of (1), since $\psi(wl)/(w\psi(l))\to1$ at every fixed $w>0$. For one such component $\rho$, at $\rho$-almost every point the mass of the other components on $[y-l,y+l]$ is $o(\rho([y-l,y+l]))=o(\psi(l))$ by differentiation and the upper bound for $\rho$. This applies simultaneously to every interval of length $l$ containing $y$ by containment. Thus the uncentered assertion follows for $M_a$. Reflection preserves the assertion for arbitrary intervals, and division by $h(a)$ gives the constant for $F_a$.

### 5.2. Centered and dyadic versions

We give an elementary argument for a finite atomless measure $\mu$ with uncentered upper density equal to a common $c>0$ almost everywhere at this gauge. For any Borel set $A$ of positive $\mu$-measure and almost every $y\in A$, along every shrinking interval $I\ni y$ of length $l$,
$$
                 \mu(I\setminus A)=o(\psi(l)).                 \tag{25}
$$
Indeed $I\subseteq[y-l,y+l]$, the latter has mass $O(\psi(l))$ by the uncentered bound, and centered differentiation applies to $\mathbf1_A$. We also use $\psi(tl)/\psi(l)\to t$ uniformly when $t$ ranges in a fixed compact subset of $(0,\infty)$.

Suppose the centered limsup is strictly smaller than $c$ on a set of positive measure. On a Borel subset $A$ of positive measure we may impose a bound $c-\delta$ on the centered ratios at all sufficiently small lengths, with fixed $0<\delta<c$ and a common cutoff. Choose $0<\alpha<1/4$ so that $(1+2\alpha)(c-\delta)<c$. Shrink $A$ to a subset of positive measure having an additional uniform uncentered bound $c+\epsilon$ below a common cutoff, with $\epsilon>0$ so small that $(1-2\alpha)(c+\epsilon)<c$. Such restrictions are Borel by approximation with rational endpoints and atomlessness. At a point $y\in A$ satisfying (25) and the uncentered assertion, take intervals $I\ni y$ with length $l\downarrow0$ and mass $(c+o(1))\psi(l)$. The middle segment of length $2\alpha l$ must meet $A$ for all sufficiently small members of the sequence. Otherwise the mass of $A$ in the two outer pieces is at most $2(c+\epsilon)\psi((1/2-\alpha)l)$, using the uncentered bound in any piece that meets $A$. This contradicts (25). A point of $A$ in the middle segment centers an interval of length $(1+2\alpha)l$ covering $I$, again a contradiction by the centered bound. This proves the centered result.

For the dyadic assertion suppose instead there is a positive-measure $A$ on which all sufficiently fine dyadic ratios are at most $c-\delta$, uniformly. Choose $\alpha>0$ with $(1+2\alpha)(c-\delta)<c$ and use the same intervals $I$ at a point of $A$ satisfying (25). Cover $I$ by the dyadic cells meeting it at the level of mesh width $l'$ with $\alpha l/2<l'\le\alpha l$. The cells meeting $A$ each have mass at most $(c-\delta)\psi(l')$, and the total length of the covering cells is at most $l+2l'$, ignoring endpoints of zero mass. This contradicts (25) after division by $\psi(l)$ and passage to the limit. The reverse bounds for both families follow from the uncentered one. This completes (1).

### 5.3. Exact Hausdorff measure

Let $D$ be the Borel set in the compact support where both centered and uncentered upper densities equal $c=c_\mu$. It has full measure. For every Borel $A\subseteq D$,
$$
                          \mu(A)\le c\,\mathcal H^\psi(A).
$$
In fact first restrict to the increasing subsets of $A$ with $\mu(I)\le(c+\epsilon)\psi(|I|)$ for all intervals $I$ containing the point of length below $1/j$. Replace each covering set by its closed interval hull of the same diameter and use the bound whenever that interval meets the subset. Let $j\to\infty$ and then $\epsilon\downarrow0$.

Conversely $\mathcal H^\psi|_D\ll\mu$ by the $5r$ argument of TGE (15), using the common positive centered upper density. For an open set $O\supseteq A$ use the fine cover at points of $A$ by centered closed intervals $I\subset O$ of arbitrarily small diameter with $\mu(I)\ge(c-\epsilon)\psi(|I|)$, for $0<\epsilon<c$. The Vitali covering theorem for a finite Radon measure on the line supplies a countable disjoint selection covering $A$ up to a $\mu$-null set. Equivalently one may apply ordinary Lebesgue Vitali covering to the intervals under the continuous distribution function of $\mu$. Their image lengths are $\mu(I)$, this function sends $\mu$ to length measure on its range, and it is injective on the support after discarding the countably many gap endpoints and the extreme endpoints. In either argument the omitted set in $D$ is $\mathcal H^\psi$-null by the preceding absolute continuity. At every diameter cutoff the cost is at most $\mu(O)/(c-\epsilon)$. Let the cutoff tend to zero, use outer regularity and let $\epsilon\downarrow0$ to obtain $\mathcal H^\psi(A)\le\mu(A)/c$. This proves (2). $\square$

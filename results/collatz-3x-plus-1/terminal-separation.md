# Separating first-entry measures using an early meeting of two counts

16 December 2026 · Research manuscript

Let $T(2x)=x$, $T(2x+1)=3x+2$, and write $u_k(x)$ for the number of odd inputs in the first $k$ steps. Put
$$
             \gamma=\log_2 3,\qquad \sigma=1-\gamma/2.
$$
For a fixed finite set $E$ of positive integers and $a\in E$, take the first-entry measure $\nu_a=\nu_{E,a}$ of [All dates](all-dates.md), AD (2), in the coordinate $y=a-B$. At a first entry through $a$ with clocks $k,d=u_k(x)$ the corresponding coordinate is $Y=x3^d2^{-k}$. For $t>0$ put $\mathcal S_t\rho=t(y\mapsto ty)_*\rho$ and
$$
             \lambda_a(dy)=\frac{\nu_a(dy)}{\sigma\ln 2\,y}.
$$

**Theorem.** For every $a,b\in E$ and $j,e\in\mathbb Z$,
$$
     \boxed{\displaystyle
       \nu_a\perp\mathcal S_{2^j3^{-e}}\nu_b
                 \quad\text{if }(a,j,e)\ne(b,0,0).}             \tag{1}
$$
In particular the images of $\lambda_a$ and $\lambda_b$ by $y\mapsto\log_6 y\bmod1$, the latter then rotated by $l\log_6 2$, are mutually singular for every integer $l$ unless $a=b$ and $l=0$. Indeed overlaps between the respective strips of the logarithm would require overlap at some scale $2^l6^i=2^{l+i}3^i$, $i\in\mathbb Z$. Each strip maps injectively to the circle, and all weights in this comparison are strictly positive. A countable sum of pairwise singular cross comparisons gives the asserted singularity.

This proves [Real correction measures](terminal-density.md), TD (6), by a shorter route. Two extreme counts meet early with a fixed positive probability. Interior counts then give the same first-entry label. For any exterior count that has not joined, we bound the chance of a competing date by using only its own future. A small probability of the early meeting is harmless because the estimate for every exterior count contains the same factor.

**Inputs.** The arithmetic results used below are the unrestricted central pair law of [Integer clocks](integer-clocks.md), IC §§1–9, its one extra ternary digit estimate (7), and the first-entry subtraction and simple-path bound in AD §§1, 8. These inputs use the published results of T. Tao, [Forum Math. Pi 10 (2022), e12](https://doi.org/10.1017/fmp.2022.8), as detailed in IC. The pair estimates are elementary results of [Universal return law](shift-entrance.md), SE §§1–2, and [Parity spectra](shift-spectrum.md), SP (1), based on [Synchronization](synchronization.md), SY (1). The window argument adapts [Short prefixes](short-prefix.md), SH §2. We give the version requiring just modulus three. No mixed-modulus estimate, joint projection theorem, independence assumption on terminal marks, or solution of universal convergence is needed. The companion project proofs are research manuscripts without external review or full formal verification.

## 1. A bound on a sparse arithmetic progression

For two positions $X,3^iX+c$ with initial counts $0,i$, $i\ge0$, $c\in\mathbb Z$, use independent fair low digits of $X$. A label after $m$ steps consists of the total count and the position. We use
$$
          \Pr\{\text{different labels at }m\}
             \ll\frac{i+\sqrt{\log(2+|c|)}}{\sqrt m}.            \tag{2}
$$
This is the estimate proved through SE (12), including the trivial bound at shorter times. A fixed odd coefficient and a translation on the fresh digits are allowed by the parity bijection. The equality test uses just $m$ low bits, since at equal counts the high terms in the two positions cancel.

Write $\Pr_I$ for uniform sampling of an integer in an interval $I$ of length $H\ge 2^{2m}$ and $\Pr_{I,Q}$ for the restriction to any specified class modulo an odd $Q\le 2^{\sigma m/8}$. For any event $F$ determined by the label after $m$ steps,
$$
 \begin{split}
       |\Pr_{I,Q}(F)-\Pr_I(F)|
          &\ll \sqrt{\log(2Q)/m}+Q2^m/H,\\
       \Pr_{I,Q}(F)
          &\ll \Pr_I(F)^{1/3}+m^{-1/2}+Q2^m/H.                 \tag{3}
 \end{split}
$$
The bounds are uniform over the event and class. For the first estimate add a uniform independent offset $v=0,\ldots,Q-1$ to the restricted integer. The sum is uniform on the original interval up to total variation $O(Q/H)$. For each offset, (2) with $i=0$ bounds the label change, with an added error $O(Q2^m/H)$ since the restricted integer has that accuracy of uniformity on its low $m$ bits.

For the second estimate define
$$
 f(x)=\frac1{2Q+1}\#\{v\in[-Q,Q]\cap\mathbb Z:
                   (u_m,T^m)(x+v)=(u_m,T^m)(x)\}.
$$
This is periodic modulo $2^m$. Here the radius $Q$ may be any integer in $[1,2^{\sigma m/8}]$, including even integers. The oddness condition in (3) is needed for the progression. For uniform low bits we claim for $0<\delta<1/16$ that
$$
                 \Pr\{f(x)\le\delta\}
                       \ll\sqrt\delta+m^{-1/2}.                  \tag{4}
$$
Set $k=\lfloor\log_2 Q\rfloor$, $l=\lfloor m/2\rfloor$, $\eta=\sqrt\delta$. Use the aligned block of $2^k$ consecutive integers containing $x$. Given the common bits from positions $k$ through $l-1$, partition the block into bins according to
$$
           \left\lfloor\frac{z}{\eta(1+|z|)}\right\rfloor,
                    \qquad z=(u_l-l/2)/\sqrt m .
$$
The lower $k$ bits of $x$ are uniform in the block. There are $O(1/\eta)$ bins, so the chance that $x$ lies in one with less than a $10\delta$ fraction of the block is $O(\delta/\eta)$.

Choose a second member $x'$ uniformly in the bin of $x$, with the same high bits. Its marginal low bits are uniform by symmetry within each bin. Both members have the same high digits not yet used at $l$. Write $z'$ for its normalized count. By the choice of bins,
$$
           i=|z-z'|\sqrt m
                 \le\eta\sqrt m(1+|z|)(1+|z'|).
$$
This follows by subtracting the two fractions with their signs, including when the signs differ. Both marginal counts are binomial, so $\mathbb E i\ll\eta\sqrt m$ by Cauchy–Schwarz.

Write $Z_l(x)=T^lx-3^{u_l(x)}2^{-l}x$. The marginal bound $\mathbb E\sqrt{Z_l}\ll1$ follows by iterating the updates $Z/2,(3Z+1)/2$ with equal probabilities. At $l$ the high-count position is $3^i$ times the low-count position plus an integer $c$ determined by the exposed bits, with
$$
       |c|\le 2^{k-l}3^{u_{\rm high}}+Z_{\rm high}+3^i Z_{\rm low}.
$$
The logarithm of the first term is nonpositive except on probability $O(e^{-cm})$ by the two marginal binomial tails and $k\le\sigma m/8$, and is always $O(m)$ from above. Consequently $\mathbb E\sqrt{\log(2+|c|)}\ll1+\mathbb E i$. Conditional on the low $l$ bits and the choice in the bin, apply (2) to the fresh high digits. The unconditional chance that the two labels differ at $m$ is $O(\eta+m^{-1/2})$. If $f(x)\le\delta$ and the bin is large enough, at most a fraction
$$
                    \frac{\delta(2Q+1)}{10\delta\,2^k}\le1/2
$$
of that bin can have the same label as $x$. This proves (4).

Under $\Pr_{I,Q}$, (4) has additional error $O(Q2^m/H)$. On $F$ with $f(x)>\delta$, a uniform offset from $[-Q,Q]$ has probability at least $\delta$ of preserving $F$. The displaced law is bounded by an absolute multiple of the unrestricted one on $I$, with $O(Q/H)$ mass outside, since each value has at most three preimages in the specified class. Consequently
$$
 \Pr_{I,Q}(F)\ll\delta^{-1}\big(\Pr_I(F)+Q/H\big)
                      +\sqrt\delta+m^{-1/2}+Q2^m/H .
$$
Take $\delta=(\Pr_I(F)+Q/H)^{2/3}$ when this is below $1/16$, and use the trivial estimate otherwise. The term $(Q/H)^{1/3}$ is exponentially small in $m$. This proves (3). Only the first bound will be used for weights in $[0,1]$, by integration of level sets.

## 2. A test for an overlap at fixed resolution

Suppose (1) fails. Fix $t=2^j3^{-e}$. There are a Borel set $D$ and a finite $C\ge1$ with
$$
          s_0=\lambda_a(D)>0,\qquad
                     {\bf1}_D\nu_a\le C\mathcal S_t\nu_b.       \tag{5}
$$
This follows by restricting to a region on which the ratio of the two densities with respect to their sum is finite and positive. Use a continuous function $0\le g\le1$ on $[0,a]$, extended constantly past its endpoints, approximating $\mathbf1_D$ in $L^1(\lambda_a)$. It will be chosen at the end.

Take $x$ uniform on $[2^N,2^{N+1})$ in the integers and $P=\lfloor x/2^r\rfloor$ with $r=N-h$. Let $w^a_{k,d}(P)$ denote the fraction of all completions of $P$ first entering $E$ through $a$ with pair $k,d$. Use zero for inadmissible indices. Put $w^{a,g}_{k,d}$ for the weighted fraction, each counted start having weight $g(Y)$. Define
$$
   G(k)=\frac{2\sigma^{3/2}}{\gamma\sqrt N}(k-N/\sigma),
   \qquad \theta=\sqrt{h/N},\qquad
   H_{N,h}=\mathbb E_P\sum_{|G(k)|\le 1,\ d}
               (w^{a,g}_{k,d}-C w^b_{k+j,d+e})_+ .
$$
For every fixed integer $h\ge1$ we have
$$
                   \limsup_{N\to\infty} H_{N,h}
                      \le\int_{D^c}g\,d\lambda_a.                \tag{6}
$$

Here are the scalar input facts. At first entry the simple-path bound in AD §8 gives $c_0a\le Y\le a$ for a fixed $c_0>0$. Write $I_P=2^{-h}[P,P+1)$ and $D_{\eta,P}(s)=\eta(2^{-s}I_P)/|2^{-s}I_P|$. Put $s=k-\gamma d-N$, $z=2\sigma^{3/2}(d-N/(2\sigma))/\sqrt N$. On the contributing pairs $s$ is bounded, $G(k)=z+O(N^{-1/2})$, and uniformly on bounded bands
$$
              \sqrt N\,w^{a,g}_{k,d}
             =2\sqrt\sigma\,\varphi(z)D_{g\nu_a,P}(s)+o(1),      \tag{7}
$$
where $\varphi$ is the standard normal density. This is the unrestricted central pair law IC (1) with the finite subtraction AD (2) and Stirling's formula. Approximation by step functions gives the continuous weight. The second pair in (6) has $s+\log_2 t$ and its density in (7) becomes $D_{\mathcal S_t\nu_b,P}(s)$. By (5) the positive difference of interval densities, with factor $C$ on the second, is at most $D_{{\bf1}_{D^c}g\nu_a,P}(s)$.

For each fixed $P$ the sum in $k,d$ of the main term of (7) divided by $\sqrt N$ converges on a fixed $G$-band to the integral against $\varphi(z)\,dz\,ds/\sigma$ of the interval density. Indeed the $z$ mesh has spacing $2\sigma^{3/2}/\sqrt N$, and $s$ runs over $\mathbb Z-\gamma d$ for each $d$. Periodize the compactly supported continuous interval density in $s$ and use the uniform average of an irrational rotation on blocks of $\lfloor N^{1/4}\rfloor$ consecutive $d$. Continuity follows from atomlessness, also for restrictions. Finally
$$
               \int D_{\eta,P}(s)\,ds
                           =\frac1{\ln2}\int\frac{\eta(dy)}y .
$$
This proves (6). The same reasoning with an entire real octave of logarithmic size $H$ tending to infinity gives, on first entry through any $b\in E$,
$$
 \left(\frac{2\sigma^{3/2}}{\gamma\sqrt H}
                          (k-H/\sigma),\,Y\right)
          \ \longrightarrow\ \varphi(z)\,dz\,\lambda_b(dy)       \tag{8}
$$
as finite measures tested against continuous weights in $Y$ and bounded intervals of the normalized date, uniformly when their endpoints stay in a compact range. The additive shift by a noninteger $H$ in the rotation has no effect. Only such central intervals are needed. In particular $\|\lambda_b\|\le1$ by exhausting the date bands.

## 3. Replacing one window with modulus three

Use the order of limits $N\to\infty$ at fixed $h$, then $h\to\infty$. Put $I=[-1/2,1/2)$ and take windows
$$
                (G(k)-g_i)/\theta\in I,\qquad g_i=i\theta,
                           \qquad |g_i|\le1/2.
$$
In one such window, for fixed $L>1$, set
$$
 \begin{gathered}
 B=h^{3/4},\qquad
 S=\left\lfloor(r+\gamma\sqrt N\,g_i/(2\sqrt\sigma)-B)/\sigma\right\rfloor,
 \qquad \alpha=S/2+\sqrt N\,g_i/(2\sqrt\sigma),\\
 \xi(u)=2\sqrt\sigma(u-\alpha)/\sqrt h,\qquad
 \mathcal I=\{u\in\mathbb Z:|\xi(u)|\le L\},\qquad
 \pi(u)=2^{-S}\binom Su,\qquad L_u=2^{r-S}3^u .
 \end{gathered}                                                   \tag{9}
$$
The model for this window gives each $u\in\mathcal I$ mass $\pi(u)$ and at date $S$, with initial count $u$, starts from an integer $X_u$ uniform on $[P L_u,(P+1)L_u)$. Read the first entrance in the continuation, adding $S,u$ to the two clocks. Take the masses $\widetilde w^a_{k,d}$ and $\widetilde w^b_{k+j,d+e}$ with $k$ in this window. The second collection thus uses a shifted output window and the **same** input counts. Uniformly in the chosen windows,
$$
 \log_2 L_u=B+O_L(\sqrt h),\qquad
    \pi(u)=\theta\,\frac{2\sqrt\sigma}{\sqrt h}
                      (\varphi(g_i)+o_N(1)).                    \tag{10}
$$
Here $o_N(1)$ tends to zero at fixed $h$.

For either collection, uniformly in $P$ and the window, we have
$$
                \sum_{\text{window}}(\widetilde w-w)_+
                                      =o(\theta).                \tag{11}
$$
In (11) and below, little-oh with these successive limits means that the limsup of the absolute error divided by the indicated scale as $N\to\infty$ tends to zero as $h\to\infty$.

We detail why the one-step form of SH §2 suffices. At a date $l\le S$ write $d_0=S-l$, $H_0=B+\sigma d_0$. A count $v$ is useful when $[\min\mathcal I-d_0,\max\mathcal I]$ contains $v$ and good when
$$
             |v-\alpha+d_0/2|\le H_0/(16\gamma).
$$
At a good count the interval $[P A,(P+1)A)$ with $A=2^{r-l}3^v$ has log length between $7H_0/8$ and $9H_0/8$. The initial count is good and useful.

At each successive $l$ compare the law with fair bits up to $l$, keeping good useful counts there and at all earlier dates, followed by a uniform integer in that interval and then actual iteration. Require the actual part through $S+f$, $f=\lfloor B/8\rfloor$, to stay above $2^h$. Test **only** the label at $S+f$ with a function in $[0,1]$. At the last comparison no count at $S$ needs to be read by the test. All earlier history restrictions on the fair part are already imposed.

Replace the low bit at $l<S$ by a fair bit, costing $O(2^{-7H_0/8})$. Discard outcomes without a good useful count $v'$ at $l+1$, decreasing the test integral. On each kept outcome the new position is uniform in the new interval translated by $0$ or $1/2$ in a residue class modulo $1$ or $3$ respectively. Removing the translation costs exponentially little in $H_0$. Put
$$
            T_0=\min\{d_0-1+f,\lfloor(H_0-\sigma)/8\rfloor\}
                            \asymp H_0 .
$$
All positions through these $T_0$ further steps exceed $2^h$ by halving. The test can therefore be applied to their final label and its continuation. This works even when this segment crosses $S$. By IC (34a) for modulus three, the cost of removing the class is $O_A(H_0^{-A})$ for each fixed $A$, since the ratio of $2^{T_0}$ to the interval length is exponentially small. For this modulus the discrepancy (34) in its proof is exactly the case of one extra ternary digit of IC (7). No large modulus argument is used.

A useful fair count at $l$ has probability $O_L((d_0+\sqrt h)/\sqrt N)$ by the maximum binomial atom for $l\ge S/2$, trivially earlier. The total error is thus
$$
        O_{A,L}\left(\frac1{\sqrt N}
               \sum_{d_0\ge1}(d_0+\sqrt h)(B+\sigma d_0)^{-A}\right)
              =O_{A,L}(B^{2-A}/\sqrt N)=o(\theta)
$$
for $A>2$. At the end condition on a fair final count $u\in\mathcal I$. Usefulness is automatic. At every earlier date the conditional mean $u(1-d_0/S)$ differs from $\alpha-d_0/2$ by at most $O_L(\sqrt h+d_0/\sqrt N)=o(H_0)$. The number of ones in the last $d_0$ steps is a sample without replacement. Hoeffding's bound gives failure probability $O(\exp(-c H_0^2/d_0))$ for goodness. Summing over all $d_0\ge1$ costs $O(e^{-c' B})$ conditionally, hence $o(\theta)$ after (10). The final actual segment from $S$ through the delay is above $2^h$ by halving. On all the retained paths the requested entrance can be read from the delayed label since $E\subset[1,2^h]$. Testing all subsets of the desired outputs proves (11).

We also need the opposite discrepancy for the second collection after summing over windows and averaging in $P$. Write $\mathcal G=\int_{-1/2}^{1/2}\varphi(z)\,dz$ and take $Z$ standard normal. Then
$$
 \limsup_{h\to\infty}\limsup_{N\to\infty}
   \mathbb E_P\sum_{i}\sum_{\text{window }i}
                    (w^b_{k+j,d+e}-\widetilde w^b_{k+j,d+e})_+
 \le\mathcal G\|\lambda_b\|
           \int_{|\xi|>L}\Pr\{\xi+Z\in I\}\,d\xi .              \tag{12}
$$
Indeed by (8) the true total tends to $\mathcal G\|\lambda_b\|$. Averaging $X_u$ over $P$ gives the unrestricted octave of log size $H_u=N-S+\gamma u$ up to error $O(1/L_u)$ by the lengths of the consecutive intervals. We have
$$
 H_u\sim h,\qquad (G(S+H_u/\sigma)-g_i)/\theta=\xi(u).
$$
Thus (8) gives modeled probability $\|\lambda_b\|\Pr\{\xi(u)+Z\in I\}+o(1)$ at this count. The fixed time shift costs $O_j(1/\sqrt h)$ in normalized coordinates. A restriction that an odd count index after subtracting $e$ be nonnegative is automatic for large $N$ on the retained counts. Sum (10) first as a Riemann sum in $\xi$, then in $g_i$, and use $\int_{\mathbb R}\Pr(\xi+Z\in I)d\xi=1$. Equation (11) now gives (12).

## 4. A common early experiment

Fix a small constant $\rho>0$, put $q=\lfloor\rho h\rfloor$, $v=\sigma\rho$, and let $m=\lfloor h/8\rfloor$. Write $u_0=\min\mathcal I$. Given $P$, draw one auxiliary $X$ uniform in $[P L_{u_0},(P+1)L_{u_0})$. For every $u\in\mathcal I$ use the reference position
$$
                 A_u=3^{u-u_0}X
$$
with count $u$ at date $S$. Write $w_u=u_q(A_u)$ and
$$
              \xi'_u=\xi(u)+2\sqrt\sigma(w_u-q/2)/\sqrt h .
$$

In the average over $P$ we may use $X$ uniform on the unrestricted octave of height $H_{u_0}$ at cost $o(1)$ in probabilities. Given $P$ and $X$, an independent draw $X_u$ is $A_u+c$ where $|c|\le L_u$ and each particular $c$ has conditional probability at most $2/L_u$. For fixed $c$, (2) bounds disagreement with the reference at $q$ by $O(\sqrt{B/q})+o(1)$ over the unrestricted $X$. Indeed $A_u$ has an odd coefficient and the test uses just $q$ bits. Multiply by $2/L_u$ and sum over $c$. Thus the probability of a different label at $q$ in such a draw is $o(1)$ uniformly over the counts. The same estimate works with any event involving $X$ imposed by an indicator. All positions involved stay above $2^{h/2}$ through $q$ by halving.

### 4.1. A one-branch bound after observing the early digits

Given the low $q$ bits of the unrestricted $X$, the position $T^q A_u$ is uniform in one class modulo
$$
            Q=3^{u-u_0+w_u}
$$
on a translate by $Z_q(A_u)$ of the octave of height $H'=H_u-q+\gamma w_u$. The translation is at most $(3/2)^q$ and may be discarded with exponentially small error. Take $\rho$ so small that $Q\le2^{\sigma m/8}$ for all large $h$ at fixed $L$, using $u-u_0=O_L(\sqrt h)$ and $w_u\le q$. We also have $H'\ge h/2$ and $2^{H'}\ge2^{2m}$. All positions in this octave remain above $E$ through another $m$ steps.

The normalized output coordinate $(G(k)-g_i)/\theta$ for $k$ equal to $S+q$ plus the remaining time has center $\xi'_u$ and scale $\sqrt{H'/h}$ in (8). On bounded ranges of $\xi'_u$ the scale tends to $\sqrt{1-v}$. The following bounds hold conditionally on those early bits, uniformly on each such bounded range.

* If $|\xi'_u|\le1$, the conditional mean of the indicator of entry through $a$ in the window, multiplied by $g$ of the terminal value computed from the position after $q$ steps, is at least
$$
                 c_1\int g\,d\lambda_a-C_1\sqrt\rho-o(1)        \tag{13}
$$
for absolute $c_1>0,C_1<\infty$. Indeed the normal probability of the window from that center is bounded below by a positive constant for $0\le v\le1/2$. The first bound of (3) and (8) apply. To test $g$ after the $m$-step delay use the terminal value read from that later position. Changing the starting point along these $m$ steps changes the value by $O_a(m2^{-h/4})$ on entry, since each odd multiplier contributes a factor $1+1/(3x)$ and the positions stay above $2^{h/4}$. Uniform continuity suffices.
* The probability of entry through $b$ with $(G(k-j)-g_i)/\theta\in I$ is at most
$$
                           C_2 e^{-c_2(\xi'_u)^2}+o(1).          \tag{14}
$$
Here $k$ denotes the actual augmented time for this branch. Use the second bound of (3) with the same delay, (8) on the unrestricted octave and a Gaussian tail for a bounded interval. The fixed shift is $o(1)$ in this coordinate. The positive constants in the main bound are absolute and independent of the chosen compact range.

We can first restrict $\xi'_u$ to an arbitrarily large compact range and then let the range increase at fixed $L$. Its tightness is uniform by the marginal binomial variance under the unrestricted $X$, since the first $q$ bits are uniform up to exponentially small error.

### 4.2. Two reference counts and a third draw

Fix $1<R<L$ and take counts $u_-,u_+$ nearest to coordinates $\xi=-R,R$. Let $\mathcal C$ mean that their labels at $q$ agree and the common coordinate $\xi'_{u_-}$ is in $[-1,1]$. This is an event of the first $q$ bits alone. With the time scale $h/\sigma$, the early counts in the coordinates $\xi$ converge to standard Brownian motions, independent until meeting, moving together thereafter. We only need the law for two or three fixed counts whose initial coordinates tend to distinct limits, up to time $v$.

For clarity, before the first tie the centered increments of twice each count are fair signs. The accumulated conditional product of two signs is the number of steps minus twice the number of steps of different parity. Stop the cross variations at a tie, continuing the signs independently thereafter. SP (1) applied to the original pairs gives $o_{\mathbb P}(h)$ uniformly for these stopped cross variations, since their gaps before stopping are nonzero. The diagonal variations are the times. The martingale central limit argument of [Fixed lists](list-error.md), (5), gives independent Brownian limits for the continued signs. It follows also by expanding the conditional characteristic functions to second order for piecewise constant tests, with total third-order error $O(h^{-1/2})$, and using the marginal fourth moments for tightness. A Brownian difference crosses immediately at its first contact, and ties at a specified positive time as first contact or simultaneous first contacts have probability zero. Delete one branch at the first contact, keeping the others on their original digits, and repeat with the fresh digits. The stopped limit applies uniformly on these histories since the count gaps are polynomially bounded. This gives the coalescing limit for the deleted system. Its law permits any priority by the strong Markov property.

In the actual system a count tie is followed by full agreement at $q$ except on probability $o(1)$ for any of these fixed pairs. Indeed at a tie the linear parts cancel since the initial counts were included. The absolute position difference is bounded by the sum of the corrections on the two branches, which are at most $h^6$ at all dates with probability $1-o(1)$ by the square-root bound in §1. For ties before $q-\lceil h^{3/4}\rceil$, condition at the first tie with this bound at the tie and apply (2) to the remaining fresh digits. Later first ties have probability $o(1)$ by convergence of the first contact time. Each deletion uses two still original representatives and hence a first tie of that pair. A finite union bound gives agreement along all deletion links at $q$. Distinct remaining representatives have unequal counts. This proves the asserted convergence of the final coordinates jointly with the equality partition, including for the original system.

In particular $\Pr(\mathcal C)\to p_R>0$. Two independent Brownian drivers from $\pm R$ have positive probability of meeting before $v/2$, and their common continuation has positive probability of ending in $[-1,1]$. This probability depends on $R,\rho$ and is independent of $L$, since changing $u_0$ only changes a common odd multiplier on the low bits. For an interior count with limiting $-R<\xi<R$, the chance of $\mathcal C$ without sharing the common label at $q$ tends to zero by preservation of order. For an exterior count use priority for the two extremes. If the third has not joined their class at time $v$ on the limiting event, its path up to that time agrees with an independent Brownian driver from $\xi$. Dropping the prohibition on contact in this last driver, (14) gives
$$
 \begin{split}
 \limsup\Pr\{&\mathcal C,\ \text{third label at }q\text{ differs},
       \ \text{third enters through }b\text{ in the shifted window}\}\\
       &\le C_2 p_R\,\mathbb E\exp(-c_2(\xi+\sqrt v Z)^2)
        \ \le C_3 p_R e^{-c_3\xi^2}.                            \tag{15}
 \end{split}
$$
The order of the limits here and below is that of §3. The event preceding the last entry test in (15) is determined by the first $q$ bits. Thus (14) is used only for one continuation, before taking the Brownian limit. The factor $p_R$ on the right is essential. These comparisons hold along every sequence of initial coordinates converging to distinct limits. In averages with (10), arbitrarily short neighborhoods of the two exceptional boundary coordinates can be discarded at cost proportional to their length.

## 5. A positive discrepancy and the contradiction

In the window let $\ell=(k,d)$ and $\Delta=(j,e)$. For each $\ell$ write $g_\ell=g(2^r P\,3^d2^{-k})$. In $w^{a,g}_\ell$ we may replace the weight by $g_\ell$ at cost $o(1)$ after summing all windows. Indeed on a counted start the argument differs from $Y$ by at most $a2^{-h}$. By (11)–(12) a lower bound for $H_{N,h}$ is now given by
$$
       \mathbb E_P\sum_i\sum_{\ell\ \mathrm{in\ window}\ i}
                 (g_\ell\widetilde w^a_\ell
                         -C\widetilde w^b_{\ell+\Delta})_+        \tag{16}
$$
up to a loss with limsup at most $C\mathcal G\|\lambda_b\|\int_{|\xi|>L}\Pr(\xi+Z\in I)d\xi$. Here we used the modeled excess bound for the first collection and the true excess bound for the second.

At fixed $P$ in one window draw the auxiliary $X$. On $\mathcal C$ let $\ell_X$ be the common final pair of the extremes if they enter $E$, assigning any fixed pair when it is undefined. Require first entry through $a$ in the window, and denote the joint event including $\mathcal C$ by $\mathcal A_X$. The inner sum of (16) is at least
$$
  \mathbb E_{X\mid P}\Big[{\bf1}_{\mathcal A_X}
       (g_{\ell_X}\widetilde w^a_{\ell_X}
                    -C\widetilde w^b_{\ell_X+\Delta})\Big].       \tag{17}
$$
This just selects one summand or zero, before averaging. The modeled masses on the right remain the original conditional masses at $P$.

On $\mathcal A_X$, the reference start $X2^S3^{-u_0}$ before the cut, considered as a real number, lies in the same prefix interval as the original starts. Its linear terminal coordinate is exactly that computed from $A_{u_-}$ with the remaining clocks, by the common powers of three. Thus $g_{\ell_X}$ differs by $o(1)$ from the weight in (13), since the further change through $q$ steps costs $O_a(q2^{-h/2})$ in the coordinate. Assume $\int g\,d\lambda_a\ge s_0/2$ and choose $\rho>0$ sufficiently small depending only on $s_0$ and the constants of (13), subject also to §4.1. Then
$$
           \liminf\mathbb E_{P,X}
                     [{\bf1}_{\mathcal A_X}g_{\ell_X}]
                                \ge c_4 s_0 p_R                  \tag{18}
$$
with $c_4>0$ absolute.

Expand either modeled mass in (17) by its count $u$ and its independent draw $X_u$ at the given $P$. Under the average over $P,X$, this draw can be replaced for each count by its reference at the observation from $q$ onwards with error $o(1)$ in probability as proved in §4. The sum of these errors with weights $\pi(u)$ costs $o(\theta)$ per window at fixed $L$. For the positive term keep only interior counts. On $\mathcal A_X$ they share the same label with error tending to zero in the average in (10). For the negative term a common label at $q$ makes the competing event impossible, since either $a\ne b$ or $\Delta\ne(0,0)$. The interior counts therefore contribute negligibly to it as well. For exterior counts drop all requirements on the central continuation, retaining $\mathcal C$ and the disagreement at $q$. Use (15). In particular no future of a competitor has been conditioned on a successful continuation of the central branch.

Now (10), (17) and (18), summed in the windows, give
$$
 \begin{split}
 \liminf_{h\to\infty}\liminf_{N\to\infty} H_{N,h}
  \ \ge\ &\mathcal G p_R
      \left(2R c_4s_0-C C_3\int_{|\xi|>R} e^{-c_3\xi^2}\,d\xi\right)\\
       &- C\mathcal G\|\lambda_b\|
                       \int_{|\xi|>L}\Pr(\xi+Z\in I)\,d\xi .    \tag{19}
 \end{split}
$$
The uniformity needed in the two Riemann sums follows from the bounds along arbitrary sequences of windows with $g_i$ converging and coordinates away from the two boundary values. Formula (19) is valid for every fixed $L>R$. First take $R$ large enough that the parentheses are positive, then let $L\to\infty$. The resulting lower bound is strictly positive, independent of the continuous test subject to $\int g\,d\lambda_a\ge s_0/2$. By regularity of the finite measure $\lambda_a$ we can approximate $\mathbf1_D$ in $L^1(\lambda_a)$ by such tests with $\int_{D^c}g\,d\lambda_a$ arbitrarily small. This contradicts (6) and proves (1). $\square$

The comparison concerns mutual singularity even when the topological supports intersect. The rotation relation on the circle is a countable consequence. No numerical resolution sufficient to recognize a particular rotation is obtained.

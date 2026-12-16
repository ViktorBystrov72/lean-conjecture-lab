# A Brownian sheet for the Collatz clocks of a growing prefix

16 December 2026 · Research manuscript

Let $x$ be uniform on the integers in $[2^N,2^{N+1})$. Use $T(2z)=z,\ T(2z+1)=3z+2$ and let $u_k$ count the odd inputs before date $k$. Write
$$
 \gamma=\log_2 3,\qquad \sigma=1-\gamma/2,\qquad
 m(x)=\min_{i\ge0}T^i x,\qquad \tau(x)=\min\{i:T^i x=m(x)\}.
$$
Both quantities exist for every positive integer. Define
$$
 G_N=\frac{2\sigma^{3/2}}{\gamma\sqrt N}(\tau-N/\sigma),\qquad
 h(u)=\lfloor\epsilon_N Nu\rfloor,\qquad
 P(u)=\lfloor 2^{h(u)-N}x\rfloor .
$$
Thus $h$ counts the known digits after the leading one. In this paper $\epsilon=\epsilon_N\downarrow0$ and $N\to\infty$ **in the same limit**. Write $\Phi,\varphi$ for the standard normal distribution function and density.

Here is the result for first arrival at 1. Put $\mathcal A=\{m=1\}$, $p_N=\Pr(\mathcal A)\to p>0$, and
$$
 R_N(u,q)=\Pr(\mathcal A,\ G_N\le q\mid P(u)),\qquad
 S_N(u)=R_N(u,+\infty).
$$
On $\mathcal A$, $\tau$ is the true first-arrival date. For any fixed $D>0$, if $\epsilon\ge(\log N)^{-D}$, then
$$
 \boxed{\displaystyle
 \frac{R_N(u,q)-R_N(0,q)}{\epsilon^{1/4}}
 \ \Longrightarrow\
  \sqrt{\frac{2p(1-p)}{\pi}}\,
     W\big(\sqrt u,\Phi(\sqrt2\,q)\big) .}                       \tag{1}
$$
Here $W$ is a standard Brownian sheet. Convergence holds uniformly in distribution on $[0,U]\times[-\infty,\infty]$ for every fixed $U>0$, using $\Phi$ to compactify the second argument. The limit is continuous. In particular for the conditional distribution given success, with arbitrary values where $S_N(u)=0$, we have
$$
 \boxed{\displaystyle
 \frac{R_N(u,q)/S_N(u)-R_N(0,q)/p_N}{\epsilon^{1/4}}
 \ \Longrightarrow\
 \sqrt{\frac{2(1-p)}{\pi p}}\,
 \big[W(\sqrt u,\Phi(\sqrt2\,q))-\Phi(q)W(\sqrt u,1)\big].}      \tag{2}
$$
The two different normal distribution functions in (2) are essential. The second term centers at the distribution of one date. The covariance of the first term uses two samples which coalesce. Their common location has the narrower Gaussian law in this limit.

The assertions hold on the full octave and also under conditioning of the sampled $x$ on $\mathcal A$. We do not know that $p<1$, or that $p=1$. The limits in (1)–(2) vanish when $p=1$. Centering at the actual initial distribution avoids any hypothesis on the time needed to reach 1 after a first visit to a small integer.

**Inputs and status.** We use [The process of conditional clocks](prefix-process.md), PP §§2–3, 7–8, [Integer flow](integer-flow.md), IF §§1–3, [Joint projection](joint-projection.md), JP, [Averaging over powers of three](fan-mixing.md), FM §8 with [Arbitrary logarithmic accuracy](fan-rates.md), FR (3), and the finite comparison in [Coalescing Brownian motions](list-arratia.md), LA §§1–2. We use the scalar estimates of [Record cuts](record-cuts.md), RC, [Minimum local time](minimum-local-time.md), ML, and [An exact gauge](terminal-gauge-exact.md), TGE (3). Further references below specify the exact inputs. The new estimates here and in the companion manuscripts are paper arguments without independent formal verification.

## 1. Other marks and the two smaller fluctuation scales

### 1.1. Terminal marks

Use any finite family of bounded real marks $g_i(x)$ of the following types, including products and linear combinations.

* A bounded function of $m(x)$.
* A bounded function of the first member reached of a fixed finite set $E\subset\mathbb N_{>0}$, with a separate value on nonentry. On entry through $a$ at date $k$ this function may also depend in a Lipschitz way on $x3^{u_k}2^{-k}\in[0,a]$, as in PP (2).

Write $\Sigma_{ij}=\lim_N\operatorname{Cov}(g_i(x),g_j(x))$. These limits exist by §2. For a mark $g$ define the conditional subdistribution
$$
       R_{N,g}(u,q)=\mathbb E[g(x){\bf1}_{G_N(x)\le q}\mid P(u)] .
$$
Signed functions are allowed. For $G_N$ one may also use either of the coordinates
$$
 \frac{2\sigma^{3/2}}{\sqrt N}\big(u_\tau-N/(2\sigma)\big),
 \qquad \frac{2\sigma^{3/2}}{(1+\gamma)\sqrt N}
                      \big(\tau+u_\tau-3N/(2\sigma)\big).       \tag{3}
$$
The choices may be different for different tests. For a mark supported on entry into $E$, the corresponding clocks at that entry can replace the minimum clocks.

**Theorem 1.** For each fixed $D>0$, if $\epsilon\ge(\log N)^{-D}$ and $\epsilon\to0$, then jointly over the indicated family (1) becomes
$$
  \frac{R_{N,g_i}(u,q)-R_{N,g_i}(0,q)}{\epsilon^{1/4}}
             \ \Longrightarrow\ \sqrt{2/\pi}\,
                   W_i(\sqrt u,\Phi(\sqrt2\,q)),                 \tag{4}
$$
where the centered Gaussian sheets have covariances
$$
 \mathbb E W_i(s,y)W_j(t,z)=\Sigma_{ij}\min(s,t)\min(y,z).
$$
The uniform topology is as in (1). Equivalently use the step functions in the supremum metric, or continuous interpolants with error vanishing in probability. In particular the unmarked distribution, $g=1$, has zero limit at this scale. At $q=+\infty$ and $g={\bf1}_{\mathcal A}$ the center $p_N$ may be replaced by $p$, by [Density rate](density-rate.md), DR (3).

### 1.2. Unmarked passage dates

Fix $\alpha>0$ and let $N^\alpha\le V_N\le2^{N^{1/3}}$. Define $\tau_V$ as the first date at which the value is at most $V_N$. Use $Z_N$ for the normalized variable defined as $G_N$ or as either coordinate of (3), now with $\tau_V$ in place of $\tau$. On nonentry set $Z_N=0$. Put
$$
 H_N(u,q)=\Pr(Z_N\le q\mid P(u)),\qquad
 D_N(u,f)=\mathbb E[f(Z_N)\mid P(u)] .
$$
The choice of normalization and threshold sequence may be made separately in a finite family.

**Theorem 2.** For some $\delta_\alpha>0$, if $\epsilon\ge N^{-\delta_\alpha}$ and $\epsilon\to0$, then jointly for any fixed finite list of real $q$ and real $C^1$ functions $f$ with compactly supported derivative,
$$
 \boxed{\begin{split}
 \epsilon^{-1/2}(H_N(u,q)-\Phi(q))&\Longrightarrow\varphi(q) B_q(u),\\
 \epsilon^{-3/4}(D_N(u,f)-\textstyle\int f\varphi)
                         &\Longrightarrow \mathcal B_f(u^{3/2}).
 \end{split}}                                                    \tag{5}
$$
Use uniform convergence in law on compact $u$-intervals. The $B_q$ are standard Brownian motions, independent for distinct fixed thresholds, and $\mathcal B$ is an independent Brownian vector with covariance per unit time
$$
             \mathcal D(f,g)=\frac8{3\sqrt\pi}
                              \int f'(z)g'(z)\varphi(z)^2\,dz .
$$
Repeated thresholds use the same motion. In the range of (4) the two theorems hold jointly, with the sheets independent of (5). No uniformity over a continuum of thresholds is asserted in (5).

There is a version for the **actual** minimum clocks. For the first failing record set $\mathcal V$ of ML §2.1, put
$$
  b_N=\sum_{v\in\mathcal V}\frac{(1+\log_2 v)^2}{v}
                          \min(1,\tau(v)/\sqrt N).
                                                                    \tag{6}
$$
Then $b_N\to0$. In the first line of (5) the actual minimum clocks are allowed if $b_N=o(\epsilon^{1/2})$, and in the second if $b_N=o(\epsilon^{3/4})$. This gives a simultaneous limit even without a quantitative bound on the small-start delays, for example by taking $\epsilon=\max(N^{-\delta_\alpha},b_N)$. Theorems 1 and 2 for the first passage do not require any additional condition on (6).

The argument needs quantitative joint estimates on **at most four** sample completions at a time. The number of completions of a prefix can be exponentially large. Using all the moments of the rescaled conditional law would require a rate uniform in arbitrarily high moment orders. We instead identify the quadratic variation of a limiting martingale from mixed moments through degree four.


## 2. Cutting off the last part of the orbit without bounding its length

Take $A_N=\lfloor N^\kappa\rfloor$ with $0<\kappa<c_*/4$, where $c_*$ is the threshold exponent in FR (1)–(3). The first member reached of $[1,A_N]$ is denoted by $b$, with an extra symbol for failure. Write $\lambda_N$ for the **natural** law of this first member, treating $A_N$ as fixed when taking the natural limit. DR (3) gives a power saving in total variation between this law and the actual octave law, uniformly in the threshold here. The mass of failure in either law is $O(A_N^{-c})$ by ML (8), since failure requires the global minimum to exceed $A_N$.

At a finite entrance $b$, evaluate each $g_i$ on the integer $b$, giving $g_i^N(b)$. Use zero at failure. The minimum from $b$ is the global minimum of the original start. The fixed entrance types are also unchanged once $A_N\ge\max E$. For the continuous part of the mark, the product of odd-step correction factors before the first passage to $b$ differs from one by $O(A_N^{-c})$ by [All dates](all-dates.md), AD §8. Indeed these earlier inputs are distinct, exceed $A_N$, and the sum of their reciprocals is $O(A_N^{-c})$. Thus all marks and their fixed products have $L^1$ approximation error $O(N^{-c'})$ for some $c'>0$. The same argument with a fixed large threshold $A$ followed by $A\to\infty$ proves existence of their limiting moments. In particular
$$
                 \operatorname{Cov}_{\lambda_N}(g_i^N,g_j^N)
                                   \longrightarrow\Sigma_{ij}. \tag{7}
$$

For the shortcut date put $d_N(b)=2\sigma^{3/2}\tau(b)/(\gamma\sqrt N)$. Use the analogous shift for (3), using the spent odd or ordinary count of $b$ and the corresponding multiplier in that display. At failure use zero. On entry, the exact normalized minimum clock is the normalized passage clock plus $d_N(b)$. For a test timed at entry into a fixed $E$, this identity is used with the minimum clock and the bounded difference described below. Moreover
$$
                        d_N(b)\longrightarrow0
                       \quad\text{in }\lambda_N\text{-probability}. \tag{8}
$$
To see this at the original input, fix $D$. Outside an event of probability $O(D^{-c})$, the first failing record $v$ of ML §2.1 is at most $D$. For $A_N\ge D$ the first entrance $b$ precedes or equals that record, since $v$ itself is below the threshold. From $b$ to $v$ the record stages take at most $C\log(2A_N)$ steps by RC §2, cutting the last stage at $v$. The remaining delay is at most $\max_{v\le D}\tau(v)<\infty$. The odd and ordinary clocks add at most twice the total delay. First take $N\to\infty$ and then $D\to\infty$. The scalar comparison with $\lambda_N$ proves (8). This reasoning gives no polynomial rate in (8). On a path entering a fixed $E$, the first entry and the first minimum differ by at most a constant depending on $E$. If the entry occurs first, its future starts from $E$. If the minimum occurs first, its value is at most $\max E$, and among those finitely many values only the ones later reaching $E$ matter. This also bounds the differences of the other two clocks.

### 2.1. Passage after the common cut

Use PP §2 with common final cut
$$
 t_*=\lfloor N/\sigma-N^{3/4}\rfloor,\quad H_*=N-\sigma t_*,
                         \quad f_*=\lfloor H_*/4\rfloor .
$$
If the absolute count there is $a$, set
$$
         z(a)=\frac{2\sqrt\sigma}{\sqrt N}(a-t_*/2),
         \qquad H(a)=H_*+\gamma(a-t_*/2).
$$
On the good histories of PP the individual fresh positions are sampled on translates of $[2^{H(a)},2^{H(a)+1})$ in an odd progression. Both the logarithm of the step and the logarithm of two plus the absolute translation are $O(N^{3/5})$, while $H(a)\asymp N^{3/4}$. For any of the passage thresholds of Theorem 2, or $A_N$, conditionally on this history,
$$
        \Pr\{|Z_N-z(a)|>N^{-1/16}\ \text{or nonentry}\}
                                     \ll_\alpha N^{-c}             \tag{9}
$$
for some $c>0$. The clock of the fresh position is augmented by $t_*$ steps and $a$ odds, as in IF (6).

Indeed the translation costs exponentially little by interval lengths. The first $\lfloor H(a)/8\rfloor$ values all exceed the threshold by halving. Remove the odd class for this single marginal by [Integer clocks](integer-clocks.md), IC (34a), with error $O(N^{-10})$, retaining time and count at passage and allowing failure. In the full octave TGE (3) with $n$ nearest to $H(a)$ and $w=\log N$ gives passage to $2^{n^{1/4}}$ at date $H(a)/\sigma+O(\sqrt{H(a)}\log N)$ outside an error smaller than any inverse power. Moving between this and the desired threshold costs $O(N^{1/3})$ further or fewer steps except on an event of probability $O_\alpha(N^{-c})$. In fact if the first failing record is below both thresholds, each intervening stage passes the descent test until the lower threshold is reached, and the sum of their lengths is $O(1+\log_2\max(V_N,2^{n^{1/4}}))$. Apply ML (8) to the complementary event. At a first crossing the value lies between half the threshold and the threshold, and AD §8 gives
$$
           k-\gamma u_k=H(a)-\log_2 V_N+O(1)
$$
for the remaining passage clock. These estimates, with $2\sigma+\gamma=2$, yield (9) since $N^{-1/8}\log N=o(N^{-1/16})$. The same proof applies with $A_N$ in place of $V_N$.

All these passage tests can be read from the delayed observation of IF (1). For the fresh positions halving suffices up to $f_*$. For the original sample use IF (4) and the uniform full-octave marginal law of each completion. Thus passage data, the first small member $b$, and any tests of its **entire** continuation are legitimate observations. We only use (9) for the time before $b$ or another indicated threshold.

### 2.2. Replacing a passage by the actual minimum in (5)

The sum of the weights in (6) is finite by ML (8). Dominated convergence gives $b_N\to0$. We check a comparison in the original octave, uniformly in the threshold $q$ in the distribution function. Let $v$ be the first failing record and put $L_v=1+\log_2 v$. Outside a set of probability $O(e^{-cN})$, for each $v\le 2^{c_0N}$ and each specified integer shortcut date $s'$ to that record, the probability of that pair is at most
$$
                          C L_v^2/(v\sqrt N).                  \tag{10}
$$
Here the exception is a single set for all the pairs. This is ML §2.3 before the summation over $v$, with $Q=1,\ c=2$ there. The same bound holds for the ordinary date by using $c=3$. For the odd count $d'$ alone, (10) of ML gives only a bounded number of possible $s'$ for fixed $v,d'$ and the octave. The probability bound $CL_v^2/v$ without prescribing any date is ML (8).

When $v\le V_N$, the first passage precedes or equals that record. Between them the three unnormalized clocks differ by at most $C(1+\log_2 V_N)$ by RC §2, and the remaining contribution from $v$ is at most $2\tau(v)$. If the two threshold tests differ, the date at the record lies in an interval of length at most $C(1+\log_2 V_N+\tau(v))$ about the specified date. Apply (10) and the unrestricted bound, then sum. Values $v>V_N$ cost $O_\alpha(N^{-c})$ by ML (8). Thus for a fixed bounded Lipschitz function or a half-line indicator $F$, uniformly in the half-line,
$$
 \mathbb E|F(G_N)-F(Z_N)|\ll_{F,\alpha} N^{-c}+b_N               \tag{11}
$$
with matching clock conventions. For Lipschitz tests the unrestricted bound alone suffices. The nonnegative martingale of conditional expectations of the absolute difference controls the supremum over $u$ by Doob's weak $L^1$ inequality. This proves the replacement claims following (6) once (5) is established.


## 3. A quantitative comparison for a fixed number of samples

For a fixed list of times $u_i\in[0,U]$, take at most four samples in total, independently given all the observed prefixes, using the indicated prefix for each draw. The product of conditional averages at these times has expectation equal to the product test on these samples, averaged over the experiment. Repeated times use independent samples as well.

The continuous experiment is that of PP §§2–3 at times $s_i=\epsilon u_i$. Insert an independent $N(0,1-s_i)$ point at time $-s_i$ for each sample and evolve by coalescing standard Brownian motions to time zero. Equivalently use the conditional measures $\mu_{s_i}$ of PP (4), independently given the whole flow. At positive times give the **same** mark $b_z\sim\lambda_N$ to all occurrences of an output location $z$, independently at distinct locations and independently of the unmarked flow. Samples at time zero are independent standard normals with their own independent marks.

The test for a passage in (5) uses the Brownian output $z$. The test for $R_{N,g_i}$ uses
$$
            g_i^N(b_z){\bf1}_{z+d_{N,i}(b_z)\le q}.              \tag{12}
$$
The shifts are from §2 for the corresponding clock. This is a triangular array, with the actual residual delay retained as part of the mark.

**Lemma 1.** Suppose $\epsilon\ge N^{-1/64}$, $\epsilon\to0$. The expectation of any product of at most four tests in (5) differs from its continuous counterpart by $O(N^{-c_\alpha})$, with $c_\alpha>0$. With any of the tests of (4) included the bound is $O_a((\log N)^{-a})$ for every fixed $a>0$. These bounds are uniform in all thresholds, including moving thresholds, for a fixed list of times and a fixed finite family of marks and smooth tests. Constants can depend on the distinct positive times and their spacings. The exponents need no such dependence.

### 3.1. Prefix comparison and the count vector

For completeness we check the power margins in PP §2. For the distinct positive times in increasing order put
$$
 h_i=\lfloor N\epsilon u_i\rfloor,\quad r_i=N-h_i,\quad
 S_i=\lfloor r_i/\sigma-r_i^{3/4}\rfloor,\quad h_0=0,\quad S_0=t_*.
$$
All $r_i\asymp N$ and $S_{i-1}-S_i\gg\epsilon N$. The one-input comparisons to $S_i$ cost $O(N^{-c})$ by IF (1) with width $r_i$, uniformly in the fixed prefix as in FM §2. Their observation delays are $O(N^{3/4})=o(\epsilon N)$. The new count is $\operatorname{Bin}(S_i,1/2)$ and the new integer in PP (8) is uniform given the count. On integrating out $h_i-h_{i-1}$ bits take the overall least count as reference, in PP (9). The replacement of the other positions by the corresponding powers of three times this reference costs
$$
                    O(N^{-1/8}\epsilon^{-1/2})
$$
per sample. Indeed in PP §2.2 use $\lfloor c\epsilon N\rfloor$ bits, with $c$ small compared to all positive gaps in the $u_i$. The log lengths of the combined intervals exceed this number by a positive multiple of $\epsilon N$, while the log sizes of all displacements are $O(N^{3/4})$ on good histories. The JP (3) estimate at fixed displacement is multiplied, before summing, by the bound $2/D_i(a_*)$ on each conditional atom of the other reference displacement. Its possible interval has length at most $2D_i(a_*)+1$. Thus there is no conditioning of JP on a selected value of the reference.

Use IF §§2.2–2.4 up to the next insertion or $t_*$. As in PP §2.3 the terminal width exponent on each such segment is $\asymp N^{3/4}$, all comparison lengths are $\gg N^{3/4}$, and the good initial exponents and logarithmic offset bounds are $O(N^{11/20})$. The $O(\log N)$ uses of JP (1) on each segment still give a fixed power saving. The exceptional histories have probability smaller than any inverse power by the maximal sign bound and JP (2). The relative state before each new insertion and the absolute observations after the delay are preserved in the comparison. In the fair experiment all positions have zero relative offsets just after combining each group. New counts are independent binomials, and each segment uses fresh common fair bits. At $t_*$ a fresh reference is used only after the relative state has been generated.

In the coordinates $z(a)$, with the current date substituted for $t_*$ at intermediate times, the vector of final counts is within $O(N^{-c})$ in $W_1$ of the stated Brownian vector in the fair experiment. Here $W_1$ uses the sum norm. To verify it on a segment of length $l\gg\epsilon N$, condition on the incoming counts, treating the offsets as zero. The initial gaps are $O(N)\le l^2$ for large $N$. In the normalization by $\sqrt l$ for sign increments, the deletion and block proof LA §§2.3–2.4 costs $O(l^{-1/160})$. In detail, at a first tie the linear terms cancel and the two corrections are at most $2^{l^{1/4}}$ except with exponentially small probability in a power of $l$, by JP (2) summed over dates. The conditional expected terminal count gap after such a tie is $O(l^{1/8})$ by [Universal return law](shift-entrance.md), SE §§1–2. Sum over the finitely many possible deletion links as in LA §2.3. For the auxiliary system deleting at ties, apply LA (9), (12)–(13) with blocks of length $\lfloor l^{63/64}\rfloor$ and time horizon $l$. [Pair activity](shift-collisions.md), CL (1), (16) apply uniformly to all initial gaps on every full block, since these gaps are bounded by a fixed power of the block length. The sum of the expected probabilities of a new deletion over all blocks is bounded by the number of representatives. The comparison is thus uniform also at zero incoming gaps, which merge immediately in the auxiliary process.

The factor converting the segment estimate to our coordinates is $\sqrt{\sigma l/N}=O(1)$. Each incoming binomial has a Gaussian approximation in $W_1$ with power saving, for instance by LA §2.1 in one dimension. Replacing its variance $\sigma S_i/N$ by $1-s_i$ and each time length $\sigma(S_{i-1}-S_i)/N$ by $s_i-s_{i-1}$ costs $O(N^{-1/8})$ in these tests by the marginal variance bound. The coalescing semigroup contracts $W_1$ by the common ordered coupling of LA §1. Hence summing the finitely many errors proves the assertion.

### 3.2. Keeping the equality partition

We need a quantitative bound on small **nonzero** distances. Condition at the start of the last segment of length $l\gg\epsilon N$. For two counts of initial distance $j$ the chance of no tie is $\operatorname{erf}(j/\sqrt l)+O(l^{-1/16})$ by CL (16), with zero probability at $j=0$. The probability of a first tie in the last $\lceil l^{3/4}\rceil$ steps is $O(l^{-1/16})$ by subtraction, using the boundedness of $y e^{-y^2}$. At earlier first ties the failure probability for equality of the actual labels at the endpoint is $O(l^{-1/4})$ by JP (2), (3) with the same correction cutoff as above. Thus the probability of final label equality is within $O(l^{-1/16})$ of the corresponding Brownian meeting probability conditional on the starting counts.

The nonzero Brownian distance, in sign units normalized by $\sqrt l$, has probability $O(v)$ of lying in $(0,2v]$ uniformly in the starting gap, by the independent Gaussian density before meeting. Apply the segment $W_1$ bound to the function of distance which equals one up to $v$, vanishes after $2v$ and is linear between them. Subtract the probability of label equality. For distinct labels with sign distance at most $v\sqrt l$ the resulting bound is
$$
                    O(v+l^{-1/160}/v+l^{-1/16}).
$$
Taking $v=l^{-1/400}$ covers every absolute count gap at most $N^{7/16}$, since $l\gg N^{63/64}$. This proves the separation needed below.

For the global comparison, apply the segment estimates of §3.1 also in coordinates divided by $\sqrt\epsilon$. In those units the $W_1$ errors from the transitions are still $O(l^{-1/160})$ times bounded factors since all the segment lengths are comparable to $\epsilon N$. The new count errors are $O(N^{-1/64}/\sqrt\epsilon)$ by LA §2.1, and the variance and time errors cost $O(N^{-1/8}/\sqrt\epsilon)$, still powers of $N^{-1}$. By contraction, the vector entering the last segment is coupled with a power saving in these units. The last Brownian pair meeting probability is uniformly Lipschitz in these coordinates since the last duration is bounded below in the new units. Its dependence on the length costs at most the relative time error times an absolute constant. The conditional meeting estimate above thus gives the global two-point meeting probability with a power error for every pair.

In the limiting experiment the unconditional chance of a nonzero final distance at most $v$ is $O(v)$ in the original normalized coordinates, since before meeting a pair has the corresponding independent standard normal endpoints. Subtract the just established probability of equality from the global two-point ramp estimate, with $v=N^{-c'}$ and $c'$ small enough. With probability $1-O(N^{-c''})$ neither system has distinct labels at distance at most $2v$ and the two vectors are within $v/2$ in the sum norm. Their partitions then agree. This proves the claim, including the possibility of equal counts but unequal finite labels. Samples at time zero can be treated separately, with independent laws and no shared marks. The partition here is only used within the positive-time component. Independence of the time-zero observations follows directly from the use of fresh completions of the empty prefix.


### 3.3. Tests on the common future

For the passage tests, use (9). Crossing a prescribed threshold when changing a count by at most $N^{-1/16}$ in normalized units requires a coordinate within that distance of the threshold. Its probability has a power bound by the global coupling and the bounded standard normal density. Smooth tests have bounded derivative. This proves the first assertion of Lemma 1, including uniformity in $q$.

For (12), condition on the fair relative state at $t_*$, with the good bounds of §2.1 and all distinct labels at count distances greater than $N^{7/16}$. Equal labels give one and the same $b$. Use a single representative of each label. FM (3) and the argument of FM §7.1 compare their entrance marks to those for
$$
      \lfloor 2^H3^{j_i}z\rfloor,\qquad
      H=N-t_*+\gamma\lfloor t_*/2\rfloor,\qquad
      j_i=a_i-\lfloor t_*/2\rfloor
$$
with a common fresh uniform $z\in[1,2)$. The probability cost is $O(\sqrt{N^{3/5}/H})$, since all early positions used in the offset comparison exceed $A_N$. Here $H\asymp N^{3/4}$, $|j_i|\le H^{9/10}$ and the squared separations divided by $H$ are at least $c N^{1/8}$. For any bounded product test of the marks $b$, with a single factor for each distinct representative, FR (3) therefore gives an error $O_a((\log N)^{-a})$ on replacing them by independent variables of law $\lambda_N$. Each factor can depend on all the fixed counts and on $N$, because it is a test of the first entrant and is invariant above $A_N$. Products within one class use the same $b$ and form one such factor. In particular the error has no multiplier depending on the number of possible $b$.

Use (9) to replace the true threshold coordinate by $z(a_i)+d_{N,i}(b)$. The probability of a change is bounded by the probability of lying in a band of width $O(N^{-1/16})$ about $q$, plus the error of (9) and nonentry into the small set. This band test itself is a permitted factor given the counts. After the mark replacement, each individual $b$ has law $\lambda_N$ independent of its count, so the bound for ordinary thresholds applies by conditioning on $b$, uniformly in the shift. The same argument handles the bounded changes in raw dates for entry into a fixed set. The $L^1$ error for the mark value was handled in §2 on the original marginal. Finally couple the partitions and the counts by §§3.1–3.2, assigning identical independent marks on matching classes. Use the conditional normal band bound once again. At $u=0$ an independent sample has the law of one sample from any of the positive times before observing the prefix. Its single-coordinate expectation is covered by the same estimates. This proves Lemma 1. $\square$

## 4. Gaussian limits and moment bounds in the continuous experiment

Write $p_z(s)=\mu_s(\{z\})$ for the named masses of PP, with value zero at time zero. For bounded real $a(z)$, put
$$
                 A_a(s,t)=\sum_z p_z(s)p_z(t)a(z).
$$
All the bounds below are uniform for $|a|\le1$. If $0<s\le t\le\epsilon U$, the martingale property of each named mass from time $s$ gives $\mathbb E A_a(s,t)=\mathbb E A_a(s,s)$. For the latter use two independent insertions at $-s$. The probability of meeting is $(2/\pi)\arcsin\sqrt s$ by PP (15). The initial average of the two locations is $N(0,(1-s)/2)$, independent of the difference. Until meeting, the Brownian average has variance rate $1/2$, independently of the difference. Given the meeting time $r\le s$ measured from insertion, the common endpoint thus has centered normal law of variance $(1-s)/2+r/2+s-r=(1+s-r)/2$. Consequently, uniformly over these functions,
$$
 \begin{split}
 \mathbb E A_a(s,t)
     &=\frac{4\sqrt s}{\sqrt\pi}
                 \int a(z)\varphi(z)^2\,dz +O(s^{3/2}),\\
 |\mathbb E A_a(s,t)|&\le C\sqrt s\int |a(z)|\varphi(z)\,dz .
 \end{split}                                                       \tag{13}
$$
Indeed these variances differ from $1/2$ by at most $s/2$, the normal densities vary in $L^1$ at rate $O(s)$, and all are bounded by a fixed multiple of $\varphi$ for $s\le1/2$.

As in PP §7.1, with $R=\sqrt\epsilon\log(1/\epsilon)$,
$$
   \operatorname{Var} A_a(s,t)\ll_U R^3,\qquad
   \mathbb E\sum_z p_z(s)^4\ll_U R^3,\qquad
   \mathbb E\sum_z p_z(s)^3\ll_U R^2.                           \tag{14}
$$
For the first estimate couple a joint system of four starts to two independent pairs until the first cross meeting. Outside probability smaller than every power of $\epsilon$ all displacements in both systems stay below $R$. For the weighted products to differ there must be a cross meeting and both internal pair equalities in at least one system. These give a connected graph on the four initial positions with edge lengths at most $2R$. Its probability is $O(R^3)$ since the independent starting densities are bounded. This works even if the weights are discontinuous, because the two systems coincide until a cross meeting. The other two assertions use the same connectedness estimate with all samples at one location.

For later use,
$$
                      \mathbb E A_1(s,s)^3\ll s^{3/2}.          \tag{15}
$$
Insert six independent starts and require the three specified pairs to meet. Given the starting points, bound the expectation of the three indicators by the product of the three meeting probabilities to power $1/3$ by Hölder. The two-point marginal has its usual law even in the larger system. Each factor is at most $C\exp(-c|z_i-z_j|^2/s)$, integrating to $O(\sqrt s)$ for that pair. This proves (15).

### 4.1. The mark terms

For a test (12) with fixed $i,q$ put $H(z,b)=g_i^N(b){\bf1}_{z+d_{N,i}(b)\le q}$ and $\bar H(z)=\mathbb E_{\lambda_N}H(z,b)$. The corresponding centered statistic at time $s>0$ is the sum of
$$
 \sum_z p_z(s)\big(H(z,b_z)-\bar H(z)\big),\qquad
                   (\mu_s-\mu_0)\bar H .                        \tag{16}
$$
At zero both parts are defined to be zero. The second has $L^6$ norm $O(\sqrt s)$ uniformly in $N,q$. In fact (4) of PP at a single threshold has that bound for its increment from zero by bounded spatial and time derivatives of $\Phi(x/\sqrt{1-s})$ for $s\le1/2$. The formula holds at each deterministic real threshold by one-sided approximation. Integrate over $b$, using the uniform bound on $g_i$.

Conditioned on the unmarked flow, the first term in (16) is a sum of independent centered bounded marks. Its sixth moment is at most $C A_1(s,s)^3$ conditionally, by expanding and retaining only indices of multiplicity at least two. Thus its scaled sixth moment after division by $\epsilon^{1/4}$ is bounded by (15). For two tests $H,H'$ let
$$
                      a_N(z)=\operatorname{Cov}_{\lambda_N}
                                       (H(z,b),H'(z,b)).
$$
Equations (7)–(8) show $a_N(z)\to\Sigma_{ij}{\bf1}_{z\le\min(q,q')}$ at all points other than finite thresholds, also when the two residual shifts are different. By (13)–(14), the conditional covariance of the scaled sums at $s=\epsilon u,t=\epsilon v$ converges in probability to
$$
        \frac2\pi\sqrt{\min(u,v)}\,\Sigma_{ij}
                                  \Phi(\sqrt2\min(q,q')).       \tag{17}
$$
The factor follows from integrating $\varphi^2$. Also $\epsilon^{-1/4}\max_z p_z(s)\to0$ in probability by the last estimate of (14). The conditional characteristic function expansion of PP §7.2 now gives the finite-dimensional Gaussian limits (4), independently of any jointly convergent list of unmarked statistics. Indeed the Taylor remainder for a scalar combination is bounded by a constant times the largest scaled coefficient times the sum of their squares. The latter is tight by (13). The second term of (16) vanishes at this scale. The sixth-moment estimates show uniform integrability of all products through degree four.


### 4.2. The unmarked terms

In the continuous experiment the fixed threshold variables $F_s(q)=\mu_s((-\infty,q])$ and smooth averages $\mu_s f$ are continuous martingales. For the threshold variables their bracket rates at $s<1/2$ are
$$
       \varphi_{1-s}(X_s(q))\varphi_{1-s}(X_s(r))
                                {\bf1}_{X_s(q)=X_s(r)},
$$
where $X$ is the backward system in PP (4) and $\varphi_v$ denotes the centered normal density of variance $v$. One can include the finite list of real $q$'s in its countable starting set. Itô's formula gives the display. The diagonal rates converge at zero to $\varphi(q)^2$ and for distinct thresholds the rates vanish until a strictly positive meeting time almost surely. For the smooth terms, PP (20)–(21) give convergence of the scaled brackets uniformly in $L^1$ on compact $u$-intervals to $u^{3/2}\mathcal D(f,g)$. The cross rate between a threshold and a smooth term is obtained by integrating the display against $-f'(r)\,dr$, as in the Riemann sum proof of PP (20). Its mean absolute value is $O_f(\sqrt s)$ since the meeting probability is $\operatorname{erfc}(|r-q|/(2\sqrt s))$. The scaled cross bracket is therefore $O(\epsilon^{1/4})$ in expected supremum. The continuous martingale central limit theorem gives the joint limits in (5), with independence of the two types.

The scaled sixth moments are bounded. For the thresholds this was shown in §4.1. For a smooth term, let $J_s$ be its nonnegative bracket rate from PP (20). Expand the third power of its double integral. Hölder applied to the three pair equalities, as in (15), and integration of the bounded derivative factors over their compact support yield $\mathbb E J_s^3\ll_f s^{3/2}$. Hence the bracket up to $\epsilon U$ has third moment $O_{f,U}(\epsilon^{9/2})$ by integration or Hölder in time. The martingale moment inequality of Burkholder, Davis and Gundy gives the required sixth-moment bound. Together with §4.1 this proves convergence of all mixed moments of degree at most four in the continuous experiment.

### 4.3. A bound for a spatial increment

For a fixed mark $g_i$, use the deterministic distribution function
$$
                     L_{N,i}(q)=\mathbb E_{\lambda_N}
                                         \Phi(q-d_{N,i}(b)).
$$
It increases continuously from zero to one, strictly on the real line, and approaches $\Phi$ uniformly by (8). For two ordered thresholds $q<r$ write $\Delta=L_{N,i}(r)-L_{N,i}(q)$. The scaled statistic in (16) at $s=\epsilon U$, taken at $r$ minus its value at $q$, has fourth moment bounded by
$$
             C_U\left(\Delta^2+\sqrt\epsilon\log^3(1/\epsilon)\right).
                                                                    \tag{18}
$$
The second term of (16) has scaled fourth moment $O(\epsilon)$. For the first term let $a(z)=\Pr_{\lambda_N}(q<z+d_{N,i}(b)\le r)$. Its conditional second moment before scaling is at most $C A_a(s,s)$. The fourth moment is at most $C(A_a(s,s)^2+\sum_z p_z(s)^4)$ by independence and boundedness. In (13) the integral of $a\varphi$ equals $\Delta$. Use (14) and divide the resulting estimate by $\epsilon$ to obtain (18). These bounds also hold for the constant mark one. No estimate on the rate of (8) is used.

## 5. Returning to the discrete filtration

### 5.1. Four moments suffice

On a finite list of $u$'s, scaled mixed moments of order at most four of the discrete processes converge to the Gaussian mixed moments just obtained. Indeed expand the products of centered conditional expectations as products of at most four independent completions, with deterministic centers. Lemma 1 gives error at most a constant times
$$
  \epsilon^{-3}N^{-c_\alpha}\quad\text{for (5) alone},\qquad
  \epsilon^{-3}(\log N)^{-a}\quad\text{for the joint comparison}.
$$
The error from the deterministic centers of (4) has the same estimate, by applying that lemma to one sample. Choose $\delta_\alpha<\min(1/64,c_\alpha/4)$, decreasing it if needed for (11). For (4) and its joint convergence with (5), take $a>5D+1$ in Lemma 1. Any fixed power saving in $N$ suffices for the passage estimates in this range.

For any finite list of the coordinate processes, each is a martingale in the increasing prefix filtration, with a deterministic centering. For each coordinate the limiting second moment of an increment on $[v,u]$ is $V(u)-V(v)$ for a deterministic continuous increasing function $V$ with $V(0)=0$, and the limiting fourth moment is $3(V(u)-V(v))^2$. On a fixed mesh of $[0,U]$ apply Doob's fourth-moment inequality separately on every interval, including the steps from the left endpoint. Sum the resulting probability bounds, let $N\to\infty$, then refine the mesh. The sum of squares of the increments of $V$ tends to zero. This proves tightness with continuous limits, including vanishing jumps on the bit grid.

Every subsequential limit $M$ of the finite vector is a continuous martingale in its own filtration: test increments against bounded continuous functions of finitely many earlier values and pass by bounded second moments. Its initial value vanishes by the convergence of second moments. For any linear combination $Y$ of its coordinates let $V_Y$ denote the variance function for the Gaussian combination specified in (4)–(5). On any fixed partition of $[0,u]$, lower semicontinuity of nonnegative moments and convergence through degree four imply
$$
 \mathbb E\left(\sum_j(\Delta Y_j)^2-V_Y(u)\right)^2
                      \le 2\sum_j(\Delta V_{Y,j})^2 .           \tag{19}
$$
Indeed for the Gaussian combination the increments are independent, giving exactly this right side. The left side is a nonnegative polynomial of degree four in the observed values. Refining shows that the bracket of $Y$ is $V_Y$. Polarization and continuity identify the deterministic bracket matrix. The exponential martingale for any real linear combination now gives the centered Gaussian law with independent increments: on a compact interval the exponential with imaginary argument and deterministic bracket compensation is bounded. This proves joint convergence for the finite list, without inferring a distribution just from its first four moments.

### 5.2. Uniformity over thresholds

Use the coordinate $y=L_{N,i}(q)\in[0,1]$ for each marked subdistribution. In these coordinates let $M_{N,i}(u,y)$ be the left side of (4). Lemma 1 and (18) give, uniformly in $y<z$, at $u=U$,
$$
 \mathbb E|M_{N,i}(U,z)-M_{N,i}(U,y)|^4
   \ll_U (z-y)^2+\sqrt\epsilon\log^3(1/\epsilon)
                             +\epsilon^{-1}(\log N)^{-a}.       \tag{20}
$$
Use a dyadic grid down to spacing $d_N^*\asymp\epsilon^{1/3}$. For intervals of dyadic length $d\ge d_N^*$ the right side is $O_U(d^{4/3})$ since $a>5D+1$. The same holds with the supremum over $u\in[0,U]$ inside the fourth power by Doob's inequality. Thus at each such scale the expected maximum of the adjacent increments, uniformly over $u$, is at most $C_U d^{1/12}$, by summing fourth moments over $1/d$ intervals and taking the fourth root. Summing this geometric bound from a small mesh down to $d_N^*$ controls the modulus on the finest grid: projecting a grid point successively to its lower dyadic ancestors uses at most one increment at each scale, with at most two additional adjacent increments at the starting mesh.

For a nonnegative mark the uncentered conditional subdistribution is monotone. Its initial change across a finest interval is at most
$$
                 C(d_N^*+(\log N)^{-a})
$$
by the one-sample comparison and the definition of $L_{N,i}$. After division by $\epsilon^{1/4}$ this tends to zero. The centered increment inside the interval is consequently bounded by the absolute centered change across that interval and twice the indicated scaled deterministic bound. For signed marks apply this to their positive and negative parts, for which the same proof applies. Equivalently, the small-entrance approximation in §2 commutes with taking these parts up to its stated error, since the two part maps are Lipschitz.

This proves spatial equicontinuity in probability uniformly in $u$. Since $L_{N,i}\to\Phi$ uniformly, the same holds in the fixed compact coordinate $\Phi(q)$. Combine with the finite-list convergence from §5.1 on any fixed spatial grid and then refine. Continuous interpolation on deterministic grids with mesh tending sufficiently slowly to zero gives the equivalent uniform convergence formulation. This proves (4). The assertions of (5) and (11) have already been proved. $\square$

## 6. Conditioning on success

For $g={\bf1}_{\mathcal A}$, $\Sigma=p(1-p)$ and (4) is (1). Uniformly on compact observation intervals, $S_N(u)=p_N+O_{\mathbb P}(\epsilon^{1/4})$, so it is bounded below by $p/2$ with probability tending to one. The initial subdistribution tends uniformly to $p\Phi$ by Lemma 1, (7)–(8) and the bounded normal density. The identity
$$
 \frac{R_N(u,q)}{S_N(u)}-\frac{R_N(0,q)}{p_N}
 =\frac{R_N(u,q)-R_N(0,q)
       -(R_N(0,q)/p_N)(S_N(u)-p_N)}{S_N(u)}
$$
then gives (2). All finite-$N$ statistics above on $[0,U]$ are measurable at $P(U)$. Conditioning the sampled start on success weights their law by $S_N(U)/p_N$, which tends to one in $L^1$ by boundedness and convergence in probability. Thus this conditioning leaves the limits unchanged. The same observation applies to any fixed retained event of the stated mark types with a positive limiting probability.

The spatial limit in (2) has value zero at both ends. At a finite $q$ its variance at time $u$ is
$$
 \frac{2(1-p)}{\pi p}\sqrt u\,
       \big[\Phi(\sqrt2 q)(1-2\Phi(q))+\Phi(q)^2\big].
$$
The formula involves the **initial octave distribution** in the centering at finite $N$. A rate of convergence of individual long delays to their asymptotically negligible contribution was never assumed.

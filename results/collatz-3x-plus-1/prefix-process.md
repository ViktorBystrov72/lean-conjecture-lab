# The process of conditional Collatz clocks as leading bits are revealed

16 December 2026 · Research manuscript

Let $T(2x)=x,\ T(2x+1)=3x+2$, and write $u_k(x)$ for the number of odd inputs before shortcut date $k$. Put $\gamma=\log_2 3,\ \sigma=1-\gamma/2$. Sample an integer $x$ uniformly on $[2^N,2^{N+1})$ and reveal its leading bits in order. At $0\le t\le1$ the observation is
$$
                 h=\lfloor Nt\rfloor,\qquad P_h=\lfloor x2^{h-N}\rfloor.
$$
The bit at position $N$ is always one. Each new bit divides the set of completions into two equal halves.

Here is one consequence for the first arrival at 1. Condition the sampled integer on this arrival. At each $t$ count the fraction of **all** completions of its prefix that first reach 1 with the same pair of clocks as the sampled integer. The entire curve of these fractions converges to a continuous process $Q$. It has the following explicit representation. Take a standard three-dimensional Brownian motion $W$ and an independent standard one-dimensional Brownian motion $B$, both starting at zero, and let $\Phi$ denote the standard normal distribution function. Put
$$
 Z=(W_1^{(1)}-B_1)/\sqrt2,\qquad
 C_t=Z+B_t/\sqrt2,\qquad D_t=|W_t|/\sqrt2 .
$$
Then
$$
 \boxed{\quad Q_t=
 \Phi\!\left(\frac{C_t+D_t}{\sqrt{1-t}}\right)
       -\Phi\!\left(\frac{C_t-D_t}{\sqrt{1-t}}\right)
       \quad(0<t<1),\qquad Q_0=0,\quad Q_1=1 .\quad}            \tag{1}
$$
The sampled normalized date converges jointly to $Z$. Thus the date and the mass process come from the same Brownian motions. Below we also give the joint evolution of the whole conditional distribution, the ranked probabilities of exact labels, and the conditional probability of success.

**Scope.** We use the individual comparisons from [Integer Arratia](integer-arratia.md), IA §§1–4, the nested comparison of [Terminal process](terminal-process.md), TP §2, the late comparison [Integer flow](integer-flow.md), IF (1), (4)–(6), [Joint projection](joint-projection.md), JP, and the stopped comparison [List error](list-error.md), LE (5). Joint marks use [Averaging over powers of three](fan-mixing.md), FM (3), (15), the scalar entrance measures of [All dates](all-dates.md), AD, and the minimum law of [Minimum local time](minimum-local-time.md), ML. These project inputs are research manuscripts without independent formal verification here. The argument does not determine the density of arrival at one.

## 1. Statements and the limiting random probability measures

### 1.1. Clocks, marks and conditional masses

Every positive integer has a global minimum $m(x)=\min_{j\ge0}T^j x$, first attained at a finite time $\tau(x)$. This holds also for unbounded orbits. Write $d_*(x)=u_{\tau(x)}(x)$ and
$$
 G_N(x)=\frac{2\sigma^{3/2}}{\gamma\sqrt N}(\tau(x)-N/\sigma).
$$
Fix a nonempty finite set $E$ of positive integers. Our mark $M(x)$ is $\partial$ on nonentry into $E$, and otherwise
$$
 M(x)=(a,Y(x)),\quad
 a=T^k x\text{ at first entry},\qquad d=u_k(x),\qquad Y(x)=x3^d2^{-k}.
$$
Its state space is the disjoint union of $\{\partial\}$ and $\{a\}\times[0,a]$ for $a\in E$. Denote by $\rho$ the probability there given by
$$
 \rho(\{a\}\times dy)=\frac{\nu_{E,a}(dy)}{\sigma\ln2\, y},
 \qquad
 \rho(\{\partial\})=1-\sum_{a\in E}\rho(\{a\}\times[0,a]),         \tag{2}
$$
where $\nu_{E,a}$ is the first-entry measure of AD (2) in the $y=a-B$ coordinate. This is the scalar law in AD (20). We will also use the unmarked version, discarding the mark everywhere.

For a fixed $a\in E$ let $\mathcal A$ mean first entry through $a$, with density $p=\rho(\{a\}\times[0,a])$. Write
$$
 \begin{split}
 \Pi_N(t)&=\mathcal L((G_N(x),M(x))\mid P_h),\\
 S_N(t)&=\Pr(\mathcal A\mid P_h),\\
 w_{N,\ell}(t)&=\Pr(\mathcal A,\ L(x)=\ell\mid P_h).
 \end{split}                                                     \tag{3}
$$
Here $L$ is any one of the exact first-entry labels $k,d,k+d,(k,d)$ on $\mathcal A$. The unmarked convention takes $\mathcal A$ certain, $p=1$, and any one of the first-minimum labels $\tau,d_*,\tau+d_*,(\tau,d_*),(m,\tau,d_*)$. Let $w_N^\downarrow(t)$ be the decreasing rearrangement of the masses, completed with zeros. The sampled mass is $Q_N(t)=w_{N,L(x)}(t)$ on $\mathcal A$, and zero off it. The denominator in (3) is always the number of all completions. In particular $\sum_\ell w_{N,\ell}(t)=S_N(t)$.

### 1.2. A construction on the output line

Start coalescing standard Brownian motions $X_t(q)$ at all rational positions $q$ at time zero. Any finite system evolves independently until meetings, with paths together thereafter. Use the consistent countable construction. For rational $q$ specify distribution functions
$$
 F_t(q)=
 \begin{cases}
 \Phi(X_t(q)/\sqrt{1-t}),&0\le t<1,\\
 {\bf1}_{X_1(q)>0},&t=1 .
 \end{cases}                                                     \tag{4}
$$
The random probability measure with this distribution function is denoted by $\mu_t$. In particular $\mu_0$ is standard normal, and $\mu_1=\delta_{Z_*}$ for a single standard normal $Z_*$. For positive $t$ the measures are purely atomic. Their atoms form a countable collection over all $t>0$, with locations only disappearing as $t$ increases. The masses change continuously away from zero. These facts are proved in §3.

Conditional on the motions, give the distinct atom locations $z$ independent marks $M_z$ with law $\rho$, once for all positive times. Put
$$
 \begin{split}
 \Pi(t)&=\sum_z\mu_t(\{z\})\delta_{(z,M_z)}\quad(t>0),\qquad
 \Pi(0)=\mu_0\otimes\rho,\\
 S(t)&=\Pi(t)(\mathbb R\times(\{a\}\times[0,a])),\qquad
 \mathcal A_*=\{M_{Z_*}\in\{a\}\times[0,a]\}.
 \end{split}                                                     \tag{5}
$$
In the unmarked version $\Pi(t)=\mu_t$, $S(t)=1$, and $\mathcal A_*$ is certain. Write $w^\downarrow(t)$ for the decreasing sequence of masses of the retained atoms, with $w^\downarrow(0)=0$. Let $Q^*(t)=\mu_t(\{Z_*\})$ at positive times, $Q^*(0)=0$.

### 1.3. Process theorem

**Theorem 1.** On the full octave law, jointly,
$$
 \boxed{\begin{split}
  \big(&\Pi_N(\cdot),\, S_N(\cdot),\, w_N^\downarrow(\cdot),\,
               Q_N(\cdot),\, G_N(x),\, M(x)\big)\\
  &\Longrightarrow
   \big(\Pi(\cdot),\, S(\cdot),\, w^\downarrow(\cdot),\,
          {\bf1}_{\mathcal A_*}Q^*(\cdot),\, Z_*,\,M_{Z_*}\big).
 \end{split}}                                                    \tag{6}
$$
Use the weak topology for probability measures, the $\ell^2$ topology for ranked masses on $[0,1]$, and the $\ell^1$ topology for them on every $[a_0,1]$ with $a_0>0$. All process limits are continuous, with convergence in the Skorokhod $J_1$ topology or uniform convergence in law after linear interpolation on the bit grid. On the full interval the ranked sequence cannot in general converge in $\ell^1$, since its limit has zero norm at zero and norm tending to $p$ from positive times.

For $p>0$ one may condition on $\mathcal A$, with limiting conditioning on $\mathcal A_*$. Then $S$ is bounded away from zero on the whole time interval almost surely, with a sample-dependent bound. Hence $Q_N/S_N$ and $w_N^\downarrow/S_N$ converge under this conditioning to their corresponding ratios. The normalized clocks at entry,
$$
 \frac{2\sigma^{3/2}}{\gamma\sqrt N}(k-N/\sigma),\qquad
 \frac{2\sigma^{3/2}}{\sqrt N}(d-N/(2\sigma)),\qquad
 \frac{2\sigma^{3/2}}{(1+\gamma)\sqrt N}(k+d-3N/(2\sigma)),         \tag{7}
$$
may replace $G_N(x)$ there, jointly or separately. The statements hold simultaneously for the finite list of label choices above. A further option on the full law is to pool nonentries through the specified $a$ into a single extra symbol. This adds the mass $1-S_N(t)$ before rearrangement, with limiting mass $1-S(t)$.

**Theorem 2.** The joint law of $(Z_*,Q^*)$ is precisely $(Z,Q)$ of (1). The sampled mark $M_{Z_*}$ is independent of that pair. In particular conditioning on $\mathcal A_*$ does not change it. The curve $Q^*$ is strictly positive at every $t>0$ almost surely.

The single-time laws of (6) are consistent with IA. The two assertions here concern dependence between resolutions of one and the same input.

## 2. Sampling from several nested prefixes

At fixed times $0<t_1<\cdots<t_J\le1$, draw fixed finite numbers of independent uniform completions at the respective prefixes of the same uniform $x$. Conditional on all the prefixes the draws at the different levels are independent. A sample at time one is $x$ itself, so we may include it once and repeat it when needed. We use no conditioning on eventual success in this sampling argument.

**Sampling lemma.** The limiting experiment inserts independent normal points of variance $1-t_i$ and mean zero at time $-t_i$, one for each sample at that level, with the point zero at $t_i=1$. Between insertions the positions follow standard coalescing Brownian motions up to time zero. The normalized minimum clocks converge jointly to the endpoints, together with their partition by exact label equality converging to endpoint equality. Give distinct endpoints independent marks of law $\rho$. The marks and the partition of the retained samples by exact first-entry labels converge jointly to these marks and the restriction of the same endpoint partition. The entry coordinates (7) have the same limits on retention. Samples at time zero can be added as independent normal endpoints with independent marks.

We verify the nested comparison, in particular the observation retained at each change of prefix.

### 2.1. Independent initial segments

Let $h_i=\lfloor Nt_i\rfloor,\ r_i=N-h_i,\ P_i=P_{h_i}$, with $h_0=0,\ P_0=1,\ t_0=0$. For $t_i<1$ put
$$
 S_i=\lfloor r_i/\sigma-r_i^{3/4}\rfloor,\qquad
 D_i(a)=2^{N-h_i-S_i}3^a .
$$
For $t_i=1$ use $S_i=0$ and $D_i(0)=1$. The common last cut and delay are
$$
 T_*=\lfloor N/\sigma-N^{3/4}\rfloor,\qquad
 H_*=N-\sigma T_*,\qquad f_*=\lfloor H_*/4\rfloor.
$$
For large $N$ all successive dates $S_J,\ldots,S_1,T_*$ are separated by fixed positive multiples of $N$. Our only joint observation for the moment is the relative state at $T_*$ and all absolute positions and counts from $T_*+f_*$ onward, as in IF (1). In a group with absolute counts $a_j$ and minimum $a_*$ the relative offsets $c_j$ specify positions $3^{a_j-a_*}X+c_j$ from its minimum reference $X$. The first minimizing index is used throughout. The relative state consists of the counts and offsets and determines exact equality at the cut.

As in IA §1 apply the one-branch comparison IF (1) with width parameter $r_i$, fixed prefix $P_i$ and initial count zero to each sample with $t_i<1$. The interval at elapsed date $s$ with count $a$ is $2^{r_i-s}3^a[P_i,P_i+1)$. The endpoint and length argument of IA §1 works for any positive $P_i$. At $S_i$ use a fresh independent count $a\sim{\rm Bin}(S_i,1/2)$ and uniform integer in
$$
                         D_i(a)[P_i,P_i+1).                    \tag{8}
$$
The absolute observation is preserved only after the delay $\lfloor(r_i-\sigma S_i)/4\rfloor$, well before $T_*$. The error is $o(1)$ in total variation uniformly in the prefixes for our joint observation. Indeed each sample's absolute data after this delay determine its absolute data at the common cut and thereafter, and all these replacements are independent conditional on the prefixes. The possible sample at time one is already the single integer $P_N=x$ at date zero, and needs no replacement.

### 2.2. Combining the groups at a cut

Process the levels in decreasing order of $i$. On reaching $S_i$ the earlier insertions, if any, form one group as above, with reference uniform in (8) at its minimum count, and relative history independent of the prefixes through $P_i$. This follows by induction from §2.3. The new samples are singleton groups in (8), independent of one another and of this reference, given the prefixes and retained history. On good histories all count deviations from $S_i/2$ and all $\log_2(2+|c_j|)$ are $O(N^{11/20})$. The bound follows at each stage from the maximal sign bound and the formula of IF §2.1 for offsets, losing $o(1)$ over the fixed number of stages. Thus for $t_i<1$
$$
             \log_2 D_i(a)=\sigma r_i^{3/4}+O(N^{11/20}).
$$

Let $a_0$ be the overall least count and $X$ the chosen minimum reference. Conditional on the coarser prefix $P_{i-1}$, integrate out the $h_i-h_{i-1}$ intervening bits. The reference is uniform up to an exponentially small total variation error on the integers in
$$
                  2^{N-h_{i-1}-S_i}3^{a_0}
                                [P_{i-1},P_{i-1}+1).           \tag{9}
$$
The component intervals in (8) have cardinalities within one of their common length. For $t_i=1$ the law in (9) is exact because the component lengths are one with integral endpoints. The integer $X$ determines $P_i$.

As in TP §2.3, replace all positions by $3^{a_j-a_0}X$, keeping their counts. For the group containing $X$ the offsets removed are fixed. For another group with minimum $a_*$, its reference differs from $3^{a_*-a_0}X$ by an integer $v$ of modulus at most $D_i(a_*)$, with each conditional atom given $X$ at most $2/D_i(a_*)$. Its member $j$ thus has displacement $3^{a_j-a_*}v+c_j$. Apply JP (3) for each fixed $v$ under the unrestricted reference law (9), using $\lfloor\delta_0 N\rfloor$ low digits with $4\delta_0<\min_i(t_i-t_{i-1})$. The logarithmic displacement is $O(N^{3/4})$, the reference interval has log length $(t_i-t_{i-1})N+O(N^{3/4})$, and the multiplier is odd. Hence the probability of different labels at this delay is $O(N^{-1/8})$. Multiply by the conditional atom bound and sum over $v$, paying only a fixed factor. The selected group needs just the fixed-offset estimate. At $t_i=1$ there is only one sample, with no displacement. By a finite union bound this change preserves all labels at the delay, hence the desired observation, with probability $1-o(1)$. No condition on equality at an earlier insertion has been imposed on the unrestricted test.

### 2.3. Moving to the next prefix and to the terminal cut

For $i>1$ start with (9) and use fair shared bits for the relative process for $l=S_{i-1}-S_i$ steps, then a new independent uniform reference in the interval (8) at level $i-1$, given its new minimum count. This replacement preserves the joint observation up to $o(1)$ in total variation. Here are the parameters for IF §§2.2–2.4, as in TP §2.4. At elapsed date $v\in[0,l]$ the comparison interval is
$$
 2^{N-h_{i-1}-S_i-v}3^{a(v)}[P_{i-1},P_{i-1}+1),
$$
where $a(v)$ is the minimum absolute count. Its log length is
$H(v)+O(N^{11/20})$ on good histories, with
$$
 H(v)=N-h_{i-1}-\sigma(S_i+v)
     =r_{i-1}-\sigma S_{i-1}+\sigma(l-v).
$$
In particular $H(l)\asymp N^{3/4}$. Take the final delay $\lfloor H(l)/4\rfloor$. The comparison lengths of IF (3) are $\gg N^{3/4}$, the preceding piece lengths are at most a small fixed multiple of them, and the exponent and log offset bounds are $O(N^{11/20})$. On each piece the reference slope multiplies the left endpoint and the length by the same number. Discarding the translate and rounding therefore has exponentially small cost, uniformly in $P_{i-1}$. JP (1) with exponent parameter $1/10$ removes the new ternary class at each comparison. The errors sum to $o(1)$ over $O(\log N)$ cuts. The relative state at $S_{i-1}$ is retained, while absolute data are needed only after the new delay. In particular the full observation at $T_*$ and later is allowed.

The relative experiment just generated is independent of all coarser prefixes. Future new samples at those prefixes use only the coarser digits and independent randomness, so can be included in the comparison before changing to the new experiment. This justifies the induction in §2.2. At $i=1$, (9) is the full interval of IF (1) at $S_1$, with zero offsets after the replacement. Apply IF (1) directly to $T_*,f_*$. We have obtained fair common relative evolution between all insertions and a single fresh reference at $T_*$ for the terminal observation. The comparison never requires the original absolute positions at a cut to be uniform.

### 2.4. The Brownian system and marks

In units
$$
                   \frac{2\sqrt\sigma}{\sqrt N}
                               (\text{count}-\text{date}/2)
$$
the new independent binomial counts converge to the specified independent normal positions of variance $1-t_i$. The case $t_i=1$ gives zero. The segment durations in units $N/\sigma$ tend to $t_i-t_{i-1}$. As in IA §3 and TP §2.5, the stopped comparison LE (5) up to the next tie gives independent Brownian motions up to meeting. The first-meeting map for finitely many distinct starting points is almost surely continuous, since a difference crosses immediately at a hit, there is no simultaneous meeting and no meeting exactly at the final time. Iterating the deletion of a tied representative with fresh bits is valid first on compact separated states, then by exhaustion. Incoming independent normal points at a positive-variance insertion do not fall on existing representatives. At each tie the linear terms cancel since the segment starts with zero offsets. JP (2) and a union bound keep the displacement below $2^{N^{1/4}}$ except with negligible probability. With at least $N^{3/4}$ steps remaining in that segment, JP (3) gives conditional failure probability $O(N^{-1/4})$ for actual label equality at its end. Later first ties have probability $o(1)$ by the stopped limit. Thus the normalized counts and the exact finite partition at $T_*$ converge jointly to the stated endpoints and their equality partition.

Each original sample is marginally uniform on the full octave. By IF (4), ML (8) and a finite union bound, with probability $1-o(1)$ all minima are below $2^{H_*/2}$, and no positions up to $T_*+f_*$ are below that threshold. Hence all minimum clocks and first entrances can be read from the delayed observation, adding the spent counts and dates. On entry, computing $Y$ from that delayed state changes it by at most $O_a(N2^{-H_*/2})$ by the odd-step product in AD §8. The same conclusion holds from the fresh cut to the delay in the model, by halving and IF §3.1.

At the fresh cut, for absolute count $a_j$ on a branch, the marginal log size is $H_*+\gamma(a_j-T_*/2)$ up to a bounded error. IF (6) shows that each normalized minimum clock differs by $o_{\mathbb P}(1)$ from its normalized count at the cut. On first entry the same holds for (7), as the minimum and first-entry dates differ by a bound depending on $E$. Indeed whichever occurs first leaves one of a fixed finite set of possible positions, whose relevant continuation time is fixed if the other event occurs. The same bound holds for the odd counts. Thus different limiting classes have different exact clocks with probability tending to one, and within one finite class all later clock data agree. The real mark coordinates in one such class differ by $o_{\mathbb P}(1)$.


We detail the use of FM for the full mark in (2). For a fixed large $A>\max E$, stop at first passage into $[1,A]$ and use the mark computed from the entrant there, or $\partial$ on nonentry. Every bounded test of this approximating mark is invariant under $T$ above $A$ and has a natural mean by AD (20) applied to the finite set $[1,A]\cap\mathbb N$. Its entrance type is exact. On an actual entrance the product of corrections before this passage changes the $Y$ coordinate by $O_a(A^{-\delta})$ uniformly, by the simple-path estimate in AD §8. This is obtained by summing $1/(3y)$ over distinct positions $y>A$ along the initial part of the path. Thus bounded continuous tests of the full mark can be uniformly approximated by these tests, using uniform continuity on each compact component. Their means converge to (2).

Choose one representative of each distinct finite class at the last cut. Outside a set of probability $o(1)$, the counts on these representatives differ by more than $N^{7/16}$ by joint convergence of the counts and equality partition. As in FM §7.1, put $H=N-T_*+\gamma\lfloor T_*/2\rfloor\asymp N^{3/4}$ and $j_i=a_i-\lfloor T_*/2\rfloor$. For the approximating invariant tests, FM (3) removes the offsets and moves the powers inside the floors, giving the inputs $\lfloor2^H3^{j_i} z\rfloor$ with one common uniform $z\in[1,2)$, independent of the fair history. The error is $o(1)$ since the log offset sizes and $|j_i|$ are $O(N^{3/5})$. Now $|j_i|\le H^{9/10}$ for large $N$, and the row gaps divided by $\sqrt H$ tend to infinity. FM (15) gives independent marks on these representatives with the stated limiting means, uniformly by subsequences. Send $A$ to infinity. This proves the joint marked assertion. If only one mark is needed, the marginal marked law of AD §4.4 on the late progression suffices, as in TP §2.5.

A time-zero completion is sampled independently from the original octave. Its limiting clock and mark have the joint product law, also seen by taking a single sample at time one. Independent continuous endpoint coordinates do not tie with the finite list of other endpoints. This proves the sampling lemma. $\square$

## 3. A backward construction of all conditional distributions

For a fixed positive time $a_0$, the paths started at rational points of any bounded interval have only finitely many distinct values at $a_0$ almost surely. Indeed for a finite increasing list the expected number is one plus the sum of the nonmeeting probabilities for neighbors. By reflection each probability is at most a constant times the initial gap divided by $\sqrt{a_0}$. The sum is bounded using the interval length. Increase the finite lists to the rationals in the interval. By coalescence the same partition can only merge thereafter. We take these assertions simultaneously over a countable sequence $a_0\downarrow0$ and over bounded integer windows.

At every fixed rational $q$, rational points approaching it from either side are eventually coalesced with it by each such $a_0$ almost surely. This follows by order and the same two-point estimate. Also $X_t(q)\to\pm\infty$ uniformly in $0\le t\le1$ as integer $q\to\pm\infty$, by the maximal Gaussian tail. For every rational $q$, $X_1(q)\ne0$ almost surely. Consequently (4) extends to a distribution function, with no jumps at rational locations simultaneously for any time. Its values there are continuous in time, including time one. It defines a weakly continuous curve of measures by the distribution function criterion. On $[a_0,1]$, inside each bounded window the possible atom locations are the finite set of boundaries between successive classes at $a_0$. They disappear upon coalescence of adjacent paths, and can also disappear at time one. At each such location the mass is the difference between the two distribution function values at neighboring rational test points on either side. The masses are continuous. The tails outside increasing windows vanish uniformly by the preceding maximal bound. This proves continuity in $\ell^1$ on $[a_0,1]$ using the fixed labels of the atoms at $a_0$. At time one there is just one jump since the values of (4) are zero or one. Its location $Z_*$ is standard normal because $\mathbb E F_1(q)=\Phi(q)$.

For clarity the marks may be assigned at the stages $1,1/2,1/3,\ldots$, adding independent marks only to locations not previously marked. Measurable enumerations in bounded windows can be made by taking the jump locations in order there, using rational adjacent tests. Equivalently one may enumerate atoms at each stage by decreasing mass with an order tie rule. Conditional on the entire motion the marks of the atoms at any given positive $s$ are independent with law $\rho$. This conditional law depends only on their locations at $s$, with no further information about their future.

### 3.1. Duality at several insertion times

We verify the backward interpretation of (4) directly. For finitely many deterministic rational thresholds $q$ the positions $X_t(q)$ give the preimage boundaries of these thresholds for the coalescing system from time $-t$ to zero. What we need is the joint law of the comparisons with these thresholds, allowing different insertion times. One elementary proof uses the nearest-neighbor arrow construction on the integer space-time lattice.

At each site $(j,l)$ with $j+l$ even put an independent arrow to $(j+\epsilon,l+1)$ with equal probabilities for $\epsilon=\pm1$. At a complementary threshold $q$ at time $l+1$, the left preimage of the set of sites strictly below $q$ is the set of sites strictly below $q-\epsilon(q,l)$ at time $l$. This follows by testing the only undecided input $q$. Thus the backward thresholds use the reversed arrows, with symmetric independent increments at distinct sites until meeting. The preimage rule iterates exactly, for any list of starting times and thresholds. Under diffusive scaling the forward and, separately, the backward finite systems converge to coalescing standard Brownian motions. Indeed apply the ordinary invariance principle to independent walks up to meeting and then delete a representative, using the first-contact continuity argument of §2.4. The parity lattice has spacing two at each date, so two paths cannot cross without meeting. Rounding all starting sites and thresholds to their respective lattices causes no change in the limit. The distributional comparison passes to the limit because each forward endpoint and each positive-time threshold location has a continuous marginal. We only need equality in law of the two arrays of comparisons, without a joint limit of the two arrow systems.

Integrating the independent initial positions at each time $-t$ now gives conditional endpoint probabilities (4). The input law is $N(0,1-t)$, or a point at zero for $t=1$. Hence the limiting array of endpoints in the sampling lemma has the law of independent samples from the respective $\mu_t$ given the family of backward motions. Indeed all joint threshold tests agree. This identifies their full joint distribution, including the equality partition as a measurable function of the endpoints. Assigning marks as in (5) therefore gives the corresponding law with exact retention types and marks.


### 3.2. Continuity and the martingale property

For rational $q$, (4) is a bounded martingale in the natural filtration of the backward paths. In fact it is the conditional probability of $X_1(q)>0$. The finite coalescing systems have the Brownian transition law in each coordinate given the past of the whole system. Passing from finite to countably many coordinates follows by testing the past on cylinder events. Thus the masses of rational intervals are martingales.

Fix $a_0>0$ and enumerate the atoms at $a_0$ using the data at $a_0$. Each of their masses remains a martingale up to time one in the filtration enlarged at $a_0$ by these marks. For example isolate each location by a rational interval chosen at $a_0$ containing no other possible location, and use the countable selection of the intervals. The marks add no information on the future of the motions given the paths so far. The entire vector of masses of the retained locations, still indexed by their original names, is a bounded $\ell^2$-valued martingale on $[a_0,1]$ with continuous $\ell^1$ paths. Integrals of fixed bounded continuous tests against $\Pi(t)$ are continuous bounded martingales there, by summation and bounded convergence. In particular $S$ is a martingale.

At zero, weak continuity of $\mu_t$ and atomlessness of $\mu_0$ imply that the largest atom tends to zero almost surely. This follows by partitioning a large compact interval into finitely many intervals of arbitrarily small $\mu_0$-mass and controlling the two tails. Thus $\|w^\downarrow(t)\|_2^2\le\sup_z\mu_t(\{z\})\to0$, and the same upper bound controls $Q^*(t)$. Away from zero their continuity follows from continuity of the named masses, using the contraction of decreasing rearrangement in $\ell^1$ or $\ell^2$. These contractions follow first for finite lists by uncrossing pairs, then by truncation.

For a bounded continuous $f$ on the marked state space, given the paths the variance of $\Pi(t)f$ around $\int \rho(f(z,\cdot))\,\mu_t(dz)$ is at most $\|f\|_\infty^2\sum_z\mu_t(\{z\})^2$. This tends to zero and the conditional mean tends almost surely to $\Pi(0)f$. Convergence thus holds in $L^2$. It holds almost surely as a continuous-time limit at zero as well. For $0<a_0<b$ apply the maximal $L^2$ inequality to $\Pi(t)f-\Pi(0)f$ on $[a_0,b]$, then send $a_0\downarrow0$ and $b\downarrow0$. The mean square of the supremum over $0<t\le b$ is bounded by $4\mathbb E|\Pi(b)f-\Pi(0)f|^2$, which tends to zero. A countable determining family and the uniform tail bound give weak continuity at zero. This proves all path assertions concerning (4)–(5).

## 4. Convergence as processes

### 4.1. Fixed sets of times

For integrals of bounded continuous tests against the measures in (3), their mixed moments, also with a bounded continuous test of the sampled point $(G_N(x),M(x))$, are the sampling averages of §2. The joint laws at finitely many times therefore converge by §3.1 and polynomial approximation on bounded sets. Tightness of the sampled minimum coordinate follows from IF (5). The retained event is both open and closed in the mark variable, including for the sampled point. For integer powers of $Q_N$ add independent completions at the respective times and require that they be retained and have the sampled retained label. This proves the joint convergence also for the sampled mass.

For ranked probabilities, at each time take $m$ additional independent completions and form the empirical masses on the retained labels with denominator $m$, using zero for every omitted label. The expected squared $\ell^2$ error of the named masses given the prefix is
$$
             \frac1m\sum_\ell w_{N,\ell}(1-w_{N,\ell})\le 1/m .
$$
Rearrangement only reduces the error. At positive times the limit satisfies the same bound. At time zero the independent limiting samples are distinct almost surely and the empirical ranked mass has squared norm at most $1/m$. For fixed $m$ the joint convergence of the empirical arrays follows from the sampling lemma, also in combination with the other tests, including the multiple label choices. Let $m\to\infty$. This proves finite-dimensional convergence in all coordinates of (6) with the $\ell^2$ topology for the ranked lists.


### 4.2. Controlling motion between tested times

We use an elementary consequence of martingale inequalities. If $M$ is a Hilbert-space-valued continuous martingale with $\|M\|\le1$ on a compact interval, then along deterministic partitions of mesh tending to zero,
$$
                       \sum_j\mathbb E\|\Delta M_j\|^4\to0.      \tag{8a}
$$
Indeed $\sum_j\|\Delta M_j\|^2$ is bounded in $L^2$. Telescope the squared norm and subtract $2\sum_j\langle M_{j-1},\Delta M_j\rangle$, whose second moment is at most $4\sum_j\mathbb E\|\Delta M_j\|^2\le4$ by orthogonality. Multiply by the squared maximum increment, which tends to zero in $L^2$ by continuity and boundedness. Cauchy–Schwarz proves (8a).

For a fixed test $f$ of absolute value at most one, $M_N(t)=\Pi_N(t)f$ is a bounded martingale on the bit grid. On a deterministic mesh interval $[s,t]$, Doob's fourth-moment inequality bounds the expected fourth power of the largest change from $M_N(s)$ by $(4/3)^4\mathbb E|M_N(t)-M_N(s)|^4$. Sum these bounds over a fixed mesh, pass to the limit by §4.1, then refine the mesh and apply (8a) to the limit. This controls the oscillation in probability, including jumps of the bit-grid paths. Thus every such scalar process is tight with continuous limits. For measure-valued tightness, use a countable family of bounded Lipschitz tests determining weak convergence. The measures are uniformly tight in space in probability simultaneously over all times. Indeed the posterior masses of the sets $\{|G_N|>A\}$ are nonnegative martingales with mean $\Pr(|G_N|>A)$, and the latter tends uniformly to zero as $A\to\infty$ by tightness. Apply the maximal inequality with a summable sequence of tolerances and increasing cutoffs to obtain compact containment. The mark space is compact. On any resulting compact set of probability measures finitely many tests control the weak metric to any prescribed accuracy, proving the desired process tightness. This also gives it for $S_N$.

For the label probabilities keep the **named**, unsorted vector $U_N(t)=(w_{N,\ell}(t))_\ell$, a bounded $\ell^2$ martingale. At fixed positive $s,t$ we have
$$
 \mathbb E\|U_N(t)-U_N(s)\|_2^4
   \longrightarrow \mathbb E\|U(t)-U(s)\|_2^4,                  \tag{9a}
$$
where $U$ uses names from any fixed $a_0\le\min(s,t)$ in §3.2. Indeed expand the square of
$\|U_N(t)\|_2^2+\|U_N(s)\|_2^2-2\langle U_N(t),U_N(s)\rangle$.
Each product in the expansion, apart from its numerical coefficient, is a sampling probability with four independent completions at the indicated prefixes, requiring two specified pairs of retained labels to agree. The two pairs need not differ from one another. The sampling lemma applies to every term. In particular this step uses cross-time equalities, which cannot be recovered just from separate marginal laws of the ranked lists.

Apply the same maximal fourth-moment bound on $[a_0,1]$, with (9a) and (8a) for the continuous named limit of §3.2. This controls the norm of the change of $U_N$ inside each mesh interval. The same estimates control the ranked vector by contraction and $Q_N$ since every single-coordinate difference is bounded by the norm, even when the selected coordinate depends on $x$. At the left endpoint use
$$
 \Pr\left\{\sup_{0\le t\le a_0}\|U_N(t)\|_2>\epsilon\right\}
       \le\epsilon^{-2}\mathbb E\|U_N(a_0)\|_2^2 .
$$
By §4.1 the limit on the right tends to zero as $a_0\downarrow0$. This finishes tightness on the whole interval. The oscillation estimates and finite-dimensional tightness suffice in the separable spaces used here, by piecewise interpolation on a fixed coarse mesh and then refinement. They also show that linear interpolation on the bit grid differs by a vanishing error in probability.

### 4.3. The stronger topology at positive times

At time $a_0>0$ select the names of the $m$ largest retained masses, breaking ties deterministically, and keep those names until time one. The residual total of all omitted masses is a nonnegative martingale on that interval. Its initial expectation tends as $N\to\infty$ to
$$
           \mathbb E\left[S(a_0)-\sum_{j\le m}w^\downarrow_j(a_0)\right],
$$
by §4.1. This tends to zero with $m$, since the limiting distribution at $a_0$ is purely atomic. The maximal inequality now controls the omitted mass uniformly on the interval. At every time the tail after the $m$ largest current masses is no greater than this residual. Consequently truncation of the ranked list to its first $m$ entries has vanishing uniform $\ell^1$ cost in the successive limits. The same follows for the continuous limit, or directly by compactness of its $\ell^1$ path. This proves the $\ell^1$ assertion and the unconditional convergence (6).

The mark at the unique location $Z_*$ at time one has law $\rho$ independent of the entire unmarked motion, by construction. The location $Z_*$ belongs to the positive-mass support at each earlier positive time because the locations only disappear, with this assertion simultaneous on each $[a_0,1]$. Hence $Q^*(t)>0$ for all $t>0$. On $\mathcal A_*$ we have $S(t)\ge Q^*(t)$ there and $S(0)=p>0$. Continuity on the compact interval gives the stated positive random lower bound. Conditioning in (6) is legitimate since the event is a union of mark components with limiting probability $p>0$. Division is now continuous at almost every limiting path so conditioned. Adding the extra symbol is continuous under concatenation and rearrangement. The clock replacements follow from the sampling lemma with the sample at time one. This proves Theorem 1. $\square$


## 5. Law of the mass at the sampled endpoint

Consider the interval $(g,g+v]$ at the output, $v>0$, and set
$$
                  q_t^{g,v}=\mu_t((g,g+v]).
$$
For any fixed positive times $t_i<1$ and bounded continuous $f$, almost surely the intervals containing $Z_*$ shrink to that point uniformly in their position. Hence
$$
 \mathbb E f(Z_*,(Q^*(t_i))_i)=
 \lim_{v\downarrow0}\frac1v\int_{\mathbb R}
 \mathbb E\left[q_1^{g,v} f(g,(q_{t_i}^{g,v})_i)\right]\,dg .    \tag{10}
$$
Indeed $q_1^{g,v}$ is the indicator of $g\in[Z_*-v,Z_*)$ up to endpoints, and each mass of a containing interval is between the mass at $Z_*$ and the mass in its $v$-neighborhood. This proves (10) by bounded convergence.

For each fixed pair of real boundaries one can add them to the countable coalescing system. The rational approximation argument of §3 gives the same values in (4) there almost surely. Until meeting, the center of these two backward paths has law $g+v/2+B_t/\sqrt2$ and their distance has law $L_t^v$, a Brownian motion with variance rate two starting from $v$, absorbed at zero. Before absorption the center and the difference use independent Brownian motions. A meeting before time one gives $q_1^{g,v}=0$, so only the trajectories still separated at one matter. Then $q_1^{g,v}$ indicates that zero lies between the boundaries at time one. For $t<1$, writing $C$ for the center and $l$ for the length, the mass is
$$
       q(t,C,l)=\Phi((C+l/2)/\sqrt{1-t})-
                         \Phi((C-l/2)/\sqrt{1-t}).
$$
Inside (10) integrate first in $g$, for the independent center increments and the absorbed length. The allowed $g$'s form an interval of length $L_1^v$ centered at $-v/2-B_1/\sqrt2$. Equivalently, use weight $L_1^v/v$ and an independent $U$ uniform in $[-1/2,1/2]$, and substitute
$$
       g=-v/2-B_1/\sqrt2+U L_1^v,\qquad
       C_t=(B_t-B_1)/\sqrt2+U L_1^v .                          \tag{11}
$$
The change of order of integration is legitimate since $\mathbb E L_1^v=v$.

As in TP §3.2 the length weight $L_1^v/v$ changes the killed density at each transition from $x$ to $y>0$ by the factor $y/x$. The new lengths have the law of the radii $|(v,0,0)+\sqrt2 W_t|$, independently of $B,U$. Let $v\downarrow0$ in (11) with this common construction. The resulting length process is $\sqrt2|W_t|$. Conditional on its entire radial path, the direction of $W_1$ is uniform on the sphere by rotation invariance. Its first coordinate as a unit vector is uniform on $[-1,1]$. Thus $U\sqrt2|W_1|$ may be replaced by $W_1^{(1)}/\sqrt2$ jointly with the radial path and $B$. Substitution gives precisely (1). Both sides have continuous paths up to the endpoints. At time one $|W_1^{(1)}|<|W_1|$ almost surely, so the limit there is one, and at zero the width goes to zero. The joint finite-dimensional identity proves Theorem 2. $\square$

## 6. Consequences

### 6.1. The small visible fraction

In the explicit model, as $\epsilon\downarrow0$ on any compact interval of $u\ge0$,
$$
        \left(Z,\left(\frac{Q_{\epsilon u}}{\sqrt\epsilon}\right)_u\right)
        \ \Longrightarrow\
        \left(Z,\left(\sqrt2\,\varphi(Z)|\widetilde W_u|\right)_u\right),
                                                                    \tag{12}
$$
where $\varphi=\Phi'$ and $\widetilde W$ is a standard three-dimensional Brownian motion independent of $Z$. Indeed $W_{\epsilon u}/\sqrt\epsilon$ is standard Brownian motion, and its covariance with $W_1$ vanishes in the limit. Tightness and joint Gaussianity give the independent limit. Also $C_{\epsilon u}\to Z$ uniformly in probability, so the mean-value formula in (1) gives (12). This recovers the process of TP (3) in successive limits. The direct triangular assertion $n=o(N)$ needs TP's separate small-window comparison.

### 6.2. Reaching a prescribed posterior probability

For $0<p<u<1$ the full-law probability that at some revealed prefix the fraction of completions in $\mathcal A$ reaches at least $u$ satisfies
$$
            \lim_{N\to\infty}\Pr\{\max_{0\le h\le N} S_N(h/N)\ge u\}
                                =p/u.                          \tag{13}
$$
Indeed the limiting continuous martingale $S$ starts at $p$ and ends in $\{0,1\}$. At the first hit of $u$ it equals $u$, and on no hit it ends at zero. Optional stopping gives the asserted tail, continuous in the interior, so (6) applies. Similarly the chance of ever reaching a level at most $l$, for $0<l<p$, tends to $(1-p)/(1-l)$. No optional stopping at a numerically computed Collatz termination time is involved.

For a fixed list length $k$, the optimal conditional probability of a correct guess among at most $k$ labels is the sum of the first $k$ ranked masses, after division by $S_N$ in the law conditioned on retention. Theorem 1 gives the whole process of these conditional probabilities in the corresponding law. If a single failure symbol is allowed on the full law, insert its mass as specified in Theorem 1. The parameter $p$ remains the natural density, and none of these consequences asserts that it equals one.


### 6.3. The last visible fraction

In the process of (1) the rate of approach to one is random. Almost surely
$$
 \lim_{t\uparrow 1}(1-t)\ln\frac1{1-Q_t}
       =\frac{(|W_1|-|W_1^{(1)}|)^2}{4}>0 .                   \tag{14}
$$
Indeed the smaller of the two distances of the limiting boundaries from zero is $(|W_1|-|W_1^{(1)}|)/\sqrt2$. Eventually the boundaries have opposite signs, so $1-Q_t$ is the sum of the two one-sided Gaussian tails at those distances divided by $\sqrt{1-t}$, with the current boundaries used at time $t$. The Gaussian logarithmic tail gives (14). This is a statement about the limiting path. It does not claim a logarithmic approximation for discrete samples that may already have mass exactly one.

## 7. Small-time fluctuations of the conditional success probability

The process (5) permits a second scaling limit. At the start of the observation the locations are diffuse, and the independent marks at positive times give the leading random fluctuation of their total. For a bounded real Borel test $g$ of the mark let
$$
     S_g(t)=\int g(m)\,\Pi(t)(dz,dm),\qquad
     \bar g=\rho(g),\qquad v_g=\rho((g-\bar g)^2).
$$
This includes $S(t)$ by taking the retention indicator. The process is continuous by the proof of §3.2, which in this case does not need continuity in the mark.

**Theorem 3.** For $0\le s\le t\le1$,
$$
 \operatorname{Cov}(S_g(s),S_g(t))
              =v_g\,\frac2\pi\arcsin\sqrt s.                    \tag{15}
$$
As $\epsilon\downarrow0$, on any fixed compact interval of $u\ge0$,
$$
 \boxed{\displaystyle
   \left(\frac{S_g(\epsilon u)-\bar g}{\epsilon^{1/4}}\right)_u
       \ \Longrightarrow\
          \left(\sqrt{\frac{2v_g}{\pi}}\,B'_{\sqrt u}\right)_u,}   \tag{16}
$$
with uniform path topology and a standard Brownian motion $B'$. The convergence holds jointly for finitely many tests, using a Brownian vector with covariance matrix given by the corresponding mark covariances and the same time change and factor $\sqrt{2/\pi}$. In particular $v_g=p(1-p)$ for the retained fraction. For the integer process this gives the successive limits $N\to\infty$ then $\epsilon\downarrow0$ for bounded continuous tests. No rate of simultaneous independence of a growing number of terminal marks is used.

### 7.1. Overlap of the masses

Write $p_z(t)=\mu_t(\{z\})$ for the atom locations of §1, setting these masses to zero at zero. Define
$$
                       A(s,t)=\sum_z p_z(s)p_z(t).
$$
By the martingale property of the named masses on $[s,1]$, $\mathbb E A(s,t)=\mathbb E A(s,s)$ for $0<s\le t$. By §3.1 this is the probability that two samples inserted at $-s$ have the same endpoint. Their initial separation has the law of $\sqrt{2(1-s)}|Z_1|$, where $Z_1$ is standard normal. The reflection principle makes the meeting probability
$\Pr\{\sqrt s |Z_2|\ge\sqrt{1-s}|Z_1|\}$ for an independent standard normal $Z_2$, namely $(2/\pi)\arcsin\sqrt s$ by polar coordinates. This extends to both endpoints. Independence of the marks then gives (15).

For $0\le u,v\le T$ fixed and $\epsilon T<1/2$ we claim
$$
    \frac{A(\epsilon u,\epsilon v)}{\sqrt\epsilon}
             \longrightarrow\frac2\pi\sqrt{\min(u,v)}
                        \quad\text{in }L^2 .                    \tag{17}
$$
It remains to bound the variance. For positive times the second moment is the probability of both pair equalities for four independent starts, one pair of samples at $-\epsilon u,-\epsilon v$ and a second pair at the same two times. The square of the mean is the analogous probability for two separate systems, with no coalescence between pairs. Couple these by independent driving motions, keeping a specified member's driver at each meeting. They agree until the first encounter between pairs in the joint system. Put $R=\sqrt\epsilon\ln(1/\epsilon)$. Except on an event of probability $O_T(\exp(-c_T\ln^2(1/\epsilon)))$ each sampled path in both systems stays within $R$ of its initial position, by its Brownian marginal and the maximal bound. If the events differ, the four initial positions are connected by three edges of length at most $2R$, one for each successful pair in the system having both equalities and one for the first cross encounter. Their joint probability is $O_T(R^3)$, by the independent bounded initial densities. Hence the variance is $o(\epsilon)$. The assertion at zero is immediate.

At one fixed positive $u$, the same argument with three starts and two edges gives
$$
        \mathbb E\sum_z p_z(\epsilon u)^3
                 \ll_T \epsilon\ln^2(1/\epsilon),\qquad
        \epsilon^{-1/4}\max_z p_z(\epsilon u)\to0
                                   \quad\text{in probability}.  \tag{18}
$$
Use Markov's inequality on the sum of cubes for the last assertion.

### 7.2. Conditional Gaussian comparison and tightness

Condition on the unmarked motions. A linear combination over finitely many times of the variables in (16) is a sum of independent centered bounded marks with coefficients made from $\epsilon^{-1/4}p_z(\epsilon u)$. By (17) the sum of squares of the coefficients converges in probability to the Gaussian quadratic form with the claimed time parameter. By (18) the largest coefficient tends to zero in probability. Thus the conditional characteristic functions converge in probability to the indicated deterministic ones. This follows directly by the Taylor expansion to second order, with the sum of the absolute cubic remainders bounded by a constant times the maximum coefficient times the sum of squares. Countable sums follow by $L^2$ truncation. For several tests use their independent vectors across locations, with the same expansion for a scalar projection. This proves the finite-dimensional assertion.

For fixed $u,v$, the conditional fourth moment of the rescaled difference of $S_g$ is bounded by
$$
 C_g\,\epsilon^{-1}
 \big(A(\epsilon u,\epsilon u)+A(\epsilon v,\epsilon v)
                              -2A(\epsilon u,\epsilon v)\big)^2 .
$$
The formula also applies at zero since the centered initial value is zero. By (17), its expectation has upper limit at most $C'_g|\sqrt u-\sqrt v|^2$. Apply the maximal fourth-moment inequality for the martingale $S_g$ on a fixed mesh in $u$, sum over the intervals and then refine. The sum of squared increments of the deterministic increasing function $\sqrt u$ tends to zero by continuity. This proves tightness, and hence (16). $\square$

The conditional characteristic function proof also gives the finite-dimensional limits in (16) independently of tests of the unmarked system, even for bounded tests varying with $\epsilon$. In particular (12) and (16) hold jointly with independent limiting Brownian motions. To include the sampled mark, omit the single term at $Z_*$ in the centered sums before the conditional comparison. Its rescaled contribution vanishes in probability by (18), so the same joint convergence holds under conditioning on a retained sampled point whenever $p>0$.


## 8. Smooth tests of the date alone

The small-time scale changes if the test ignores the marks and averages smoothly over the normalized clock. Let $f:\mathbb R\to\mathbb R$ be $C^1$ with compactly supported derivative, write $\mu_t f=\int f\,d\mu_t$, and set
$$
            \mathcal D(f,g)=\frac{8}{3\sqrt\pi}
                      \int_{\mathbb R} f'(q)g'(q)\varphi(q)^2\,dq .
$$
For a finite family of such tests we have
$$
 \boxed{\displaystyle
 \left(\frac{\mu_{\epsilon u}f-\mu_0 f}{\epsilon^{3/4}}\right)_{u,f}
          \ \Longrightarrow\ \big(\mathcal B_f(u^{3/2})\big)_{u,f},}
                                                                    \tag{19}
$$
on compact time intervals with uniform topology. Here $\mathcal B$ is a Brownian vector with covariance matrix $\mathcal D$ per unit time. The limit in (19) is independent of the limit in (16) in joint convergence. Thus a smooth unmarked clock test fluctuates on the scale $\epsilon^{3/4}$, while a test with positive variance under the mark law fluctuates on the larger scale $\epsilon^{1/4}$. For the integer clocks (19) again uses successive limits.

To prove (19), write $\varphi_v$ for the centered normal density of variance $v>0$. For $t\le1/2$ the continuous martingales $\mu_t f$ have covariation
$$
 \begin{split}
 [\mu f,\mu g]_t&=\int_0^t J_s(f,g)\,ds,\\
 J_s(f,g)&=\int_{\mathbb R^2} f'(q)g'(r)
       \varphi_{1-s}(X_s(q))\varphi_{1-s}(X_s(r))
                  {\bf1}_{X_s(q)=X_s(r)}\,dq\,dr .               \tag{20}
 \end{split}
$$
Indeed integrate the distribution function (4) by parts. For rational arguments Itô's formula gives $dF_s(q)=\varphi_{1-s}(X_s(q))\,dX_s(q)$. Two motions have zero covariation before meeting and unit covariation rate afterwards. For a direct justification of the integral in (20), approximate both test integrals using Riemann sums with rational sample points. At each positive time the maps are step functions with finitely many steps on the bounded integration windows by §3, using the monotone extensions from the rational arguments. The double sums for the brackets converge since the discontinuities of the integrands lie on finitely many horizontal and vertical lines. Bounded convergence in time and expectation passes the martingale identity for the product minus its bracket to the limit. This proves (20).

In $J_s$ replace the two Gaussian densities by $\varphi(q),\varphi(r)$, obtaining $J_s^0$. The $L^1$ error is $O_{f,g}(s)$. In fact the mean squared change in each bounded density is $O(s)$ by the bounded derivatives for variances in $[1/2,1]$ and the Brownian increment. Cauchy–Schwarz on the meeting event gives a further factor
$\operatorname{erfc}(|q-r|/(2\sqrt s))^{1/2}$, whose integral in $r$ is $O(\sqrt s)$. By the same meeting probability and change of variables,
$$
 \frac{\mathbb E J_s^0(f,g)}{\sqrt s}\longrightarrow
 \frac4{\sqrt\pi}\int f'(q)g'(q)\varphi(q)^2\,dq .              \tag{21}
$$
Here $\int_{\mathbb R}\operatorname{erfc}(|w|/2)\,dw=4/\sqrt\pi$.

The variance of $J_s^0$ is $o(s)$. To see this expand it as an integral over four starting locations in the bounded windows. Use the same coupling of two pairs as for (17), this time at deterministic starts. Outside a uniform exceptional probability $O(\exp(-c\ln^2(1/s)))$ all paths in both systems remain within $R=\sqrt s\ln(1/s)$ of their starts. The two pair-equality events can differ between the systems only if all four starting points are connected by edges of length at most $2R$. This region of the bounded integration domain has volume $O_{f,g}(R^3)$. The deterministic weights in the integral are bounded, proving the claim.

Combining this estimate with (20)–(21), we obtain, uniformly on compact $u$-intervals in $L^1$ of the supremum,
$$
      \epsilon^{-3/2}[\mu f,\mu g]_{\epsilon u}
                           \longrightarrow u^{3/2}\mathcal D(f,g).
$$
Indeed one can bound the supremum of the error by integrating the absolute error of the instantaneous rates, with $L^1$ error $o(\sqrt s)$. The continuous martingale central limit theorem gives (19). Equivalently apply the Brownian time-change theorem to every scalar combination, first to individual coordinates for tightness and then to scalar stochastic integrals with deterministic piecewise constant vector integrands for the joint finite-dimensional distributions. Their brackets converge to deterministic limits by the same formula, and the time-change errors vanish by the uniform modulus of continuity of a Brownian motion on compact intervals. Independence from the Gaussian mark limit follows from the conditional characteristic functions in §7.2. $\square$

For comparison, at a fixed threshold $q$ the distribution function itself has the exact one-point process (4), so its small-time scale is $\sqrt\epsilon$. Smoothing in the clock variable averages the motions across a continuum of starting points. The factor in (21) is the integral of the probability that two of these motions have already coalesced.


**Simultaneous limits.** In [Growing prefixes](prefix-diagonal.md), $\epsilon=\epsilon_N\to0$ may decrease with the octave. For each fixed $D>0$, $\epsilon_N\ge(\log N)^{-D}$ suffices for the jointly marked distribution functions of the actual minimum clocks after centering at the initial octave law. The limit is a Brownian sheet in $\sqrt u$ and $\Phi(\sqrt2\,q)$, where $t=\epsilon_N u$ and $q$ is the date threshold. For the two smaller unmarked fluctuation scales the simultaneous result is stated for first passage to a growing threshold. The replacement by actual minima on those scales uses an additional condition on the small-start delays there.

# First Collatz clocks from a short prefix

16 December 2026 · Research manuscript

Let $x$ be uniform in the integer octave $[2^N,2^{N+1})$. Reveal the leading one and $h$ further bits, that is, observe $P=\lfloor x/2^r\rfloor$ where $r=N-h$. We study the regime
$$
               h\to\infty,\qquad h=o(N),\qquad
               \theta=\sqrt{h/N}.
$$
There is no lower bound on how fast $h$ grows. The conditional law of a clock given $P$ has many atoms, most of its mass on atoms of order $\theta$. We give the limiting histogram of their sizes for a typical prefix. This determines the constant term in the conditional entropy and the exact asymptotic list size at a fixed error tolerance.

For $T(2x)=x,\ T(2x+1)=3x+2$ let $u_j$ count the odd inputs in the first $j$ steps. Write
$$
 \gamma=\log_2 3,\quad \sigma=1-\gamma/2,\quad
 m=\min_{j\ge0}T^jx,\quad \tau=\min\{j:T^jx=m\},\quad
 d=u_\tau,\quad D=\tau+d .
$$
As in [First Collatz clocks](integer-arratia.md), IA Theorems 1–3, use either of the following observations.

* Take the label $\tau,d,D,(\tau,d)$ or $(m,\tau,d)$ at the first minimum, retaining all starts or those with minimum in a fixed set.
* Retain starts whose first visit to a fixed finite set of positive integers is through a specified member. Use the shortcut time, odd count, ordinary time at that shortcut endpoint, or the pair of shortcut time and odd count there. In particular the set can be $\{1\}$.

Let $\mathcal A$ denote retention, and $p_N=\Pr(\mathcal A)\to p>0$. This includes $p=1$ for unrestricted first-minimum labels on all positive integers, even if some orbits are unbounded. For first arrival at one, $p$ is its positive natural density. The value of $p$ is left open.

## Statements

Write $w_\ell(P)$ for the fraction of **all** $2^r$ completions which are retained with label $\ell$, and $S_N(P)=\sum_\ell w_\ell(P)$. Let $Z$ be standard normal with density $\varphi$. Independently take $R$ with density
$$
              f_R(v)=\frac{v^2}{2\sqrt\pi}e^{-v^2/4}
                        \quad(v>0),\qquad W=\varphi(Z)R .
$$
In particular $W$ has a positive continuous density on $(0,\infty)$.

**Theorem 1.** For every bounded continuous $F$ on $(0,\infty)$,
$$
 \boxed{\displaystyle
     \sum_{\ell:\ w_\ell>0}w_\ell(P)\,
            F\big(w_\ell(P)/\theta\big)
             \ \longrightarrow\ p\,\mathbb E F(W)}
      \qquad\text{in }L^q(P),\quad 1\le q<\infty .               \tag{1}
$$
The convergence also holds for continuous tests of growth at most a fixed power of $1+|\log u|$ at both ends. In particular $S_N(P)\to p$ in probability. Under the law of the sampled start conditioned on $\mathcal A$, the probability of its own label given $P,\mathcal A$, divided by $\theta$, converges in law to $W/p$. Every positive absolute moment of the logarithm of this ratio converges.

**Theorem 2.** With the same conventions,
$$
 \boxed{\displaystyle
  H(\mathrm{label}\mid P,\mathcal A)=
   \tfrac12\log_2(N/h)+\tfrac12\log_2(2\pi e)
                       -\mathbb E\log_2 R+\log_2 p+o(1).}        \tag{2}
$$
For list size $K=K_N$ with $\theta K\to\lambda\in(0,\infty)$ define $a>0$ by
$$
        p\,\mathbb E[W^{-1}{\bf1}_{W>a}]=\lambda .                \tag{3}
$$
Then the minimum missed probability for $K$ guesses under the retained law tends to $\Pr(W<a)$. Even the conditional optimum at the observed prefix has this limit in probability. In particular for $0<\epsilon<1$ and the $\epsilon$-quantile $a_\epsilon$ of $W$, the smallest such list with overall miss at most $\epsilon$ satisfies
$$
 \boxed{\displaystyle
 K_{\min}(N,h,\epsilon)\sim p\sqrt{N/h}\,
                   \mathbb E[W^{-1}{\bf1}_{W>a_\epsilon}].}       \tag{4}
$$
For the full law with a common failure symbol the limiting error at the scale in (3) is $p\Pr(W<a)$. Its entropy is
$$
 H(\mathrm{label\ with\ failure}\mid P)=
   p_N\{\tfrac12\log_2(N/h)+\tfrac12\log_2(2\pi e)
                             -\mathbb E\log_2 R\}
          -(1-p)\log_2(1-p)+o(1).                              \tag{5}
$$
Here $0\log_2 0=0$. We keep $p_N$ in front of the unbounded term since convergence of a density alone gives no quantitative error at that scale.

**Inputs and method.** The scalar comparison uses [Integer clocks](integer-clocks.md), IC (34a), on arbitrary intervals. The simultaneous continuation uses [Joint integer flow](integer-flow.md), IF (1), [Joint projection](joint-projection.md), JP (3), [All dates](all-dates.md), AD §4.4, and the coalescing limit argument of IA §§2–4. The restriction to a proper basin uses [Averaging over powers of three](fan-mixing.md), FM (15). To pass to logarithms we use IA (12), based on [Leading bits](leading-bits.md), LB §6. These are paper proofs using new estimates in the companion manuscripts. They have no external review or formal verification here and give no assertion of universal convergence to one.

The limit in IA (3) at a fixed ratio of visible bits does not directly imply (1). An absolute error in a path comparison can be larger than a typical atom when $h$ increases slowly. We use a separate clock window for each short interval of **output** dates. A one-sided scalar comparison has error $o(\theta)$ per window. It discards paths before each replacement and pays for them under a binomial bridge only in the final comparison law. A common cut for a group of windows then gives concentration of the histogram by a comparison of two windows at a time.

## 1. Windows and their common cuts

For the scalar clock $C$ of the label put
$$
             G_C=\frac{a_C}{\sqrt N}(C-b_C N),\qquad
 \begin{array}{c|ccc}
       C&\tau&d&D\\ \hline
 a_C&2\sigma^{3/2}/\gamma&2\sigma^{3/2}&2\sigma^{3/2}/(1+\gamma)\\
 b_C&1/\sigma&1/(2\sigma)&3/(2\sigma)
 \end{array}
$$
using the corresponding clocks at entry in the second case. For a vector label use the shortcut coordinate. On retention the scalar is a function of the label. For $j\in\mathbb Z$ let $g_j=j\theta$, $I=[-1/2,1/2)$, and use the disjoint output windows
$$
                      (G_C-g_j)/\theta\in I.                    \tag{6}
$$
Fix $A,L>0$ and first use only $|g_j|\le A$. Group the indices consecutively into groups of size
$$
         J=\left\lfloor\min\{h^{1/32},\theta^{-1/2}\}\right\rfloor ,
$$
allowing one shorter group. We have $J\to\infty$ and $J\theta\to0$.

Within each group put $g_*$ equal to the first $g_j$, and set
$$
 \begin{split}
 B&=h^{3/4},\qquad
 S=\left\lfloor
             \frac{r+\gamma\sqrt N\,g_* /(2\sqrt\sigma)-B}{\sigma}
                                  \right\rfloor,\\
 \alpha_j&=S/2+\sqrt N\,g_j/(2\sqrt\sigma),\qquad
 \xi_j(a)=2\sqrt\sigma(a-\alpha_j)/\sqrt h,\qquad
 \mathcal I_j=\{a\in\mathbb Z:|\xi_j(a)|\le L\}.
 \end{split}                                                     \tag{7}
$$
Thus $S\sim N/\sigma$ and for $a\in\mathcal I_j$,
$$
       \log_2 L_a=r-S+\gamma a=B+O_L((1+J)\sqrt h),\qquad
                         L_a=2^{r-S}3^a.                        \tag{8}
$$
For a fair binomial $U\sim{\rm Bin}(S,1/2)$ the probability $m_j=\Pr(U\in\mathcal I_j)$ satisfies
$$
        m_j/\theta=2L\varphi(g_j)+o(1).                          \tag{9}
$$
Conditionally on the window, $\xi_j(U)$ converges to the uniform law on $[-L,L]$. Indeed the standardized center $(2\alpha_j-S)/\sqrt S$ equals $g_j+o(1)$, and the binomial mass of each count in the window is $(2/\sqrt S)(\varphi(g_j)+o(1))$ by the local central limit estimate. All these estimates are uniform for the fixed $A,L$. Throughout the proof uniformity in choices of windows can equivalently be checked along sequences with $g_j$ convergent.

For given $P$, define a subprobability experiment in window $j$.

1. Draw $U$ as above and retain only $a=U\in\mathcal I_j$.
2. At time $S$ with count $a$, draw the current integer uniformly from
$$
                         [P L_a,(P+1)L_a).                      \tag{10}
$$
3. Continue its ordinary integer shortcut path, adding the count and elapsed time already spent. Keep the requested retained label only if it satisfies (6) and its first minimum on the continuation is below $2^h$.

Call the masses from this experiment $\widetilde w_{\ell,j}(P)$. In the first-entry case the extra minimum condition is automatic for a retained output once $h$ is large. The lengths (8) are large regardless of the size of $h$ relative to $\log N$.

## 2. The scalar comparison at one window

We prove, uniformly in the individual prefix and the chosen window, that
$$
     \sum_{\ell\ \mathrm{in}\ (6)}
         \big(\widetilde w_{\ell,j}(P)-w_\ell(P)\big)_+
                               =o(\theta).                      \tag{11}
$$
Thus we control the excess of the modeled mass over the true one. The opposite discrepancy will be controlled in aggregate in §5.

### 2.1. Comparisons through good cuts

Put $f_B=\lfloor B/8\rfloor$. Under the actual conditional law on $[2^rP,2^r(P+1))$ observe
$$
                 u_S,\quad u_{S+f_B},\quad T^{S+f_B}x .
$$
Restrict to $u_S\in\mathcal I_j$ and to paths with every position through $S+f_B$ greater than $2^h$. We claim that every test of this observation in $[0,1]$ has integral at least its modeled integral minus $o(\theta)$, where the model uses the first two steps of the experiment and the same delay. The modeled path from $S$ through the delay is deterministically above $2^h$ by (8), $P\ge2^h$ and halving.

We give the cuts in detail. At a date $l\le S$ write
$$
        D=S-l,\qquad H_D=B+\sigma D,\qquad
                       L(l,a)=2^{r-l}3^a .
$$
A count $a$ at this cut is useful and good respectively when
$$
 \begin{array}{ll}
 \text{useful}&\min\mathcal I_j-D\le a\le\max\mathcal I_j,\\
 \text{good}&|a-\alpha_j+D/2|\le H_D/(16\gamma).
 \end{array}                                                     \tag{12}
$$
Only useful counts can lead to the requested observation. On a good count,
$$
                 7H_D/8\le\log_2 L(l,a)\le9H_D/8               \tag{13}
$$
for large $h$, since $r-S+\gamma\alpha_j=B+o(B)$ uniformly. The initial count is good for large $N$.

Fix a sufficiently small constant $\rho>0$. If $0<D\le\rho B$, take $q=D$ as the last step. Otherwise for $D>0$ take $q=\lfloor\rho\min(D,H_D)\rfloor$. Write $l'=l+q$, $D'=D-q$. The comparison length is
$$
 T_0=\min\{D',\lfloor H_{D'}/8\rfloor\}
              \quad(D'>0),\qquad T_0=f_B\quad(D'=0).
$$
There are positive constants depending only on $\rho$ such that
$$
       T_0\gg_\rho H_D,\qquad q\le 20\rho T_0,\qquad
                 T_0\le H_{D'}/8 .                             \tag{14}
$$
Indeed at nonfinal steps $D'\ge(1-\rho)D$, $H_{D'}\ge(1-\sigma\rho)H_D$ and $D>\rho B$. At a final step $q\le\rho B$. Also $q\gg_\rho D$ before the final step, so there are boundedly many cuts in each dyadic range of $D$ above $\rho B$. The total number with $D\le B$ is bounded in terms of $\rho$.

Compare experiments in which the counts use fair bits up to one of these dates $l$, and at $l$ the position is taken uniform on
$$
                 [P L(l,a),(P+1)L(l,a))
$$
at the current count $a$. Require usefulness and goodness at the fair cuts reached so far. After the last fair cut use the real deterministic path and test the final observation, requiring positions above $2^h$ during the part from that cut through $S+f_B$. The experiment at zero is the restricted actual one.

Conditionally at a good useful cut, replace the next $q$ low bits by fair digits at cost $O(2^q/L(l,a))$. They determine the next count $a'$ and the affine correction $0\le Z\le(3/2)^q$. Discard any outcomes for which $a'$ is not good and useful. This only lowers the integral of the nonnegative test. On every remaining residue the new position is uniform in one class modulo $M=3^{a'-a}$ on the translate by $Z$ of the new interval at $l'$. This follows by increasing the old integer by $2^q$ and applying the affine identity. Remove the translation at cost $O((Z+M)/L(l',a'))$.

On both the old and new intervals all positions up to $l'+T_0$ from the relevant cut are above $2^h$. Indeed (13), (14) and halving suffice even over $q+T_0$ steps from $l$. At $l'$ the test therefore depends on the next $T_0$ steps only through their count and endpoint. For $D'>0$ this uses $T_0\le D'$ so the required count at $S$ can still be read. For $D'=0$ the count at $S$ is already fixed. Apply IC (34a) to remove the odd progression on the new interval. For any fixed large $E$ we may choose $\rho$ so small that $M\le\exp(c_E T_0)$, and the normalized cost is
$$
          O_E(T_0^{-E}+M2^{T_0}/L(l',a'))=O_{E,\rho}(H_D^{-E}).
$$
The change from weighted counts in IC to probability is included in this bound by counting the endpoints of the progression. Both earlier interval errors are exponentially small in $H_D$. This proves the one-step lower comparison with the history restrictions just specified.

### 2.2. Paying for the window and closing the bridge

At $l$ the probability of a useful count under fair digits is
$$
                       \ll_L (D+\sqrt h)/\sqrt N .              \tag{15}
$$
For $l\ge S/2$ use the largest binomial atom and the length of the useful interval. Earlier the right side already dominates one. In the comparisons of §2.1 we have imposed extra restrictions on the fair history, which can only reduce its unnormalized mass. Thus the sum of all step errors in the lower comparison is
$$
 \ll_{E,L,\rho} \frac1{\sqrt N}
                 \sum_{l<S\ \mathrm{a\ cut}}(D+\sqrt h)H_D^{-E}
             \ll_{E,L,\rho}\frac{B^{1-E}}{\sqrt N}
             =o(\theta) \qquad(E>2).                           \tag{16}
$$
In passing to the last experiment we have paid no estimate for the discarded part of an actual integer history.

In the final experiment, condition on the fair count $U=a\in\mathcal I_j$. Usefulness then holds everywhere. The count in the last $D$ steps is a sample without replacement of $D$ places in $S$ with $a$ successes in total. Its mean is $Da/S$, so the conditional mean of the earlier count differs from $\alpha_j-D/2$ by at most
$$
        |a-\alpha_j|+D|a/S-1/2|=O_L(\sqrt h)+O_{A,L}(D/\sqrt N)
                            =o(H_D)
$$
uniformly in $D$. Hoeffding's bound for sampling without replacement gives probability $O(\exp(-c H_D^2/D))$ of failure of goodness when $D>0$. At $D=0$ goodness holds. Summing over the same cuts gives $O_\rho(e^{-c' B})$ conditionally on $a$. Upon multiplying by (9) this costs $o(\theta)$. This removes the history restrictions in the last experiment and proves the claimed lower bound for every test.

Finally from the delayed state compute the minimum of the remaining path and the first clocks with the spent time and count added. Retain only outputs in (6) satisfying the required basin event and with this minimum below $2^h$. If the requested clock concerns entry in a finite set, that set is below $2^h$ for all large $h$. On the restricted actual paths these tests yield genuine first labels. On the modeled paths they give exactly step 3. The tests need only be measurable on the countable state space. Taking any subset of the possible labels and then the supremum over subsets gives (11).

## 3. The law inside one window or two windows

Consider a fixed number of independent draws at given $P$ from the experiment through step 2, conditioning each count on its own $\mathcal I_j$. We may use one window, or two in the same group such that the difference of their indices tends to infinity. In the latter case use a fixed number of samples in each. Average over the uniform prefix. Inside each window the limiting inputs are independent uniform $\xi_i$ on $[-L,L]$. From those points run standard Brownian motions for one time unit, independently until they meet and then together. Write $Y_i$ for their terminal coordinates. In the two-window case use independent Brownian systems in the two windows.

We will use the following conclusion.

* Within a window the partition by exact first-minimum labels, and the normalized coordinates $(G_C-g_j)/\theta$, converge jointly to the partition by equality of $Y_i$ and the values $Y_i$. On a retained first entry the same assertion holds for its corresponding normalized coordinate and the induced partition.
* Each distinct class has an independent retention mark of probability $p$, independent of the limiting systems. Restricting to the windows in (6) and to the small minimum of step 3 simply keeps the marked classes with $Y_i\in I$. For two windows these joint limiting data are independent.

The statements concern samples **conditioned on the input windows** before restriction of the output. They allow the two centers $g_j$ to have the same limit.

### 3.1. A common reference on scale $h$

At fixed counts $a_i$ put $a_0=\min a_i$, $k_i=a_i-a_0$, and
$$
                H=h+r-S+\gamma a_0=h+B+O_L((1+J)\sqrt h).
$$
Here $H\sim h$ and $0\le k_i\ll_L(1+J)\sqrt h=o(h^{3/5})$. The uniform integer at the smallest count in (10), after averaging over $P$, can be taken uniform in $[2^H,2^{H+1})$ at cost $O(1/L_{a_0})$ in total variation. As in IA §2, the intervals are consecutive with cardinalities differing from their lengths by at most one. Given this integer $X$, each of the others is $3^{k_i}X+b_i$ with $|b_i|\le L_{a_i}$. The conditional probability of any one $b_i$ is at most $2/L_{a_i}$.

We can replace all positions by $3^{k_i}X$ for observations beginning at time $S+\lfloor h/4\rfloor$. Indeed for every fixed possible $b$ the failure of equality of count and position at that time, starting from $3^{k_i}X+b$ and $3^{k_i}X$, has probability
$$
                        \ll \sqrt{\log(2+|b|)/h}
$$
by JP (3). For this test $X$ is unrestricted on the full interval. The test depends only on $X$ modulo $2^{\lfloor h/4\rfloor}$ since at equal counts the remaining common term cancels. The corresponding residue probabilities are at most twice uniform. Multiply the unrestricted probability by $2/L_{a_i}$ and sum over $|b|\le L_{a_i}$. This bounds the actual failure probability by $O_L(\sqrt{B/h})=o(1)$, without assuming independence of $b_i$ and $X$.

All original and replacement positions remain above $2^{h/2}$ until this observation by halving. For the replacement $3^{k_i}X$ the marginal is uniform in an odd progression of modulus $3^{k_i}$ on a real octave of log size $H+\gamma k_i$. By AD §4.4, applied by subtraction of two cumulative interval laws, the minimum is tight and the first shortcut clock to it is
$$
                 (H+\gamma k_i)/\sigma+O_{\mathbb P}(\sqrt h) .
$$
The progression is permitted since $k_i=o(h)$. A specified entry into a fixed finite set, when it occurs, is within a bounded number of steps of the minimum, as shown in IA §4. With probability tending to one the minimum is therefore below $2^{h/2}$ and reached after the first observation. Equality of the finite labels then gives the same first clocks and marks in both experiments, and the extra minimum test is automatic up to $o(1)$.

### 3.2. The continuation and the marked partition

Apply IF (1) at size $H$ with initial date zero, counts $k_i$ and zero offsets. The real parameter $H$ is allowed since the proof uses the real interval lengths $2^{H-l}3^{a_0(l)}$, with rounding only at the cut dates and at integer interval endpoints. The ending cut and delay are
$$
 t=\lfloor H/\sigma-H^{3/4}\rfloor,\qquad
                         f=\lfloor(H-\sigma t)/4\rfloor .
$$
On the original replacements the minimum and any entry occur after $t+f$ with probability tending to one, by the marginal estimate in §3.1. Thus these data may be read from the delayed observation in IF. The comparison is uniform in the counts in our windows.

Under its fair-digit experiment write $B_i(l)=u_l^{(i)}-l/2$ for the centered count increments since $S$. In particular the relative counts before restoring $a_0$ are $k_i+l/2+B_i(l)$. In each window the terminal normalized counts and the equality partition by full finite labels at $t$ converge jointly to the coalescing system described above, using the coordinates
$$
                    \xi_j(a_i)+\frac{2\sqrt\sigma}{\sqrt h}B_i(t).
                                                                   \tag{17}
$$
Here the time in units $h/\sigma$ tends to one. To justify the claim, condition on a sequence of initial coordinates converging to distinct points in each window. The initial count gaps between windows equal
$$
             \frac{\sqrt h}{2\sqrt\sigma}(|j-j'|+O_L(1))
$$
in absolute value. The marginal maximal sign bound rules out any cross-window tie with probability tending to one. The stopped invariance principle LE (5) of [Fixed lists](list-error.md) applies to all representatives together, since all gaps are polynomially bounded and the common coordinate has fresh fair bits. Before the first tie the centered increments therefore have independent Brownian limits, with the two groups centered separately. Stop at the first within-group tie and delete all but one representative of the tied class. Repeat as in IA §3. The first meeting maps are almost surely continuous on the independent Brownian paths, with no simultaneous or endpoint contact, and the stopped comparison holds uniformly conditionally on each history. The cross-window centering makes no change to these within-group stopping maps. Induction gives independent coalescing systems in the two windows.

For the true relative evolution, the normalized offset of each pair starts at zero and has bounded square-root mean by LE (9). At the finitely many deletion dates, except on a set of probability $O_M(t\,2^{-t^{1/4}/2})$, the displacement at equal counts is at most $2^{t^{1/4}}$ by the same union bound as in IA §3. A contact at least $\lceil t^{3/4}\rceil$ steps before the end gives equality of full labels by $t$ except with conditional probability $O(t^{-1/8})$ by JP (3). The bound uses the offset at the actual contact, before looking at the future. Later contacts have probability $o(1)$ by convergence of the contact times. This proves the full-label assertion, and integration over the initial counts is valid by (9) and the almost sure distinctness of the limiting starting points. Equivalently, restrict initial points within each group to compact subsets with positive separation and use subsequences for uniformity there.

Condition now on the terminal relative state. The estimates of IA §4, (8)–(10), apply at size $H$ with counts $k_i+t/2+B_i(t)$. Uniformly on the good states of IF (2), the residual clock errors at this cut are $O_{\mathbb P}(H^{3/8})$, and in the fresh-integer experiment the eventual minimum is small and attained after the delay with high probability. After restoring the original counts and times, the first two clocks satisfy
$$
 \begin{split}
 \tau_i &= S+ H/\sigma +(\gamma/\sigma)(k_i+B_i(t))
                                  +o_{\mathbb P}(\sqrt h)\\
        &= N/\sigma+(\gamma/\sigma)(a_i-S/2+B_i(t))
                                  +o_{\mathbb P}(\sqrt h),\\
 d_i &= a_0+ H/(2\sigma)+(k_i+B_i(t))/\sigma
                                  +o_{\mathbb P}(\sqrt h)\\
     &= N/(2\sigma)+(a_i-S/2+B_i(t))/\sigma
                                  +o_{\mathbb P}(\sqrt h).
 \end{split}                                                       \tag{18}
$$
The first equality for $d_i$ includes all $k_i$ odd inputs in its count in the experiment. Adding the two lines gives the result for $D_i$. The same formulas hold on retention for first entry. Substitution into (6) gives (17) up to $o_{\mathbb P}(1)$ for all the normalizations. Different limiting classes in a window have strictly different values and each coordinate has a continuous marginal. Within one finite class the paths and counts subsequently agree. Thus exact label equality, including for a vector label, has the stated limiting partition, and no window boundary carries limiting mass.

For the marks, different finite classes at $t$ have count gaps greater than $H^{7/16}$ with probability tending to one. This follows within windows from the joint partition limit just proved, and between windows from their diverging separation on scale $\sqrt h$. Apply IA §9.1 at size $H$, using FM (15) at the remaining log size of order $H^{3/4}$. The conditional product estimate is uniform on the good separated states. This proves the asserted independent marking, including across the two groups. For unrestricted first-minimum labels this last application of FM is unnecessary.

## 4. The interval of starting points that merge with a sampled path

We recall the Brownian fact needed below, including the dependence on the sampled endpoint. In a coalescing Brownian system on the line through time one, put a tagged starting point at zero. Let $Z_0$ be its displacement, and let $U,V$ be the left and right distances from zero to the ends of the interval of initial points coalescing with it by this time. Then $Z_0$ is standard normal and
$$
               \Pr(U>u,V>v)=\operatorname{erfc}((u+v)/2)
                              \qquad(u,v\ge0).                 \tag{19}
$$
We do not use independence of $Z_0$ from $U,V$. To give a precise construction, take the consistent finite-dimensional coalescing systems from the rational points including zero, and define the distances by suprema on this countable set. Order preservation gives the interval property on the rationals. For rational $u,v\ge0$ the chance that the two extremes coalesce is given by reflection for a Brownian difference of variance rate two, and coalescence then includes zero. Approximation from either side gives (19), including the absence of atoms at fixed endpoints. One may add any finite number of specified real points by the same consistency. Their coalescence indicators with zero are determined by the interval almost surely, by comparison with rationals and absence of endpoint atoms. The same holds for independent random initial points by conditioning on their locations. The law of the original rational system and the tagged displacement is unchanged by these additions.

The mixed derivative in (19) gives joint density $(u+v)e^{-(u+v)^2/4}/(2\sqrt\pi)$, so $U+V$ has the law of $R$. For a point $x\in[-L,L]$ set
$$
          R_L(x)=|[x-U,x+V]\cap[-L,L]|.
$$
By translation the joint law of the displacement and the two relative distances applies at every such $x$. Given those quantities, an independent uniform initial point in $[-L,L]$ coalesces with the tagged one with probability $R_L(x)/(2L)$. For several independent draws the probability they all do so is the corresponding power. This follows by first fixing their locations as in the countable construction.

For a bounded continuous $F$ and a real $g$ put
$$
 \mathcal J_L(g,F)=p\varphi(g)\int_{-L}^{L}
       \mathbb E\!\left[
       {\bf1}_{x+Z_0\in I}F(\varphi(g)R_L(x))\right]\,dx .         \tag{20}
$$
For fixed $L$ this is continuous in $g$. Moreover
$$
 \begin{split}
 |\mathcal J_L(g,F)|&\le p\varphi(g)\|F\|_\infty,\\
 \lim_{L\to\infty}\mathcal J_L(g,F)
                   &=p\varphi(g)\,\mathbb E F(\varphi(g)R).
 \end{split}                                                     \tag{21}
$$
Indeed for each realization of the tagged system the integral of $\mathbf1_{x+Z_0\in I}$ over the whole line is exactly one. For fixed $x$, $R_L(x)\to U+V$ almost surely. Dominated convergence on the product of probability and Lebesgue measure, with the indicator as the integrable bound, proves both assertions. Thus cutting by the **output** window does not bias the final length distribution in (21).

## 5. Concentration and recovery of the whole law

First take $F$ bounded continuous on $[0,\infty)$ such that $u\mapsto uF(u)$ is Lipschitz there. The constant function one and $F(u)=e^{-du}$, $d>0$, satisfy this. For each model window set
$$
 H_j(P)=\theta^{-1}\sum_\ell \widetilde w_{\ell,j}(P)
                      F(\widetilde w_{\ell,j}(P)/\theta).
$$
These quantities have a common bound for fixed $A,L,F$ by (9). We claim
$$
 \begin{aligned}
       \mathbb E H_j&=\mathcal J_L(g_j,F)+o(1),\\
       \operatorname{Cov}(H_j,H_{j'})&=o(1)
 \end{aligned}                                                   \tag{22}
$$
where the second line is for two windows of the same group with $|j-j'|\to\infty$.

To prove the first line initially take the monomial $F(u)=u^d$, $d$ a nonnegative integer, on the bounded interval of possible arguments. Conditionally on $P$, $H_j$ equals $(m_j/\theta)^{d+1}$ times the probability that $d+1$ draws with counts conditioned on $\mathcal I_j$ all have one and the same retained label in the output window, satisfying the small minimum test. By §3 the limit of this probability, after averaging over the prefix, is
$$
     \frac p{2L}\int_{-L}^L
        \mathbb E\!\left[{\bf1}_{x+Z_0\in I}
                        (R_L(x)/(2L))^d\right]\,dx .
$$
Only one mark is needed for this event. With (9) the result is (20) for the monomial. For the product of two monomials use independent draws in both windows at the given $P$ and apply the second assertion of §3. This gives the product of the two limits for sequences of converging centers. Uniform approximation by polynomials on a common bounded interval gives (22), with uniformity by subsequences. The same proof works for two different tests.

For every full group the centered average of its $H_j$ has variance $o(1)$ uniformly. The pairs at distance at most $\sqrt J$ cost $O(J^{-1/2})$ by boundedness, and the others use (22). Multiply each group average by $\theta J$ and sum. The triangle inequality in $L^2$ suffices, since the sum of these weights is bounded. The short last group costs $O(\theta J)=o(1)$. By the Riemann sum of the continuous function in (20),
$$
 \sum_{|g_j|\le A}\sum_\ell \widetilde w_{\ell,j}(P)
           F(\widetilde w_{\ell,j}(P)/\theta)
            \ \longrightarrow\ \int_{-A}^A\mathcal J_L(g,F)\,dg
                                    \qquad\text{in }L^2(P).     \tag{23}
$$

Each retained label specifies exactly one output window. Write $\widetilde w_\ell$ for the mass in that window, taking zero outside the chosen range. The positive excess in (11) summed over all chosen windows is $o(1)$ for fixed $A,L$, uniformly in $P$. Thus
$$
 \mathbb E\sum_\ell|w_\ell-\widetilde w_\ell|
      =p_N-\mathbb E\sum_\ell\widetilde w_\ell+o(1)
      \ \longrightarrow\ p-\int_{-A}^A\mathcal J_L(g,1)\,dg .
$$
The latter difference tends to zero as $L\to\infty$ and then $A\to\infty$ by (21). The function $u\mapsto u F(u/\theta)$ has a Lipschitz constant independent of $\theta$, by rescaling. The expected absolute error in replacing the left side of (23) by the true statistic is bounded by this constant times the displayed discrepancy. Equations (21) and (23) give (1) in $L^1$ for the selected tests. Boundedness gives the other $L^q$ conclusions for them.

For completeness the tests $F(u)=e^{-du}$ with $d=0,1,2,\ldots$ suffice for every bounded continuous $F$ on $(0,\infty)$. Transform by $u\mapsto e^{-u}\in(0,1)$. The random measures have mass at most one and the polynomial moments converge in probability to those of $p$ times the law of $e^{-W}$. Approximation on $[0,1]$ gives convergence for continuous tests there. The limiting measure gives no mass to either endpoint, and bounded continuous cutoffs there give the assertion for tests continuous only in the interior. The same reasoning permits any bounded test continuous except on a set of limiting measure zero.

We will also use the joint version. If $G_\ell$ is the value of $G_C$ determined by a retained label, then
$$
   \sum_{\ell:\ w_\ell>0} w_\ell\,\Psi(G_\ell,w_\ell/\theta)
             \ \longrightarrow\ p\,\mathbb E\Psi(Z,\varphi(Z)R) \tag{23a}
$$
in every finite $L^q(P)$ for bounded continuous $\Psi$ on $\mathbb R\times(0,\infty)$. Indeed in (23) multiply each summand by a bounded continuous function of $g_j$. Replacing it by its value at $G_\ell$ costs $o(1)$ on the chosen compact band by (6). The mass comparison controls what was omitted. These product tests give both marginal tightness in probability and joint convergence by approximation on compact rectangles. In particular the factor $R$ in (1) is independent of the limiting normalized date.

## 6. Logarithms and optimal lists

By IA (12), with its full denominator $2^r$, for every fixed $a>0$,
$$
       \sup_N\mathbb E\sum_{\ell:\ w_\ell>0}w_\ell
                      |\log_2(w_\ell/\theta)|^a<\infty          \tag{24}
$$
along the sequences in question. Indeed $\sqrt{(N+1)/(h+1)}\sim1/\theta$. Jensen's inequality for a subprobability measure, adding a zero contribution for the missing mass, and a higher moment in (24) allow logarithmic truncation in every fixed $L^q$. The limiting logarithms have all moments since $\log\varphi(Z)$ is quadratic and the density of $R$ has polynomial behavior at zero and a Gaussian tail. This proves the full version of (1).

The law of the observed prefix on retention has density $S_N/p_N$ relative to its original uniform law. In particular $S_N\to p$ there too. Its logarithms have uniformly bounded moments of every order on that law since $s|\log s|^a$ is bounded on $[0,1]$. At the sampled retained label the mass $w_\ell/\theta$ converges in law to $W$ by (1) and division by $p_N$. Dividing by $S_N$ gives the claimed distribution and logarithmic moment limits of Theorem 1. Taking minus the expected base-two logarithm, and using $\mathbb E[-\log_2\varphi(Z)]=\tfrac12\log_2(2\pi e)$, proves (2). The same calculation before division by $S_N$, adding the entropy of the failure symbol, gives (5).

For $a>0$, (1) applied to a cutoff indicator and its product with $1/u$ on $u>a$ gives in probability
$$
 \begin{aligned}
    \theta\,\#\{\ell:w_\ell>a\theta\}
                  &\longrightarrow p\,\mathbb E[W^{-1}{\bf1}_{W>a}],\\
    \sum_{\ell:w_\ell>a\theta}w_\ell
                  &\longrightarrow p\,\Pr(W>a).
 \end{aligned}                                                   \tag{25}
$$
Conditioning on $Z$ gives the positive continuous density of $W$ on every compact subinterval of $(0,\infty)$, by the displayed density of $R$ and domination there. The right side in the first line decreases strictly and continuously from infinity to zero. For the infinite limit use independence and $\mathbb E[1/\varphi(Z)]=\infty$. Thus (3) has exactly one solution. Squeeze the mass covered by the largest $K$ atoms between the cutoff masses at $a+\delta$ and $a-\delta$ with probability tending to one, then let $\delta\downarrow0$. Division by $S_N$ on retention proves the list assertion at typical prefixes and, by boundedness, in mean. With a failure symbol the missed mass lies between the unnormalized optimal misses on retained atoms with $K$ and $K-1$ slots, so the full-law limit follows. Finally the strictly decreasing continuous limiting error as a function of $\lambda$ gives (4) by applying the result just above and below the required value. This completes the two theorems. $\square$

## 7. A fixed number of visible bits

We now hold $h\ge0$ fixed and let $N\to\infty$. We give the exact counterpart of (1) at a fixed prefix $P$, with normalization $\sqrt N$. In this limit each prefix can have a different answer. All logarithms in constants denoted by $\ln$ are natural.

For entry into $E$ through $a$, let $\nu_a$ be the finite measure in the variable $y=a-B$ from AD (2), that is, the image of $\mu_{E,a}$ under this map. For first minima use the analogous measures in AD (6), summing only over the allowed minima. Use $\nu=\sum_a\nu_a$, with just one term for the specified entrant. Then
$$
      p=\frac1{\sigma\ln2}\int\frac{\nu(dy)}y,\qquad
              Y=\frac{3^d x}{2^\tau}                            \tag{26}
$$
where $\tau,d$ are taken at the requested endpoint. By AD (3), §8 each $\nu_a$ is atomless and supported on $[c a,a]$ for an absolute $c>0$. The total mass of $\nu$ itself need not be finite when infinitely many minima are allowed. Its weighted integral in (26) is finite by AD (20).

Write $I_P=2^{-h}[P,P+1)$ and for a measure $\rho$ in the $y$ coordinate put
$$
     D_{\rho,P}(s)=2^{s+h}\rho(2^{-s}I_P)
                    =\frac{\rho(2^{-s}I_P)}{|2^{-s}I_P|}.
$$
Take a random pair $(a,Y_*)$ with probability measure
$$
              \Pr(a,\ Y_*\in dy)=\frac{\nu_a(dy)}{\sigma p\ln2\,y}.
$$
Independently let $U_P$ be uniform on $I_P$ and $Z$ standard normal, independent of one another. Set $s_*=\log_2(U_P/Y_*)$. Define $D_*$ as follows, according to the label type.
$$
 \begin{array}{c|c}
      \mathrm{label}&D_*\\ \hline
      (m,\tau,d)&D_{\nu_a,P}(s_*)\\
      (\tau,d)&D_{\nu,P}(s_*)\\
      C=\tau,\ d,\ D&\displaystyle\sum_{l\in\mathbb Z}
              D_{\nu,P}(s_*+l\,b),\qquad
              b=\gamma,\ 1,\ \gamma+1\ \text{respectively}
 \end{array}                                                     \tag{27}
$$
In the last line the three scalar choices are separate. Use the corresponding entry clocks when applicable.

**Theorem 3.** At each fixed prefix, $S_N(P)\to p$. Under its retained law the endpoint $a$, the actual $Y$, the normalized coordinate $G_C$ of §1, and the original-denominator mass of the observed label have the joint limit
$$
     (a,Y,G_C,\sqrt N\, w_{\mathrm{label}}(P))
          \ \Longrightarrow\ (a,Y_*,Z,W_P),\qquad
                  W_P=2\sqrt\sigma\,\varphi(Z)D_*.              \tag{28}
$$
For a vector label take $G_\tau$. The logarithm of the last coordinate has convergence of all positive absolute moments. Thus the conditional entropy at the prefix equals
$$
         \tfrac12\log_2 N-\mathbb E\log_2 W_P+\log_2 p+o(1).
                                                                    \tag{29}
$$
For $K/\sqrt N\to\lambda\in(0,\infty)$ the limiting miss at this prefix under retention is $\Pr(W_P<a_P)$ where
$$
                  p\,\mathbb E[W_P^{-1}{\bf1}_{W_P>a_P}]=\lambda .
                                                                    \tag{30}
$$
Averaging (29) or these misses uniformly over $P$ gives the corresponding result given the observation of $P$. For an overall target miss $0<\epsilon<1$, the coefficient of $\sqrt N$ for the optimal list size is the unique $\lambda$ for which this average miss is $\epsilon$.

### 7.1. A central atom and the averaging over counts

At fixed $P$ the initial numbers are uniform with $x/2^N\in I_P$, so $S_N(P)\to p$ by subtraction of two cumulative densities. For $k=\tau$ and $d$ put $s=k-\gamma d-N$, $z=2\sigma^{3/2}(d-N/(2\sigma))/\sqrt N$. Then $x/2^N=2^sY$. At fixed $a$ the value of $s$ is in a fixed compact interval by AD (3). Uniformly for $\lvert z\rvert\le C_0$ and such $s$, (1)–(3) of AD and Stirling's formula give
$$
  \sqrt N\,\Pr(a,\tau=k,d,\ Y\in J\mid P)
       = 2\sqrt\sigma\,\varphi(z)\,D_{\nu_a|_J,P}(s)+o(1)       \tag{31}
$$
for any interval $J$, with the indicated retention understood. Indeed the count factor is $\binom{k}{d}/3^d$, and $2^k/3^d=2^{N+s}$. The binomial probability $2^{-k}\binom{k}{d}$ is $(2\sqrt\sigma/\sqrt N)(\varphi(z)+o(1))$ because $k-2d=N-2\sigma d+s$. Each of the clock normalizations in §1 equals $z+O_{a}(N^{-1/2})$ at that pair. All intervals are legitimate by the uniform interval estimate in AD.

First truncate to a fixed finite set of endpoints. For a pair label sum (31) without $J$ over the allowed endpoints to get its mass. For a scalar clock, summing over the other coordinate gives exactly the periodization in (27). At fixed $d$ the allowed $s$ differ by integers. At fixed $k$ changing $d$ changes $s$ in steps of $\gamma$, and at fixed $k+d$ in steps of $\gamma+1$. Only boundedly many terms occur for the finite truncation, and their Gaussian coordinates differ by $O(N^{-1/2})$.

To compute a test on the sampled start, multiply (31) by the test of the corresponding normalized mass and coordinates, and sum over $k,d$. The $z$ mesh has spacing $2\sigma^{3/2}/\sqrt N$, and $s$ ranges over $\mathbb Z-\gamma d$ since $N$ is integral. For any continuous function of $(z,s)$ supported in a fixed compact set, summing with this mesh weight converges to integration in $dz\,ds$. Indeed periodize in $s$, use irrationality of $\gamma$, and subdivide the central $d$ range into blocks of length $\lfloor N^{1/4}\rfloor$ as in AD §4.4. On each block the variation in $z$ is $o(1)$, and a geometric sum handles every nonconstant Fourier mode of the periodic function uniformly in the initial phase. Approximation on the compact range gives the assertion. The functions $D_{\nu_a|_J,P}$ are continuous and compactly supported by atomlessness and the support bound. Hence the limit before normalization by $p$ has joint measure
$$
                \varphi(z)\,dz\ \frac{D_{\nu_a|_J,P}(s)}{\sigma}\,ds
$$
at that endpoint and interval. This is exactly the law in (28) multiplied by $p$ and restricted to $Y_*\in J$. For fixed $Y_*=y$ the change of variables $U_P=2^s y$ has differential $(\ln2)2^s y\,ds$. The integral over all $s,z,a$ is $p$, proving that the central truncations exhaust the retained probability.

### 7.2. Removing the endpoint truncation

For any submeasure $\rho$ of $\nu$, the sum of $D_{\rho,P}(s+l b)$ over $l\in\mathbb Z$ is bounded by $2^{h+1}\int y^{-1}\rho(dy)$ for each of the three periods, since $2^{s+l b}y\in[1,2)$ on the associated interval and these intervals have disjoint interiors. The same bound holds for one term. Hence all the limiting formulas for the masses converge uniformly as more endpoints are included. Also $D_*>0$ almost surely since the sampled $Y_*$ lies in the support of its measure and in the interior of its sampled interval.

On the true side it suffices to use bounded tests Lipschitz in the mass coordinate. Let $w_\ell^{(0)}$ be the retained masses from a fixed finite truncation. For a fixed compact band of $G_C$ the values $\sqrt N\,w_\ell^{(0)}$ are bounded uniformly for all sufficiently large $N$ by a constant depending only on $h$ and the band, by (31) and the preceding uniform bound on its limiting expression. For the scalar clocks all counts in the finite truncation contributing to this band have bounded $z$ by the relation between $s,z$ and the clock. The error in a Lipschitz test on the truncated samples from using $\sqrt N w_\ell$ in place of $\sqrt N w_\ell^{(0)}$ is thus at most a fixed constant times
$$
                         \sum_\ell(w_\ell-w_\ell^{(0)}).
$$
Indeed the sample weight at a given retained label in the truncation is $w_\ell^{(0)}$. The discarded mass itself has arbitrarily small limiting probability by (26) and the density at fixed $P$. Let the truncation increase, then exhaust the central bands. This proves (28) in full.

At fixed $h$ there are only $2^h$ prefixes, each of positive fixed mass, and $S_N(P)\to p>0$. Thus IA (12) gives the asserted logarithmic moment convergence and (29). To see (30), repeat (25) with $\theta$ replaced by $1/\sqrt N$ and $W$ by $W_P$. The latter is the product of the independent positive factors $2\sqrt\sigma D_*$ and $\varphi(Z)$. It is atomless, has infinite reciprocal mean, and gives positive mass to every nonempty subinterval between zero and its essential supremum, by conditioning on $D_*$. This justifies the inversion at each prefix and the strict monotonicity and continuity of the average miss. The conditional prefix weights converge to uniform by the density assertion. This completes Theorem 3. $\square$

## 8. Two local consequences for exact pairs

We give two refinements for a fixed finite entry set $E$. Use $h\to\infty$, $h=o(N)$ again, and the pair label $(\tau,d)$ on first entry. For $a\in E$ let $w^a_{k,d}(P)$ be the fraction with first entry through $a$ and those two clocks, with zero assigned to inadmissible indices. Use the measures of §7 for this entry set, and put $p_a=(\sigma\ln2)^{-1}\int y^{-1}\nu_a(dy)$.

**Proposition 4.** At $p_a>0$ and conditionally on first entry through $a$,
$$
 \left(Y,G_\tau,\frac{w^a_{\tau,d}(P)}{\theta}\right)
      \ \Longrightarrow\ (Y_*,Z,\varphi(Z)R),                    \tag{32}
$$
where $Y_*$ has law $\nu_a(dy)/(\sigma p_a\ln2\,y)$ and is independent of $(Z,R)$. This statement averages over the sampled prefix. For any fixed $a,b\in E$ and integers $j,e$ with $(a,j,e)\ne(b,0,0)$,
$$
       \mathbb E_P\sum_{k,d}
           \min\{w^a_{k,d}(P),w^b_{k+j,d+e}(P)\}
                         \ \longrightarrow\ 0 .                 \tag{33}
$$
These two assertions need just the marginal terminal mark, without FM (15).

### 8.1. Retaining the terminal multiplier

For (32) use the expectation argument of §§2–5 for only one window at a time and one marked class. We detail how a continuous function $\psi$ of $Y$ can be retained, taking $0\le\psi\le1$ on $[0,a]$. In the scalar comparison use the delayed multiplier
$$
      Y'=\frac{3^{d-u_{S+f_B}}}{2^{\tau-S-f_B}}\,T^{S+f_B}x
$$
on the first entry as read from the delayed state. On the restricted actual paths which contribute, $0\le Y'-Y\ll_a2^{-c h}$ by AD §8. Indeed all inputs before the first entry are distinct, and the sum of the logarithmic corrections over inputs greater than $2^h$ is $O(2^{-c h})$, independently of $N$. The same comparison holds in the experiment measured from its start at $S$. Thus one may weight each kept atom by $\psi(Y)$ using the law of $Y'$ from §2 up to an aggregate error $o(1)$ after summing over disjoint windows. For the actual paths their total retained probability is at most one. For the model it is at most $\sum_j m_j=O_{A,L}(1)$.

More explicitly let $w^\psi_\ell$ and $\widetilde w^\psi_\ell$ denote the weighted masses on the two sides. The lower comparison applied to $\psi(Y')$ and $1-\psi(Y')$ separately, with arbitrary subsets of labels, bounds both sums of positive modeled excesses by $o(1)$ over the chosen windows. Since the two weights add to one, the expected total absolute discrepancy for the weighted masses is at most
$$
      \mathbb E\sum_\ell |w_\ell-\widetilde w_\ell|+o(1).
$$
This tends to zero in the successive limits used in §5. For tests $F(u)$ with bounded $F$ and Lipschitz $uF(u)$, the replacement of the **unweighted** mass inside $F$ is also justified. Indeed for $w,v\ge0$ one has
$$
 v\,|F(w/\theta)-F(v/\theta)|
       \le \big(\|F\|_\infty+\operatorname{Lip}(uF(u))\big)|w-v|.
$$
This follows by adding and subtracting $wF(w/\theta)$. The case of zero arguments can be handled first with the exponential tests of §5.

In §3 the offset replacement through $\lfloor h/4\rfloor$ also has all earlier values greater than $2^{h/2}$, so the multipliers after this replacement differ by $o(1)$ on agreement for retained paths. To read the multiplier from the observation at $t+f$, the least position on the replacement path through $t+f$ tends to infinity in probability. For any fixed cutoff $C$, an earlier value at most $C$ would force the minimum by $t+f+\max_{x\le C}\tau_{\min}(x)$, where $\tau_{\min}$ denotes the first time of the global minimum from the specified small start. This contradicts the clock tightness estimate in §3.1 up to an event of probability tending to zero. Thus AD §8 again permits the multiplier to be read from the delayed observation with error $o_{\mathbb P}(1)$ on retention. In the fresh experiment the values through the delay after $t$ are deterministically large on good states. For the single tagged branch the limiting conditional integral of its retention indicator times $\psi$ is
$$
             \frac{1}{\sigma\ln2}\int\psi(y)\frac{\nu_a(dy)}y
$$
uniformly on those states by AD §4.4 with its interval restriction and odd modulus range. This uses one arithmetic progression, as in IA (8)–(9). Every member of a common finite class has the same subsequent trajectory.

Consequently the one-window monomial computation in §5 with the tagged draw weighted by $\psi(Y)$ has the same answer with $p$ in (20) replaced by this integral. Use (23a), now only in expectation, and divide by $p_a$ in the limit. Products of continuous tests determine the joint law, proving (32).

### 8.2. Excluding a second class at a bounded clock difference

For (33) a zero-density endpoint can be discarded immediately. For positive-density endpoints, under the actual prefix distribution the estimates in §5 for the expected absolute discrepancy between true and modeled masses apply to both collections. They require only one tagged draw for total mass. The map $(u,v)\mapsto\min(u,v)$ is Lipschitz for the sum norm. The fixed translation of label indices is one-to-one. Thus it suffices to bound the overlap of modeled collections in the successive limits of §5.

Use the same windows and common cuts for both collections, always on the shortcut coordinate. The mass for which the paired indices would be in different windows is negligible. Indeed the tagged normalized output in a window, in the units of (6), must be within $O_j(h^{-1/2})$ of a boundary. By §3 its limiting law before any restriction is continuous. This costs $o(1)$ uniformly in the conditioned input windows and hence $o(1)$ in total by (9), for fixed $A,L$.

Within a single output window, two independent draws conditioned on the input window cannot with appreciable probability have the indicated two different marked labels at a bounded clock difference. On agreement of their finite labels at the late cut, their subsequent first entries agree in both endpoint and clocks except on an event of probability $o(1)$ as in §3. Otherwise their normalized shortcut coordinates in the joint partition limit are distinct. On retention these coordinates would have to be within $O_j(h^{-1/2})$ of each other. The bounded time difference between first entry and minimum suffices here. The probability is therefore $o(1)$ uniformly. This argument does not condition on either endpoint being retained. Multiplying by $m_i^2$ for window index $i$ and summing shows
$$
     \mathbb E_P\sum_{k,d}\widetilde w^a_{k,d}
                                \widetilde w^b_{k+j,d+e}
                         {\bf1}_{\text{same window}}=o(\theta).
$$
The contribution to the corresponding minimum from $\widetilde w^a_{k,d}\ge\delta\theta$ is $o(1)$ for any fixed $\delta>0$, by dividing the product bound by $\delta\theta$. For smaller masses the contribution is at most the total modeled mass in such atoms. It is bounded by the true mass in atoms of size at most $2\delta\theta$ plus twice the absolute discrepancy. For this last inequality split by the true size and use $\widetilde w\le|w-\widetilde w|$ when $w>2\delta\theta$ and $\widetilde w<\delta\theta$. By (32) and positivity of $W$, the true contribution tends to zero as $\delta\downarrow0$ after the successive limits. This proves (33). $\square$

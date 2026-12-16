# First Collatz clocks and the leading bits of an integer

16 December 2026 · Research manuscript

For the shortcut $T(2x)=x,\ T(2x+1)=3x+2$, let $u_l$ count the odd inputs before time $l$. Write
$$
    m(x)=\min_{l\ge0}T^l x,\qquad
    \tau(x)=\min\{l:T^l x=m(x)\},\qquad
    d(x)=u_{\tau(x)}(x),\qquad D(x)=\tau(x)+d(x).
$$
These first-minimum clocks are finite for every positive integer, including a start with an unbounded orbit. The ordinary map has the same minimum, first attained at time $D$. On $m=1$ they are precisely the first-arrival clocks at one.

Choose $x$ uniformly in $[2^N,2^{N+1})$, observe $P=\lfloor x/2^r\rfloor$ and let
$$
 \gamma=\log_2 3,\qquad \sigma=1-\gamma/2,\qquad
                     r/N\longrightarrow z\in(0,1).
$$
Given $P$, let $x_i=2^rP+v_i$ use independent uniform completions $0\le v_i<2^r$. The random prefix is included in all unconditioned laws. Natural logarithms are used only when denoted by $\ln$ or in error estimates.

## Statements

Let $B_i$ be independent standard Brownian motions from zero through time one, coalescing upon meeting thereafter. Put $s=1/z$. Use the directing probability measure $\mu_s$ of the exchangeable sequence $B_i(s)/\sqrt s$, the ranked masses $p_j(s)$ of its atoms and the limiting list error $L_k(s)=1-\mathbb E\sum_{j\le k}p_j(s)$ as in [Coalescing Brownian motions](list-arratia.md), LA §1. In particular $L_0=1$. All results below hold for each fixed sample size and fixed positive list size.

**Theorem 1.** For any first-minimum label among
$$
                \tau,\quad d,\quad D,\quad(\tau,d),\quad(m,\tau,d),
$$
the equality partition of the sampled labels converges to the equality partition of $B_i(s)$. Jointly the three normalized clocks of branch $i$ converge to three copies of the same random variable $B_i(s)/\sqrt s$. The normalizations are
$$
 \mathcal Y_\tau=\frac{2\sigma^{3/2}}{\gamma\sqrt N}
                 \left(\tau-\frac N\sigma\right),\qquad
 \mathcal Y_d=\frac{2\sigma^{3/2}}{\sqrt N}
                 \left(d-\frac N{2\sigma}\right),\qquad
 \mathcal Y_D=\frac{2\sigma^{3/2}}{(1+\gamma)\sqrt N}
                 \left(D-\frac{3N}{2\sigma}\right).              \tag{1}
$$
The random distribution of any normalized clock over the completions and the ranked label masses converge jointly to $\mu_s$ and $(p_j(s))$ in the weak and $\ell^1$ topologies. In particular
$$
 \begin{aligned}
  \Pr(\text{two different first-minimum labels})&\longrightarrow
                                      (2/\pi)\arcsin\sqrt z,\\
  \Pr(\text{all }b\text{ first-minimum labels distinct})&\longrightarrow
                                      F_b(1/z),\\
  \text{optimal missed probability with }k\text{ guesses}
                                &\longrightarrow L_k(1/z).
 \end{aligned}                                                   \tag{2}
$$
Here $F_b$ is given explicitly by LA (4), (5). The time of the minimum has leading scale $N/\sigma$. This accounts for the change in the Brownian time parameter from the deadline $N$ used in LA.

**Theorem 2.** For the label of the sampled start, let $Q_N$ be the fraction of its prefix's completions with the same label. Let $X$ be standard normal, independent of the positive random pair $(U,V)$ with
$$
       \Pr(U>u,V>v)=\operatorname{erfc}
                         \left(\frac{u+v}{2\sqrt{s-1}}\right)
                         \qquad(u,v\ge0).
$$
Write $\Phi$ for the standard normal distribution function. Then
$$
 \boxed{\begin{aligned}
     Q_N&\ \Longrightarrow\ Q_s=\Phi(X+V)-\Phi(X-U),\\
     H(\text{first-minimum label}\mid P)
          &\longrightarrow H_*(s)=\mathbb E[-\log_2 Q_s].
 \end{aligned}}                                                  \tag{3}
$$
Every fixed positive moment of the information $-\log_2 Q_N$ converges. These formulas give a distributional refinement of the order of the list size and of conditional entropy at a fixed fraction of visible bits.

**Theorem 3 (restriction to a basin).** The following events $\mathcal A$ are allowed.

* The minimum belongs to any fixed set of positive integers. Use the first-minimum labels above.
* There is a first visit to a fixed finite nonempty set $E$ of positive integers through a specified member. Use the shortcut time, odd count, ordinary time at that shortcut endpoint, or the pair of shortcut time and odd count at that first entry.

Write $p_N=\Pr(\mathcal A)\to p$, with $p$ given by [All dates](all-dates.md), AD §4.4. Assume $p>0$. This includes the first visit to one. For a sampled member of $\mathcal A$ let $Q_N^{\mathcal A}$ be the fraction **among all completions** which also belong to $\mathcal A$ and have its label. Write $S_N(P)=\Pr(\mathcal A\mid P)$ for the fraction in the basin. Then under the law conditioned on $\mathcal A$,
$$
 \begin{aligned}
 Q_N^{\mathcal A}&\ \Longrightarrow\ Q_s,\qquad
 \mathbb E[-\log_2 Q_N^{\mathcal A}\mid\mathcal A]\longrightarrow H_*(s),\\
 H(\text{label}\mid P,\mathcal A)
     &= H_*(s)+\frac{\mathbb E[S_N(P)\log_2 S_N(P)]}{p_N}+o(1).
 \end{aligned}                                                   \tag{4}
$$
Use $0\log_2 0=0$. The last expectation is over the original prefixes. In particular the correction lies between $\log_2 p_N$ and zero. For $M$ independent completions the probability that all belong to $\mathcal A$ and have a common label tends to $p\,\mathbb E Q_s^{M-1}$. The condition on all $M$ is in the event whose probability is measured.

Let $R_k^{\mathcal A}$ be the optimal list error under the conditional law. For real $v\ge0$ interpolate $L_v(s)$ linearly between consecutive integer indices. Then
$$
 \boxed{\quad
 L_{k/p}(s)\le\liminf R_k^{\mathcal A}
             \le\limsup R_k^{\mathcal A}\le L_k(s).
 \quad}                                                         \tag{5}
$$
The lower bound is strictly positive by LA (7). For the full law with a single failure label outside $\mathcal A$ the lower and upper bounds become $p L_{k/p}(s)$ and $\min(L_k(s),p L_{k-1}(s))$. Formulas (4) and (5) need only the law of a single mark.

**Further results.** Sections 7 and 8 treat $r\to\infty$, $r=o(N)$ on the scale of the rare prediction errors. Section 9 gives the exact limits for first entry at one in both regimes, using the additional input [Averaging over powers of three](fan-mixing.md), FM (15). In the limit retain each distinct Brownian class independently with probability $p$. In particular for $r=o(N)$ and $r\to\infty$,
$$
 R_k^{\mathcal A}\sim p^kD_k(r/N)^{k(k+1)/4},\qquad
 H(\mathrm{label}\mid P,\mathcal A)\sim p\,\mathcal H\sqrt{r/N}.
$$
Here $D_k$ is the constant of LA (2), with $D_1=\sqrt2/\pi$, and $\mathcal H$ is given in §8. The density $p$ remains a parameter. We give no criterion for universal arrival at one.

**Inputs and scope.** The main input is [Joint integer flow](integer-flow.md), IF (1), based on [Joint projection](joint-projection.md). We also use the pair estimate SE (15) and the survival bound of [Universal return law](shift-entrance.md), the stopped limit LE (5) and its offset bound LE (9) in [Fixed lists](list-error.md), and [Synchronization](synchronization.md), SY (1). For the minimum we use [Parallel clocks](carry-graph.md), CG (1), and AD §4.4 in its extended modulus range. The information estimates extend [Leading bits](leading-bits.md), LB §6, with [Record cuts](record-cuts.md), RC, and [Terminal gauge](terminal-gauge.md), TG. These are paper arguments, including new estimates in the cited manuscripts. The analytic inputs and their published sources are discussed there. No formal verification, external review or solution of universal convergence is claimed.

## 1. Independently processing the hidden digits

Define the two cuts and a delayed observation by
$$
  S=\lfloor r/\sigma-r^{3/4}\rfloor,\qquad
  t=\lfloor N/\sigma-N^{3/4}\rfloor,\qquad
  f=\lfloor(N-\sigma t)/4\rfloor,\qquad W=t+f .
$$
For a fixed number $M$ of completions, the following model gives, up to $o(1)$ in total variation, the joint law of the relative state at $t$ and the full positions and counts from $W$ onwards. The relative state consists of the counts $a_i$ and the offsets $c_i$ in
$$
         Y_i=3^{a_i-a_0}Y_{\rm ref}+c_i,\qquad
         a_0=\min_i a_i ,
$$
using the first minimizing index as reference. It determines equality of full labels.

1. At $S$ choose independent $a_i\sim\operatorname{Bin}(S,1/2)$ and all relative offsets zero.
2. Run the common fair-digit relative dynamics of IF to $t$.
3. Given that relative state, take the reference at $t$ uniform on the integers of $[2^{N-t}3^{a_0(t)},2^{N+1-t}3^{a_0(t)})$ and continue all trajectories from their indicated positions. Use arbitrary default values on any exceptional states with empty intervals or nonpositive positions.

In fact for $z$ in a compact subinterval of $(0,1)$ the error in this comparison saves a fixed power of $N$ (the exponent may depend on $M$). We explain the reduction, in particular why a very large common odd modulus never has to be removed at once.

First hold $P$ fixed. Apply the one-branch unrestricted part of IF (1) with size parameter $r$ and starting date zero, replacing the intervals at each intermediate date $l$ by
$$
                 [L_l P,L_l(P+1)),\qquad L_l=2^{r-l}3^{a(l)} .
$$
This version follows from the same proof. The interval length is still $L_l$. On revealing $q$ bits the slope $3^{a(l+q)-a(l)}2^{-q}$ takes both endpoints to the corresponding new endpoints before adding the bounded correction. The residue discrepancy, the cost of removing the additive translation, and the projection estimate in IF §2.3 depend on the length alone. Joint projection is uniform in the location of the interval, and the fair-digit bounds and cut dates do not change. Thus the comparison is uniform in the positive integer $P$.

It gives the count $a_i$ at $S$ as above and a uniform integer in
$$
             I_i(P)=[L_iP,L_i(P+1)),\qquad
             L_i=2^{r-S}3^{a_i},                               \tag{6}
$$
in the model. The reported absolute positions and counts are preserved in law only from $S+\lfloor(r-\sigma S)/4\rfloor$ onward. This is earlier than $t$ by order $N$. The independent completions conditional on $P$ permit independent applications, with at most $M$ times the marginal error. We can now use the model joint observation at $t$ and all its future. No actual uniformity of an individual absolute position at $S$ is asserted.

## 2. Combining the branches

Restrict the independent counts to $|a_i-S/2|\le N^{3/5}$ for each $i$, with exponentially small loss in a power of $N$. The restriction is independent of $P$. At fixed counts write $a_0$ for the minimum, $L_0=2^{r-S}3^{a_0}$, $j_i=a_i-a_0$. All $\log_2 L_i$ are $\sigma r^{3/4}+O(N^{3/5})$, and $L_i=3^{j_i}L_0$ exactly. In particular each length is large.

Average over the integer prefixes $P$ in $[2^{N-r},2^{N-r+1})$. The reference position $X$ in (6) has law within $O(1/L_0)$ in total variation of the uniform integer in
$$
                     [2^{N-S}3^{a_0},2^{N+1-S}3^{a_0}).
$$
Indeed the intervals $I_{\rm ref}(P)$ are consecutive with integer cardinalities $L_0+O(1)$. Reweight the reference to this uniform law, keeping all conditional distributions. Its value determines $P$ by the half-open intervals. Each other position, given $X$, is $3^{j_i}X+D_i$ with integer $|D_i|\le L_i$, each value having probability at most $C/L_i$.

We can replace all $D_i$ by zero when testing labels at $t$ and their future. To see this, put $h=\lfloor(N-r)/4\rfloor$. Then $S+h\le t$. For each fixed $d$ with $|d|\le L_i$, the probability that the finite labels from $3^{j_i}X$ and $3^{j_i}X+d$ at equal initial count still differ after $h$ steps is
$$
                        \ll \sqrt{\log(2+|d|)/h}.
$$
This is the pair bound of SE §§1–2, equivalently Joint projection (3). The event depends only on $X\bmod 2^h$. The reference law on the long interval assigns at most twice uniform mass to any such residue, and multiplication by $3^{j_i}$ is a permutation. We use the bound **before** restricting $X$ by any particular value of $D_i$. The actual failure probability is at most $C/L_i$ times the sum of these bounds over all $d$ in range, hence $O_z(N^{-1/8})$. Fusion persists, so a union bound suffices.

The resulting starts at $S$ are precisely $3^{j_i}X$ with the common uniform integer above. Apply IF (1) at size $N$, date $S$ and zero offsets. This proves the model of §1. The argument controls averaged observations over random prefixes. It does not replace the law at every fixed observed prefix by the common-reference experiment.

## 3. The partition at the late cut

In this section use the relative model of §1. We claim joint convergence of the sign coordinates
$$
                     Z_i^*=\frac{2a_i(t)-t}{\sqrt t}             \tag{7}
$$
and the partition by equality of the finite labels at $t$ to $B_i(s)/\sqrt s$ and their equality partition. Here $t/S\to s>1$.

At $S$ the sign coordinates divided by $\sqrt S$ converge to independent standard normals. From $S$ onwards form the auxiliary system which deletes a representative at a count tie, keeping the least index in each tied group. Deleted coordinates follow their representative. At any stopping time before deletion the remaining common coordinate is uniform in the unused bits, with odd coefficient in each branch. For a fixed deterministic horizon of order $S$ all pair count gaps are bounded by a fixed multiple of $S$. Continue the increments independently after the first count tie among remaining representatives. LE (5) therefore applies, uniformly in all admissible starting histories. It gives independent Brownian motions until the first tie in time units $S$ and sign space $\sqrt S$.

Here is the iteration argument. For a limiting strictly ordered starting configuration with finitely many coordinates, the first contact map of the independent paths is almost surely continuous up to a fixed endpoint. Each difference crosses immediately after a hit, and a hit at the endpoint has probability zero. At the first meeting no other pair meets simultaneously almost surely. For disjoint pairs this follows by independence and atomlessness of the hitting times. For a third path one can condition on the meeting pair and use the independent Gaussian density at their positive meeting time. Convergence of the first time and pair thus follows by interpolation, since the discrete count gaps change by at most one. Conditional on that history the smaller system again satisfies the uniform stopped limit. More explicitly, for any convergent sequence of rescaled initial states and starting times with a strictly ordered limit, the stopped convergence holds along that sequence. It is therefore uniform on compact subsets of such states and times by subsequences. One may restrict the configurations after the first hit to a compact subset of strict order and the remaining duration away from zero with arbitrarily small loss, since there is no simultaneous or endpoint meeting. Applying the same reasoning to the remaining paths proves the assertion by induction through at most $M-1$ deletions. In particular the auxiliary partition and terminal positions converge jointly to the coalescing system. Ordering or scaling back by $\sqrt{S/t}$ gives the normalization (7).

For the real relative paths the initial normalized offset of every pair is zero, since the initial positions are $3^{j_i}X$. By LE (9) the square-root means of the normalized offsets are bounded throughout the interval. Except for $O_M(t 2^{-t^{1/4}/2})$ probability they are at most $2^{t^{1/4}}$ at every time, by Markov and a union bound (the threshold here applies to the offsets). At a count tie this bounds the absolute integer displacement of the pair. If the tie is at least $\lceil t^{3/4}\rceil$ steps before $t$, the conditional probability of different finite labels at $t$ is $O(t^{-1/8})$ by SY (1). Impose the bound only at the actual tie, before testing future bits. There are at most $M-1$ deletion links. The chance of any new auxiliary deletion in the last $\lceil t^{3/4}\rceil$ steps tends to zero by the convergence of the meeting times. Therefore, with probability tending to one, all deleted coordinates actually have the labels of their representatives at $t$. Different representatives have different counts then. This proves the claim, including the equality partition.

## 4. From a delayed observation to the first minimum

By CG (1), for a uniform integer in the original octave the first minimum is reached at $N/\sigma+O_{\mathbb P}(\sqrt N)$. Since $N/\sigma-W\gg N^{3/4}$, the actual first minimum occurs after $W$ with probability tending to one, jointly for any fixed number of samples. Thus one can compute the minimum and its first clocks by taking the minimum of the tail from $W$, and adding the already accumulated times and counts. This is a measurable function of the delayed observation. It does not require an algorithm deciding global minimality.

Conditional on the relative state at $t$ in the model, with probability tending to one in that state,
$$
 \max_i |a_i(t)-t/2|\le 2N^{3/5},\qquad
              \max_i|c_i(t)|\le 2^{C_M N^{3/5}}
$$
by IF (2). For every such state branch $i$ at $t$ is uniform on an arithmetic progression of step $3^{a_i(t)-a_0(t)}$ inside the translated octave
$$
           [2^{w_i},2^{w_i+1})+c_i(t),\qquad
        w_i=N-t+\gamma a_i(t)=N-\sigma t+O(N^{3/5}).              \tag{8}
$$
Indeed it is the affine image of a uniform integer in the common reference interval. The logarithm of the step and the logarithm of $2+|c_i(t)|$ are $O_M(N^{3/5})=o(w_i)$. The translation of the endpoints can be discarded at exponentially small cost, retaining the progression class. The extended uniformity of AD §4.4 thus applies by subtracting two cumulative interval laws. In this conditional marginal, the residual first-minimum clocks and the minimum itself obey
$$
 \begin{split}
 \tau_{\rm rem}&=w_i/\sigma+O_{\mathbb P}(\sqrt{w_i}),\\
 d_{\rm rem}&=w_i/(2\sigma)+O_{\mathbb P}(\sqrt{w_i}),\\
 \Pr(m_{\rm rem}\in D_0\mid\text{relative state at }t)
                                  &=p_{D_0}+o(1)                 \tag{9}
 \end{split}
$$
uniformly on the displayed good states for every fixed set $D_0$ of minima. The odd count bound follows by subtraction of the ordinary and shortcut clock estimates. The corresponding conditional probability for first entry through a specified member of $E$ is also $p+o(1)$ by AD. A first entry into $E$, when it occurs, differs in time from the first minimum by a bounded amount depending only on $E$. If entry is first, the remaining time is fixed by the entry point. If the minimum is first, it is at most $\max E$ and has one of finitely many fixed continuations reaching $E$. The difference in odd counts is bounded as well.

Since $f=\lfloor(N-\sigma t)/4\rfloor$, (9) implies that in the model the residual minimum and any indicated entry occur after the extra $f$ steps with probability tending to one. The same holds after the delay for the original starts by the first paragraph. We may consequently use (9) for the observation kept in §1. The conditional marginal statement is not a claim of independence amongst the different residual branches.

Substitution from (8) gives, jointly for the finitely many branches, in the model with the negligible exceptions just specified,
$$
 \begin{split}
  \tau_i&=N/\sigma+(\gamma/\sigma)(a_i(t)-t/2)+o_{\mathbb P}(\sqrt N),\\
  d_i&=N/(2\sigma)+(1/\sigma)(a_i(t)-t/2)+o_{\mathbb P}(\sqrt N).
 \end{split}                                                     \tag{10}
$$
Indeed $\sqrt{w_i}=O(N^{3/8})$. The factors of (1) turn the deviations into $Z_i^*+o_{\mathbb P}(1)$ since $\sigma t/N\to1$. This applies to first entry on the corresponding event as well.

At equal finite labels at $t$ the entire later paths and counts agree, so all the indicated first-minimum labels agree, up to the already discarded events. For two different finite labels, (7) and the joint partition convergence in §3 show that the probability of distinct labels with $|Z_i^*-Z_j^*|\le\epsilon$ has upper limit tending to zero as $\epsilon\downarrow0$. This follows because in the limit distinct classes have different coordinates. By (10) different classes therefore have different values of each of the three clocks with probability tending to one. This proves the partition and coordinate assertions of Theorem 1. The joint convergence of the random measures and ranked masses follows by the mixed moment argument of LA §3. The directing measure is purely atomic at $s>1$, giving the $\ell^1$ topology. Taking expectations of the largest $k$ masses gives (2).

We record the additional conclusion needed for a restricted basin. Let $\Pi$ denote the partition at $t$, and $G$ any test of the relative state with $|G|\le1$. For each specified branch in a fixed sample,
$$
              \mathbb E[{\bf1}_{\mathcal A_i}G]
                         =p\,\mathbb E G+o(1).                    \tag{11}
$$
This follows in the model from (9) and then for the original variables by the delayed comparison. One may also select the branch index as a function of $\Pi$, by summing over its finitely many possibilities. Except on probability $o(1)$ the event $\mathcal A_i$ is constant in each class of $\Pi$, and the labels of the retained classes are distinct. This last statement uses the bounded difference for a fixed $E$ and (10). In particular, one mark is asymptotically independent of the full unmarked partition and of its normalized coordinates. Joint independence of several marks does not follow from (11).

## 5. Lists and the mass of the sampled class

For a fixed sample of $M$ completions let $w_1\ge w_2\ge\cdots$ be the empirical fractions of the classes of $\Pi$, padded with zeros and with ties broken using sample indices. Write $B_j$ for the indicator of $\mathcal A$ on a representative of class $j$, taking zero for a missing class. By (11), a bounded function of the empirical partition times $B_j$ can be averaged by replacing $B_j$ by $p$ on existing classes, at a cost $o(1)$ for fixed $M$.

The fraction of the entire sample covered by the best $k$ guesses for the retained labels is, up to the exceptional events of §4, the sum of the largest $k$ values $w_j B_j$. It is at least $\sum_{j\le k} w_jB_j$. For an upper bound put $h=\lfloor k/p\rfloor$. For every assignment of the indicators, the sum is at most
$$
                \sum_{j\le h}(w_j-w_{h+1}) B_j+k w_{h+1}.
$$
Indeed each selected atom has a portion of size at most $w_{h+1}$ and only the first $h$ can have a positive excess. By (11) and the unmarked limit, then taking $M\to\infty$, the lower and upper bounds on expected coverage are
$$
      p\,\mathbb E\sum_{j\le k}p_j(s),\qquad
      p\,\mathbb E\left(\sum_{j\le h} p_j(s)
                          +(k/p-h)p_{h+1}(s)\right),
$$
respectively. The empirical approximation is uniform in $N$ because, conditionally on $P$, the mean error in the sum of the top $k$ **subprobability** masses is at most $\sqrt{k/M}$ by the variance estimate of LA §3.1. The unmarked empirical limit is justified by the same estimate, or for the $h+1$-st mass by differencing two such sums. Divide by $p_N$ to pass to the successful law. Subtracting from one proves (5). With a failure symbol, the miss probability is at least the unconditioned miss on the retained labels. One strategy uses a slot for failure and the remaining slots for the retained labels. Another uses the $k$ largest unmarked classes and gives the associated output for each, including failure when needed. Formally this last bound can first be applied in the empirical sample, using the agreement statement of §4, and then passed to the full law. This proves the two bounds for the full law.

For the mass of a sampled class and each integer $l\ge0$, $\mathbb E Q_N^l$ is the probability that $l+1$ independent completions have the same label. With the restriction, $p_N\mathbb E[(Q_N^{\mathcal A})^l\mid\mathcal A]$ is the probability that all of them belong to $\mathcal A$ with a common label. This last event agrees with $\{\Pi\text{ has one class}\}\cap\mathcal A_1$ except on probability $o(1)$ by §4. Thus (11) gives the same limiting moments for both mass distributions, after division by $p_N$ in the restricted case.

To identify the moments, take $l+1$ independent standard normal starting positions at time one, writing the first as $X$. By order preservation and pair consistency, all coalesce by $s$ with probability $\operatorname{erfc}(\text{range}/(2\sqrt{s-1}))$, conditional on those positions. The mixed derivative of the joint survival function for $U,V$ in Theorem 2 gives the probability density
$$
         \frac{u+v}{2\sqrt\pi(s-1)^{3/2}}
                    \exp\!\left(-\frac{(u+v)^2}{4(s-1)}\right)
                    \qquad (u,v>0).
$$
Conditional on the positions, the chance that all lie in $[X-U,X+V]$ is exactly the same, since the two required one-sided distances sum to the range. Conditioning instead on $X,U,V$ gives $Q_s^l$. Moments on $[0,1]$ determine the distribution. This proves both mass limits, including the joint-success assertion of Theorem 3.

## 6. Information and periodic records

To pass from the mass limits to information we need uniform integrability. We give a version for all resolutions. Write $m_0=N-r$ and $B=\sqrt{(N+1)/(m_0+1)}$. For the unconditional first-minimum label, and for the subprobability mass of any of the restricted labels in Theorem 3 on its event,
$$
 \Pr\{|\log_2(BQ_N)|>u\}\ll 2^{-cu},\qquad
 \Pr\{|\log_2(BQ_N^{\mathcal A})|>u\mid\mathcal A\}
                                              \ll_{\mathcal A} 2^{-cu}
                      \qquad(u\ge0).                            \tag{12}
$$
Here $N$ is sufficiently large, $0\le r\le N$ and $p>0$ in the restricted case. The same estimates hold with constants depending on the fixed entry set. The subprobability version uses the original denominator $2^r$.

We explain the changes to the proof of LB §6. Choose a fixed threshold $A\ge4$, at least $\max E$ in the entry case. Starting with $x$, stop at the first strict record $v$ which is at most $A$ or fails the record test RC (8), with $\delta=(2-\gamma)/4$. The cut exists on every trajectory. If its first minimum is greater than $A$, that record necessarily fails the test. Before the cut all records pass and are above $A$. Thus the cut occurs by the first minimum, and also by any first entry in $E$. Write $k,u'$ for the counts of shortcut steps and odd inputs to the cut, $L_v=1+\log_2 v$, and $\mathcal C=(v,k,u')$ for the augmented label. This label determines the minimum clocks and any of the indicated events and entry clocks, since the remaining path is fixed by $v$.

The estimates (18)–(22) of LB hold under the **full octave law** for this cut. In detail, the possible records are the failures of the rank test together with the fixed small values. RC (7), (16), (17) apply to the paths reaching their first such record. They give probability $O(L_v^2/v)$ for each $v$, an exponential tail for $L_v$, and summability of $L_v^a/v$ over the possible values for each fixed exponent $a$. The geometric stages preceding $v$ give $k\le(N+1)/\delta$, $k-\gamma u'=\log_2 x-\log_2 v+O(1)$ and the inverse multipliers bounded by $\min(1,2v2^{-\delta j})$ at every depth $j\le u'$. The passage-window proof of LB (20) first bounds an exceptional set in the whole octave and uses just these record properties. The local comparison LB (21) drops the requirement of being the selected cut, applies the fixed-total projection to the last part of a word satisfying the multiplier restrictions, then divides by a denominator of order $2^N$. That denominator here is exactly $2^N$. No condition on the future from $v$ enters those steps. This gives the same bound for every augmented atom and every event on the indicated initial inverse segment. Consequently the heavy-atom argument of LB §6.3 using TG (12) is unchanged.

The small-atom argument of LB §6.4 needs a uniform cover with cost polynomial in $v$. Here a record can be periodic. For a cycle through $v$ let $w$ be its lap multiplier. The product formula on the lap gives
$$
                  w^{-1}=\prod_{\mathrm{odd\ inputs}\ a}
                     (1+1/(3a))\ \ge\ 1+1/(3v).
$$
Indeed the first odd input is reached from $v$ by divisions and is at most $v$. The total multiplier of **all** visits from a positive source $x'$ to $v$ is therefore at most $v(3v+1)/x'$, including the nonperiodic case. One can use the entire visit family in TG (17). Its synchronization argument may replace a covered word by another visit, so allowing all visits matters here. The deeper words then cost at most a polynomial in $v$ times $\sqrt{m_0+1}$ by the harmonic sum of TG §4.1 through rank $m_0+\log_2 v$. The shallow words cost at most a fixed multiple of $(4/3)^{\log_2 v}$. This proves the required polynomial dependence even for a cycle. All other parts of LB (25), (26) use only the prefix estimates already obtained and the same cover. In particular with $\pi_x=\Pr(P=P(x),\mathcal C=\mathcal C(x))$ under the full law, LB (23), (26) give both exponential tails of $\log_2(2^{m_0}B\pi_x)$.

At fixed $v$ and final label there are only $O(1)$ choices of $\mathcal C$. If the label fixes the odd count, subtract the remaining count determined by $v$ and use $k-\gamma u'=N-\log_2 v+O(1)$ to bound the number of $k$. If it fixes the shortcut time this works in reverse. If it fixes the ordinary time it determines $k+u'$ instead, and the two linear forms still give bounded multiplicity. This applies to either destination. For a retained label in a fixed prefix, consider the share $b_x$ of its mass due to its actual augmented label. The chance that $b_x<1/T$ with $v\le\sqrt T$, under the sampled law, is $O(T^{-1/2})$ by the multiplicity bound. The discarded larger records have probability $O(T^{-c})$. For the restricted law these estimates can be divided by $p_N$, bounded away from zero. Since $P$ is uniform under the original law and $\mathcal C$ determines membership, the actual mass with denominator $2^r$ is $2^{m_0}\pi_x/b_x$ in both cases. This proves (12).

For $r/N\to z\in(0,1)$, $B$ stays bounded. The limiting variable $Q_s$ is positive almost surely. Hence (12) and the mass limits give convergence of all fixed information moments, in particular (3) and the first line of (4). The conditional probability of a retained label given $P$ on the restricted law is $Q_N^{\mathcal A}/S_N(P)$. The observed prefix under that law has density $S_N(P)/p_N$ relative to the full prefix distribution. Taking logarithms and expectations gives (4), with the stated bounds by convexity of $x\log_2 x$ on $[0,1]$. This completes Theorems 1–3. $\square$

### 6.1. The scale as the visible fraction tends to zero

A consequence of the explicit law in (3) is
$$
 H_*(s)=\tfrac12\log_2\frac1{s-1}
          +\tfrac12\log_2(2\pi e)-\mathbb E\log_2 R+o(1)
                 \qquad(s\downarrow1),                          \tag{13}
$$
where $R$ has density $r^2 e^{-r^2/4}/(2\sqrt\pi)$ for $r>0$. Indeed write $(U,V)=\sqrt{s-1}(U_0,V_0)$ with fixed law, so $R=U_0+V_0$. The mass divided by $\sqrt{s-1}$ tends pointwise to $R\varphi(X)$, with $\varphi$ the standard normal density. For $s-1\le1$ it is between $R\varphi(|X|+R)$ and $R/\sqrt{2\pi}$. Their logarithms are integrable. This proves (13) by dominated convergence. The expansion in (13) is for the limiting function. It does not assert uniformity of (3) as the visible fraction varies with $N$.

### 6.2. Very short prefixes

If $r/N\to1$, then for every fixed $k$ the first-minimum list error tends to one. Indeed the probability of two equal labels decreases as more low bits are hidden, by the conditional second-moment inequality applied to each label probability. It is bounded in the limit by $1-F_2(1/z_0)$ for every fixed $z_0<1$ by comparison with $\lfloor z_0N\rfloor$ hidden bits. Let $z_0\uparrow1$. The expected covered fraction of $k$ guesses is at most the square root of $k$ times the pair equality probability, with the product under the square root. For the restricted labels the same conclusion follows from monotonicity of optimal error under the restricted law, using (5) and $L_j(1/z_0)\to1$ for each fixed $j$. With a failure symbol the limiting optimal error is $p$ by the full-law bounds there.

## 7. When only a vanishing fraction of bits is hidden

We now assume $r\to\infty$, $r=o(N)$, and put $x_*=r/N$. Keep $k\ge1$ fixed and let $b=k+1,\ \beta=b(b-1)/4$. As in LA, write $V$ for the Vandermonde product in the indicated dimension, $Z$ for $b$ independent standard normals,
$$
  A_b=\frac{\mathbb E|V(Z)|}{b!\prod_{j=0}^{b-1}j!},\quad
  C_b=A_b\mathbb E|V(Z)|,\quad
  q_i(v)=\Phi(v_i)-\Phi(v_{i-1})\quad(1\le i\le b),
$$
with $-\infty=v_0<v_1<\cdots<v_k<v_b=\infty$. The use of $V$ for the polynomial is separate from the random distance in (3). Write $w$ for the ranked class probabilities of a first-minimum label given the prefix, and $q(v)^\downarrow$ for the ranked interval masses with zero padding.

**Theorem 4.** Let $G$ be any bounded function of nonincreasing probability vectors which is Hölder for the supremum norm with an exponent $0<\eta\le1$ and vanishes on vectors having at most $k$ positive entries. Then
$$
 \boxed{\displaystyle
 x_*^{-\beta}\mathbb E G(w)
   \longrightarrow
     k! A_b\int_{v_1<\cdots<v_k} V(v)G(q(v)^\downarrow)\,dv .}     \tag{14}
$$
In particular for first-minimum labels the optimal list risk and the distinctness probability satisfy
$$
 R_k^{\min}(N,r)\sim D_k x_*^\beta,\qquad
 \Pr(\text{all }b\text{ distinct})\sim C_b x_*^\beta ,           \tag{15}
$$
with the positive constant $D_k$ of LA (2). In the case $k=1$ the risk is asymptotic to $(\sqrt2/\pi)\sqrt{r/N}$. Combining with Theorem 1, §6.2 and LA (5), (29) gives
$$
                   R_k^{\min}(N,r)\sim L_k(N/r)                 \tag{16}
$$
uniformly over all $N\ge r$ as $r\to\infty$. For distinctness the corresponding uniform equivalent is $F_b(N/r)$.

For the restriction of Theorem 3 let $R_k^{\rm full}$ denote the risk with a failure symbol. Then
$$
 \begin{aligned}
 (b-k/p)_+ D_k
   &\le \liminf x_*^{-\beta}R_k^{\mathcal A}
     \le \limsup x_*^{-\beta}R_k^{\mathcal A}\le D_k,\\
 \big(1-b(1-p)/2\big)_+D_k
   &\le\liminf x_*^{-\beta}R_k^{\rm full}
     \le\limsup x_*^{-\beta}R_k^{\rm full}
                                   \le \min(1,bp/k)D_k .
 \end{aligned}                                                   \tag{17}
$$
The lower constants here can be zero. For first arrival at one, the sharp order for fixed lists, with positive lower comparison constants, is proved independently in [Sharp orders](list-refinement.md), LR. The estimates (17) use only one marginal mark at a time.

### 7.1. Rare configurations of a fixed sample

We give the argument for the transfer, since absolute errors in §§1–4 could exceed the probabilities in (15) by arbitrarily large factors. For a fixed number $M\ge b$ of completions take a date $l=\lfloor\rho N\rfloor$ with $\rho>0$ small depending on $M$. For all large $N$ we have $r<l<N$. Reveal the low $l$ digits of all branches by conditioning on the $v_i$ and the low $l-r$ digits of $P$. These histories have exactly the fair-bit law. Let $\mathcal B$ be the event of at least $b$ distinct finite labels at $l$. By LA (18) and the union bound over subsets of size $b$,
$$
                         \Pr(\mathcal B)\ll_M x_*^\beta.         \tag{18}
$$
For at least $b+1$ distinct labels the bound is $O_M(x_*^{\beta_{b+1}})=o(x_*^\beta)$, with zero probability when $M=b$.

The event of any early minimum, up to $W=t+f$, costs $O_{M,A}(N^{-A})$ for every fixed $A$. Indeed IF (4) bounds the probability of visiting a value below $2^{(N-\sigma t)/2}$ before that date. By the record estimate used in §6 the minimum has tail $\Pr(m>Y)\ll Y^{-c}$ since $m\le v$. For entry into the fixed set $E$, (4) of IF already rules out earlier entry with the same cost. These bounds are applied to the marginal original octave before any conditioning. Thus, apart from negligible events, equality at $l$ forces equality of every later first-minimum label and agreement on membership and the indicated entry labels. In particular the event of at least $b$ classes of the eventual labels requires $\mathcal B$.

At $l$ except on an exponentially small set in a power of $N$ all counts differ from $l/2$ by at most $N^{11/20}$ and the affine corrections have size at most $2^{N^{11/20}}$. This follows from marginal binomial tails and the square-root correction estimate ST (5) in [Typical shifts](shift-typical.md). The offsets relative to the minimizing branch then satisfy the hypotheses of IF (1). Indeed their initial differences are at most $2^r$, so their contribution after multiplication by $3^{u_l}2^{-l}$ is exponentially small since $r=o(N)$. The correction terms cost at most $2^{O_M(N^{11/20})}$ after allowing the powers of three from count differences.

To check the actual reference law, write $2^rP=2^l H+B_0$ with $0\le B_0<2^l$ and $H$ uniform in the remaining octave. For the minimizing branch $i$ at count $a_0$ the reference is $3^{a_0}H+T^l(B_0+v_i)$, in a single class modulo $3^{a_0}$ on a translate of $[2^{N-l}3^{a_0},2^{N+1-l}3^{a_0})$. The translation is at most $3^{a_0}+2^{N^{11/20}}$, since $B_0+v_i<2^l$. Take $\rho$ small enough that the modulus and translation satisfy the initial bounds of IF (1). Applying that estimate **only on $\mathcal B$** gives error $o(x_*^\beta)$ in the unconditioned probabilities of all restricted observations. The relative evolution from $l$ to $t$ is exactly the continuation of the fair-bit experiment. The estimates apply with the history through $l$ retained. This is the argument of IF §4.2 with growing independent completions.

Consequently the laws of configurations with at least $b$ finite classes at $t$ can be read from LA §§4–7, with its deadline replaced by $t$. Its scale $n/t$, with $n=\lfloor r/\sigma\rfloor$, is asymptotic to $x_*$. In particular the limiting mass of $b$ distinct marked labels, divided by $x_*^\beta$, is $C_b$. The corresponding ordered sign coordinates have a limiting density on strict order by LA (30), (31). Hence on the scale $x_*^\beta$, the cost of having any two distinct classes within $\epsilon$ in normalized count coordinates has upper limit tending to zero with $\epsilon$. For $M>b$ extend any such pair to $b$ representatives and take a finite union. By (9), (10) on the conditional good states in the experiment, each first-minimum clock has the same normalized value as (7) up to $o_{\mathbb P}(1)$, and one chosen mark has probability $p+o(1)$. The errors are paid on the event (18). Good states at $t$ fail with negligible probability by IF (2). Equality within a class persists. Thus the same statements hold for actual first-minimum labels, including their order, with error $o(x_*^\beta)$ on configurations with at least $b$ classes. For restricted labels retain the classes marked by $\mathcal A$, with distinct retained outputs. The analogue of (11) holds with error $o(x_*^\beta)$ on these configurations.

Here is the empirical consequence. Let $\widehat w$ be the ranked frequencies of first-minimum labels in the $M$-sample, and let $\widehat q(v)$ denote the frequencies of $M$ independent standard normals in the intervals cut by $v$. LA (23), summed over the consecutive blocks of the sample in the initial count order used there, gives
$$
 \lim x_*^{-\beta}\mathbb E G(\widehat w)
    =k! A_b\int_{v_1<\cdots<v_k}V(v)
                    \mathbb E\,G(\widehat q(v)^\downarrow)\,dv . \tag{19}
$$
The initial ordering date $n+\lceil n^{3/4}\rceil$ in LA precedes $l$. The exceptions to consecutive blocks with at least $b$ labels have probability $o(x_*^\beta)$ for fixed $M$ by LA (19). Fewer blocks give zero, including when a Gaussian interval has no sample. The same argument works for the ordered block sizes and one specified mark before ranking.

### 7.2. Approximation uniformly on the rare scale

The following stronger bound at the earlier date $N$ will be useful. For one uniform original start the probability of reaching the minimum by $N$ is $O(e^{-cN})$. Before $N/2$ all positions are at least $2^{N/2}$. From $\lfloor N/2\rfloor$ to $N$ they are at least $3^{N/8}$ except for the binomial tail $u_{\lfloor N/2\rfloor}<N/8$, by $T^j x\ge3^{u_j}2^{-j}x$. Use again the power tail for the global minimum. First entry in a fixed set by $N$ has the same bound. Therefore except for prefix probability $O(2^r e^{-cN})$ **all** completions have every required future label determined by their finite labels at $N$. Even after a further factor $2^r$ this exception is smaller than every power of $N^{-1}$, since $r=o(N)$.

Use the layers of LR §3 at $a=C_0r$, with $\mathcal G$ the low $a-r$ prefix bits, $w'_j$ the fraction in layer $j$, and $K_j$ the number of finite labels at **date $N$** in layers through $j$. Then
$$
       \mathbb E w'_j\ll e^{-cj},\qquad
       \Pr(K_j\ge b\mid\mathcal G)\ll_b(1+j)^{4\beta}x_*^\beta    \tag{20}
$$
by LR (11), (12). The weights $w'_j$ are $\mathcal G$-measurable. We use the full finite-label counts also when the eventual outputs are coarser or restricted.

For (14) extend $G$ to ranked subprobability measures by adding any missing mass to the largest entry, using the unit vector if empty. The extension still vanishes on support size at most $k$. For two subprobability vectors the supremum distance after this operation is at most their previous supremum distance plus the difference in total mass in absolute value. Sorting cannot increase a supremum bound between aligned lists of coordinates. Adding a layer of mass $w'_j$ thus changes the test by at most $C_G(w'_j)^\eta$, and the change vanishes if $K_j<b$ on the good prefixes of §7.2. For empirical measures the same assertion uses the sampled mass of the layer, whose $\eta$-moment conditional on the prefix is at most $(w'_j)^\eta$ by concavity. By (20) the cost after scaling by $x_*^{-\beta}$ of discarding all layers above $J$ is at most
$$
                         C_{G,b}e^{-c_\eta J}+o(1)
$$
for either law. In detail, sum $(1+j)^{4\beta}\mathbb E(w'_j)^\eta$ over $j>J$ and use Jensen. The exceptional prefixes can be removed once for both bounded tests.

For the first $J$ layers the difference between empirical and actual tests vanishes when $K_J<b$ on good prefixes. The conditional $\eta$-moment of the sum of the supremum error and the total-mass error is $O(M^{-\eta/2})$, by the variance bound for subprobabilities in §5. Thus the scaled difference of expectations is at most $C_{G,b}(1+J)^{4\beta}M^{-\eta/2}+o(1)$. Let $M\to\infty$ at fixed $J$ and then $J\to\infty$. On the right of (19), deleting the smallest Gaussian interval and combining its mass with the largest gives
$$
 |\mathbb E G(\widehat q(v)^\downarrow)|
      \le C_G \mathbb E(\min_i\widehat q_i(v))^\eta
      \le C_G(\min_i q_i(v))^\eta
      \le C_G \Phi(-\max_i|v_i|)^\eta .
$$
This is integrable against $V(v)$. Pointwise convergence and domination prove (14). Taking $G(w)=1-\sum_{i\le k} w_i$ gives the first part of (15), and the distinctness assertion was proved in §7.1. The uniform conclusions follow by taking a subsequence on which $r/N$ converges in $[0,1]$, using continuity at finite positive Brownian times and the rare asymptotics at infinity.

For (17) use the empirical optimum as in (27) of LA, with the finite labels at $N$ controlling the number of eventual outputs on the good prefixes. For retained labels the empirical measure is a subprobability. The change upon adding a layer is at most its mass and is zero if $K_j<b$. The same conditional approximation as above thus holds for either risk, before division by $p_N$ in the restricted law. For fixed sample size only the event of exactly $b$ unmarked classes matters on the rare scale. On that event the unmarked risk is the smallest class fraction. The restricted missed mass equals this fraction if all $b$ marks are retained, and is zero otherwise. The full-law missed mass equals this fraction if at most one mark fails, and is zero otherwise, since failures share a single output. Let $T$ be the number of marked successes. The indicators can be bounded by
$$
   T-k\le {\bf1}_{T=b}\le T/b,\qquad
   1-(b-T)/2\le{\bf1}_{T\ge b-1}\le T/(b-1).
$$
Trivial bounds zero and one are available too. In expectations against the smallest class fraction on this event we may replace $T$ by $bp$ by the single-mark conclusion of §7.1. Passing from the sample to the full optimum and dividing the restricted risk by $p_N$ gives (17). $\square$

## 8. Small classes and the exact first-order information cost

There is a corresponding formula for tests which sum contributions over arbitrarily many small classes. Continue to suppose $r\to\infty,\ r=o(N)$. Let $g$ be any fixed Hölder function on $[0,1]$ with $g(0)=g(1)=0$. For each prefix let $w_i^{\mathcal A}$ be the masses of its retained labels with the original denominator $2^r$. Taking every label to be retained gives the first-minimum case with $p=1$. We have
$$
 \boxed{\displaystyle
 \lim\sqrt{N/r}\ \mathbb E\sum_i g(w_i^{\mathcal A})
       =\frac{p}{\sqrt\pi}\int_{\mathbb R}
                     \{g(\Phi(v))+g(1-\Phi(v))\}\,dv .}          \tag{21}
$$
Indeed the integrand decays at a Gaussian rate by the endpoint conditions and Hölder continuity. The prefactor $p$ concerns the **unnormalized** masses among all completions. In particular write
$$
 \mathcal H=\frac1{\sqrt\pi}\int_{\mathbb R}
       [-\Phi(v)\log_2\Phi(v)-(1-\Phi(v))\log_2(1-\Phi(v))]\,dv.
$$
Taking $g(u)=-u\log_2u$ gives
$$
 \begin{split}
 H(\text{first-minimum label}\mid P)&\sim\mathcal H\sqrt{r/N},\\
 \mathbb E[-\log_2 Q_N^{\mathcal A}\mid\mathcal A]
                                      &\sim\mathcal H\sqrt{r/N},\\
 H(\text{label}\mid P,\mathcal A)
       &=\mathcal H\sqrt{r/N}
           +\frac{\mathbb E[S_N(P)\log_2 S_N(P)]}{p_N}
           +o(\sqrt{r/N}).
 \end{split}                                                     \tag{22}
$$
The correction in the last line can be of the same order as the first term. Section 9 evaluates it using FM. The choice $g(u)=u(-\log_2 u)^a$ works for every fixed $a>0$. For the full first-minimum distribution one can also take $g(u)=u^\alpha-u$ for each $\alpha>0$ to obtain the asymptotic difference of the expected sum of $\alpha$-powers from one.

To prove (21), include all failures as one label in a probability vector $w^{\rm all}$ and let $i_*$ index its largest mass, using an arbitrary tie rule. For every fixed $0<\alpha\le1$ we claim
$$
             \mathbb E\sum_{i\ne i_*}(w_i^{\rm all})^\alpha
                                      \ll_\alpha\sqrt{r/N}.       \tag{23}
$$
The same holds with no failure symbol if every label is retained. On the good prefixes of §7.2 choose a reference output in the first nonempty layer. Excluding that output increases or preserves the sum compared with excluding a largest atom. Split each other atom into its contributions from successive layers and use subadditivity of the $\alpha$-power. In every nonempty layer $j$ the reference is already in the layers through $j$. Thus the number of other outputs in the layer is at most $(K_j-1)_+$, and each layer contribution per output is at most $(w'_j)^\alpha$. This bounds the sum by $\sum_j(w'_j)^\alpha(K_j-1)_+$. In LR (10) the maximum relevant $j$ is $O(r)$ deterministically by the count range and the maximal affine correction. Hence $N-C_0r\ge200(1+j)$ eventually for all these layers. LR (13) gives
$$
              \mathbb E[(K_j-1)_+\mid\mathcal G]
                        \ll (1+j)^2\sqrt{r/N}
$$
also for the empty collection. Sum using (20) and Jensen. The bad prefixes contribute at most $O(2^{2r}e^{-cN})$ by §7.2 since there are at most $2^r$ labels. This proves (23).

Choose $0<\eta\le1$ so that $g$ is $\eta$-Hölder. Replacing each mass by its empirical frequency in an independent $M$-sample costs in expected absolute difference, conditionally on the prefix, at most
$$
 C_g M^{-\eta/2}\sum_i\big(w_i^{\rm all}(1-w_i^{\rm all})\big)^{\eta/2}
       \le 2 C_g M^{-\eta/2}\sum_{i\ne i_*}(w_i^{\rm all})^{\eta/2}.
$$
Use the binomial variance and bound the term for $i_*$ by subadditivity applied to $1-w_{i_*}^{\rm all}$. This controls the retained sum as well. Thus (23) gives error $O_g(M^{-\eta/2})$ on the scale in (21).

For fixed $M$, a single unmarked class contributes zero because both endpoints of $g$ vanish. More than two classes have probability $o(\sqrt{r/N})$, and the sum is bounded by $M\|g\|_\infty$. For exactly two classes, (19) and the single-mark factor from §7.1 give the right side of (21) with the empirical Gaussian interval frequencies replacing $\Phi(v),1-\Phi(v)$. Indeed $A_2=1/\sqrt\pi$. The expected absolute integrand is bounded by $2C_g\Phi(-|v|)^\eta$ by concavity. Let $M\to\infty$ using dominated convergence and the empirical error bound. This proves (21) and (22). $\square$

As a consequence the limiting function of (3) satisfies
$$
                        H_*(s)\sim\mathcal H/\sqrt s
                                     \qquad(s\to\infty).          \tag{24}
$$
For any sequence $s_j\to\infty$, at each fixed $s_j$ use (3) with $r/N\to1/s_j$ to choose $r_j\ge j$ and $N_j$ so that the entropy error is at most $1/(j\sqrt{s_j})$ and $s_j r_j/N_j=1+O(1/j)$. Apply (22) to this sequence. This proves (24) without an interchange of unquantified limits.

Finally (21) applies also to the **finite** labels at date $N$ with the change of scale $\sqrt{N/r}\mapsto\sqrt{\sigma N/r}$ and $p=1$. For this experiment the empirical identity is LA (23) at $b=2$, and LR (13) controls the same $K_j$ directly, with no need to compare premature minima. These constants separate the cost of predicting a finite endpoint from that of predicting the first time of the global minimum.

## 9. Exact first-entry laws using independent marks

The input in this section beyond the preceding proofs is FM (15), including its version for bounded functions with a natural mean and invariance under $x\mapsto Tx$ for all $x$ above a fixed threshold. This covers the specified first entrant of Theorem 3 by AD §4.4. Minimum membership can be used directly as a function of the minimum in FM (15).

For $1<s<\infty$ take independent Bernoulli variables $I_i$ of parameter $p$, independent also of the Brownian directing measure. Define
$$
 v_i=p_i(s) I_i,\qquad S_s=\sum_i v_i,\qquad
 e_k(w)=\sum_{i>k} w_i^\downarrow .
$$
The arrow orders a finite or summable nonnegative list in nonincreasing order. A comma inside the argument of $e_k$ below appends an extra atom. Set
$$
 \begin{split}
 L_{k,p}^{\mathcal A}(s)&=p^{-1}\mathbb E e_k(v),&
 L_{k,p}^{\rm full}(s)&=\mathbb E e_k(v,1-S_s),\\
 H_p^{\mathcal A}(s)&=H_*(s)+p^{-1}\mathbb E[S_s\log_2 S_s],&
 H_p^{\rm full}(s)&=pH_*(s)-\mathbb E[(1-S_s)\log_2(1-S_s)] .
 \end{split}                                                     \tag{25}
$$
At $s=1$ define the two list limits to be $1$ and $p$ respectively. The terms with zero mass in the entropy formulas have value zero.

**Theorem 5.** For $r/N\to z\in(0,1)$ the partition and normalized coordinates in Theorem 1 have, jointly, independent marks on their distinct limiting classes, each retained with probability $p$. The retained class masses with the original denominator converge in $\ell^1$ in law after ranking to $v^\downarrow$, and $S_N(P)$ converges in law to $S_s$ for $s=1/z$. For any of the allowed labels the restricted and full optimal risks and entropies converge to the respective quantities in (25). In the full law all failures share one symbol.

For $r\to\infty,\ r=o(N)$ the limits on the rare scales are
$$
 \boxed{\begin{aligned}
 R_k^{\mathcal A}
    &\sim p^kD_k(r/N)^{\beta_{k+1}},\\
 R_k^{\rm full}
    &\sim p^k\{p+(k+1)(1-p)\}D_k(r/N)^{\beta_{k+1}},\\
 H(\mathrm{label}\mid P,\mathcal A)
    &\sim p\,\mathcal H\sqrt{r/N},\\
 H(\mathrm{label\ with\ failure}\mid P)
    &\sim p(2-p)\,\mathcal H\sqrt{r/N}.
 \end{aligned}}                                                  \tag{26}
$$
In particular the constants for conditional first arrival at one use its natural density $p$, without a hypothesis that $p=1$. Uniformly over $N\ge r\to\infty$,
$$
 R_k^{\mathcal A}\sim L_{k,p}^{\mathcal A}(N/r),\qquad
 R_k^{\rm full}\sim L_{k,p}^{\rm full}(N/r).                     \tag{27}
$$

### 9.1. Applying the separated-row estimate

Take a fixed sample and the relative state in the comparison experiment at $t$. Use all surviving finite classes, one representative each. Suppose (8) holds with the indicated bounds on deviations and offsets, and any two representatives have counts separated by at least $N^{7/16}$. Put
$$
          H=N-t+\gamma\lfloor t/2\rfloor,\qquad
          j_i=a_i(t)-\lfloor t/2\rfloor .
$$
Thus $H\asymp N^{3/4}$, $|j_i|\le H^{9/10}$ for large $N$, and the gaps divided by $\sqrt H$ tend uniformly to infinity. In this experiment the joint law of the representative marks differs by $o(1)$ in total variation from independent Bernoulli marks, uniformly in these states.

Indeed the reference at $t$ may be taken as $\lfloor 2^H3^{j_0}z'\rfloor$ with the least exponent $j_0$ and a common uniform $z'\in[1,2)$, up to an exponentially small error. Each other position is $3^{j_i-j_0}$ times the reference plus $c_i(t)$. As in FM §7.1 we may replace these by $\lfloor 2^H3^{j_i}z'\rfloor$. To see this, on the complete cells of the reference variable the fractional part is uniform and independent of the integer part. Thus after fixing it the replacement changes an additive offset of logarithmic size $O_M(N^{3/5})$. Use JP (3) up to $\lfloor H/8\rfloor$ steps with equal initial counts and the common odd multiplier. The resulting probability of a difference is $O_M(\sqrt{N^{3/5}/H})$. Both paths have exponentially large positions through those steps, by halving. The true marks can therefore be read from the later trajectories with error $o(1)$, by (9) and the analogous marginal tightness for the replacement. A union bound over representatives suffices. Now FM (15) gives the asserted product law on the common variable $z'$. Uniformity follows by applying the theorem to a violating sequence of states if necessary. This argument concerns the marks at the end of the delayed observation, so it also applies when testing bounded functions of the fair history retained in the experiment.

In §§1–4 the excluded small gaps cost $o(1)$ by the joint limit of the partition and coordinates. In §7.1, restricted to at least $b$ finite classes, they cost $o(x_*^\beta)$ by the limiting density of each transversal of size $b$. A pair can be extended to such a transversal, and one takes a finite union. In the latter comparison all uniform conditional errors multiply the bound (18). Thus on the relevant configurations the product assertion replaces (11) with the same precisions as those single-mark results. Fewer classes cannot contribute to the rare functionals, apart from the negligible early visits already excluded.

### 9.2. The marked distribution and lists

For $1<s<\infty$, conditionally on the Brownian directing measure, the sample chooses atoms independently with probabilities $p_i(s)$. Marking the chosen distinct atoms by independent variables is equivalent to marking the entire countable collection first. The preceding argument gives precisely this law for every finite sample limit. In particular the empirical ranked retained frequencies have this marked limit for fixed sample size. To pass to the true frequencies, every fixed number of leading masses is uniformly approximated in mean as in §5, and the total retained mass has empirical mean absolute error at most $M^{-1/2}$. This gives joint convergence of the totals and each finite set of ranked coordinates. The limit has no lost mass since $\sum v_i=S_s$ almost surely. Explicitly the mean tail beyond $J$ converges to $\mathbb E\sum_{i>J}v_i^\downarrow$, which tends to zero. This proves the $\ell^1$ assertion. The formula for the full entropy follows from (4) by adding the contribution of the one failure symbol. The restricted formula and list limits follow directly from (4) and the ranked frequencies. In taking the restricted optimum a prefix has likelihood ratio $S_N(P)/p_N$, so the unnormalized expected missed mass is divided by $p_N$.

At $r=o(N)$ put $b=k+1$. In the fixed sample proof of (17) exactly $b$ distinct unmarked classes are relevant. Independent marking gives the smallest class fraction times $p^b$ in the retained subprobability, and times $p^b+b(1-p)p^{b-1}$ with one failure symbol. Indeed the latter misses positive mass exactly with at most one failed class. The comparison in §7.2 passes these constants to the true optima. Dividing only the first by $p_N$ gives both list assertions in (26).

For the entropy, either $g(u)=u\log_2 u$ or $g(u)=(1-u)\log_2(1-u)$ vanishes at both endpoints and is Hölder. In the fixed sample evaluate $g$ at the total marked fraction. With two classes of empirical masses $q,1-q$ its conditional expectation after marking is $p(1-p)\{g(q)+g(1-q)\}$. One class gives zero, and more than two classes are negligible. The empirical comparison is again uniform on the scale $\sqrt{r/N}$. Indeed, conditionally on $P$, the variance of the empirical marked fraction is $S_N(1-S_N)/M$, and $(S_N(1-S_N))^{\eta/2}$ is bounded by the sum in (23) at exponent $\eta/2$. If the failure atom is largest, use the sum over all retained atoms. Otherwise use the failure atom. Thus for both choices,
$$
      \mathbb E g(S_N(P))=
          -p(1-p)\mathcal H\sqrt{r/N}+o(\sqrt{r/N})
$$
by exactly the two-class integral in (21). Together with (22) this proves both entropy statements, including $p=1$.

Finally the list functions in (25) are continuous for $1<s<\infty$ by a finite empirical approximation uniform in $s$. For a fixed sample the coalescence times have no atoms at a fixed positive duration, so each finite marked partition varies continuously in law with $s$. The same approximation at $s\downarrow1$ gives the assigned endpoint limits since the expected covered mass of any fixed number of retained atoms tends to zero, while the failure mass has mean $1-p$. At $s\to\infty$ the equivalents of the functions in (25) are the corresponding right sides in (26) with $r/N$ replaced by $1/s$, by the diagonal argument of (24) with the appropriate powers. The list functions are strictly positive at all finite $s$ by (5) and its full-law counterpart. The subsequence argument of §7.2, with §6.2 at $s=1$, proves (27). $\square$

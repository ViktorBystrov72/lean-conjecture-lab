# Coalescing Brownian motions and the optimal list for finite Collatz labels

16 December 2026 · Research manuscript

Choose an integer uniformly in $[2^N,2^{N+1})$. Observe its prefix $P$ after hiding the last $r$ bits. For $T(2x)=x$, $T(2x+1)=3x+2$, let $u_l(x)$ count the odd inputs before time $l$. The label considered here is
$$
                         (u_N(x),T^N x).
$$
For fixed $P$ the $2^r$ completions split into classes of equal labels. Write $p_1\ge p_2\ge\cdots$ for their relative sizes, padded with zeros. The least possible probability of missing the label in $k$ guesses from $P$ is
$$
                R_k(N,r)=\mathbb E\left(1-\sum_{j=1}^k p_j\right).
$$
The expectation includes the observed prefix. A difference in finite labels can disappear later. In particular these answers give upper bounds for predicting actual first clocks under the full octave law, with a symbol for nonarrival. They do not identify the constants for those clocks.

Set
$$
 \gamma=\log_2 3,\qquad \sigma=1-\gamma/2,\qquad
 n=\lfloor r/\sigma\rfloor,\qquad s=N/n .
$$
We take $r\to\infty$, with $N\ge r$ unrestricted. For $b\ge2$ write
$$
 k=b-1,\qquad d=b(b-1)/2,\qquad \beta=\beta_b=d/2,\qquad
 V(x)=\prod_{i<j}(x_j-x_i).
$$
We use $V$ also in other dimensions, with the empty product equal to one. For a vector $Z$ of $b$ independent standard normals put
$$
 A_b=\frac{\mathbb E|V(Z)|}{b!\prod_{i=0}^{b-1}i!},
 \qquad C_b=A_b\mathbb E|V(Z)|.
$$
The letter $\Phi$ denotes the standard normal distribution function.

## Main results

Start independent standard Brownian motions from zero. Run them independently through time $1$. From that date, whenever two paths meet, let them move together from then on. We call this the coalescing system. For any $s>0$ let $\mu_s$ denote the random probability measure directing the exchangeable sequence of positions at time $s$, divided by $\sqrt s$. Equivalently, given $\mu_s$, samples from it reproduce every finite joint law of those normalized positions. For $s>1$ this is the law of standard normal mass transported by coalescing Brownian motions (the Arratia flow) over time $s-1$, with a final spatial division by $\sqrt s$. Section 1 gives a construction requiring only countably many paths. Let $p_j(s)$ be the ranked atom sizes of $\mu_s$, with zero padding, and put
$$
                     L_k(s)=1-\mathbb E\sum_{j=1}^k p_j(s).
$$
For $0<s\le1$, $\mu_s$ is the standard normal law and $L_k(s)=1$.

**Theorem 1 (optimal list).** For each fixed $k\ge1$ there is $c_k>0$ such that uniformly over $N\ge r$,
$$
                \boxed{R_k(N,r)=L_k(N/n)(1+O_k(n^{-c_k})).}       \tag{1}
$$
When $s\to\infty$,
$$
 \boxed{\begin{aligned}
 L_k(s)&\sim D_k s^{-\beta},\\
 R_k(N,r)&\sim D_k\left(\frac r{\sigma N}\right)^\beta,\\
 D_k&=k! A_b \int_{t_1<\cdots<t_k}
               V(t)\min_{1\le i\le b}q_i(t)\,dt,\\
 q_i(t)&=\Phi(t_i)-\Phi(t_{i-1}),\qquad
             t_0=-\infty,\quad t_b=\infty,\quad b=k+1 .
 \end{aligned}}                                                  \tag{2}
$$
Here $0<D_k<\infty$. In particular $D_1=\sqrt{2}/\pi$. Formula (2) involves the smallest of $b$ masses of Gaussian intervals. The proof recovers the distribution of the $k$ cuts separating those intervals from distinctness probabilities for just $b$ marked completions.

**Theorem 2 (sampling and the class sizes).** Given $P$, sample $M$ completions independently with replacement. The total variation distance between their partition by equality of finite labels and the equality partition in the coalescing system at time $s$ is at most
$$
                              C M^4 n^{-1/320}.                  \tag{3}
$$
Both laws here average over all their randomness. The same bound holds for the partition by the counts $u_N$ alone. In particular, for $M=b$ fixed, the probability of all distinct finite labels is, with a power saving **relative to the main term**,
$$
 \begin{split}
 \Pr(\mathcal D_N^{(b)})&=F_b(s)(1+O_b(n^{-c'_b})),\qquad c'_b>0,\\
 F_b(s)&=\mathbb E[\operatorname{sgn}V(Z)
                 \operatorname{sgn}V(\rho Z+\sqrt{1-\rho^2}Z')],\\
 \rho&=\min(1,s^{-1/2}),
 \end{split}                                                     \tag{4}
$$
where $Z'$ is an independent copy of $Z$. The relative estimate also holds for distinct counts. We have $F_2(s)=(2/\pi)\arcsin\rho$, and in general
$$
      F_b(s)=\sum_{j\ge0} a_{b,j}\rho^{d+2j},\qquad
       a_{b,j}\ge0,\quad \sum_j a_{b,j}=1,\quad a_{b,0}=C_b .      \tag{5}
$$

If $s\to s_0<\infty$, let $\mu_{r,N}$ denote the law of $(2u_N-N)/\sqrt N$ over all completions of the observed random prefix. Then
$$
        \big(\mu_{r,N},(p_j)_{j\ge1}\big)
             \ \Longrightarrow\
        \big(\mu_{s_0},(p_j(s_0))_{j\ge1}\big) .                  \tag{6}
$$
The measure topology is weak. The mass topology is coordinatewise for $s_0\le1$ and can be taken to be $\ell^1$ for $s_0>1$. All mixed moments of bounded continuous measure tests and ranked masses converge. For $s\to\infty$, $p_1\to1$ in probability. Section 7 also describes the exceptional prefixes seen on sampling $b$ distinct labels.

**Inputs and status.** We use the following research manuscripts.

* [Typical shifts](shift-typical.md) (ST), [Metric entropy](shift-entropy.md) (ME) §7, [Pair activity](shift-collisions.md) (CL), [A universal return law](shift-entrance.md) (SE).
* [Fixed lists](list-error.md) (LE), [Sharp orders](list-refinement.md) (LR) and [A limiting kernel](list-kernel.md) (LK). In particular we use the ordered-kernel estimate LK (1), (1a) for long times and the conditional bounds LR (11), (12) for the layers of a prefix.

The first stage is a quantitative comparison with independent motions up to a cut near $r/\sigma$, followed by coalescence. The second is a relative estimate on rare events using the Vandermonde kernel. Both stages concern finite binary dynamics. They require neither an assumption of convergence for integer orbits nor a density input for actual first visits. This is a paper argument without external review or formal verification.

## 1. The limiting system

Use independent Brownian drivers indexed by positive integers. From time $1$ onwards, at each meeting of active representatives, use the driver of the least index in the merged class. For the first $M$ paths this defines a process by at most $M-1$ deletions. Increasing $M$ leaves all earlier paths unchanged. For any finite set of deterministic starting positions, coincident starts are merged at once. The law is independent of priority. Indeed until the first meeting the distinct positions move independently, and at the meeting the surviving drivers have independent fresh increments by the strong Markov property. Induction on the number of positions proves the assertion. In particular any subset can be given priority and has the appropriate marginal law. This proves exchangeability for random independent Gaussian starts. The usual de Finetti theorem on the real line gives the directing measure $\mu_s$.

For $s>1$ the directing measure is purely atomic almost surely. Condition on the positions at time $1$. Take the nearest neighbour of the first among the next $M-1$ positions. Its distance tends to zero almost surely by the positive Gaussian density. The chance of their remaining apart after duration $s-1$ is
$$
              \operatorname{erf}\left(\frac{\text{distance}}
                                                {2\sqrt{s-1}}\right)
$$
by reflection for a Brownian difference of variance rate two. Other starts do not change this pair law. Hence the first sample almost surely has an equal partner in the infinite sequence. Conditional on the directing measure, the probability that the first sample has no partner is exactly the mass of its diffuse part. This proves the assertion.

We will use a contraction property. For two starting vectors of the same dimension, run their union in one coalescing system. Each corresponding pair of paths preserves its starting order and each coordinate is a martingale, so the expected absolute difference equals the starting distance. Thus the semigroup of the coalescing system, for any fixed duration, takes a function of Lipschitz constant one for $\ell^1$ into another such function. This holds also with repeated starting positions.

For $s>1$ the event of $b$ distinct Brownian outputs is the event of no meeting of the independent motions in $[1,s]$. On this event the product of the two signs of the Vandermonde at $1$ and $s$ equals one. After a meeting its expected value is zero by exchanging two continuations at the first meeting. The joint normalized Gaussian endpoints give the formula for $F_b$ in (4). At $s\le1$ independence gives the same formula with $\rho=1$. For $b=2$ two correlated normal differences have concordance minus discordance $(2/\pi)\arcsin\rho$ by rotational symmetry in the plane.

For (5) decompose $\operatorname{sgn}V$ into orthogonal multivariate Hermite polynomials in Gaussian $L^2$, grouped by total degree. For correlated standard normals as in (4) the degree-$l$ contribution is $\rho^l$ times the squared norm of that projection. This follows from the generating function $\exp(tx-t^2/2)$ in each coordinate. Completeness follows for instance since a Gaussian $L^2$ function orthogonal to all polynomials has zero entire Laplace transform against Gaussian measure, hence zero Fourier transform there. Each projection is alternating and thus divisible by $V$. Degrees below $d$ vanish, and the parity under $x\mapsto-x$ is $(-1)^d$. At degree $d$ the only possible projection is a multiple of $V$ itself. The determinant of the monic one-dimensional Hermite polynomials of degrees $0,\ldots,b-1$ evaluated at the $b$ coordinates equals $V$. Orthogonality and the determinant expansion give $\mathbb E V(Z)^2=b!\prod_{i=0}^{b-1}i!$. The first squared projection norm is therefore $C_b$, proving (5). In particular
$$
 F_b(s)\ge C_b\min(1,s^{-\beta}),\qquad L_k(s)\ge F_{k+1}(s)/(k+1). \tag{7}
$$
For the second inequality, any fixed list of $k$ atoms misses at least one sample whenever $k+1$ samples are distinct, and we may condition on the directing measure.

## 2. A quantitative comparison of the counts

Represent the completions as $x_i=2^r P+v_i$, with independent uniform $0\le v_i<2^r$ and a common independent $P$ with fresh fair low bits. Up to $N$ this gives exactly the laws of counts and of equality of labels in the integer experiment. Indeed only the low $N-r$ common bits enter the words, and whenever two counts agree the remaining common term cancels out of the difference of positions. Extra common bits may be supplied for comparisons extending beyond a deadline.

Reveal one low bit of every $v_i$ at each step before $r$, then one common bit of $P$ at each subsequent step. In this filtration the increments of $2u_t-t$ are centered signs. Up to $r$ they are independent across branches because each parity word is a bijective encoding of the corresponding low bits. Subsequently a pair's sign product is the predictable quantity $1-2A_t^{ij}$ with $A_t^{ij}$ the indicator of different parities. As in LE §1, at each date $l\ge r$ the positions have the form $3^{a_i}X+c_i$ with $a_i=u_l(x_i)$, integer $c_i$ and a fresh common variable $X$.

For laws on $\mathbb R^M$ with finite first moments write $d_1$ for the supremum of the difference of expectations against functions with Lipschitz constant at most one in the $\ell^1$ norm. Our comparison, with $B_i$ denoting the coalescing system of §1, is
$$
 d_1\left(\left(\frac{2u_N(x_i)-N}{\sqrt N}\right)_{i=1}^M,
          \left(\frac{B_i(s)}{\sqrt s}\right)_{i=1}^M\right)
                   \ll M^4 n^{-1/160}.                         \tag{8}
$$
Here and below one may use random vectors as arguments of $d_1$.

### 2.1. A martingale estimate

Consider $h$ steps of an $M$-dimensional martingale from zero with coordinate increments $\xi_t^i$ equal to centered signs. Write
$$
 Q_l^{ij}=\sum_{t<l}\mathbb E(\xi_t^i\xi_t^j\mid\mathcal F_t),\qquad
 \mathbb E\max_{l\le h}|Q_l^{ij}|\le C h^{1-1/16}\qquad(i\ne j),    \tag{9}
$$
where $\mathcal F_t$ precedes step $t$. The distance $d_1$ from the normalized sum $h^{-1/2}\sum_{t<h}\xi_t$ to an independent standard Gaussian vector is $O_C(M^4 h^{-1/64})$.

Here are details including dimension dependence. For a test $f$ of Lipschitz constant one smooth with an independent Gaussian vector of coordinate standard deviation $\epsilon=h^{-1/64}$. This costs $O(M\epsilon)$ at either endpoint. Use the remaining Gaussian evolution as in LK §1.2, writing
$$
 F(t,z)=\mathbb E f\big(z+\sqrt{\epsilon^2+(h-t)/h}\,Z_M\big),
$$
with $Z_M$ standard Gaussian. Each individual mixed derivative of order $j=1,\ldots,4$ is bounded by $C_j\epsilon^{1-j}$. For instance take one derivative by the coordinate Lipschitz bound, and move the others onto the Gaussian kernel. Only the differentiated coordinates contribute to its derivative norm. The time derivative is $-(2h)^{-1}\Delta F$.

Write $X_t$ for the normalized partial sums. Expand $F(t+1,X_{t+1})-F(t,X_t)$ to second order in space and first order in time. The linear term has conditional mean zero and the diagonal second derivatives cancel the time derivative. Summing the remainder costs at most
$$
             C(M^3 h^{-1/2}\epsilon^{-2}+M^2 h^{-1}\epsilon^{-3}).
$$
Indeed the third spatial derivatives occur with $h^{-3/2}$ per step, the change of the time derivative over the spatial step has at most $M^2$ terms of the same size, and the second time derivative is bounded by $CM^2 h^{-2}\epsilon^{-3}$. For a fixed pair the other term is the expectation of
$$
       h^{-1}\sum_{t<h} D_t(Q_{t+1}^{ij}-Q_t^{ij}),
       \qquad D_t=\partial_{ij}F(t,X_t).
$$
In summation by parts the factor multiplying $D_{t+1}-D_t$ is $Q_{t+1}^{ij}$, known at $\mathcal F_t$. The conditional mean increment of $D_t$ is $O(M^2 h^{-1}\epsilon^{-3})$, by a first-order spatial expansion with second derivative remainder and the time derivative. The terminal term uses $|D_h|\ll\epsilon^{-1}$. Thus all pairs together cost $O_C(M^4 h^{-1/16}\epsilon^{-3})$ by (9). The stated bound follows. This argument also applies conditionally at a block start with uniform constants in (9).

### 2.2. Before the coalescence cut

Put
$$
                      m=n+\lceil n^{3/4}\rceil .
$$
For every $r\le h\le m$, (9) holds for the original increments. The predictable sum before $r$ is zero. After $r$ it is bounded up to $n$ by taking differences of ST (13) for the two-completion experiment, with the improvement in ME §7 at $\delta=1/16$. The exceptional probability is $O(n^{-12})$ for each pair, with deterministic bound $O(n)$ there. Up to $m$ the additional cost is $O(n^{3/4})$, and $h\asymp n$. In particular
$$
 d_1\left(\left(\frac{2u_h(x_i)-h}{\sqrt h}\right)_{i=1}^M,Z_M\right)
                          \ll M^4 n^{-1/64}.                    \tag{10}
$$
Moreover a whole fixed number of these paths through date $n$, with time scaled by $n$ and space by $\sqrt n$, converges to independent standard Brownian motions. For example, the characteristic-function argument of LE (5) applies with (9) for the predictable cross variations and the marginal sign fourth moments for tightness. There is no stopping at a count tie before this cut.

For a pair ordered by count at $l\ge r$, put $j=a_{\rm hi}-a_{\rm lo}$ and $Z_l^{ij}=|3^{-j}c_{\rm hi}-c_{\rm lo}|$, with either ordering at equality. The index $j$ for the gap in this definition is local. At date $m$ each pair satisfies
$$
 Z_m^{ij}\le 2^{C m},\qquad
 \Pr(Z_m^{ij}>2^{m^{1/4}})\ll \exp(-c n^{1/4}).                  \tag{11}
$$
Indeed ST (6) bounds this by $2^r 3^{a_{\rm lo}}2^{-m}$ plus the two nonnegative affine corrections of ST (5). The logarithm of the initial term is at most $O(1)-\sigma(m-n)+\gamma(u_m(x_i)-m/2)$ to base two, for either member $i$ of the pair. The binomial tail makes this term at most one except for probability $O(\exp(-c\sqrt n))$. The correction square-root means are uniformly bounded and their deterministic maxima are at most $(3/2)^m$. This proves (11). The extra $o(n)$ steps avoid a large typical real displacement at the earlier date $n$.

### 2.3. Deletion at equal counts

For $N\ge m$ form an auxiliary system starting at $m$. At every equality of representative counts retain only the representative of least index in the tied group. Deleted paths copy their surviving representative and all its later successors. The retained paths remain actual branches.

The change in terminal expectations against our Lipschitz tests after scaling by $\sqrt N$ is $O(M^3 n^{-1/8})$, with room to spare. For each original pair, let $\tau$ be its first count tie on $[m,N]$, possibly absent. By (11), the contraction LE (9) from $m$ and a union bound, the probability of a tie with $Z_\tau^{ij}>2^{2N^{1/4}}$ is at most
$$
                 C e^{-c n^{1/4}}+C N 2^{-N^{1/4}/2}.
$$
On this exception the contribution of its terminal normalized gap is bounded by the square root of the probability times an absolute constant, by marginal second moments. At a tie with the indicated bound the position difference is an integer of that magnitude or smaller. Conditional on this tie history, its expected terminal absolute count gap is at most $C\sqrt{1+\log(1+Z_\tau^{ij})}\ll N^{1/8}$ by SE (15) and monotonicity of the expected gap from zero. Only the current bound is imposed at the tie. The remaining input is still uniform. Every deletion link between two representatives occurs at their first count tie since $m$, because both have remained active. The discrepancy of any coordinate is bounded by the sum of the original terminal discrepancies along its chain of links. Summing over all pairs and allowing each link to affect $M$ coordinates proves the asserted error.

### 2.4. Comparison in blocks after the cut

For the auxiliary system take blocks of length $h=\lfloor N^{63/64}\rfloor$ starting at $m$, with a possible shorter block at the end. Use the centered sign coordinates $(2u_l-l)/\sqrt N$. Brownian motion in these coordinates has variance $1/N$ per discrete step. At the end of any block use the test function evolved backwards by the coalescing Brownian semigroup over the remaining duration. It is still one-Lipschitz by §1. The differences of expectations telescope. At a block start repeated coordinates form existing classes and move together. A test on all $M$ coordinates pulled back to their representatives has Lipschitz constant at most $M$. In applying §2.1 one can keep the bound $O(M^4 h^{-1/64})$ for this pulled-back test, as detailed next.

For a full block condition on its starting history and denote by $p$ the probability of **any** new tie of representatives within the block. Continue the sign increments by independent fresh signs just after the first tie, as in LE (5). The variation (9) holds for these continued increments by CL (1) with $\delta=1/16$ and any fixed $0<\lambda<1/4$, since all preceding gaps are nonzero. Apply CL to each original pair before testing any tie. Initial gaps are at most $N\le h^2$ for large $N$, and the exceptional probability is exponentially small in a positive power of $h$. After the tie all cross variations of the continued increments vanish. If the class sizes at the start are $w_i$, the test pulled back to the representatives has coordinate Lipschitz constants $w_i$. Thus in §2.1 the smoothing cost is at most $C\epsilon\sum_i w_i$, and the derivative bound with first index $i$ has the extra factor $w_i$. In each derivative sum, summing over that index replaces the number of representatives by $\sum_i w_i=M$. All remaining indices have at most $M$ choices. In the terminal summation by parts one can take the first index of each pair as that index. This proves the claimed dimension bound. After rescaling, the continued block differs from independent Brownian increments in the terminal test by at most
$$
                       C M^4\sqrt{h/N}\, h^{-1/64}.
$$

The replacement of the actual auxiliary block by this continuation costs at most $C M\sqrt{h/N}\,p$. Up to the first tie both agree, and conditional on its history each coordinate of either continuation has expected centered absolute movement at most $\sqrt{h/N}$ by the martingale variance bound. The Brownian comparison between independent and coalescing increments has the same cost with its own probability $p'$ of any meeting. We have
$$
                         p'\le C M^2(p+h^{-1/16}).               \tag{12}
$$
For each starting pair at positive integer count distance $j$, the independent Brownian probability of **no** meeting is $\operatorname{erf}(j/\sqrt h)$ in this normalization. By CL (16) the corresponding probability for the two original branches differs by $O(h^{-1/16})$. A tie of any original pair of the initial representatives forces some deletion by the same time, even if one of that pair was deleted earlier. The union bound proves (12).

The sum of the expectations of $p$ over blocks is at most $M-1$, since each realized block with a new tie loses at least one representative. A final short block costs $O(M\sqrt{h/N})$ by the marginal variance bound alone. The total after the cut is therefore
$$
              O\left(M^4\left(\sqrt{h/N}
                                +\sqrt{N/h}\,h^{-1/64}\right)\right)
                        =O(M^4 N^{-1/160}).                     \tag{13}
$$
The comparison starts with the actual counts at $m$, merging ties there immediately. Its initial test is one-Lipschitz even at a tie by the contraction in §1. We may use (10) at $n$ and replace the increments from $n$ to $m$ by those of the limiting coalescing system at cost $O(M\sqrt{(m-n)/N})$ by the marginal variance bound on both sides. For $N<m$ use (10) directly through $\min(N,n)$ and the same short-interval estimate for any remaining steps. With §2.3 and (13) this proves (8).

## 3. From positions to partitions

Equality is a discontinuous test in (8). For a single pair we also know by ST (4) and ME §7 that the probability of distinct finite labels differs from $F_2(s)$ by $O(n^{-1/32})$ uniformly. Here replacing $r/\sigma$ by its floor in the arcsine formula costs at most $O(n^{-1/2})$. Equal labels imply equal counts.

For the Brownian pair the probability of a nonzero normalized distance at most $2\epsilon$ is $O(\epsilon)$ uniformly in $s$. On the event of distinctness the terminal positions are those of the independent paths, whose normalized difference has variance two. Use a function of the absolute distance equal to one on $[0,\epsilon]$, decreasing linearly to zero at $2\epsilon$. By (8) for two branches, and subtracting the known probability of equal finite labels, we get
$$
 \Pr\left(\text{distinct labels},\
          \frac{2|u_N(x_i)-u_N(x_j)|}{\sqrt N}\le\epsilon\right)
       \ll \epsilon+n^{-1/160}/\epsilon+n^{-1/32}.               \tag{14}
$$
Choose $\epsilon=n^{-1/320}$. Outside the union of these pairwise exceptions, the discrete equality partition of normalized coordinates is the correct label partition, and each positive distance exceeds $\epsilon$. For the limiting vector the analogous good set costs $O(M^2\epsilon)$ in probability.

On the set of vectors with every pairwise distance either zero or greater than $\epsilon$, any $[0,1]$-valued test of the equality partition is $1/\epsilon$-Lipschitz for $\ell^1$. Indeed different partitions require one distance to change by more than $\epsilon$. Extend to the whole space preserving this bound, for example by taking the infimum of the original values plus distance divided by $\epsilon$ and clipping to $[0,1]$. Apply (8) and add the exceptional probabilities. This proves (3) for both partitions. The argument also gives joint convergence with the coordinates for each fixed $M$, by multiplying such a test by a bounded Lipschitz coordinate test.

For (6) consider the compact space of nonincreasing sequences of nonnegative numbers with sum at most one, in the coordinatewise topology. The power sums $S_j(p)=\sum_i p_i^j$ for integers $j\ge2$ are continuous there, since $p_i\le 1/i$. They separate points. Indeed they specify all moments of the probability measure $\sum_i p_i\delta_{p_i}+(1-\sum_i p_i)\delta_0$ on $[0,1]$, hence all its positive atoms with their multiplicities in the sequence. Products of power sums are probabilities of requiring equality within specified disjoint groups of independent samples, with no restriction between groups. Include extra independent samples for products of bounded Lipschitz tests of $\mu_{r,N}$. The joint sample comparison proves convergence of all these mixed expectations to those from $\mu_{s_0}$ and its atom sizes, since Brownian paths are continuous and pair meeting times have no atom at a specified positive duration. At $s_0=1$ two independent positions are almost surely distinct.

The laws of the random measures are tight by the uniformly bounded expected second moment (in fact one), using compactness of probability measures with a bounded second moment in the weak topology. In any subsequential limit the mixed moments just obtained identify the joint law, by polynomial approximation for bounded variables and a countable determining family of bounded Lipschitz tests. This proves (6) in the product topology. At $s_0>1$ the limiting sequence sums to one almost surely by §1. The expected mass after rank $J$ is $1-\mathbb E\sum_{i\le J}p_i$ and its limiting value tends to zero as $J\to\infty$. Truncation then gives $\ell^1$ convergence in law. As $s\to\infty$, $1-\mathbb E p_1\le1-\mathbb E\sum p_i^2=\Pr(\mathcal D_N^{(2)})\to0$ by (3).

The same comparison gives a path interpretation for a fixed number of samples. In units of time $n$ and sign space $\sqrt n$, the count paths converge jointly on compact time intervals to the system of §1. Up to date $n$ this was shown in §2.2. For finitely many later observation dates split the block argument at those dates, allowing one short block per segment. With a bounded Lipschitz test of the tuple of observations, the continuation test in the current vector has Lipschitz constant at most the original constant times the fixed number of dates, by the coupling of §1. The deletion comparison applies at each endpoint. At the cut the continuation test of the earlier observations and the cut vector is uniformly bounded and uniformly Lipschitz, so the pre-cut joint convergence suffices (or use uniform approximation on compact sets). This gives the joint finite-dimensional limits. Tightness follows from the marginal sign fourth moments. Applying (14) at each of finitely many observation dates at or after $r$ also gives joint convergence with the equality partitions there. At any fixed rescaled positive date below $r/n$ two independent initial words have equal counts with probability $O(n^{-1/2})$, so the corresponding partition is asymptotically discrete. These path statements refer to a continuing supply of common fair bits.

### 3.1. An absolute bound for the optimal list

For any probability distribution of labels, the empirical missed mass after choosing the best $k$ atoms in an independent sample of size $M$ differs in mean from the population optimum by $O(\sqrt{k/M})$, uniformly in the law. In a discrete distribution this follows from
$$
 \left|\max_{|I|\le k}\sum_{i\in I}\widehat p_i-
        \max_{|I|\le k}\sum_{i\in I}p_i\right|
 \le\sqrt k\left(\sum_i|\widehat p_i-p_i|^2\right)^{1/2},\qquad
 \mathbb E\sum_i|\widehat p_i-p_i|^2\le 1/M.
$$
In the diffuse case in §1 the sample is almost surely distinct, and the error is at most $\min(1,k/M)$. Apply this conditionally on the prefix and also to the directing measure. The empirical optimum is a bounded test of the partition. With $M=\lceil n^{1/1600}\rceil$, (3) yields
$$
                         |R_k(N,r)-L_k(s)|\ll_k n^{-1/3200}.      \tag{15}
$$
An absolute error alone is insufficient when $s$ is large.

## 4. Rare survival of marked samples

We now assume $s\ge4$ and $n$ large, so $N\ge2m$. Write
$$
     X_i=\frac{2u_m(x_i)-m}{\sqrt m},\qquad
     \kappa_b=\frac1{1000(\beta_b+1)},\qquad
     e_b=n^{-1/128}+s^{-\kappa_b}.
$$
For a specified $b$-tuple of sample indices $I$ let $\mathcal D_I$ mean that all its terminal labels are distinct. Write $\mathcal F_m$ for the history through $m$ of the whole sample. For any event $E\in\mathcal F_m$,
$$
 \begin{aligned}
 s^\beta\Pr(E,\mathcal D_I)
       &=A_b\mathbb E[{\bf1}_E|V(X_I)|]+O_b(e_b),\\
 s^\beta\Pr(\mathcal D_I,\ \text{a count tie in }I
                                 \text{ during }[m,N])
       &\ll_b e_b .                                             \tag{16}
 \end{aligned}
$$
The constants are independent of $E$ and of the total number $M$ of samples. For the first line apply LK (1), and for the second use LK (1a). At $m$ the centered count vector of LK is $X_I/2$, with all fixed moments bounded by the binomial tails. The offset hypotheses follow from (11). For a restriction to $E$ one can replace the starting tuple outside $E$ by $b$ identical branches at count $\lfloor m/2\rfloor$, with zero offsets. This keeps the moment bounds without dividing by $\Pr(E)$, and both survival and the initial Vandermonde vanish on the replaced part. The future digits remain independent of the modified state. Now $m/n=1+O(n^{-1/4})$. In the normalization of LK, rescaling the Gaussian integral at variance $1/4$ gives $2^{-d}{\cal K}_b(1)=A_b$. This proves (16).

A consequence of (10) needed below concerns ordered samples. Let $X_{(1)},\ldots,X_{(M)}$ and $Z_{(1)},\ldots,Z_{(M)}$ be the order statistics of $X$ and of $M$ independent standard normals. For any $i_1<\cdots<i_b$,
$$
 \left|\mathbb E V(X_{(i_1)},\ldots,X_{(i_b)})
         -\mathbb E V(Z_{(i_1)},\ldots,Z_{(i_b)})\right|
                        \ll_b M^4 n^{-1/128}.                   \tag{17}
$$
Clip each coordinate to $[-B,B]$ with $B=C_b'\sqrt{\log n}$, choosing $C_b'$ large. The error on either side is $O_b(M n^{-1})$ by bounding the discarded product by a constant times the $d$-th power of the largest absolute coordinate on the tail and summing marginal subgaussian bounds. Sorting and clipping are nonexpansive for the maximum norm. On the clipped box the selected product has Lipschitz constant $O_b((1+B)^{d-1})$ for that norm and hence for $\ell^1$. Use (10) at $m$ and absorb the logarithm into the spare power.

Taking $M=b$ in (16), (17) gives
$$
            s^\beta\Pr(\mathcal D_N^{(b)})=C_b+O_b(e_b).         \tag{18}
$$
The second line of (16) gives the same estimate for the event that all terminal counts are distinct. This identifies the coefficient at large $s$. In particular, by (5) the Brownian answer has the same coefficient with error $O_b(s^{-1})$ after multiplication by $s^\beta$. Section 6 below will combine the two ranges.

## 5. Recovering the cuts of an ordered partition

Sample $M\ge b$ completions, and arrange their indices by increasing count at $m$, breaking ties by their original indices. An ordered partition into $b$ consecutive blocks is specified by the last index of each of its first $k=b-1$ blocks,
$$
                       1\le j_1<\cdots<j_k<M .
$$
Denote this exact terminal partition event by $B_j$. The exceptional event that there are at least $b$ classes but they do not form exactly $b$ consecutive blocks has probability at most
$$
                         O_b(s^{-\beta} M^{b+1}e_b).             \tag{19}
$$
Indeed the chance of at least $b+1$ classes is at most $O_b(M^{b+1}s^{-\beta_{b+1}})$ by (18) with $b+1$. Here $\beta_{b+1}-\beta_b=b/2$. For exactly $b$ classes, exclude the union of the second events in (16) over all original $b$-tuples. Now every two indices in different final classes have strictly ordered counts throughout $[m,N]$, since they can be extended to a transversal of the $b$ classes. Counts cannot jump over each other. Their initial order agrees with the strict order of the corresponding terminal counts. This forces consecutive blocks and proves (19).

For an increasing tuple of ranks $i_1<\cdots<i_b$ write $D(i_1,\ldots,i_b)$ for the indicator of distinct terminal labels on those ranks. Set it to zero for a weakly increasing tuple with repetitions. On a consecutive $b$-block partition this is the determinant of rows $e_{\nu(i_l)}$, where $e_j$ are the standard row vectors of dimension $b$ and $\nu$ gives the block number. Thus
$$
        \sum_{\epsilon\in\{0,1\}^k}(-1)^{\sum_l\epsilon_l}
           D(j_1+\epsilon_1,\ldots,j_k+\epsilon_k,M)
                    ={\bf1}_{B_j}                               \tag{20}
$$
outside the exception in (19). In fact the determinant on the left after differencing has rows $e_{\nu(j_l)}-e_{\nu(j_l+1)}$ and last row $e_b$. It vanishes unless all specified cuts are present, in which case it is one. With fewer than $b$ classes all terms are zero.

Each choice of $b$ distinct ranks is made at $\mathcal F_m$. Sum the first line of (16) over the at most $\binom Mb$ original index sets, using as $E$ the event of selecting that set. By (17),
$$
 s^\beta\mathbb E D(i_1,\ldots,i_b)
     = A_b\,\mathbb E V(Z_{(i_1)},\ldots,Z_{(i_b)})
                     +O_b((M^b+M^4)e_b).                        \tag{21}
$$
This holds also for repetitions by the zero convention. The determinant on the right has a useful integral form. For $x_1\le\cdots\le x_b$,
$$
        V(x)=k!\int_{\{x_l<t_l<x_{l+1},\ 1\le l\le k\}}
                                             V(t)\,dt .          \tag{22}
$$
Integrate the $k$ rows of the determinant of the powers $1,t,\ldots,t^{k-1}$ separately. Up to the factor $1/k!$ the resulting entries are $x_{i+1}^j-x_i^j$, $1\le i,j\le k$. Subtract successive rows of the $b$-row Vandermonde determinant from bottom to top and expand on its constant column to get (22).

For sorted distinct Gaussian sample points and almost every $t_1<\cdots<t_k$, the integrand restriction in (22) for selected ranks is precisely the indicator that their $b$ points lie one in each of the intervals cut by $t$. This is the same row determinant as in (20), allowing empty intervals. If any interval is empty the determinant vanishes. Taking the same differences gives
$$
 \begin{aligned}
 s^\beta\Pr(B_j)
   &= k! A_b\, \mathbb E\int_{Z_{(j_l)}<t_l<Z_{(j_l+1)},\ 1\le l\le k}
                                            V(t)\,dt\\
   &\quad +O_b((M^{b+1}+M^4)e_b) .                              \tag{23}
 \end{aligned}
$$
All integrations here have finite expectation by Gaussian moments. In particular for each fixed sample size the asymptotic measure of the cuts has an explicit density integrated over the sample spacings.

Let $\widehat R_{k,M}$ be the expected empirical optimum on this sample. On $B_j$ it is the smallest block size divided by $M$ before averaging. With fewer than $b$ classes it is zero. Multiply (23) by the corresponding missed fraction and sum over all $j$, adding (19). For $t$ ordered, let $\widehat q_i(t)$ be the fraction of $M$ independent standard normals in the $i$-th interval cut by $t$. The minimum is zero if an interval is empty. Thus
$$
 \left|s^\beta\widehat R_{k,M}
       -k! A_b\int_{t_1<\cdots<t_k}V(t)\,
                                \mathbb E\min_i\widehat q_i(t)\,dt\right|
                            \ll_b M^{2b+4} e_b .                 \tag{24}
$$
The displayed polynomial in $M$ is a convenient upper bound. In particular no conditioning on a large set of ranks with tiny probability is required.

For fixed $t$ the difference of $\min_i q_i(t)$ and $\mathbb E\min_i\widehat q_i(t)$ is nonnegative by concavity. It is at most both $\min_i q_i(t)$ and $C_b'M^{-1/2}$ by the individual binomial variances. Hence it is at most $C_b'M^{-1/4}\sqrt{\min_i q_i(t)}$. The minimum is bounded by the Gaussian tail $\Phi(-\max_i|t_i|)$ using the two outer intervals. This proves integrability against the polynomial $V(t)$ even after taking the square root. Consequently the integral with prefactor in (24) equals $D_k+O_b(M^{-1/4})$, with $D_k$ finite and strictly positive. For $k=1$, $A_2=1/\sqrt\pi$ and the integral is $2\int_0^\infty\Phi(-t)\,dt=\sqrt{2/\pi}$, proving the stated one-guess value.

## 6. From the sample to the full list

For very large $s$ a uniform empirical deviation of order $M^{-1/2}$ would exceed the risk itself. The layer bounds in LR §3 allow the deviation to be charged only on prefixes where it matters.

Let $a=C_0 r$ be the preliminary date of LR (10), with $C_0$ a sufficiently large fixed integer. For this step assume $N\ge a$ and $s\ge4$. Reveal the low $a-r$ bits of $P$ and call this information $\mathcal G$. At this date a completion $x=x_0+v$ with $x_0=2^rP$ belongs to the smallest layer $j\ge1$ satisfying
$$
 |u_a(x)-a/2|\le j\sqrt a,\qquad
 0\le T^a(x)-\lfloor3^{u_a(x)}2^{-a}x_0\rfloor\le2^j .
$$
Its membership is determined by $\mathcal G,v$. Let $w_j$ be the fraction in layer $j$ and $K_j$ the number of distinct terminal labels in layers through $j$. By LR (11), (12),
$$
             \mathbb E w_j\ll e^{-c j},\qquad
        \Pr(K_j\ge b\mid\mathcal G)\ll_b (1+j)^{4\beta}s^{-\beta}. \tag{25}
$$
In particular $w_j$ is known at $\mathcal G$, although $K_j$ can depend on the remaining prefix digits.

For a finite measure $p$ on labels let $T_k(p)$ be its total mass minus the mass of its $k$ largest atoms. Use the full probabilities and the empirical probabilities, and truncate either to layers through $J$, retaining the original normalization. Adding later layers cannot decrease $T_k$. The increment on adding layer $j$ is at most its mass and is zero if $K_j<b$. For empirical mass this last implication still holds using the **full** $K_j$. Conditional on the entire prefix the expected empirical layer mass equals $w_j$. Hence for either measure the expected effect of all omitted layers is at most
$$
       \sum_{j>J}\mathbb E[w_j{\bf1}_{K_j\ge b}]
                     \ll_b s^{-\beta}e^{-c'J}                   \tag{26}
$$
by (25). This also accounts for possible overlap of labels in different layers.

On the retained layers both risks vanish if $K_J<b$. Otherwise the conditional mean absolute difference given $P$ is at most $(1+\sqrt k)/\sqrt M$ by the argument in §3.1 and the binomial variance of the retained total mass. Therefore
$$
 s^\beta|R_k(N,r)-\widehat R_{k,M}|
                \ll_b e^{-c'J}+(1+J)^{4\beta}M^{-1/2}.           \tag{27}
$$
Choose $J=\lceil C_b'\log(2M)\rceil$ with a sufficiently large constant. Combining (24)–(27),
$$
     |s^\beta R_k(N,r)-D_k|
                       \ll_b M^{-1/4}+M^{2b+4}e_b .
$$
Taking $M=\max(b,\lceil e_b^{-1/(2b+6)}\rceil)$ yields, for $s\ge s_b$ with a fixed sufficiently large $s_b$,
$$
        |s^\beta R_k(N,r)-D_k|
               \ll_b (n^{-1/128}+s^{-\kappa_b})^{1/(8b+24)} .    \tag{28}
$$
In particular this is an asymptotic for every joint limit $r\to\infty,\ r=o(N)$, however slowly $r$ grows.

For any fixed real $s_0>s_b$ take $N/n\to s_0$. The list limit follows from (6) or (15) and continuity of $L_k$ on positive times. For this continuity one can approximate by each fixed empirical sample as in §3.1 and use absence of atoms of pair meeting times. Passing to the limit in (28) proves
$$
              |s_0^\beta L_k(s_0)-D_k|
                        \ll_b s_0^{-\kappa_b/(8b+24)} .          \tag{29}
$$
This proves (2). To see (1) with uniform relative error, split at $s=n^\theta$, $\theta=1/(6400(\beta+1))$. Below this value use (7), (15). Above it use (28), (29) and the positive constant $D_k$. Both errors save a positive power of $n$. Exactly the same split with (3), (5), (7), (18) proves the relative statement (4) for labels and for counts. This completes the main assertions. $\square$

## 7. The class sizes seen by distinct samples

There is a more detailed limit in the regime $s\to\infty$, still with $r\to\infty$. Condition on $\mathcal D_N^{(b)}$ for the first $b$ sampled completions. Arrange their labels by terminal count, breaking ties arbitrarily, and let $Q_i$ denote the fractions of **all** completions of $P$ in these $b$ classes, in this order. Let $Y_i$ be their corresponding normalized sign coordinates $(2u_N-N)/\sqrt N$. Then
$$
                 ((Q_i)_{i=1}^b,(Y_i)_{i=1}^b)
                  \ \Longrightarrow\ (q(T_*),Y_*) .              \tag{30}
$$
The two random vectors on the right are independent. With $\varphi$ the standard normal density, their underlying variables have densities
$$
 \begin{aligned}
 T_*:\quad &\frac{k! A_b b!}{C_b}
               V(t)\prod_{i=1}^b q_i(t)
                         &&(t_1<\cdots<t_k),\\
 Y_*:\quad &\frac{b!}{\mathbb E|V(Z)|}
               V(y)\prod_{i=1}^b\varphi(y_i)
                         &&(y_1<\cdots<y_b).
 \end{aligned}                                                   \tag{31}
$$
In particular the remaining mass tends to zero in conditional probability. This is a distribution conditioned on a successful draw of distinct labels, so the factor $\prod q_i$ in the first density is essential.

To verify (30), first include a bounded Lipschitz test $f$ of the sorted terminal sign coordinates of the $b$ marked labels in (16), (21). LK (1) applies to a constant multiple of $y\mapsto f(2y)$ making it an admissible test. The main terms are multiplied by $\mathbb E f(Y_*)$, by the change of variance in the Gaussian integral. On a consecutive $b$-block partition each contributing transversal has the same sorted terminal vector. Formula (20) can therefore be used with these weighted indicators, paying the same negligible exceptions for fixed $M$. We may replace $B_j$ by the invariant event of exactly $b$ classes of the specified sizes in **increasing terminal count order**, with all these counts distinct. The symmetric difference is negligible on the scale $s^{-\beta}$ by the proof of (19), including the exclusion of every surviving transversal with a count tie. This gives the weighted version of (23) for that event.

Take $M=b+\sum_i l_i$ for any nonnegative integers $l_1,\ldots,l_b$. Require the first $b$ samples to occupy distinct terminal classes and prescribe for each further sample one of these classes by its terminal rank, with $l_i$ prescriptions to rank $i$. Conditional on the prefix and the first $b$ samples this has the extra factor $\prod_i Q_i^{l_i}$. Ignore terminal count ties by (16). The full sample must now have ordered class sizes $1+l_i$. By exchangeability, among assignments with these sizes the required fraction is
$$
                       \frac{b!\prod_i(1+l_i)!}{M!}.
$$
This applies also with the symmetric terminal test. In (23), for fixed $t$ the probability of those interval occupancies for the independent Gaussian sample is $M!\prod_i q_i(t)^{1+l_i}/\prod_i(1+l_i)!$. Multiplying, then dividing by (18), gives exactly the mixed moments of (30), (31). Taking $l_i=0$ and $f=1$ also verifies the first normalization in (31). Polynomial approximation on $[0,1]^b$ and the terminal marginal limit prove joint convergence. The fractions in (30) add up to one in the limit, as claimed. In particular, on the same conditioning, $\mu_{r,N}$ tends in law to $\sum_i q_i(T_*)\delta_{Y_{*,i}}$.

The conditioning in this section concerns finite labels. Neither it nor the coalescing description implies that two distinct labels have different eventual first-visit clocks or that a given start reaches one.

# Translation periods of the Collatz visit measure and the cost of small displacements

16 December 2026 · Research manuscript

Let $T(2v)=v,\ T(2v+1)=3v+2$, and count odd inputs by $u_k(v)$ through $k$ steps. We use the full visit measures $M_a$ of [Integer clocks](integer-clocks.md), IC, in the coordinate $v3^d2^{-k}$ at $T^k v=a,\ u_k(v)=d$. Write
$$
 \lambda=4/3,\qquad \gamma=\log_2 3,\qquad \sigma=1-\gamma/2,\qquad
 \Gamma=2^{\mathbb Z}3^{\mathbb Z},\qquad
 s_0=1-\frac{3(\gamma-1)}{2+4(\gamma-1)}<3/5.
$$
Let $\tau_r$ denote translation of a measure by $r$, and put
$$
 \mathcal S_c\mu=c(y\mapsto cy)_*\mu\quad(c>0),\qquad
 \mathcal V=\sum_{e\in\mathbb Z,\ a\ge1}\mathcal S_{3^{-e}}M_a
                      \quad\text{on }(0,\infty).
$$
In formulas about arbitrary translations we extend finite measures by zero to the line. Total variation is the full norm, so two disjoint probabilities have distance two.

For a set of integers $F$, $N\ge1$ and $0<s\le1$, use the covering cost
$$
 \mathcal C_s(F,N)=\inf\left\{\sum_I (|I|/N)^s:
      F\cap[N,2N)\subseteq\bigcup I,\quad
      \sqrt N\le |I|\le N\right\}.
$$
Use finite interval covers and cost zero for the empty set. Write
$$
              \mathfrak I_s=\left\{F:
                \sum_{h\ge1}\mathcal C_s(F,2^h)<\infty\right\}.
$$

**Theorem 1 (uniform cost in annuli).** Let $\mu\ne0$ be a finite positive measure absolutely continuous with respect to $\mathcal V$. Define
$$
       d_m(\mu)=\min_{\lambda^{-m-1}\le |r|\le\lambda^{-m}}
                         \|\tau_r\mu-\mu\|_{\rm TV}.
$$
For every $s_0<s\le1$ there is $c=c(\mu,s)>0$ such that
$$
         \boxed{\quad \{m\ge1:d_m(\mu)<c\,m^{-s/2}\}
                                        \in\mathfrak I_s .\quad} \tag{1}
$$
In fact, for every set $F$ of positive integers,
$$
                \sum_{m\in F} d_m(\mu)<\infty
                         \quad\Longrightarrow\quad F\in\mathfrak I_s .
                                                                    \tag{2}
$$
Thus for each fixed $t\ne0$, outside a set in $\mathfrak I_s$,
$$
          \|\tau_{t\lambda^{-m}}\mu-\mu\|_{\rm TV}
                                  \ge c' m^{-s/2}.                 \tag{3}
$$
One may take $s/2<0.3$. Outside the exceptional ranges the lower bound applies even to the best choice of displacement at each scale. In particular no $o(m^{-s/2})$ upper bound in (3) is possible on a set of positive upper density. The conclusion applies to $M_a$ for $3\nmid a$, to its nonzero first-visit submeasures and to finite mixtures. It also holds for finite signed or complex measures on replacing absolute continuity by that of their variation.

The only arithmetic input for Theorem 1 is the necessary condition of [Shift energy](terminal-shift-energy.md), TSE (1), (37), with the fixed-factor stability there. We do not need a sufficient criterion for translations. The argument has two parts. A summable family of errors makes **every** binary sum of the corresponding displacements in a tail an overlap. Randomizing the binary choices puts defects of that overlap at a large part of the original scales. A selection of finitely many scales with nearly the same covering cost then gives (1).

## 1. From overlaps to summable coverings

For $r\in\mathbb R$ put
$$
          E_*(r)=\{n\ge0:\|r\lambda^n\|_{\mathbb R/\mathbb Z}>2/15\}.
$$
We first record
$$
       \mu\wedge\tau_r\mu\ne0\quad\Longrightarrow\quad
                         E_*(r)\in\mathfrak I_s .                 \tag{4}
$$
Here the wedge is the common part of two positive measures. Since $\mathcal V$ is a countable sum, nonzero overlap gives a translated term in that sum which is not singular to another term. Otherwise there would be singularity of the two countable sums and hence of the two measures in (4). Undoing the powers of three gives a nonzero overlap for a pair $M_a,M_b$ with affine intercept $3^e r$ for some integer $e$. TSE §9 proves (4), including the transfer back from the scaled intercept. This reasoning does not require $\mathcal V$ to be finite on compact intervals.

A shift of the **index set** by a fixed integer preserves $\mathfrak I_s$. For large $N$, use covers at $N/2,N,2N$, translate their intervals and split or enlarge to the allowed lengths. The cost increases by at most a constant. The same proof allows a neighborhood of radius $C\sqrt N$ on each dyadic interval for fixed $C$. Each $\mathfrak I_s$ is closed under subsets and finite unions. Its members have zero asymptotic density, since the fraction of the integers covered in a dyadic interval is $O(\sum_I (|I|/N)^s)$.

### 1.1. Finite interval weights

Here are the two elementary facts about this content that we need. For $N=2^h$ and a nonempty $F_N\subset[N,2N)\cap\mathbb Z$ let $b=\mathcal C_s(F_N,N)$. There are masses $\omega_m\ge0$ on $F_N$ such that
$$
 \sum_{m\in F_N}\omega_m\asymp b,\qquad
 \sum_{m\in I}\omega_m\ll(|I|/N)^s
                       \quad(\sqrt N\le |I|\le N).               \tag{5}
$$
There is also a subset $F'_N\subset F_N$ satisfying
$$
           |F'_N|\ll N^{s/2} b,\qquad
                           \mathcal C_s(F'_N,N)\gg b .           \tag{6}
$$
All constants are uniform in $N,F_N$.

Indeed, bisect the half-open root $[N,2N)$ down to cells of length $2^{\lceil h/2\rceil}$. Give an occupied leaf capacity $(|I|/N)^s$, and an empty one zero. At each parent use the smaller of its own cost and the sum of the child capacities. The root value is the least cost of a cover by tree intervals. It is comparable to $b$, since any allowed interval can be covered within the root by at most three tree intervals of length at most twice its length, with the root itself allowed. Send the root mass down the tree without exceeding child capacities, then place each leaf mass at one of its points of $F_N$. This proves (5).

To prove (6) traverse the points from left to right and use unit jumps of the integer part of cumulative mass divided by $N^{-s/2}$. The resulting counting measure, counting jumps with multiplicity, has mass at least $b N^{s/2}/2$ because $b\ge N^{-s/2}$. It has total mass $O(b N^{s/2})$. Its count on any allowed interval is at most $1+C N^{s/2}(|I|/N)^s$. Take the support as $F'_N$. Each cover of that support must account for all the jumps including multiplicities. This proves (6).

### 1.2. Binary choices of translations

Translation of a fixed finite measure is weakly continuous on the line. The norm of the difference is lower semicontinuous by testing against compactly supported continuous functions. Thus the minimum defining $d_m$ is attained. It is positive, since a finite nonzero measure on the line has no nonzero period.

Suppose $\sum_{m\in F}d_m<\infty$ and discard finitely many terms so that the sum is less than $\|\mu\|$. For each remaining $m$ take a minimizing $r_m$. For independent fair bits $e_m$, set
$$
                          r=\sum_{m\in F} e_m r_m .
$$
This converges absolutely for every choice of bits. The triangle inequality and lower semicontinuity show for **every** choice that
$$
                 \|\tau_r\mu-\mu\|_{\rm TV}
                     \le\sum_{m\in F}d_m<\|\mu\| .
$$
In particular (4) applies to every resulting $r$.

For $m\in F,\ m\ge3$, changing the single bit $e_m$ changes $r\lambda^{m-3}$ by a number of absolute value between $(3/4)^4$ and $(3/4)^3$. Its distance from the nearest integer exceeds $4/15$. Consequently, conditionally on all the other bits,
$$
                      \Pr(m-3\in E_*(r))\ge1/2 .                \tag{7}
$$
Let $F(r)=\{m\in F:m-3\in E_*(r)\}$. Apply (5) on each dyadic interval to the fixed set $F$ there. Every cover of $F(r)$ must have cost at least a constant times the mass it carries. Taking expectations by (7) gives
$$
      \mathbb E\mathcal C_s(F(r),2^h)\gg\mathcal C_s(F,2^h).
$$
If the partial sums of the costs on the right tended to infinity, divide the partial sums on the left before expectation by those deterministic sums, omitting any initial zero denominators. The ratios are bounded by one. They converge pointwise to zero, since $F(r)\in\mathfrak I_s$ by (4) and the fixed shift of indices. Bounded convergence contradicts the last inequality. This proves (2) without an assumption of independence between different defect events.

### 1.3. Extracting a uniform lower bound

If (1) were false, then for every $i\ge1$ the set
$F_i=\{m:d_m<2^{-i}m^{-s/2}\}$ would have divergent sum of costs. Choose successive disjoint finite blocks of dyadic ranges on which the sum for $F_i$ is between one and two, using that each cost is at most one. In each range $N$ of block $i$, apply (6) to $F_i$ there and keep only its selected points. The total $d_m$ on these points is at most
$$
                 C 2^{-i}\mathcal C_s(F_i,N).
$$
Their union over the blocks therefore has finite sum of $d_m$ and divergent sum of costs, contrary to (2). This proves (1). A fixed index shift gives (3). For a complex measure use
$\|\tau_r|\mu|-|\mu|\|_{\rm TV}\le\|\tau_r\mu-\mu\|_{\rm TV}$.
This completes Theorem 1. $\square$


## 2. The measure on all visit scales

Write
$$
 G=\left\{t\in\mathbb R:\mathcal V(A+t)=\mathcal V(A)
    \text{ for all Borel }A,A+t\subset(0,\infty)\right\}.
$$
We call these the local periods. We separate the assertions using only the classical decomposition of the inverse law from those using the full criterion below.

**Proposition 2.** The measure $\mathcal V$ is $\sigma$-finite and singular to Lebesgue measure, with
$$
         \mathcal S_c\mathcal V=\mathcal V\quad(c\in\Gamma),
       \qquad \mathcal V(I)=\infty
                     \quad\text{for every nonempty open interval }
                                 I\subset(0,\infty).              \tag{8}
$$
The set $G$ is a $\mathbb Z[1/6]$-module. If $G\ne\{0\}$, there is a unique measure $\overline{\mathcal V}$ on the whole line extending $\mathcal V$ and invariant under all of $G$. Its group of periods is exactly $G$, and $\mathcal S_c\overline{\mathcal V}=\overline{\mathcal V}$ for $c\in\Gamma$.

In fact the terms of $\mathcal V$ are mutually singular by [Separation of real measures](terminal-density.md), TD (1). They can be concentrated on pairwise disjoint Borel sets. By [Inverse carriers](terminal-carrier.md), TC (1), and scaling of its gauge, one has
$$
 \mathcal V=\frac{\mathcal H^\psi|_E}{\sqrt\sigma},\qquad
 E=(0,\infty)\cap\bigcup_{a,e}3^{-e}K_a,\qquad
 \psi(r)=r\sqrt{n\ln\ln n},\quad n=\log_2(1/r)
$$
at small $r$. Here $K_a$ is the compact set of limits of all inverse rays from $a$. Each set $3^{-e}K_a$ has finite $\mathcal H^\psi$-measure and hence Lebesgue measure zero. This also proves the two measure-class assertions.

The index $e$ gives the three-power symmetry. The first inverse step in TC (7) gives
$$
              M_a=\sum_{Tv=a}\mathcal S_{3^{u_1(v)}/2} M_v .
$$
Summing the scaled identities in $a,e$, every $v$ has a unique forward image and the shift in $e$ is an integer. We obtain $\mathcal V=\mathcal S_{1/2}\mathcal V$, proving homogeneity. For the second part of (8) consider the measures $\mathcal S_c M_4,\ c\in\Gamma$, each dominated by $\mathcal V$. They are pairwise mutually singular. Indeed the ratio of two different scales, or its reciprocal, is $2^j3^{-d}$ with $j\ge0$, and TD (1) applies because $4$ has no positive return. Choose a positive support point of $M_4$, then a neighborhood $J$ of it and an open interval of scales with compact closure in $(0,\infty)$ taking $J$ inside $I$. Infinitely many elements of $\Gamma$ lie in this interval by the irrationality of $\log_2 3$. The corresponding measures give $I$ masses bounded away from zero. Every finite sum of them is dominated by $\mathcal V$ by disjointness up to null sets. This proves (8).

Symmetry under negation for $G$ follows by swapping the two sets, and in a sum of opposite signs we can apply the positive translation first. This gives addition. Conjugating by the scalings in (8) proves the module assertion. Take $u>0$ in $G$ when possible and copy $\mathcal V|_{(0,u]}$ periodically onto the line. The result is $\sigma$-finite and agrees with $\mathcal V$ on the positive half-line. To check any other local period, partition the line into bounded intervals and translate each interval and its proposed image far enough to the right by the same integer multiple of $u$. The local identity applies there. Conversely any period gives a local period. Uniqueness follows by the same argument with $u$. Applying $\mathcal S_c$ gives another extension invariant under $cG=G$, so uniqueness gives the last assertion. $\square$

## 3. Consequences of the binary criterion

For the rest of the paper use [A binary criterion](terminal-shift-criterion.md), TSC, Theorem 1. The following are the two implications we use.

* A nonzero affine overlap of two full visit measures with intercept $t$ implies $t\in G$. The slope belongs to $\Gamma$ by [Affine intersections](terminal-affine.md), TA (1).
* For $t\in G$ the translations by $t\lambda^{-m}$ of each $M_a$ converge to $M_a$ in total variation.

The preceding sections are independent of these implications. Like the other manuscripts cited here, the new arguments have no formal verification or external review. None of the statements below asserts existence of a nonzero period.

### 3.1. Affine maps and the group as a set of real numbers

**Theorem 3.** For $L(y)=wy+t,\ w\ne0$, put $D=(0,\infty)\cap L^{-1}(0,\infty)$. If $w\in\Gamma,\ t\in G$, then
$$
           \mathcal V(LA)=w\mathcal V(A)
                        \quad(A\subset D\text{ Borel}).          \tag{9}
$$
In all other cases $L_*(\mathcal V|_D)\perp\mathcal V$. When $G\ne\{0\}$, the same dichotomy holds globally on the line for $\overline{\mathcal V}$. The set $G$ is $F_\sigma$ in the ordinary real topology and has packing dimension zero.

Indeed, (9) follows directly from (8) and the definition of $G$. Failure of singularity gives two terms of the two sums with nonzero common part. In unscaled coordinates their affine map has slope $3^{e'-e}w$ and intercept $3^{e'}t$ for some integers $e,e'$. Apply the two restrictions on slope and intercept and undo the three-powers. On the whole line the same argument first shifts the source and target pieces to the positive half-line by multiples of a positive period $u$. A nonzero overlap requires $w\in\Gamma$, and the modified intercept differs from $t$ by an element of $u\mathbb Z+w u\mathbb Z\subset G$. For the positive case use Proposition 2.

Choose a probability $\nu$ equivalent to $\mathcal V$ on $(0,\infty)$ and zero elsewhere, for instance a mixture with positive coefficients of all nonzero normalized terms. Then
$$
                 G=\{r:\|\tau_r\nu-\nu\|_{\rm TV}<2\}.           \tag{10}
$$
The forward direction uses that the two measures are equivalent on the intersection of the two half-lines for a local period, and that this intersection has positive measure by (8). The converse follows from the dichotomy. Lower semicontinuity of the norm proves the $F_\sigma$ assertion. The packing dimension follows from TSE §9 or TA (1) and the countable component reduction in (4). $\square$

### 3.2. The topology of translations

**Theorem 4.** Suppose $G\ne\{0\}$. Fix any probability $\nu_0$ equivalent to $\overline{\mathcal V}$. The translation-invariant metric on $G$
$$
          d(r,t)=|r-t|+\|\tau_r\nu_0-\tau_t\nu_0\|_{\rm TV}      \tag{11}
$$
is complete and separable. It induces the same topology for all such choices. It is the topology of ordinary convergence together with norm convergence of translations of every finite measure absolutely continuous with respect to $\overline{\mathcal V}$. The maps $t\mapsto ct$ for $c\in\Gamma$ are homeomorphisms, and for every $t\in G$
$$
                              \lambda^{-m}t\longrightarrow0
                                    \quad\text{in }(G,d).         \tag{12}
$$
Thus $G$ is a nondiscrete Polish group, dense in the real line, with no compact neighborhood of zero in (11).

To prove completeness take a Cauchy sequence $r_j\to r$ in the ordinary metric. Its translated probabilities are Cauchy in total variation, and their limit is absolutely continuous with respect to $\overline{\mathcal V}$ since each is. Weak continuity of translations identifies that limit with $\tau_r\nu_0$. The whole-line dichotomy of Theorem 3 implies $r\in G$. This proves convergence in (11). Separability follows by the isometric embedding into $\mathbb R\times L^1(\overline{\mathcal V})$ using densities, with the sum norm. This $L^1$ space is separable by $\sigma$-finiteness and the countable generation of the Borel sets.

For finite $\eta$, if $r_j\to0$ and $\|\tau_{r_j}\eta-\eta\|_{\rm TV}\to0$ with $\eta$ positive, the same holds for every $f\eta,\ f\in L^1(\eta)$. Approximate $f$ by a continuous function of compact support. The bound for an approximant is its supremum times the original norm difference plus $\|\eta\|$ times its modulus of continuity. This gives the topology assertion by taking $\eta=\nu_0$. The scaling assertion follows by conjugating the translations and using (8) on the line.

For (12), first use TSC on each $\mathcal S_{3^{-e}}M_a$, replacing $t$ there by $3^e t$. The convergence passes to a probability mixture equivalent to $\mathcal V$ by summability of its coefficients. A mixture of its translates by integer multiples of $u$ is equivalent to $\overline{\mathcal V}$, where $u>0$ is any period. All those translates have the same norm errors. This proves (12) by the preceding paragraph. In particular there are nonzero elements tending to zero, and the ordinary additive subgroup is dense.

Finally, suppose an open neighborhood $O$ of zero in $G$ has compact closure $K$. The compact set $K\setminus O$ projects into a real compact set missing zero. Choose $a>0$ so small that $[-a,a]$ misses this projection and $\pm a\notin G$, possible by the dimension assertion. Then $P=K\cap[-a,a]=O\cap(-a,a)$ is a compact open neighborhood. By compactness and continuity of addition, $P+v\subseteq P$ for every $v$ in some neighborhood of zero. This neighborhood contains a nonzero $v$ by (12), so $P$ contains all positive integer multiples of $v$, contradicting boundedness. $\square$

**One component determines the topology.** In (11) we can replace $\nu_0$ by *any* nonzero finite positive $\mu\ll\overline{\mathcal V}$, including just $M_4$. In particular for every real sequence $s_n\to0$,
$$
 \begin{split}
   &\|\tau_{s_n}\mu-\mu\|_{\rm TV}\longrightarrow0
          \quad\text{for one such }\mu\\
   &\hspace{6mm}\Longleftrightarrow\quad
      s_n\in G\text{ eventually and }d(s_n,0)\longrightarrow0 .
 \end{split}                                                       \tag{12a}
$$
To prove this, the modified metric on $G$ is separable by the same embedding. For a Cauchy sequence with real limit $s$, its translated measures converge in norm to $\tau_s\mu$ by weak continuity. This measure has positive overlap with $\tau_{s_n}\mu$ for every sufficiently large $n$, so $s-s_n\in G$ by Theorem 3. Hence $s\in G$, which proves completeness. The graph of the identity between the two groups is closed because both metrics dominate the real distance. Its two projections are continuous bijective homomorphisms between complete separable groups and hence open, by the Baire argument given also in [Random products](terminal-renewal.md), §8. Thus the topologies agree. If convergence on the left of (12a) holds with the $s_n$ initially real, the eventual overlap at zero gives $s_n\in G$ by the same dichotomy. When $G=\{0\}$, convergence for a nonzero finite component on the half-line simply requires $s_n=0$ eventually.

The topology has two other concrete descriptions, one by smoothed binary experiments in [Joint labels](terminal-joint-labels.md), §1, and one by products of independent random factors in [Random products](terminal-renewal.md), §8. Their equivalence to (11) is not needed in the preceding arguments.

### 3.3. A common part for a perfect set of shifts

**Corollary 5.** If $0\ne t\in G$, every finite nonzero positive $\mu\ll\mathcal V$ and every $0<\eta<\|\mu\|$ admit a compact perfect set $P\subset G$, containing zero and lying arbitrarily close to zero in (11), and a positive measure $\rho$ with
$$
       \|\rho\|>\|\mu\|-\eta,\qquad
                           \rho\le\tau_r\mu\quad\text{for all } r\in P.
                                                                    \tag{13}
$$
In particular if $A$ is compact with $0<\mathcal V(A)<\infty$, there is a compact $B\subset A$ with $\mathcal V(B)>\mathcal V(A)-\eta$ and $B-P\subset A$.

Choose $r_i=t\lambda^{-m_i}$ using (12), with $|r_{i+1}|<|r_i|/4$, $\sum_i d(r_i,0)$ arbitrarily small and
$\sum_i 2^{i-1}\|\tau_{r_i}\mu-\mu\|_{\rm TV}<\eta$.
Let $P$ be the set of binary subsums. The sum map from infinite bit strings is continuous in (11) by completeness and the uniform tail bound. It is injective by the geometric decrease. The image is compact and perfect in both topologies.

For the first $i$ terms take the common part of all $2^i$ translates of $\mu$. Adding bit $i$ decreases its mass by at most $2^{i-1}\|\tau_{r_i}\mu-\mu\|_{\rm TV}$, by comparing each old translate with the corresponding new one in densities with respect to a dominating finite measure. These common parts decrease to a measure $\rho$ of the stated mass. It is dominated by every finite subsum translate. Weak continuity and testing with nonnegative compactly supported continuous functions extend the domination to every $r\in P$. This yields one measure working for all the translations at once.

For the compact-set conclusion apply (13) to $\mathcal V|_A$ and take $B=\operatorname{supp}\rho$. Since each $A+r$ is closed, $B\subseteq A+r$ for every $r\in P$. Also $\mathcal V(B)\ge\|\rho\|$ by domination at zero. $\square$

In particular either $G=\{0\}$, or the exceptional real intercepts contain a perfect set and have cardinality continuum despite having packing dimension zero. In the latter case the convergence in (12) coexists with the quantitative obstruction (1) for every nonzero finite component. None of these conclusions gives $p=1$ for the first-arrival density or a proof of convergence of all positive integer orbits.

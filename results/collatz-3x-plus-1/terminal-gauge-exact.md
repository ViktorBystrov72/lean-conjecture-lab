# An exact Hausdorff gauge for the real Collatz correction

16 December 2026 · Research manuscript

We use $T(2x)=x,\ T(2x+1)=3x+2$, counting odd inputs by $u_k$ over the first $k$ steps. Write $\gamma=\log_2 3,\ \sigma=1-\gamma/2$. For a fixed finite set $E$ of positive integers and $a\in E$, take the first-entry measure $\nu=\nu_{E,a}$ in the coordinate $y=a-B$ of [Real correction measures](terminal-density.md), TD. At a first entry through $a$ in $k$ shortcuts with $d$ odd inputs this coordinate is
$$
                     Y(x)=x3^d2^{-k}.
$$
In particular $\nu$ is the image of the measure in [All dates](all-dates.md), AD (2). We also consider the full measure $M_a$ in $y$, of mass $h(a)$ from [Integer clocks](integer-clocks.md), IC. The probability $F_a$ in IC is its normalization after reflection to $B=a-y$. We consider only nonzero measures.

For sufficiently small $t>0$ put
$$
                 n(t)=\log_2(1/t),\qquad
                 \psi(t)=t\sqrt{n(t)\ln\ln n(t)} .
$$
Only the behavior near zero matters. This is the larger gauge in [Terminal gauge](terminal-gauge.md), TG Theorem 1.

**Theorem.** For $\mu$ any of $\nu_{E,a},M_a,F_a$ there exists $c_\mu>0$ such that
$$
    \boxed{\displaystyle
      c_\mu\le\limsup_{t\downarrow0}
           \frac{\mu([y-t,y+t])}{\psi(t)}<\infty
                             \quad\text{for }\mu\text{-almost every }y .}
                                                                  \tag{1}
$$
There is a Borel carrier of full $\mu$-measure and positive finite $\mathcal H^\psi$-measure. On a suitable such carrier $\mu$ and the restriction of $\mathcal H^\psi$ are mutually absolutely continuous. Any gauge $o(\psi)$ has a full carrier of measure zero, whereas $\mu$ gives zero mass to every set of $\sigma$-finite Hausdorff measure for any gauge dominating $\psi$ by a factor tending to infinity. We give no numerical value for the limsup.

The upper bound in (1) follows from TG. To prove the lower bound we need repeatedly large local masses at a random point. Convergence to a fixed unbounded law in TD (2) by itself does not give their required rate of growth. We prove a lower probability estimate which still holds against any weight measurable to an earlier resolution, after smoothing that weight. The proof uses a short interval of counts and an early meeting of its two extreme rows. First entry into a much larger auxiliary set assigns disjoint windows to the comparison even if the true remaining first-entry time is exceptionally long.

**Inputs.** We use the one-sided comparison and fixed-prefix limit of [Short prefixes](short-prefix.md), SH §§2, 7, and the quantitative scalar marked law of [Entrance densities](density-rate.md), DR (3), §4.1. For the meeting probability we use [Pair activity](shift-collisions.md), CL (16). For offsets we use the elementary and pair estimates in [Joint projection](joint-projection.md), JP (2), (3). For intermediate passage times we use [Record cuts](record-cuts.md), RC §§4–5. The proof needs no independence between final marks of different classes. The results are based on paper proofs in this project without external review or formal verification.

## 1. A lower estimate with a weight on the terminal coordinate

In the first-entry case put
$$
       p=\frac1{\sigma\ln2}\int\frac{\nu(dy)}y,\qquad
              \lambda(dy)=\frac{\nu(dy)}{\sigma p\ln2\,y}.
$$
The number $p>0$ is the density of the specified first entry by AD (20). The probability $\lambda$ and the normalized measure $\nu$ have mutually bounded density ratios since $c_0a\le y\le a$ by AD §8.

We will prove the following estimate. There exist constants $b,c_1,C_1,\eta,\delta>0$ and a fixed $C_2\ge1$ such that, for any sufficiently large **fixed** $K$ and all sufficiently large integers $n$, with $1\le z\le\sqrt{\ln n}$, and every $0\le g\le1$ on $[0,a]$ of Lipschitz constant at most $2^{\eta n}$,
$$
 \begin{split}
 \int g(y)\,{\bf1}_{\nu([y-C_2 2^{-n},y+C_2 2^{-n}])
                        \,\ge\, b z\,2^{-n}\sqrt n}\,\lambda(dy)
 \ \ge\ &c_K e^{-C_1 z^2}\int g\,d\lambda\\
       &-C_K\{n^{-\delta}+e^{-c_1 K^2 z^2}\}.
 \end{split}                                                     \tag{2}
$$
Here $c_K>0$ and $C_K<\infty$ may depend on $K$, but the exponents in the two exponentials and $b$ are independent of $K$. All constants can depend on the fixed $E,a$. We use the order of limits $N\to\infty$ at each fixed $n$, then $n\to\infty$.

### 1.1. Auxiliary passage

Let $V=2^{n^{1/4}}$ and $\tau_V(x)=\min\{l\ge0:T^lx\le V\}$ with value infinity on nonentry. Uniformly on real octaves $[2^H,2^{H+1})$ with $n/2\le H\le2n$, for a uniformly chosen integer $X$ and $1\le w\le n^{1/16}$,
$$
       \Pr\{|\tau_V(X)-H/\sigma|>C w\sqrt n\}\ll e^{-c w^2}.    \tag{3}
$$
This includes possible nonentry. We recall the argument of [Leading bits](leading-bits.md), LB §6.1, in this setting.

Use the levels $l_i=H(1.001)^{-i}$ through the first $i$ with $l_i\le n^{1/4}$. At a first passage to $2^{l_i}$ the input is a record in $(2^{l_i-1},2^{l_i}]$. Test passage to the next level in $\lceil l_i/8\rceil$ steps and absolute prefix imbalance $\lvert 2u_j-j\rvert\le w\sqrt H (l_i/H)^{1/3}$ over the same steps. Also apply the top test from the original octave to $2^H$. For arbitrary integers in the candidate octave the failure proportion is bounded by
$$
       C e^{-c l_i}+C\exp(-c w^2(H/l_i)^{1/3})
$$
by the passage calculation RC (21) and the maximal estimate for independent fair signs. For the real octave endpoints the discrepancy over the parity words is $O(2^{\lceil l_i/8\rceil-l_i})$ as before. Apply RC (15) to each set of failing record candidates, using $q(1+\ln(1/q))^2\ll\sqrt q$ at failure proportion $q$. The additional power of the inverse candidate size in RC (15) is $O(e^{-c l_i})$. The top test is applied directly. Summing the geometric-scale tails costs $O(e^{-c'w^2})$ since the smallest level has order $n^{1/4}$. The top test and all subsequent first-passage intervals together then give $|2u_{\tau_V}-\tau_V|\ll w\sqrt n$. The first value below the threshold is between $V/2$ and $V$. The path to it has distinct previous inputs, so AD §8 gives $\tau_V-\gamma u_{\tau_V}=H-\log_2 V+O(1)$. These two bounds imply (3).

### 1.2. Count windows

Let $N$ tend to infinity with $n,z,K$ fixed. Take the original uniform octave of size $2^N$ with $n$ visible bits beyond the leading one, $r=N-n$, $\theta=\sqrt{n/N}$, and $P=\lfloor x/2^r\rfloor$. Use disjoint windows centered at numbers $g_j\in[-1,1]$ spaced $2Kz\theta$ apart, with total count comparable to $1/(Kz\theta)$, of the form
$$
 \left|\frac{2\sigma^{3/2}}{\gamma\sqrt N}
                    (\tau_V-N/\sigma)-g_j\right|<Kz\theta .     \tag{4}
$$
No assignment is needed at the boundaries. This clock is used only to separate the windows. From the reported threshold position and its time and count one can recover the first-entrant result for $E$ and its two clocks, since $E\subseteq[1,V]$ for large $n$.

Use one cut for each window, with $B=n^{3/4}$ and
$$
 \begin{split}
 S&=\left\lfloor
   (r+\gamma\sqrt N\,g_j/(2\sqrt\sigma)-B)/\sigma\right\rfloor,\qquad
          \alpha_j=S/2+\sqrt N\,g_j/(2\sqrt\sigma),\\
 \mathcal I_j&=[\alpha_j-z\sqrt n/(2\sqrt\sigma),
                    \alpha_j+z\sqrt n/(2\sqrt\sigma)]\cap\mathbb Z .
 \end{split}                                                     \tag{5}
$$
Let $a_-,a_+$ be the two extreme counts of $\mathcal I_j$. Write $m_j$ for its fair binomial probability at time $S$. Uniformly for large $n$ and $N$ sufficiently large depending on $n$,
$$
       c z\theta\le m_j\le C z\theta,\qquad
       \log_2 L_u=B+O(z\sqrt n+1),\qquad L_u=2^{r-S}3^u
                       \quad (u\in\mathcal I_j).                \tag{6}
$$
These follow from the binomial point estimates on a fixed central band and the definition of $S$.

Use the experiment at this window with mass $m_j$ as in SH §1. Its count $u$ is binomial restricted to $\mathcal I_j$, and its position at $S$ is uniform on the integers of $[P L_u,(P+1)L_u)$. Continue directly and record the first passage to $[1,V]$, giving the position, total time and total odd count at that first passage, provided (4) holds. For every prefix and every such triple $D$, the corresponding actual probability is at least its modeled mass minus
$$
                          O_{B'}(\theta n^{-B'})                \tag{7}
$$
for each fixed $B'>0$. To see this use SH §2 with $h=n$, taking the test of that triple in the delayed observation. The requirement on the continued minimum there is automatic since $V<2^n$. The proof is uniform here. In SH (12)–(13) the width allowance $O(z\sqrt n)$ is $o(n^{3/4})$ even at the largest $z$, and the numerator $D+\sqrt h$ in SH (15) can be increased to $D+z\sqrt n$. The latter change is absorbed by $D+n^{3/4}$ in (16) there. In the conditional bridge the shift of the mean is $O(z\sqrt n)+O(D/\sqrt N)$, again within the required margins. Take the error exponent in IC (34a) as large as needed. This proves (7) for the individual triple, in fact with the same bound for the total positive excess over all triples. A triple may be chosen after seeing $P$.

## 2. A common class with an early meeting

Fix a window. In addition to the uniform prefix $P$, sample an auxiliary integer $X$ uniformly in
$$
                [P L_{a_-},(P+1)L_{a_-}).
$$
Write $H=n+\log_2 L_{a_-}\sim n$. The unconditional law of $X$ differs from the uniform law on the integers in $[2^H,2^{H+1})$ by $O(1/L_{a_-})$ in total variation. In fact the prefix intervals are consecutive and their cardinalities differ from the same length by at most one. The integer $X$ determines $P$ under both laws. Uniformly in the present parameters this error is exponentially small in $B$.

Choose a fixed $0<\rho<1/8$ so small that $3^{\rho n}\le\exp(\kappa n/3)$ for the progression constant of DR §4.1 at $\beta=1/32$. Put
$$
                 q=\lfloor\rho n\rfloor,\qquad q_0=\lfloor q/2\rfloor .
$$
For each $u\in\mathcal I_j$ consider the position $3^{u-a_-}X$ with initial count $u$. Refer to these as the reference positions. Let $\mathcal C$ denote the event that the counts of the two extreme reference positions agree at some time up to $q_0$, counting from $S$.

The first $q$ low bits of $X$ have total variation error $O(2^{q-H}+1/L_{a_-})$ from uniform. When they are uniform, subtracting $a_-$ from all initial counts puts the extreme pair in CL (16), with initial gap $a_+-a_-\ll z\sqrt n$. Choosing $\delta=1/16$ and any fixed $0<\lambda_{\rm CL}<1/4$ in that estimate gives
$$
 \Pr(\mathcal C)
   =\operatorname{erfc}\!\left(\frac{a_+-a_-}{\sqrt{q_0}}\right)
                          +O(n^{-1/16})
   \ge c\exp(-C_1 z^2)-C n^{-1/16}.                            \tag{8}
$$
The last inequality follows by integrating the Gaussian density over an interval of length one. The constants in this estimate are independent of $K$.

Given $P,X$, sample an independent count $u$ from the binomial conditioned on $\mathcal I_j$, then an integer $X_u$ uniformly from $[P L_u,(P+1)L_u)$. Define $r_X$ to be the conditional probability that
$$
      (u+u_q(X_u),T^q X_u)
                    =(a_-+u_q(X),T^q X).
$$
We claim
$$
                 \mathbb E[{\bf1}_{\mathcal C}(1-r_X)]
                             \ll n^{-1/8}.                      \tag{9}
$$

First use $3^{u-a_-}X$ in place of $X_u$. For every fixed $u$ the initial count lies between the two extremes. At the meeting of the extremes it must either equal their common count or have met at least one of them earlier, since each difference only changes by zero or one in absolute increment. In either case it has a tie with at least one extreme by $q_0$.

For any one of the three pairs consider its first tie by $q_0$, without conditioning on $\mathcal C$. We may use uniform low bits for this calculation, as the tie, the position difference at a tie and equality of the labels at $q$ are functions of those bits. At a tie the linear parts of the two positions agree by the equality of the total counts. Thus their integer difference has magnitude at most the sum of the two nonnegative affine corrections. At each fixed time the expected square root of each correction is bounded by JP (2), since each initial multiplier on $X$ is odd. Markov's inequality and a union bound over the possible tie dates show that a difference larger than $2^{n^{1/4}}$ occurs at the first tie with probability $O(\exp(-c n^{1/4}))$. At the first tie with a smaller difference, condition on the bits read up to that tie. The first position has uniform unused bits and the difference is fixed. Equation JP (3) at initial count gap zero and at least $q-q_0$ remaining steps bounds the conditional probability of different labels at $q$ by $O(n^{-3/8})$. The same reasoning includes a tie at time zero. A union bound over these pairs, including the two extremes, proves the claim for reference positions with error $O(n^{-3/8})$.

For the sampled $X_u$, write $X_u=3^{u-a_-}X+b$. Necessarily $|b|\le L_u$, and given $X,u$ any particular integer $b$ has probability at most $2/L_u$. At fixed $b,u$ the probability over the **unrestricted** $X$ of a different label from the reference at $q$ is
$$
             \ll\sqrt{\log(2+|b|)/q}+2^{q-H}+1/L_{a_-}
             \ll\sqrt{B/n}.
$$
Here again the test only uses low bits and we used JP (3). Multiply by $2/L_u$ and sum over $b$ before averaging in $u$. This gives (9) since $\sqrt{B/n}=n^{-1/8}$. In particular $\Pr(\mathcal C,\ r_X<1/2)\ll n^{-1/8}$. There is no assumption that $b$ and $X$ are independent.

## 3. Keeping the terminal coordinate and passing to first entries

Write $\mathcal A(X)$ for first entry into $E$ through $a$, and set $G(X)={\bf1}_{\mathcal A(X)}g(Y(X))$, with value zero on the complement. Take $\eta=1/10$ in (2). For the uniform integer in the octave at height $H$, uniformly in the prescribed residue, we have
$$
      \mathbb E[G(X)\mid X\bmod 2^q]
                  =p\int g\,d\lambda+O(n^{-1/32}).              \tag{10}
$$
Indeed, if $v=u_q(X)$, then $T^q X$ is uniform on one class modulo $3^v$ in the octave at height $H'=H-q+\gamma v$ translated by the fixed correction $0\le Z_q\le(3/2)^q$. This follows from the affine identity on that residue class. Removing the translation costs $O((Z_q+3^v)2^{-H'})$, exponentially small in $n$. All positions before $q$ exceed $V$ by halving. On entry the difference between the terminal coordinates computed from $X$ and from $T^q X$ is at most $O_a(q2^{-H+q})$ by the product of the odd-step corrections. Its cost is still exponentially small after multiplication by $2^{\eta n}$.

At the new position use the test of DR §4.1 with function $v'\mapsto g(av')$ for entry through $a$, zero otherwise. Its scale parameter can be taken to be $A=C_{E,a}2^{\eta n}$, so $H'-\log_2 A\ge n/3$ for all large $n$, and $3^v\le\exp(\kappa n/3)$. The mean is $p\int g\,d\lambda$ by DR (13). The odd progression version of DR (3) proves (10), including the negligible normalization for counting points in the progression.

The event $\mathcal C$ is fixed by the low bits in (10). We can return to the original sampling of $P,X$ at the cost of its total variation error after taking expectations. By (8)–(10), and then (3), the event
$$
    \mathcal B_j=\mathcal C\cap\{r_X\ge1/2\}
             \cap\{S+\tau_V(X)\text{ lies in window }(4)\}
$$
satisfies
$$
 \mathbb E[{\bf1}_{\mathcal B_j}G(X)]
     \ \ge\ c e^{-C_1 z^2}p\int g\,d\lambda
                  -C\big(n^{-1/32}+e^{-c_1 K^2 z^2}\big).      \tag{11}
$$
For the last restriction note that
$$
    S+H/\sigma=N/\sigma+(\gamma/\sigma)(a_--S/2).
$$
Its coordinate in (4) differs from $g_j$ by at most $z\theta$. Applying (3) with $w$ a sufficiently small fixed multiple of $Kz$ is legitimate for each sufficiently large fixed $K$ and all large $n$, since $z\le\sqrt{\ln n}$. Hence $c_1$ can be chosen independently of $K$.

For a prefix $P$ let $w^a_{k,d}(P)$ denote the fraction of all completions whose first entry through $a$ has clocks $k,d$. For a fixed auxiliary $X$ on $\mathcal B_j\cap\mathcal A(X)$, let $D$ be its first-passage triple at $V$, adding $S,a_-$ to the time and count. Every sample counted in $r_X$ has the same triple. Indeed, before the comparison date $q$ both positions remain above $V$, and at $q$ the total counts and positions agree. Thus the modeled mass of $D$ is at least $m_j/2$. By (7) its actual mass at $P$ is at least $m_j/3$ for all large $n$.

Every true completion $x$ in that triple therefore enters through $a$ with the same pair $k,d$, determined by $D$. Its pair mass is at least $m_j/3$. Moreover the two real coordinates are
$$
     Y(x)=x3^d 2^{-k},\qquad
     Y(X)=(X2^S3^{-a_-})\,3^d2^{-k}.
$$
The two factors $x$ and $X2^S3^{-a_-}$ belong to the same interval $2^r[P,P+1)$, so $|Y(x)-Y(X)|\le a\,2^{-n}$. Consequently the true conditional expectation at $P$ of
$$
 {\bf1}_{\mathcal A(x)}g(Y(x))\,
 {\bf1}_{w^a_{k(x),d(x)}(P)\ge b_0 z\theta}\,
 {\bf1}_{\tau_V(x)\ \text{in }(4)}
$$
is at least $(m_j/3)({\bf1}_{\mathcal B_j}G(X)-a\,2^{-(1-\eta)n})$ for every auxiliary $X$ at this prefix, with a fixed $b_0>0$ from (6). Here $k(x),d(x)$ are the clocks on entry. The inequality also holds if the right side is negative. We used nonnegativity of the weight to charge just $m_j/3$ of the true mass of $D$. Since the left side is the same for every such $X$, we may average the right side over $X$.

Now average over $P$ and sum over the windows. The true events are disjoint by the auxiliary clock $\tau_V(x)$, irrespective of the duration from the threshold to the final entry. By (6), $\sum_j m_j\asymp 1/K$. Using (11) and then dropping the window restriction gives
$$
 \begin{split}
 \mathbb E\left[{\bf1}_{\mathcal A(x)}g(Y(x))\,
      {\bf1}_{w^a_{k(x),d(x)}(P)/\theta\ge b_0 z}\right]
 \ \ge\ & c_K e^{-C_1 z^2}p\int g\,d\lambda \\
         &-C_K\big(n^{-1/32}+e^{-c_1 K^2 z^2}\big).
 \end{split}                                                     \tag{12}
$$

### 3.1. Fixed-prefix limit

Hold $n,z,K,g$ fixed as $N\to\infty$. Let $Y_*\sim\lambda$, $U\sim{\rm Uniform}[1,2)$ and $Z$ standard normal, all independent. Put
$$
 J_n^*=(Y_*/U)2^{-n}
       [\lfloor 2^nU\rfloor,\lfloor 2^nU\rfloor+1),\qquad
 D_n=\frac{\nu(J_n^*)}{|J_n^*|}.
$$
By SH (28) for a pair of clocks at the specified first entry, conditional on $\mathcal A(x)$,
$$
 \left(Y(x),\,w^a_{k(x),d(x)}(P)/\theta\right)
     \ \Longrightarrow\
 \left(Y_*,\,2\sqrt\sigma\,\varphi(Z)D_n/\sqrt n\right),          \tag{13}
$$
where $\varphi$ is the standard normal density. Indeed at each of the finitely many prefixes the probability of $\mathcal A(x)$ tends to $p$, so averaging the independent uniform coordinate on each prefix interval there yields the uniform $U$ above. Only the weak-convergence part of SH §7 is used.

The weight in (12) after conditioning is a bounded upper semicontinuous test of the two variables in (13), since $g$ is continuous and nonnegative and the inequality uses a closed half-line. The limsup of the left side is thus bounded above by $p$ times the limiting weighted probability. Now $\varphi\le1$, $Y_*\in J_n^*$ and
$$
          (c_0 a/2)2^{-n}\le |J_n^*|\le a2^{-n}.
$$
The limiting mass condition in (12) requires mass at least $b z2^{-n}\sqrt n$ within radius $C_2 2^{-n}$ of $Y_*$, for $b=b_0 c_0 a/(4\sqrt\sigma)$ and $C_2=\max(1,a)$. Divide (12) by the positive constant $p$ and adjust $C_K$. This proves (2) with $\delta=1/32$.

## 4. Large masses at infinitely many resolutions

Choose an integer $Q>4/\eta$ and put $n_i=Q^i$. Choose $\epsilon>0$ small enough that $C_1\epsilon^2<1$, then fix $K$ large enough that $c_1 K^2\epsilon^2>2$. Use $z_i=\epsilon\sqrt{\ln i}$, in the range of (2) for all sufficiently large $i$. Let $\chi$ be a Lipschitz function with $0\le\chi\le1$, equal to one on $[-C_2,C_2]$ and zero outside $[-2C_2,2C_2]$. Define
$$
 U_n(y)=\frac{2^n}{\sqrt n}\int\chi(2^n(t-y))\,\nu(dt),\qquad
 F_i(y)=\min\left(1,\max\left(0,\frac{2U_{n_i}(y)}{b z_i}-1\right)\right).
$$
The event in (2) for $n_i,z_i$ implies $F_i=1$. Conversely $F_i>0$ implies
$$
 \nu([y-2C_2 2^{-n_i},y+2C_2 2^{-n_i}])
                   \ge (b/2) z_i 2^{-n_i}\sqrt{n_i}.           \tag{14}
$$

For an arbitrary sufficiently large $i_0$ put
$$
          g_i=\prod_{i_0\le j<i}(1-F_j),\qquad a_i=\int g_i\,d\lambda .
$$
Since $\operatorname{Lip}(U_n)\ll 2^{2n}$, these products have Lipschitz constant at most $C\sum_{i_0\le j<i}2^{2n_j}\le 2^{\eta n_i}$ for all $i\ge i_0$. Apply (2) to $g_i$ and subtract the resulting lower bound on $\int g_i F_i\,d\lambda$. We obtain
$$
       a_{i+1}\le(1-c_K i^{-C_1\epsilon^2})a_i+
                           C_K(n_i^{-\delta}+i^{-c_1 K^2\epsilon^2}).
$$
The errors are summable. Hence $\sum_i i^{-C_1\epsilon^2}a_i<\infty$, and $a_i\to0$ by monotonicity and divergence of the weights. In particular the probability that every $F_i$ vanishes from $i_0$ on is zero. Taking all such $i_0$ proves (14) infinitely often at $\lambda$-almost every $y$, hence also at $\nu$-almost every $y$.

For $t_i=2C_2 2^{-n_i}$ one has $n(t_i)=n_i+O(1)$ and $\ln\ln n(t_i)=\ln i+O(1)$. Thus (14) gives the positive lower bound in (1) for $\nu$. No independence assertion about the successive resolutions has been used.

## 5. The full visit law and Hausdorff measure

For $M_a$ take $E=\{a\}$. By AD (2), or TD (7), $M_a$ is a countable sum of measures $w(y\mapsto wy)_*\nu_{E,a}$, one for each visit of $a$ to itself including time zero, with $w$ its positive lap multiplier at that visit. For each fixed $w$,
$$
                        \lim_{t\downarrow0}
                    \frac{\psi(wt)}{w\psi(t)}=1 .
$$
The lower constant in (1) is therefore the same for all the summands. Each summand is dominated by $M_a$, so this gives the lower bound almost everywhere for the sum. Reflection and normalization give it for $F_a$.

By TG Theorem 1, $F_a\ll\mathcal H^\psi$. The same holds for $M_a$ and every first-entrance submeasure $\nu_{E,a}\le M_a$ by reflection and domination. We spell out the covering implications, with balls on the line taken closed. For any bounded set $D$ and any open set $O\supset D$, suppose that at each $y\in D$ there are arbitrarily small radii $t$ with $\mu([y-t,y+t])\ge L\psi(t)$ for some common $L>0$. Use just these balls, contained in $O$ and of radii below a prescribed cutoff. The $5r$ covering lemma selects countably many disjoint balls whose fivefold enlargements cover $D$. As $\psi(10t)\ll\psi(t)$ near zero, their total covering cost is at most $C\mu(O)/L$. Passing to zero cutoff gives
$$
                  \mathcal H^\psi(D)\le C\mu(O)/L.             \tag{15}
$$
Taking the set of infinite upper density in the compact support, and letting $L\to\infty$, gives a set of zero Hausdorff measure and hence of zero $\mu$-measure. This proves the upper bound in (1).

Take the full Borel carrier in the support where the upper density is at least $c_\mu$ and finite. These sets are Borel by testing the limsup along rational radii approaching each radius from above and using continuity of the gauge. Apply (15) with $L=c_\mu/2$ to every Borel subset of the carrier and use outer regularity. The restricted $\mathcal H^\psi$ is dominated by a constant times $\mu$ and has positive finite total mass, with positivity from $\mu\ll\mathcal H^\psi$. This proves the asserted equivalence. For any gauge $o(\psi)$ the cost of covers of this carrier tends to zero. A set of finite Hausdorff measure for a gauge with ratio to $\psi$ tending to infinity has zero $\mathcal H^\psi$-measure by the same comparison in the other direction. Countable unions give the $\sigma$-finite assertion. $\square$

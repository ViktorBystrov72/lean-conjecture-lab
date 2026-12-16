# A pointwise local law for Collatz paths and every central first-arrival time

16 December 2026 · Research manuscript · [Parallel clocks](carry-graph.md) · [The first-visit identity](residue.md) · [Balanced clocks](balanced-clock.md)

The local estimates below count the **full** fibers at fixed integer endpoints. The main issue is an upper bound on paths outside a selected regular family, on the scale of a single clock value. We transfer their small mass from forward paths back to every inverse depth. A second cut of the inverse word supplies the local factor $d^{-1/2}$. No assumption is made on convergence of all orbits or on the absence of nontrivial cycles.

Write CG for [carry-graph.md](carry-graph.md). Sections 1–9 below use the published estimates of Tao stated in CG §4, the positive majorant in §7 of the same paper, and for the histogram the project's first-visit bound. Section 10 on large odd moduli is separate and uses the estimate proved in [mixed-moduli.md](mixed-moduli.md). These are paper proofs. The new arguments have not been refereed or formalized.

## 1. Statements

Take $T(2v)=v,\ T(2v+1)=3v+2$, with $u_k(x)$ the number of odd inputs in the first $k$ shortcuts. Let
$$
 A(k,d,a)=\#\{x\ge1:T^k x=a,\ u_k(x)=d\},\quad
 \gamma=\log_2 3,\quad \lambda=2-\gamma,\quad R=2^\lambda=4/3 .
$$
Unless stated otherwise $a$ is a fixed positive integer. We claim no uniform convergence rate as the endpoint grows.

**Theorem 1.** There is a finite function $h$ on positive integers, positive at every $a$ prime to 3 and zero at multiples of 3. For $3\nmid a$, as $d\to\infty$, uniformly over the integers $|k-2d|\le C\sqrt d$ for any fixed $C>0$,
$$
 A(k,d,a)\sim\frac{h(a)}{3^d}\binom{k}{d}.
 \tag{1}
$$
Imposing $x\equiv b\bmod 2^p3^q$ divides the right side by $2^p3^q$, uniformly in $b$ and $p,q\ge0$ with $p+q\le H\log(d+2)$ for any fixed $H$.

For $3\nmid a$ there is an atomless probability law $F_a$ on $[0,a]$. If we also impose
$a-x3^d2^{-k}\in I$, the count divided by the right side of (1) adjusted for the modulus is $F_a(I)+o(1)$, uniformly over the same parameters and all intervals $I$. Write $\mu_a=h(a)F_a$ on the units, and $\mu_a=0$ when $3\mid a$. In the latter case $A(k,d,a)=0$ for $d\ge1$, since no multiple of three occurs after the first odd input.

**First arrivals.** If $x$ first reaches 1 after $t$ shortcuts with $d$ odd inputs, the ordinary time is $D=t+d$. For $t\ge2$ the exact count for $t,d$ is $A(t-2,d,4)$. The last steps are necessarily $4,2,1$, and 4 cannot occur after 1. We have $h(4)=h(1)$. In particular,
$$
 \#\{x\ge1:(t,d)=(2d,d)\}
 \sim \frac{h(4)}{4\sqrt{\pi d}}\,R^d.
 \tag{2}
$$
The proportion of odd starts tends to $1/2$. For the additional condition $R^{d-1}<x\le R^d$ the coefficient of $R^d/\sqrt{\pi d}$ is $h(4)F_4([0,1))/4>0$, with a further factor $2/3$ if $3\nmid x$ is required.

**Theorem 2.** Choose one first-arrival clock. Use $c=3,\ L=\log_2 6$ for ordinary time, or $c=2,\ L=\log_2 3$ for shortcut time. Set
$$
 N=\log_2 X,\qquad |j-cN/\lambda|\le C\sqrt N,\qquad
 u=\left\lfloor\frac{j-N}{L}\right\rfloor,\qquad r=j-N-Lu .
$$
The number $H_j(X)$ of starts $1\le x\le X$ first reaching 1 at exactly $j$ on the chosen clock satisfies
$$
 H_j(X)=\frac{h(4)X}{4\sqrt{\pi u}}\,
 e^{-(j-cu)^2/(4u)}\,2^r
 \left[F_4\big([4(1-2^{-r}),4]\big)+\frac1{2^L-1}\right]
 +o(X/\sqrt N).
 \tag{3}
$$
This holds uniformly at **every** central date $j$. The bracket is bounded away from zero, so the error is also relatively small. For $x\equiv b\bmod2^p3^q,\ p+q\le H\log(N+2)$, divide the whole formula including the error scale by $2^p3^q$, uniformly in the class. The formula counts first hits only. It gives no negative certificate for an individual orbit.

## 2. Inverse words and transport

Let $\Pr(g_i=l)=2^{-l}$, $l\ge1$, independently, and for a word $w=(g_1,\ldots,g_d)$ put
$$
 S_j=\sum_{i=1}^j g_i,\qquad B_j=\sum_{i=1}^j3^{i-1}2^{-S_i},\qquad
 W_j=3^j2^{-S_j},\qquad \Phi_w(z)=B_d+W_dz .
$$
Use $B_j$ both as a real number and modulo odd integers. Define
$$
 \rho^{[m]}_{d,s}(a)=3^m\Pr(B_d\equiv a\bmod3^m,\ S_d=s),\qquad
 \rho_{d,s}=\rho^{[d]}_{d,s},\qquad
 \rho_d=\sum_s\rho_{d,s},\qquad \pi_d(s)=\Pr(S_d=s).
$$
We have $\pi_d(s)=2^{-s}\binom{s-1}{d-1}$ for $s\ge d\ge1$, zero off the support, and $\pi_0=\delta_0$. Write $B_0=0,\ W_0=\rho_0=1$. A further event inside a density, as in $\rho_d(a;G)$, means restriction without renormalization.

If $a\equiv B_d\bmod3^d$, the values
$$
 z_0=a,\qquad z_j=(a-B_j)2^{S_j}3^{-j},\qquad
 3z_j+1=2^{g_j}z_{j-1}
 \tag{4}
$$
are integers, positive by induction from $a\ge1$, and odd for $j\ge1$. Hence $B_j<a$ throughout any such legal word. A letter corresponds to exactly $g_j$ forward shortcuts with only the initial input odd, even if $z_0$ is even. For odd $a$ these are the steps of the Syracuse map $U(x)=(3x+1)/2^{v_2(3x+1)}$. When $a=2^l a_0$ with $a_0$ odd, increasing $g_1$ by $l$ gives a word to $a_0$ from the same start. Thus an odd start and $d$ determine at most one word to a specified root, even at an even root. Conversely every odd start for $(s,d,a)$, $d\ge1$, gives a legal word of sum $s$, by grouping the shortcuts starting at each odd input.

Each legal word contributes $W_d$ to $\rho_d(a)$. With $s=S_d$ fixed, $z_d\equiv b\bmod3^q$ is equivalent to $B_d\equiv a-3^d2^{-s}b\bmod3^{d+q}$. The number of odd starts with this restriction is
$$
 \frac{2^s}{3^{d+q}}\rho^{[d+q]}_{d,s}(a-3^d2^{-s}b).
 \tag{5}
$$

Use normalized counting measure on $G_k=\mathbb Z/3^k\mathbb Z$, lifting a function from a coarser quotient by reduction. For a word of length $e$ the operator $T_w$ puts $W_e f(z)$ at $\Phi_w(z)\bmod3^{e+k}$ for $z\in G_k$ and zero elsewhere. This map on classes is injective, compatible with lifting and satisfies $\Phi_{uv}=\Phi_u\circ\Phi_v$. For functions with an additional sum index shift that index by $S_e(w)$. Use the norms
$\|f\|_{\infty,1}=\sup_a\sum_s|f_s(a)|,\ \|f\|_{1,1}=\sum_s\int|f_s|$.

We use El Jaouhari's residue counting argument. For a collection of words of length $e$ with $B_e\le M,\ W_e\le\Omega$ and at most $J$ distinct sums,
$$
 \left\|\sum_w T_w f\right\|_{\infty,1}
 \le J(M+3^k\Omega)\,\|f\|_{1,1}.
 \tag{6}
$$
Indeed at fixed $s=S_e$ the integers $2^sB_e$ are distinct. Subtracting the last term $3^{e-1}$, the binary valuation of the remainder recovers $s-S_{e-1}$ when $e>1$. Divide out that power of two and continue. At a fixed integer representative of the output $a$ the preimages $(a-B_e)/W_e$ are distinct integers in an interval of length $M/W_e$. At most $1+M/(3^kW_e)$ have any given input class. Multiply by $W_e$ and sum over classes and totals. Shifting the sum index preserves its $\ell^1$ norm. This also proves the scalar version, and a common nonnegative scalar majorant for the input suffices to estimate a single output index.


## 3. Joint mixing with an exact division sum

For $1\le m\le d,\ 0\le q\le H\log(d+2)$ and fixed $H,A>0$,
$$
 \|\rho^{[d+q]}_{d,\cdot}-\rho^{[m]}_{d,\cdot}\|_{1,1}
 \ll_{A,H}m^{-A}.
 \tag{7}
$$
On the coarser quotient the exact total is still $S_d$. Joint mixing at $q=0$ appears in several manuscripts. We include a proof with the extra digits as used in the companion [local clock argument](local-clocks.md).

### 3.1. A primitive character on a fixed slice

Let $\chi$ be a primitive additive character modulo $3^n$ and $0\le j\le H\log(n+2)$, $j<n$. Then
$$
 \sup_s\left|\mathbb E\,\chi(B_{n-j}){\bf1}_{S_{n-j}=s}\right|
 \ll_{H,A} n^{-A}.
 \tag{8}
$$
Use Proposition 7.3, “Renewal process encounters many white points”, in T. Tao, [*Almost all orbits of the Collatz map attain almost bounded values*](https://doi.org/10.1017/fmp.2022.8), Forum of Mathematics, Pi **10** (2022), e12. In his notation the full word of length $n$ is paired with $b_i=g_{2i-1}+g_{2i}$. One counts white points $(i,b_1+\cdots+b_i)$ with $b_i=3$. For the resulting count $N_W$ and a sufficiently small fixed $\varepsilon>0$, the proposition gives $\mathbb E\exp(-\varepsilon^3N_W)\ll_B n^{-B}$ for the required arbitrarily large order $B$.

Condition on every complete pair sum in the word of length $n-j$, and on the final singleton when present. This fixes the indicator in (8). The pair contribution is
$$
 3^{2i-2}2^{-(b_1+\cdots+b_i)}(2^{g_{2i}}+3).
$$
The splits are conditionally independent. Their character averages have modulus at most one, and at most $\exp(-\varepsilon^3)$ at each counted white point by the cancellation estimate in Tao §7.1. Complete the word with $j$ independent letters. At most $j+1$ pairs are added to the count and all earlier complete pairs have unchanged colors since the modulus is unchanged. Thus the bound for (8) is
$\exp(\varepsilon^3(j+1))\mathbb E\exp(-\varepsilon^3N_W)$.
Choose $B>A+H+2$ first and then take Tao's $\varepsilon$ small enough, with $\varepsilon<1$. This absorbs the factor $O_H(n^H)$. The nonnegative majorant in the published proof is essential here. A bound for the unconditional complex average alone would not justify keeping a sum indicator.

### 3.2. Passing from one digit to all digits

Compare levels $l-1,l$ for $d\le l\le d+H\log(d+2)$, with word length $d$. Set $e=\lfloor9d/10\rfloor$ and retain
$$
 17d/10\le S_e\le 2d,\qquad B_e\le d^B,\qquad S_d-S_e\le4d .
$$
The omitted probability is smaller than any prescribed inverse power by taking $B$ large. Use Chernoff bounds for the sums and $\mathbb E B_e=e/3$, since $\mathbb E(3\cdot2^{-g_i})=1$. Removing probability $p$ costs at most $2p$ in the difference in (7).

At fixed $u=S_e$ the retained prefix density $f_u$ on $G_l$ has
$$
 \|f_u\|_\infty\le d^B+3^l2^{-u}.
$$
The distinct numerators $2^uB_e$ lie in an interval of length $2^u d^B$, and the density weight per word is $3^l2^{-u}$. The second term is exponentially small for large $d$, so $\|f_u\|_2$ is at most polynomial.

For each fixed $v=S_d-S_e$ convolve $f_u$ with the law of $3^e2^{-u}B'_{d-e}$ restricted to $S'_{d-e}=v$, without normalizing. On primitive characters of level $l$ this last Fourier factor satisfies (8) with $n=l-e,\ j=l-d$. Increase the constant multiplying the logarithm since $l-e\asymp d$. Subtracting the projection to level $l-1$ leaves just primitive frequencies. Plancherel bounds the $L^2$ norm, and hence the $L^1$ norm, by $\|f_u\|_2$ times the supremum of that factor. Sum over the $O(d^2)$ pairs $u,v$, retaining their indices $u+v$, and then over the extra digits.

For $l<d$ the adjacent difference at length $d$ comes from the adjacent difference at length $l$ by convolving in the sum index with $\pi_{d-l}$, since $B_d\equiv B_l\bmod3^l$. This cannot increase the norm. Summation over $l>m$ with a spare power proves (7).

## 4. Continuous parts of the density from regular prefixes

Let $K\ge1,\ \theta>0$ and put
$$
 G_j(K,\theta)=\{|S_i-2i|\le K+\theta i^{3/4}\text{ for all }1\le i\le j\}.
$$
Use $\theta=1$ in this section and set $f_{d,s}(a)=\rho_{d,s}(a;G_d(K,1))$. For a sufficiently large absolute $C_0$ we claim
$$
 \|f_{d+1,\cdot}-f_{d,\cdot}*\pi_1\|_{\infty,1}
 \ll_A 2^K(d+1)^{-A}\qquad(d\ge C_0(1+K)).
 \tag{9}
$$
The convolution is in the sum index. For the **scalar** comparison obtained by summing the densities over $s$ first, only Tao's Proposition 1.14, CG (9), is needed.

Take $m=\lfloor31d/32\rfloor,\ e=\lfloor15d/16\rfloor$. At a good prefix of length $b=m$ or $e$ we have
$$
 B_b\le C2^K,\qquad W_b\le2^{-\lambda b+K+b^{3/4}},\qquad
 S_b=O(d),\qquad 3^{d+1-b}W_b\le1.
 \tag{10}
$$
Sum $2^{-\lambda i+K+i^{3/4}}/3$ for the first bound. For the last use $2(15/16)>\gamma$, taking $C_0$ large enough to absorb $K$, the rounding errors and $b^{3/4}$.

In both terms of (9) restrict only the first $m$ letters. The error from this change is $O_A(2^K d^{-A})$. A violation at $m<i\le d+1$ with a good prefix of length $e$ requires
$$
 |S_i-S_e-2(i-e)|>i^{3/4}-e^{3/4}\ge c d^{3/4}.
$$
The union of these events depends only on the tail and has probability $O(d e^{-c'\sqrt d})$ by Chernoff bounds. Its tail density has $\|\cdot\|_{1,1}$ norm equal to that probability. Apply (6), (10) to the good prefixes of length $e$.

With restrictions through $m$ only, the difference in (9) is obtained by transporting the last one-digit difference for the tail of length $d+1-m$, retaining its full total. On the coarser quotient the final letter disappears modulo the group order and leaves the convolution with $\pi_1$. Apply (6), (7) and (10) to get (9).

It follows that
$$
 \sum_s f_{d,s}(a)\longrightarrow h_K(a)
 \quad\text{uniformly on }\mathbb Z_3,\qquad
 \sup_{d,a}\sum_s f_{d,s}(a)\le C(1+K)^2 2^K.
 \tag{11}
$$
For $d\le C_0(1+K)+1$ use (6) with tail level zero, $J=O(1+K)$ and $W_d\le3B_d$ for $d>0$. For larger $d$ sum (9) with exponent 2. Each scalar density is locally constant, so $h_K$ is continuous.

For each fixed $K$ we also have
$$
 \sup_{a,s}\sqrt d\,|f_{d,s}(a)-h_K(a)\pi_d(s)|\longrightarrow0,\qquad
 \|f_{d,\cdot}-h_K\pi_d\|_{\infty,1}\longrightarrow0 .
 \tag{12}
$$
Indeed, put $l=\lfloor d^{1/4}\rfloor$ and telescope (9) with probability convolutions to replace $f_d$ by $f_l*\pi_{d-l}$ with error $O_{A,K}(d^{-A})$ for every $A$. We use
$$
 \|\pi_b\|_\infty\ll b^{-1/2},\quad
 \|\pi_b(\cdot+1)-\pi_b\|_\infty\ll b^{-1},\quad
 \|\pi_b(\cdot+1)-\pi_b\|_1\ll b^{-1/2}\quad(b\ge1).
$$
The first two follow by Fourier inversion from $|e^{it}/(2-e^{it})|\le e^{-ct^2}$ on $[-\pi,\pi]$. The third follows from unimodality of the negative binomial distribution by the ratio of consecutive terms. The indices in $f_l$ are $O_K(l)$, and $\pi_l$ has mean $2l$. Replacing each shift of $\pi_{d-l}$ by its average over shifts with law $\pi_l$, namely $\pi_d$, therefore costs $O_K(l/d)$ and $O_K(l/\sqrt d)$ in the two unscaled norms. Apply (11).

### A uniform positive weight of extensions

For sufficiently large fixed $K$, $h_K$ has positive integral by Chernoff bounds summed over the prefix lengths. By continuity and uniform convergence the good scalar density is bounded below on a cylinder $y\bmod3^p$ for every sufficiently large length. For any ternary unit $a$ one letter $g$ from a fixed finite range $[V,V+2\cdot3^p)$ moves $a$ into this cylinder. The requirement is $2^g a\equiv 1+3y\bmod3^{p+1}$, and the order of 2 is $2\cdot3^p$ by $v_3(4^{3^r}-1)=r+1$.

Prepending this letter to the good words gives absolute $c_*,K_*,r_*>0$ such that
$$
 \inf_{3\nmid a}\rho_r(a;G_r(K_*,1),\,B_r\le1/2)\ge c_*
 \qquad(r\ge r_*).
 \tag{13}
$$
For the real bound take $V$ sufficiently large first, since $B_{1+r}=2^{-g}(1+3B'_r)$ and (10) bounds the good tails by $C2^K$. The cost $3\cdot2^{-g}$ is bounded below on the chosen range and the extra prefix imbalance is bounded. This argument uses only the scalar part of (9). The role of (13) below is to transfer smallness of arbitrary exceptional families to individual integer endpoints.


## 5. From logarithmic density to a fixed integer root

This section uses only (13) and the two published propositions in CG §4. For an odd integer $a\ge1$ consider odd starts reaching $a$. Each such start has a first hit along its $U$-orbit. Write $D_a$ for the length of the corresponding inverse word. Let $E_K(a)$ be the starts for which the word violates
$$
 |S_j-2j|\le K+\tfrac12 j^{3/4}\qquad(1\le j\le D_a).
 \tag{14}
$$
The test concerns the **last** $j$ forward Syracuse steps.

### 5.1. Simultaneous control of all forward suffixes

We have
$$
 \lim_{K\to\infty}\limsup_{Y\to\infty}
 \frac1{\log Y}\sum_{\substack{x\le Y\\x\in E_K(a)}}\frac1x=0.
 \tag{15}
$$
To see this, take $\alpha=1.001,\ l_i=\alpha^i l_0,\ X_i=2^{l_i}$ as in CG §5 with $X_0>a$, and use an odd harmonic source in $[X_{J+1},X_{J+2}]$. Let $b_i$ be the first shortcut index at which an odd value at most $X_i$ appears. Except with probability $O(l_0^{-c})$ all $b_i,\ 0\le i\le J$, exist and the following bounds hold. In the initial piece up to $b_J$ and on every $[b_i,b_{i-1}]$, any subinterval of length $v$ with $w$ odd inputs has
$$
 |2w-v|\le l_i^{2/3},
 \tag{16}
$$
using $i=J$ on the initial piece.

Indeed use $U_i=l_i^{2/3}$ in CG (11) and drop the other two tests on subintervals. The local failure probability is $O(2^{-c l_i}+l_i^{-1/3})$. Add the transfer cost $O(l_i^{-c})$ in CG (10) and sum over the geometric scales. A fixed large $l_0$ controls the whole error uniformly in $J$.

On a first hit of $a$, the tail from $b_0$ to that hit has length bounded by a finite $C(a,X_0)$. Take the maximum over just the odd $v\le X_0$ that ever reach $a$. For a suffix beginning before $b_0$, locate its initial odd value in $[b_i,b_{i-1})$ or in the initial piece. That value exceeds $X_{i-1}$, so the suffix needs at least $l_{i-1}-\log_2 a$ shortcuts, since a shortcut can reduce a value by at most a factor of two. A suffix of $j$ Syracuse steps has exactly $S_j$ shortcuts. Sum (16) over the remaining scales to obtain
$$
 |S_j-2j|\le C'(a,X_0)+C''S_j^{2/3}.
$$
For a suffix beginning at or after $b_0$ the first term suffices. Absorb the $S_j^{2/3}$ term into half of $S_j$ plus a constant to obtain $S_j\le4j+O_{a,X_0}(1)$. The original bound now gives (14) for a sufficiently large $K=K(a,X_0)$. Pass from windows to upper logarithmic density as at the end of CG §5 and let $l_0$ grow. This proves (15). Any fixed positive coefficient of $j^{3/4}$ works.

### 5.2. Extending a bad family at many depths

For every fixed positive integer $a$,
$$
 \lim_{K\to\infty}\sup_{d\ge0}\rho_d(a;G_d(K,1)^c)=0,
 \qquad \sup_{d\ge0}\rho_d(a)<\infty .
 \tag{17}
$$
First suppose $a$ is odd. Call a legal word a first hit if $z_j\ne a$ for $1\le j\le d$. Call it extendible if $3\nmid z_d$. If $a$ has least period $p$ under $U$, take initially $d\ge p$. For a nonperiodic root take $d\ge1$. Every extension of such a first-hit word remains a first hit. Indeed $z_j=a$ at $j>d$ would imply $U^j(a)=a$. In the periodic case this would already force $z_p=a$ in the original word.

Let $\mathcal W$ be any finite family of extendible first-hit words of length $d$ violating (14). At the endpoint $z_d$ of each word append all extensions from (13) at **each** depth $r\in[B,2B]$. We can take $B$ arbitrarily large with $\mathcal W$ fixed. The resulting odd starts are distinct, because their first depths $d+r$ differ or their words differ at a common depth. All belong to $E_K(a)$. For sufficiently large $B$ they are at most $2^{7B}$, since the appended total is at most $2r+K_*+r^{3/4}\le3r$ and the original endpoints are bounded for this finite family. For a complete word $w'$ starting in forward time at $z$, (4) gives $1/z\ge W(w')/a$. Thus
$$
 \sum_{\substack{z\le2^{7B}\\z\in E_K(a)}}\frac1z
 \ge \frac{c_*B}a\sum_{w\in\mathcal W}W(w).
 \tag{18}
$$
Divide by $B$ and take the upper limit as $B\to\infty$. The bound on the original family from (15) is independent of $d$ and of the finite part chosen. Taking the supremum over finite parts proves uniform smallness as $K\to\infty$. The same argument without a bad event, using all odd starts on the left, uniformly bounds the total mass of extendible first-hit words. Each of the finitely many omitted depths has finite mass at most $3^d$, and the bad tails there tend to zero.

To remove extendibility, the length-$(d-1)$ prefix of every legal word of length $d\ge1$ is extendible. Summing the final letter costs at most $\sum_{g\ge1}3\cdot2^{-g}=3$. If the prefix obeys (14) with $K/2$ but the whole word fails $G_d(K,1)$, then
$$
 |g_d-2|>K/2+\tfrac12d^{3/4}.
$$
The geometric tail times the uniform prefix bound is negligible uniformly in $d$. This proves (17) on first-hit words.

For a nonperiodic root there are no other words. At a periodic root every inverse word splits uniquely into $r\ge0$ full turns of the cycle followed by a first-hit word, possibly empty. A turn with sum $s_c$ has weight $w_c=3^p2^{-s_c}<1$ by (4) and its positive additive term. The mass with $r>r_0$ is bounded uniformly in $d$ by a geometric tail times the first-hit bound. Up to $r_0$ turns add just a fixed constant to the prefix deviations. Finally for $a=2^l a_0$, $a_0$ odd, increasing $g_1$ by $l$ multiplies the weight by $2^{-l}$ and changes each deviation by at most $l$. This proves (17) also for even $a$. The same proof with smaller fixed positive coefficients in (14) gives (17) for any fixed $\theta>0$ in $G_d(K,\theta)$.

By (11), (13) and (17),
$$
 h(a)=\lim_{d\to\infty}\rho_d(a)=\lim_{K\to\infty}h_K(a).
 \tag{19}
$$
The limit is finite at each positive integer, positive at units and zero on multiples of 3. By (12) and (17) we also have $\sum_s|\rho_{d,s}(a)-h(a)\pi_d(s)|\to0$. A single central value of $s$ has scale $d^{-1/2}$, so we still need an error small at that scale.

## 6. A local upper estimate at a fixed integer root

We prove, uniformly for $|s-2d|\le C\sqrt d$,
$$
 \rho_{d,s}(a)=h(a)\pi_d(s)+o_a(d^{-1/2}).
 \tag{20}
$$
For $q\le H\log(d+2)$ and any $b\bmod3^q$, we may replace the left side by $\rho^{[d+q]}_{d,s}(a-3^d2^{-s}b)$. The cost of this replacement alone is $O_{A,H,a,C}(d^{-A})$ for every $A$.

### 6.1. Cut before a short tail

Take $m=\lfloor31d/32\rfloor,\ r=d-m$. First discard prefixes with $S_m<\gamma(d+q)$. They have $s-S_m\ge(\lambda-o(1))d$. The corresponding odd starts $z_d$ are distinct and at most $Y=a\,2^{s-\gamma d}$ by (4). They spend $s-S_m$ forward shortcuts with $r$ odd inputs before reaching $z_m$. Hence they have at most $r$ odd inputs in their first $p=\lfloor d/4\rfloor$ steps. By the parity bijection in CG §4 and a binomial tail, the number of these starts is at most
$$
 (Y+2^p)e^{-cd}.
$$
Indeed $r/p\to1/8$ and $Y\ge2^{(\lambda-o(1))d}$ with $\lambda>1/4$. Multiply by the normalized weight $3^{d+q}2^{-s}=3^q a/Y$ for an exponentially small error, valid also under any further restrictions.

The remaining legal prefixes satisfy
$$
 B_m<a,\qquad W_m\le3^{-r-q},\qquad S_m\le s=O(d).
 \tag{21}
$$
The first bound is a physical constraint from the positive integer $z_m$. It needs no prefix regularity. Thus (6) applies to **any** family of these prefixes at cost $O_a(d)$, even at tail level $r+q$. Use (7) to replace that level by $r$ for the tail of length $r$, retaining its exact sum. After transport by (6) the cost is smaller than any power of $d^{-1}$. The coarser value is independent of the extra digits of the endpoint. This proves the replacement assertion also with any event on the first $m$ letters.

### 6.2. Recovering the local factor from the last part of the tail

For any family $\mathcal P$ of prefixes of length $m$, set $l=\lfloor r/2\rfloor$. With $q=0$ we have
$$
 \rho_{d,s}(a;\mathcal P)
 \le \frac{C_1}{\sqrt d}\,\rho_{m+l}(a;\mathcal P)+O_{A,a,C}(d^{-A}).
 \tag{22}
$$
Remove small $S_m$ as above. Apply (7) to the tail of length $r$, keeping just $l$ ternary digits and the full sum. The error after (6) and (21) has the stated order. At level $l$ the last $r-l$ letters give an independent increment of law $\pi_{r-l}$, whose maximum is at most $C_1/\sqrt d$. Replace this one probability by that maximum. What remains is the mass at depth $m+l$ restricted by $\mathcal P$ and (21). Dropping the latter restrictions increases it. All constants are independent of $\mathcal P$.

Apply (22) to the bad prefixes $G_m(K/2,1/2)^c$. Their mass at depth $m+l$ tends to zero uniformly in $d$ as $K\to\infty$ by (17) with coefficient $1/2$. If instead the prefix is in $G_m(K/2,1/2)$ but the whole word fails $G_d(K,1)$, some $j\le r$ must satisfy
$$
 |(S_{m+j}-S_m)-2j|>\tfrac12m^{3/4}.
$$
Indeed the difference of thresholds is at least $K/2+(m+j)^{3/4}-m^{3/4}/2$. The union of these tail events has probability $O(d e^{-c\sqrt d})$ by Chernoff. After (6), (21) this is negligible even without specifying the tail sum. We obtain
$$
 \lim_{K\to\infty}\limsup_{d\to\infty}
 \sup_{|s-2d|\le C\sqrt d}\sqrt d\,\rho_{d,s}(a;G_d(K,1)^c)=0.
 \tag{23}
$$
Together (12), (19) and (23) give (20). On this range Stirling's formula gives uniformly
$$
 \pi_d(s)=\frac{1+o(1)}{\sqrt{4\pi d}}\exp\big(-(s-2d)^2/(4d)\big)
 \asymp_C d^{-1/2}.
 \tag{24}
$$
Thus the error in (20) is relatively small at every unit root.

The gap $s-\gamma d\gg d$ in §6.1 is material. This proof gives no universal delay bound for paths whose bit length is very small compared with the time to their first hit.


## 7. The atomless terminal correction

Fix $3\nmid a$. Give every legal word of length $d$ weight $W_d$, of total mass $\rho_d(a)$. A fixed legal prefix $w$ of length $j$ ending at $z_j$ has cylinder mass
$$
 W_j\rho_{d-j}(z_j)\longrightarrow W_jh(z_j).
 \tag{25}
$$
The limiting masses at every $j$ sum to $h(a)$, since (17) keeps the possible prefixes in a finite set with arbitrarily small loss for fixed $j$. The same argument for nested cylinders proves consistency. Dividing by $h(a)$ gives a probability on infinite words. There $B_j$ increases to a limit $B_\infty\le a$. Write $F_a$ for its law. By (17) applied on finite prefix levels and continuity of probability on monotone sequences, almost every word meets all the tests $G_j(K,1)$ for some finite $K$.

### 7.1. No atoms

Fix $K$ and $b\in[0,a]$. On words with $B_\infty=b$ satisfying the prefix tests at all lengths, every further prefix of length $i$ after the first $j$ letters satisfies
$$
 |(S_{j+i}-S_j)-2i|\le2K+2j^{3/4}+i^{3/4}
$$
by subadditivity of $t^{3/4}$. Set $K'=2K+2j^{3/4}$. Summing the tail series gives
$$
 0\le (b-B_j)/W_j\le C2^{K'},\qquad
 (a-b)/W_j\le z_j\le(a-b)/W_j+C2^{K'} .
 \tag{26}
$$
At each $S_j$ there are at most $1+C2^{K'}$ integers $z_j$, with just $O_K(j+1)$ possible $S_j$. Each pair $S_j,z_j$ gives at most one word. Thus the number of possible prefixes is at most $2^{O_K(j^{3/4}+\log(j+2))}$.

For each fixed integer $K$, consider the finite measures on words of length $D$ with weights $W_D{\bf1}_{G_D(K,1)}$. The alphabet at every position is finite after these restrictions and their masses are bounded. A diagonal subsequence on cylinders, common to all integer $K$, gives limit measures $\nu_K$ on infinite words. Finite branching gives consistency without loss of mass. The $\nu_K$ increase in $K$, lie below the unnormalized measure (25) and have masses $h_K(a)$. By (19) their increasing limit is exactly (25).

Under $\nu_K$ a possible prefix of length $j$ has mass at most
$$
 W_j\,C(1+K')^2 2^{K'}.
 \tag{27}
$$
Indeed for each $D\ge j$ apply (11) with parameter $K'$ to the remaining $D-j$ letters, keeping $j$ fixed when taking the subsequential limit. Since $W_j\le2^{-\lambda j+K+j^{3/4}}$, the product of the bound in (27) and the number of prefixes in (26) tends to zero. Therefore $\nu_K(B_\infty=b)=0$, and the increasing limit proves the same for $F_a$. This use of restricted measures avoids any uniform bound on $h(z_j)$ at growing integer arguments.

### 7.2. The same law at an exact pair of clocks

For $|s-2d|\le C\sqrt d$ and a prescribed $z_d\bmod3^q,\ q\le H\log(d+2)$, divide the word mass by $3^{-q}h(a)\pi_d(s)$. With a fixed prefix of length $j$ the further endpoint condition is the same, and the remaining sum is $s-S_j=2(d-j)+O_{w,C}(\sqrt d)$. By (20) with extra digits and (24) the normalized mass of the prefix tends uniformly to $W_j h(z_j)/h(a)$. For fixed $j$ this is convergence in total variation on prefixes because the limit masses sum to 1. Keep finitely many cylinders carrying at least $1-\varepsilon$ of the limit.

For fixed $K$ the difference $B_d-B_j$ on $G_d(K,1)$ is bounded by $C2^K\sum_{i>j}2^{-\lambda i+i^{3/4}}$, tending to zero. Estimate (23) still holds with the endpoint restriction and the compensating normalization $3^q$. For the prefix event use §6.1 with its arbitrary family. For the remaining tail event even multiplying the negligible error by $3^q$ suffices. Thus choose $K$ large first, then $j$ large for that $K$. We obtain weak convergence to $F_a$ uniformly over the prescribed clocks and digits. As $F_a$ has no atoms, a finite grid with small limiting mass per cell gives uniformity over all intervals.

## 8. Integer starts and binary digits

First take $x\equiv b\bmod3^q$ and allow even starts. For $d\ge1$ write uniquely $x=2^l z$ with $z$ odd and $0\le l\le k-d$. Then $T^{k-l}z=a,\ z\equiv2^{-l}b\bmod3^q$ and the correction $a-x3^d2^{-k}$ is unchanged. By (5) the count multiplied by $3^{d+q}2^{-k}$ is a sum of the corresponding densities with weights $2^{-l}$. Terms $l>D\log(d+2)$ contribute $o(d^{-1/2})$ for $D$ sufficiently large in terms of $H$. Each lifted density is at most $3^q\rho_d(a)=O_a(3^q)$ by (17).

For all remaining $l$ apply (20) and §7.2. The normalization is
$$
 \sum_{l=0}^{k-d}2^{-l}\pi_d(k-l)
 =2^{-k}\sum_{s=d}^{k}\binom{s-1}{d-1}
 =2^{-k}\binom{k}{d}\asymp_C d^{-1/2}.
 \tag{28}
$$
This proves (1) and the interval assertion at $p=0$.

For the full restriction $x\equiv b\bmod2^p3^q$ write $x=2^pz+b_0,\ 0\le b_0<2^p,\ z\equiv b_1\bmod3^q$. Write $v=T^pb_0,\ e=u_p(b_0)$, with $T(0)=0$. Then
$$
 T^px=3^e z+v,\qquad 0\le v<3^e.
 \tag{29}
$$
The identity follows from the affine recursion on a parity word. For the bound, induct on $p$. An even $b_0$ reduces immediately to a number below $2^{p-1}$. For an odd $b_0$ we have $Tb_0<3\cdot2^{p-1}$. Write it as a multiple of $2^{p-1}$ with quotient 0, 1 or 2 plus a remainder, and use the induction hypothesis on the remainder. This gives $v<3\cdot3^{e-1}$. The basis $p=0$ is immediate.

The intermediate starts are therefore exactly one class $3^e b_1+v\bmod3^{e+q}$ with clocks $k-p,d-e$ to the same endpoint. Nonnegative $z$ in the reverse direction follows from $v<3^e$. A zero start cannot hit a positive endpoint. The original correction differs from the remaining correction by
$$
 3^{d-e}2^{p-k}\big(v-3^e 2^{-p}b_0\big)
 =O(2^{-\lambda d+O_C(\sqrt d+p)}).
$$
The atomless law allows this shift. Also
$$
 \frac{\binom{k-p}{d-e}}{\binom{k}{d}}
 =\frac{(d)_{\underline e}(k-d)_{\underline{p-e}}}{(k)_{\underline p}}
 =2^{-p}(1+o(1))
$$
uniformly at $p=O(\log d)$. Indeed $d/k=1/2+O_C(d^{-1/2})$ and the accumulated relative error of the factors is $O_C(p/\sqrt d+p^2/d)$. The underlined subscript denotes a falling factorial. The powers of three in the denominator add up to $d-e+e+q=d+q$. This proves Theorem 1.

At $a=4$, increasing $g_1$ by two identifies words to 4 with words to 1 having $g_1>2$. At 1 the first letter must be even, and $g_1=2$ is the loop at 1. Thus $\rho_d(4)=4(\rho_d(1)-\tfrac34\rho_{d-1}(1))$ for $d\ge1$, giving $h(4)=h(1)$. Equation (2) follows from (1) and $\binom{2d-2}{d}/\binom{2d}{d}\to1/4$. For odd starts first hitting 1 at $t,d$, $|t-2d|\le C\sqrt d$, the equivalent count is
$$
 \frac{h(1)}{4\cdot3^d}\binom{t-1}{d-1}.
$$
This follows either from half of $A(t-2,d,4)$ asymptotically, or by removing the inverse loop of weight $3/4$ from $\rho_{d,t}(1)$.

For $k=2d-2$ we have $x=R^d(1-B_d/4)$. Thus $R^{d-1}<x\le R^d$ means $0\le B_d<1$. At every sufficiently large depth (13) gives positive mass bounded away from zero on $B_d\le1/2$. The unnormalized laws of $B_d$ under weights $W_d$ converge weakly to $h(4)F_4$ by (25), (17) and the same truncation as in §7.2. Hence $F_4([0,1))>0$. The factor $2/3$ follows by counting the two unit classes.

## 9. The histogram at every central date

For either first-arrival clock at specified odd count $d$,
$$
 k=j-(c-2)d-2,\qquad x=2^{j-Ld}(1-B_d/4).
 \tag{30}
$$
Here $B_d=4-x3^d2^{-k}$, also when the start has initial halvings. By the [first-arrival identity](residue.md) $D=\lceil\log_2(x6^d)\rceil$, every path to 4 has $1/2<1-B_d/4\le1$. We use only this bound. It puts $F_4$ on $[0,2]$. The case $d=0$ for large central dates is impossible, since powers of two up to $X$ require at most $N$ steps.

By (30), $d<u$ cannot occur for $x\le X$ since $L>1$. At $d=u$ the exact condition is $B_d\ge4(1-2^{-r})$. At $d>u$ every start qualifies. For $d=u+l,\ 0\le l\le D_0\log(N+2)$ one has $u=N/\lambda+O_C(\sqrt N)$ and $k-2d=j-cd-2=O_C(\sqrt N)$. For any fixed $D_0$ Stirling's formula gives uniformly
$$
 3^{-d}\binom{k}{d}
 =(1+o(1))\,\frac{X\,2^{r-Ll}}{4\sqrt{\pi u}}\,
 \exp\left(-\frac{(j-cu)^2}{4u}\right).
 \tag{31}
$$
The shift $l$ must be retained in the power of two. Replacing $d$ by $u$ in the square root and $j-cd-2$ by $j-cu$ in the Gaussian changes the normalized expression by $o(1)$.

Apply Theorem 1 at each such $d$, keeping the exact interval condition at $l=0$. The errors sum with weights $2^{-Ll}$. For $l>D_0\log(N+2)$ all starts are at most $X2^{r-Ll}$, giving the same upper bound on their number even with no modular restriction. Choose $D_0$ sufficiently large in terms of $H$ to make this tail $o(X/(2^p3^q\sqrt N))$. Summing $\sum_{l\ge1}2^{-Ll}=1/(2^L-1)$ proves (3) with its congruence version. Atomlessness is used here because the real threshold in the first slice varies with $X$.

In particular any central band of fixed positive width times $\sqrt N$ contains $\gg\sqrt N$ disjoint dates each contributing $\gg X/\sqrt N$ starts. Thus the basin of 1 has positive lower natural density. CG §8 gives an independent proof using only scalar mixing.


## 10. Large odd moduli and the law of the remaining path

This extension uses the mixed-character estimate in [mixed-moduli.md](mixed-moduli.md), §§1–2, a separate research argument. Sections 1–9 do not require it.

For an arbitrary interval $I$ define
$$
 \mathcal X(k,d,a;I)=\{x\in\mathbb N\cap I:T^k x=a,\ u_k(x)=d\},
$$
where only positive starts are counted. Fix $\delta,A>0$. There is $\kappa>0$ such that, for $d\ge1,\ k\ge(\gamma+\delta)d$ and odd $1\le M\le\exp(\kappa d)$,
$$
 \left|M\#\{x\in\mathcal X(k,d,a;I):x\equiv b\bmod M\}
             -|\mathcal X(k,d,a;I)|\right|
 \ll_{\delta,A} a\,2^{k-\gamma d}d^{-A}.
 \tag{32}
$$
The bound is uniform in $a\ge1,\ I,b$ on the scale of the whole range of possible starts. At a fixed unit root and central clocks, (1) and Stirling's formula give $A(k,d,a)\asymp_{a,C}2^{k-\gamma d}/\sqrt d$. Hence for each $B>0$ the left side of (32) is $O_{a,B,C}(d^{-B}A(k,d,a))$ on choosing $\kappa$ sufficiently small. One can replace $A(k,d,a)$ here by $|\mathcal X(k,d,a;I)|$ if the interval retains a fixed positive fraction of the full count. Such a relative bound fails for arbitrary intervals. Taking $I$ to contain just one start, $M=3$ and its own residue gives discrepancy 2. Equation (32) gives no convergence rate for (1) itself.

### 10.1. Input on mixed moduli

For a word of length $r$ write
$$
 f^{(M)}_{r,t}(z)=M3^r\Pr(B_r\equiv z\bmod M3^r,\ S_r=t).
$$
The mixed-character estimate, formula (4) in the companion argument, treats a character of order $3^l V$, $(V,6)=1$, with either $V>1$ or $l\ge n$. For every $D>0$, for sufficiently small $c_D>0$,
$$
 \left|\mathbb E\,\chi(B_n)\varphi(S_n)\right|\ll_D n^{-D}
 \quad\text{if }|\varphi|\le1,\quad (l-n)_++\log V\le c_D n .
 \tag{33}
$$
In particular for every $D>0$ and sufficiently small $\kappa_D>0$, formula (12) there gives
$$
 \|f^{(M)}_{r,\cdot}-\rho_{r,\cdot}\|_{1,1}\ll_D r^{-D},
 \qquad M\le\exp(\kappa_D r),\quad M\text{ odd}.
 \tag{34}
$$
For clarity, repeat §3.2 at $e=\lfloor9r/10\rfloor$ with modulus $M3^r$, comparing to the projection onto $3^r$. The prefix density at fixed total $u$ is bounded by $r^B+M3^r2^{-u}$, polynomial for small $\kappa_D$. A character outside the projection has order $3^l V$ with $V>1$ or $l>r$. Multiplication of the argument by $3^e2^{-u}$ leaves order $3^{(l-e)_+}V$, and
$$
 ((l-e)_+-(r-e))_++\log V=(l-r)_++\log V\le C'\log M .
$$
Use (33) with $n=r-e$, fixing the tail sum and choosing the order sufficiently high to absorb the polynomial losses. Plancherel costs no factor $M$, since after taking out the supremum of the Fourier multipliers the remaining sum is the normalized squared $L^2$ norm of the prefix density. The range constant for $M$ may shrink as the desired power increases.

### 10.2. A uniform comparison of the full law after a fixed cut

Here is a stronger finite assertion from which (32) follows. For an integer $p\ge1$ let
$$
 \mathcal L_p(x)=(\min(v_2(x),p),u_p(x),T^p x).
$$
For any interval $I$ of positive reals of finite length $H$, every function $|F|\le1$ on such triples and every $A>0$,
$$
 \left|M\sum_{\substack{x\in I\cap\mathbb N\\x\equiv b\bmod M}}
              F(\mathcal L_p(x))
       -\sum_{x\in I\cap\mathbb N}F(\mathcal L_p(x))\right|
 \ll_A H p^{-A}+M2^p ,
 \tag{34a}
$$
uniformly for odd $M\le\exp(c_A p)$ with some $c_A>0$. No upper bound on the position of $I$ is needed. Taking $p=\lfloor(\log_2 H)/8\rfloor$ yields total variation $O_A((\log H)^{-A})$ between the conditional and unconditional laws on the interval for odd $M\le H^{\kappa_A}$, with a sufficiently small positive exponent.

**Proof.** Starts with $d=u_p(x)<p/4$ have total cost $O(H e^{-cp}+M2^p)$ by the parity bijection, a binomial tail and the Chinese remainder theorem. For each remaining $d$, let $l=v_2(x)\le p-d,\ s=p-l$, and $y=T^p x$. First count starts with these $d,l$ by the condition $y\in J_d=3^d2^{-p}I$ in place of $x\in I$. By (4) the actual $y=3^d2^{-p}x+B_d$ has $0\le B_d\le(3/2)^d-1$. Any change of membership therefore occurs within $2^p$ of an endpoint in the original $x$-coordinate. Each positive start has just one $d,l,y$, so the total boundary cost in both sums is $O(2^p+M)$.

At fixed $d,l$ and integer $y\in J_d$, the difference of the two multiplicities, with the first one multiplied by $M$, is
$$
 \frac{2^{p-l}}{3^d}
 \left[f^{(M)}_{d,p-l}\big(y-3^d2^{-p}b\big)-\rho_{d,p-l}(y)\right].
$$
Indeed $x=2^lz_d$, and the shift is independent of $l$. This is (5) over the full odd modulus. It also works when $3\mid M$, since division by $3^d$ divides the whole modulus $M3^d$. The projection modulo $3^d$ ignores the shift. Every legal word counted at positive $y$ gives a positive start by (4).

Sum the absolute value over $y\in J_d$, covering the interval by periods of length $M3^d$ with at most one period of excess. By (34) at order $D=A+2$ this costs
$$
 \ll_D 2^{-l}(H+M2^p)d^{-D}.
$$
Choose $c_A$ small enough for (34) at all $d\ge p/4$. Sum over $l$ with the geometric weights and over $d\le p$. The claim follows. $\square$

For (32) put $Y=a2^{k-\gamma d}$. All the relevant starts are in $(0,Y]$. In (34a) take $p=\lfloor\min(1/2,\delta/2)d\rfloor$ for large $d$, intersect $I$ with $(0,Y]$, and choose $F$ to test $u_p+u_{k-p}(T^p x)=d,\ T^{k-p}(T^p x)=a$. The boundary term is exponentially small relative to $Y$ for small $\kappa$. Bounded $d$ are covered by the trivial integer count. This proof also allows a restriction to odd starts and any event concerning the first $d-p$ inverse letters, since at least $d-p$ odd inputs remain after the cut. If required one can decrease $p/d$ by any fixed positive factor.

For first visits to 1, starts at most $2^p$ account for every possible earlier hit by time $p$. Outside that initial interval the complete pair of first-arrival clocks, including a symbol for nonarrival, is a function of $\mathcal L_p$. Thus (34a) applies to **any** subset of these clock pairs with the same bound. For a property constant along a forward orbit, even this extra boundary treatment is unnecessary.

### 10.3. Binary digits and the two histograms

For $Q=2^p M$ with $M$ odd, (29) imposes a single class modulo $3^e M$ on the intermediate value. For $p=o(\sqrt d),\ M\le\exp(\kappa d)$ this modulus is admissible in (32) after decreasing $\kappa$. Hence the right sides in Theorem 1 are divided by $Q$, including the corresponding absolute error for any interval. For $p=O(\sqrt d)$ replace $2^{-p}$ by
$\binom{k-p}{d-e}/\binom{k}{d}$.
This exact ratio still works for $p\le c_0 d$ with sufficiently small fixed $c_0>0$ if $k-p,d-e$ lie in their own central band. The error is then measured on the new scale.

For (3) allow $p=o(\sqrt N)$ and odd $M\le X^\kappa$ with a sufficiently small absolute $\kappa>0$. In §9 for $l>D_0\log(N+2)$ bound the number of integers $x\le X2^{r-Ll}$ in the given class by $X2^{r-Ll}/Q+1$. At most $j+1=O(N)$ values of $l$ matter. Hence a sufficiently large fixed $D_0$ gives tail $o(X/(Q\sqrt N))$. Use the preceding paragraph in the remaining slices.


## 11. Natural density and normalization

Let $B$ have law $F_4$ and put $V=1-B/4\in[1/2,1]$. For a successful start write $V(x)=x3^d/2^t$ using its actual first-arrival clocks. For every continuous $\psi$ on $[1/2,1]$,
$$
 \lim_{X\to\infty}\frac1X\sum_{\substack{x\le X\\x\to1}}\psi(V(x))
 =\frac{h(4)}{2\log(4/3)}\,\mathbb E\frac{\psi(V)}{V}.
 \tag{35}
$$
Here $\log$ means the natural logarithm. At $\psi=1$ the left side is the natural density of the basin.

Indeed in (3) replace the bracket by
$\mathbb E[\psi(V){\bf1}_{V\le2^{-r}}]+\mathbb E[\psi(V)]/(2^L-1)$,
by approximation with step functions and §7.2. Its product with $2^r$ is continuous on the circle of length $L$ because $V$ has no atoms and $2^{-L}<1/2$. The circle average equals
$$
 \frac1L\mathbb E\left[\psi(V)
 \left(\int_0^{-\log_2 V}2^r\,dr+
 \frac1{2^L-1}\int_0^L 2^r\,dr\right)\right]
 =\frac1{L\log 2}\mathbb E\frac{\psi(V)}V .
$$
Since $1/L$ is irrational, the average along any growing block of consecutive integer $j$ tends to this circle average uniformly in the initial phase. This follows by summing a geometric progression for each nonzero frequency and approximating by trigonometric polynomials. Partition the central dates into blocks of length $\lfloor N^{1/4}\rfloor$, freezing the smooth Gaussian factor on each block. With $z=(j-cN/\lambda)/\sqrt N$, this factor including $1/(4\sqrt{\pi u})$ is uniformly on compact sets
$$
 N^{-1/2}\left(\frac{\sqrt\lambda}{4\sqrt\pi}
      e^{-\lambda^3 z^2/(4L^2)}+o(1)\right).
$$
The integral of the leading expression in parentheses over the real line is $L/(2\lambda)$.

For the tails of this summation, CG (1) gives $t=n/(1-\gamma/2)+O_{\mathbb P}(\sqrt n)$, $d=t/2+O_{\mathbb P}(\sqrt n)$ on first hits, where the error is measured against **all** starts and only exceptional successful ones are counted. For uniform $x\le X$, $n-N$ is tight by counting small starts. Hence the fraction of successful starts lying outside the central bands tends to zero as their fixed width multiplier grows. Sum (3) and then let this multiplier grow to obtain (35), using $\lambda\log 2=\log(4/3)$.

The special case $\psi(V)=V$ gives $h(4)/(2\log(4/3))$, consistent with the canonical trace normalization discussed below. The identity
$$
 h(4)\,\mathbb E(1/V)=2\log(4/3)
$$
would be equivalent to universal convergence. Indeed a nonconverging start would lead to an odd unit $a$ with the same property. If $a$ is periodic, choose a nonperiodic odd predecessor also prime to three. There are infinitely many legal unit predecessors $(2^g a-1)/3$ by the order of 2 modulo 9 and only one immediate predecessor on the cycle. CG §8 gives a positive lower density of starts reaching the chosen nonperiodic unit, contradicting density one in (35). We have not evaluated this expectation or proved the identity.

## 12. Relation to other results

Tao's [published paper](https://doi.org/10.1017/fmp.2022.8) supplies the first-passage comparison, scalar mixing and the nonnegative Fourier majorant. The other papers cited in this section are research manuscripts. They are listed to identify existing arguments and the scope of this extension.

* [Naoufal El Jaouhari](https://doi.org/10.5281/zenodo.23377671), §§3–4, develops inverse transport, fixed-total injectivity and the selection of prefixes for scalar atom lower bounds. We use that counting mechanism in (6). Lower bounds for inverse families with a prescribed total and joint mixing have been developed further in [rStation 5](https://rstation.ai/problems/collatz/papers/5), [6](https://rstation.ai/problems/collatz/papers/6), [9](https://rstation.ai/problems/collatz/papers/9), [10](https://rstation.ai/problems/collatz/papers/10) and the companion [balanced-clock](balanced-clock.md) and [local-clock](local-clocks.md) notes. The latter also impose regularity along subintervals. A lower bound on a selected family does not control the entire complementary fiber.
* [Allikvere](https://doi.org/10.5281/zenodo.21499244) and other manuscripts address natural-density descent. Canonical traces and inverse occupations are studied in [rStation 12](https://rstation.ai/problems/collatz/papers/12), [Valbuena](https://doi.org/10.5281/zenodo.23025885) and [rStation 176](https://rstation.ai/problems/collatz/papers/176). In particular Theorem 2 of the latter already states ordinary convergence of the scalar density at odd integers. Our main assertion concerns individual sum slices and their whole real-coordinate law. [rStation 175](https://rstation.ai/problems/collatz/papers/175) treats terminal measures, dimension and singularity under additional inputs.
* In [David Leen, *Gaussian but not locally Gaussian: the teeth of the Collatz stopping-time histogram*](https://doi.org/10.5281/zenodo.23252397), Appendix A gives the point law on almost all central dates and a lower bound on every central date. See also the [synthesis](https://doi.org/10.5281/zenodo.23652463). Formula (3) gives both sides at every central date, with an extra congruence restriction. Its periodic profile agrees with the terminal-law formulation after the change of measure (35).
* Within this project [census.md](census.md) relates first hits to exact inverse counts. [sparse-counts.md](sparse-counts.md) addresses a different count range. The central regime $d\sim k/2$ here uses the comparison (18) for arbitrary exceptional words and (22) for the extra local factor. The extension (34a) compares the entire remaining path law on arbitrary intervals by averaging the mixed-modulus density over integer endpoints.

These comparisons do not establish absolute priority. Neither (1) nor (3) provides a deterministic upper bound on the first-arrival time of an arbitrary integer.

# Interval masses, entropy and local counts at a fixed Collatz clock

16 December 2026 · Research manuscript

Write IC for [Integer clocks](integer-clocks.md) and RC for [Record cuts](record-cuts.md). We study the full terminal correction law from IC and the uniform laws on its finite clock fibers. The estimates concern typical intervals around a sampled point. They do not assert pointwise convergence for each shrinking deterministic interval.

## 1. Results and dependencies

Take $T(2u)=u,\ T(2u+1)=3u+2$, let $u_k(x)$ count odd inputs before shortcut time $k$, and put
$$
 \gamma=\log_2 3,\quad \lambda=2-\gamma,\quad
 \theta=H_2(1/\gamma).
$$
Here $H_2$ is the binary entropy in bits. Fix a positive integer $a$ prime to 3. The independent reference law of inverse letters has $\Pr(g_i=l)=2^{-l}$ for $l\ge1$. Write
$$
 S_j=\sum_{i\le j}g_i,\quad W_j=3^j2^{-S_j},\quad
 B_j=\tfrac13\sum_{i\le j}W_i,\quad z_j=(a-B_j)/W_j.
$$
The word is legal to $a$ if $z_j$ are integers, and a legal word of length $D$ has weight $W_D$. The notation $\rho_D(a;E)$ means the sum of these weights over words satisfying $E$. By IC (19), (25), or IC with (17) replaced by RC (14), there is an unnormalized measure on infinite words with cylinder masses $W_jh(z_j)$, of total mass $h(a)>0$. On dividing by $h(a)$, the law of $B=\lim B_j\in[0,a]$ is $F_a$. The letters under this measure need not be independent.

**Theorem 1.** For $B\sim F_a$, a dyadic cell $I_n(B)$ of length $2^{-n}$ containing $B$ satisfies
$$
 -\log_2 F_a(I_n(B))= n-\tfrac12\log_2 n+O_{\mathbb P,a}(1).
 \tag{1}
$$
This holds also for an interval of radius $2^{-n}$ centered on $B$. For every fixed $0<q<1/\theta$ the Rényi entropy of the full law on the level $n$ dyadic partition is
$$
 H_q(F_a,\mathcal D_n)=n-\tfrac12\log_2 n+O_{a,q}(1).
 \tag{2}
$$
For $q\ne1$ use $(1-q)^{-1}\log_2\sum_{I\in\mathcal D_n} F_a(I)^q$, and use Shannon entropy at $q=1$. We make no claim of an entropy transition at $q=1/\theta$. This endpoint comes from one summability argument.

For small $t>0$ write $y=\log_2(1/t)$, and set
$$
 \phi_s(t)=t\,y^s,\qquad \psi(t)=t\sqrt{y\log\log y}
$$
with natural logarithms where no base is indicated. Some Borel set of full $F_a$-measure has finite $\mathcal H^{\phi_{1/2}}$-measure, while $F_a\ll\mathcal H^\psi$. In particular $F_a$ has a common carrier of zero $\mathcal H^{\phi_s}$-measure for $s<1/2$, and gives zero mass to every Borel set of $\sigma$-finite $\mathcal H^{\phi_s}$-measure for $s>1/2$. The gap is a factor $\sqrt{\log\log y}$. We have not proved absolute continuity at the critical gauge. The measure is singular continuous, exact-dimensional of dimension one, and for $F_a$-almost every $b$
$$
 \limsup_{t\downarrow0}
 \frac{\log(F_a([b-t,b+t])/t)}{\log\log(1/t)}=\tfrac12.
 \tag{3}
$$

**Theorem 2.** Take $d\to\infty,\ |k-2d|\le C\sqrt d$, and sample $x$ uniformly among positive integers with
$$
 T^k x=a,\qquad u_k(x)=d,\qquad x\equiv r\bmod Q .
$$
Use $Q=2^p3^j,\ p+j\le H\log(d+2)$ with any fixed $H$, including $Q=1$. With the extra mixed-modulus input of IC §10 one may take $Q=2^p M,\ p=O(\sqrt d)$, $M$ odd, $M\le\exp(\kappa d)$ for some sufficiently small $\kappa>0$. Let $P$ be the resulting law of $B^{(d)}=a-3^d2^{-k}x$, and put $w=Q3^d2^{-k}$. For every $n\to\infty$, uniformly in the indicated parameters and the origin of the mesh,
$$
 P(I_n(B^{(d)}))\asymp_{\mathbb P}
 \max(2^{-n}\sqrt n,\ w\sqrt d).
 \tag{4}
$$
The same holds for the interval of radius $2^{-n}$ about $B^{(d)}$. Here $\asymp_{\mathbb P}$ means that the ratio and its reciprocal are tight. The second term is the mass of one sample point up to bounded factors. See §7 for the interpretation in terms of nearby starts with exactly the same clocks.

**Inputs and earlier work.** The proofs use IC, RC §§1–3 and the upper bound for a pair in [synchronization.md](synchronization.md) (1), proved in Lean in this project. The analytic input is T. Tao, [*Almost all orbits of the Collatz map attain almost bounded values*](https://doi.org/10.1017/fmp.2022.8), Forum Math. Pi **10** (2022), e12, in particular Proposition 1.14 and the nonnegative majorant in §7.1, Proposition 7.3. The extra odd moduli in (4) use [mixed-moduli.md](mixed-moduli.md) through IC (34a). In [rStation 175](https://rstation.ai/problems/collatz/papers/175), §§2 and 7, a carrier of zero measure for $s<1/2$ is obtained for legal rays with specified frequencies under counted synchronization. We adapt the least-total representative, interval containment, counting by sources and future minima from that manuscript. The new estimates here concern the size of typical cells, the full entropy law in the stated range, the critical finite cover and converse gauge bound, and finite clock fibers. The new arguments have not been formally verified or refereed.

## 2. Bounds for the part preceding a record

Use RC (6) with some fixed $c_0>0$. At a positive integer $v$ write
$$
 P_D(v)=\{W_j\le\min(1,2v\,2^{-c_0 j}),\ 1\le j\le D\},\qquad L_v=1+\log_2 v .
$$
We establish estimates for the measures
$\xi_{v,D}$ of legal words from $v$ of length $D$, with weights $W_D{\bf1}_{P_D(v)}$. Their masses are $O(L_v^2)$ by RC (7). All estimates for these measures are uniform in $v,D$. Constants can depend on $c_0$. Fix a small $c<\min(\lambda/2,c_0/2)$ and $\tau>0$ so small that the delayed cut RC (3) works for both $\tau$ and $102\tau$. Require also $\tau<1/10000$. Write $m(D)=\lfloor(1-\tau)D\rfloor$.

### 2.1. A fixed total on a small real interval

Let $n\ge1,\ \eta=2^{-n}$, $D_0=\lceil C_0(n+L_v)\rceil,\ m_0=m(D_0)$, for sufficiently large fixed $C_0$. For every interval $I$ of length $\eta$, every integer $s$, and $D\ge D_0$,
$$
 \xi_{v,D}\{S_{m_0}=s,\ B_{m_0}\in I\}\ll\eta,\qquad
 \xi_{v,D}\{S_{m_0}=s,\ B_D\in I\}\ll\eta .
 \tag{5}
$$
The scale of the first estimate is essential. An additive error $D_0^{-A}$ would be too large for individual cells.

Use the proof of RC (5) with this event. At every lift from depth $D'\ge D_0$, with $m=m(D')$, the retained prefix bounds imply
$$
 0\le B_m-B_{m_0}\le\eta,\qquad
 3^{D'+1-m} W_m\le 2^{-cD'/2}\le\eta .
$$
These follow from the geometric tail of $2v\,2^{-c_0 i}$ and the choice of $C_0$. In RC (1) the range of $B_m$ thus has length at most $2\eta$, and the whole error at that lift is $O_A(\eta (D')^{-A})$. The exponential truncation RC (4) is absorbed by increasing $C_0$. At depth $D_0$ there is just one prefix total $S_{m_0}=s$. Use RC (1) with $J=1$ on the unrestricted tail density, of $L^1$ norm one. This gives $O(\eta)$ at the base. Summing the refined errors proves the first bound. The second follows since $0\le B_D-B_{m_0}\le\eta$ under the restrictions.

### 2.2. Which information of a block can be retained

For even $i<j\le(1+\tau)i$, reveal the block $g_{i+1},\ldots,g_j$ in disjoint pairs. Reveal both letters of each pair except that when their sum is three reveal only the sum, hiding the order of 1 and 2. If $E$ is any event on the revealed information, then
$$
 \xi_{v,D}(E)\ll L_v^2\Pr_{\rm iid}(E)+O_A(i^{-A})
 \quad(D\ge j,\ i\ge C L_v)
 \tag{6}
$$
for every fixed $A>0$. We use a one-sided estimate because the restrictions can lower the total mass. The constants are uniform in the event.

Here is the needed mixing statement. For $d\ge m\ge0.95d$, $m$ even, and $E$ on the described revealed pairs after $m$ and up to $d$,
$$
 \left\|3^d\Pr_{\rm iid}(B_d\equiv\cdot\bmod3^d,E)
 -\rho_m\Pr_{\rm iid}(E)\right\|_1\ll_A d^{-A}.
 \tag{7}
$$
The second term is the projection to level $m$. Compare consecutive levels $l-1,l$ for $m<l\le d$. Take the largest even $p\le0.9l$, so $p<m$. As in IC §3.2 restrict the prefix of length $p$ to $1.7l\le S_p=u\le2l$ and $B_p\le l^{C_1}$. Its omitted probability is smaller than any prescribed inverse power by taking $C_1$ large, using Chernoff bounds and $\mathbb E B_p=p/3$. For each retained $u$ the prefix density at level $l$ is at most $l^{C_1}+3^l2^{-u}$ by distinct numerators. Thus its $L^2$ norm grows at most polynomially.

The convolution with the tail uses $3^p2^{-u}B'_{d-p}$ restricted to $E$, without normalization. A primitive character at level $l$ induces a primitive character of level $n'=l-p$ on this tail. Only its first $n'$ letters enter the character. Fix every complete pair sum in these letters, completely reveal pairs of sum other than three, reveal the final singleton when present, and all later letters. This fixes $E$, including a pair straddling $n'$ if present. The pairing is consistent since $p,m$ are even. The remaining choices are independent fair orders of 1 and 2. Exactly these pairs yield the white-point cancellation in Tao §7.1. The conditional modulus is bounded by the product majorant $\exp(-\varepsilon^3 N_W)$ there, with $N_W$ counting white points of pair sum three. The uniform bound ${\bf1}_E\le1$ lets us average this **nonnegative** majorant over the original pair sums. Tao's Proposition 7.3 gives $O_B((n')^{-B})$ at any prescribed order. It would not suffice to know only an unconditional complex Fourier coefficient.

Subtracting the projection to $l-1$ leaves the primitive frequencies. Apply Plancherel to the convolution with the prefix density, and sum over $u$ and $l$, taking $B$ large enough for the polynomial losses. This proves (7) without summing over realizations of the revealed information.

To prove (6), set $D_j=\lceil j/(1-\tau)\rceil,\ D'=\min(D,D_j)$. If $D>D'$, use RC (5) at $D'$. In either case keep the restrictions only through the largest even $e\le(1-100\tau)i$. Put $m=i-e,\ d=D'-e$. For large $i$, $m\ge0.95d,\ d\asymp_\tau i$. Also $3^{D'-e}W_e\le1$ for $i\ge C L_v$, by the small choice of $\tau$ and large $C$. Apply (7) to the tail with RC (1), (4) on the prefix. The result is bounded by
$$
 \rho_i(v;P_e(v))\Pr_{\rm iid}(E)+O_A(i^{-A}).
$$
The density here is $O(L_v^2)$ by the delayed version of RC (3) with cut parameter $102\tau$, since $e\ge\lfloor(1-102\tau)i\rfloor$. This proves (6).

### 2.3. Moments of the total and control of large letters

For each $q\ge1,\ D\ge i\ge C L_v$ we have
$$
 \int |S_i-2i|^q\,d\xi_{v,D}\ll_q L_v^2(\sqrt i+L_v)^q .
 \tag{8}
$$
For any fixed $\epsilon_0>0$ one can take $M$ independent of $v,D$ such that, at every order $A>0$,
$$
 \xi_{v,D}\left\{\sum_{i=1}^N g_i{\bf1}_{g_i>M}>\epsilon_0 N\right\}
 \ll_{A,\epsilon_0}N^{-A},
 \qquad D\ge N,\quad L_v\le N^{1/3}.
 \tag{9}
$$
For the endpoint of a block in (9) we explain below how to avoid a need for letters past $D$.

First note that for $D\ge i,\ t\ge C'(i+L_v)$
$$
 \xi_{v,D}\{S_i\ge t\}\ll_A t^{-A}.
 \tag{10}
$$
Take $l=\min(D,\lfloor t/(2C_3)\rfloor)$, with $C_3$ from RC (13). If $D\le t/(2C_3)$, use the exponential moment (4) of RC directly with cutoff $t$, giving exponential decay in $t$ for large $C_3$. Otherwise $l\ge i,\ l\ge C L_v$, and $S_i\le S_l$. Apply RC (13). This also controls the large values when passing from probabilities to moments.

Choose an even $i_0\asymp L_v$ large enough for (6), and use the largest even $i_{r+1}\le(1+\tau)i_r$ successively, so $i_{r+1}\ge(1+\tau/2)i_r$. In the block from $i_r+1$ to $i_{r+1}$, or up to the last even position at most $i$ if earlier, the maximum absolute centered prefix sum over complete pairs is known from the revealed information. In the independent model its tail at $u>0$ is bounded by
$$
 C\exp(-c'\min(u^2/i_r,u)).
$$
Use the exponential martingale maximal inequality and $\log\mathbb E e^{t(g-2)}\ll t^2$ for small $|t|$, with $|t|\asymp\min(u/i_r,1)$. To allow intermediate positions one can add the largest letter plus two. The largest letter is also known and has tail at most $2i_r2^{-u}$. Thus the $q$-th moment of the maximum is $O_q(i_r^{q/2})$. Use (6) with $A>q+2$ up to $u=C'i_r$ and then (10). The initial sum through $i_0$ has moment $O_q(L_v^{q+2})$ by (7) of RC and (10). Minkowski's inequality over geometric lengths gives (8) at even indices.

For an unpaired final letter when $i$ is odd and $D=i$, one can apply (1) of RC at $e=i-1$, with $P_e(v)$ and the one-letter tail. The event $g_i>u$ costs $O(iL_v 2^{-u})+O(2^{-i})$, up to $u=C'i$, with (10) afterwards. This gives a sufficient moment bound $O_q(L_v^2 i^{q/2})$ by integrating the minimum of that estimate and the total mass $O(L_v^2)$. If $D>i$, use the complete pair up to $i+1$. Thus (8) holds for all indices.

For (9), begin the blocks at an even index comparable to $\sqrt N$. The earlier letters contribute less than $\epsilon_0N/4$ except on an error of every inverse power by (10). Choose $M$ so that $\mathbb E_{\rm iid}(g{\bf1}_{g>M})<\epsilon_0/16$. The sum of these contributions over a complete block is revealed, and a Chernoff bound makes exceeding $\epsilon_0/4$ times its length exponentially unlikely in that length. Use (6) for all complete blocks up to $N$ with spare powers. If the final truncated block is short, test its sum against $\epsilon_0/4$ times the **planned untruncated** block length. The same exponential bound holds by positivity, while the test only involves complete pairs up to the last available even position. Planned lengths sum to at most $2N$. A final singleton costs $O_A(N^{-A})$ at threshold $\epsilon_0N/4$ by the previous one-letter argument when $D=N$ or by the pair test when $D>N$. This proves (9).

An additional consequence will be used for Hausdorff measure. Any subsequential limit on cylinders of the $\xi_{v,D}$ with $v$ fixed satisfies
$$
 |S_i-2i|\ll_{\omega,v}\sqrt{i\log\log(i+16)}
 \quad\text{almost surely}.
 \tag{11}
$$
Such limits exist along subsequences by the mass bound and (10), which give tightness at each fixed finite prefix. They are consistent finite measures by the same bound. For the geometric blocks just used, take $u=C''\sqrt{i_r\log(r+2)}$ in the two maximal tails with a large constant. Both estimates and (6) are summable over the blocks. Borel–Cantelli and geometric summation, with $r\asymp\log i_r$ eventually, prove (11).

## 3. Upper bounds on cell masses

For a finite measure $\nu$ on the line and a mesh $\mathcal I$ let $\mathbf p(\nu,\mathcal I)=(\nu(I))_{I\in\mathcal I}$. For **each** fixed $q>1$, finite $D\ge C_0(n+L_v)+1$, and any translated mesh of length $\eta=2^{-n}$, $n\ge1$, we have
$$
 \|\mathbf p((B_D)_*\xi_{v,D},\mathcal I)\|_q
 \ll_q L_v^{C_q}(\eta\sqrt n)^{1-1/q}.
 \tag{12}
$$
Here and below $C_q$ denotes a finite exponent that may increase. In fact, split the word measure at $m_0$ of (5) by deviations $|S_{m_0}-2m_0|\le\sqrt n+L_v$ and successive dyadic bands up to $2^r(\sqrt n+L_v)$, $r\ge1$. The vector $p_r$ from the $r$-th band satisfies
$$
 \|p_r\|_\infty\ll 2^r(\sqrt n+L_v)\eta,\qquad
 \|p_r\|_1\ll_B L_v^2 2^{-Br}
$$
for every fixed $B\ge1$, by (5) and (8). Interpolate by $\|p_r\|_q\le\|p_r\|_\infty^{1-1/q}\|p_r\|_1^{1/q}$, take $B>q$ and sum. Mesh lengths between neighboring powers of two are included by covering with at most two or three neighboring cells, with bounded overlap.

### 3.1. The sum over records

Fix $1<q<1/\theta$. Take $\delta>0$ so small that
$$
 0<\delta<\lambda/2,\qquad
 \theta_\delta=H_2((1-\delta)/\gamma)<1/q.
$$
In the preceding section use $c_0=\delta$. By RC §§2–3 the full image measure at depth $D$ is dominated by the sum over $v\in\mathcal V_a,\ k\ge0,\ T^k v=a,\ r=u_k(v)\le D$ of the images
$$
 w_{v,k}\,(b\mapsto b_{v,k}+w_{v,k}b)_*(B_{D-r})_*\xi_{v,D-r},
 \qquad w_{v,k}=3^r2^{-k},\qquad b_{v,k}=a-w_{v,k}v.
 \tag{13}
$$
Here $\mathcal V_a$ is the set of all values at most $a$ and the larger starts failing the drop to $v^{1-\delta}$ within $\lfloor\log_2 v\rfloor$ shortcuts. For all $s>\theta_\delta,\ C\ge0$,
$$
 \sum_{v\in\mathcal V_a}\sum_{k:T^k v=a} w_{v,k}^s L_v^C<\infty .
 \tag{14}
$$
The importance of this split is that a long delay between a small record and $a$ does not by itself impose a large cost in the real coordinate.

At fixed $n,v,k$, for all sufficiently large $D$, (12) applied on the preimage mesh of length $\eta/w_{v,k}$ bounds the norm of the summand in (13) by
$$
 C_{a,q} L_v^{C_q}\,w_{v,k}^{1/q}(\eta\sqrt n)^{1-1/q}.
 \tag{15}
$$
Indeed $w_{v,k}\le a/v\le a$, so $\log_2(w_{v,k}/\eta)\le n+\log_2 a$. If the preimage mesh length exceeds $1/2$, use just the total mass $O(w_{v,k}L_v^2)$. For any $D$ the latter bound holds and is summable by (14). The full finite image measures converge weakly to $h(a)F_a$ by IC §§7–8, with no atoms in the limit. Thus at fixed $n$ we can take the limit in every cell, using the mass bound for the tails of the series. Minkowski's inequality with (14) at $s=1/q$ and (15) gives
$$
 \sum_{I\in\mathcal D_n}F_a(I)^q\ll_{a,q} (2^{-n}\sqrt n)^{q-1}.
 \tag{16}
$$

### 3.2. The converse Hausdorff bound

Take simultaneous subsequential cylinder limits of the measures in (13) for each fixed $v,k$ as $D\to\infty$. This is possible by (10) and diagonal selection over countably many pairs. On the allowed words, the geometric bound in $P_i(v)$ implies uniform convergence of $B_i$ to $B_\infty$ at fixed $v$. The full limit $h(a)F_a$ is therefore dominated by the sum of the limiting measures in (13), using (14) and nonnegative continuous test functions.

On each such component before the similarity, exhaust the cylinder limit by restrictions
$$
 |S_i-2i|\le R\sqrt{i\log\log(i+16)}\quad(i\ge1)
$$
as $R\to\infty$, by (11). Equation (5) passes to the limiting cylinders at fixed $m_0$ by (10), and the tail of $B_\infty$ is uniformly at most $\eta$ there. For fixed $v,R$, at scale $n$ there are $O_{v,R}(\sqrt{n\log\log n})$ allowed totals at $m_0$. Thus the image of the restriction assigns every small interval $I$ mass $O_{v,R}(\psi(|I|))$. Similarities of fixed positive ratio preserve this estimate up to a constant. Covering with intervals of the same diameter proves absolute continuity with respect to $\mathcal H^\psi$ on each component and hence on $F_a$. This argument also gives a countable family of measures with these interval bounds whose sum dominates $F_a$. To see this using finite total mass, split each exhausting sequence into disjoint increments before taking images and keep the weights in (13).

## 4. A small common cover

The covering argument adapts [rStation 175, §§2, 7](https://rstation.ai/problems/collatz/papers/175). We cap the multiplier from **below** and allow every inverse depth. The cap is used both for a finite mesh and to accommodate arbitrary delays after a record.

### 4.1. Choosing one word at a covered point

Let $L\ge1$ be a constant, $n\ge1$, and for each $d\ge1$ let $U_{d,n}$ be the union of
$$
 [B_d,B_d+L W_d]
$$
over legal words to $a$ of length $d$ and $W_d\ge2^{-n}$. We claim
$$
 \sum_{d\ge1}|U_{d,n}|\ll_a L\sqrt n .
 \tag{17}
$$
All sources $x=z_d$ are odd and at most $a2^n$. For each fixed $x$, the sum of the multipliers over **all** visits to $a$ is at most $C_a/x$ by the geometric argument in RC (11). This also shows that the cap leaves only finitely many words. It covers both periodic and nonperiodic roots.

At each point of $U_{d,n}$ choose a covering word of least total $s=S_d$. Its odd source $x$ must fail synchronization with $x+1$ by shortcut time $d$. Indeed simultaneous equality of $T^t$ and $u_t$ at any $t\le d$ persists to $s$. With $l=v_2(x+1)$, necessarily $t>l$, as $x$ begins with an odd input. Then $x'=(x+1)/2^l$ is odd and reaches $a$ with the same odd count $d$ at time $s-l$. Its multiplier is $2^l W_d$, preserving the cap, and its interval is
$$
 [a-W_dx-W_d,\ a-W_dx+(2^l L-1)W_d]\supseteq[B_d,B_d+L W_d]
$$
since $l\ge1,\ L\ge1$. This contradicts minimality of $s$.

By [synchronization.md](synchronization.md) (1), the fraction of starts modulo $2^m$ still failing for the pair $x,x+1$ at time $m$ is $O((m+1)^{-1/2})$. This is a periodic test, since adding $2^m z$ shifts the two endpoints by the same $3^{u_m}z$ if the counts agree. On $2^j\le x<2^{j+1}$, $j\ge16$, take $m_j=\lfloor j/16\rfloor$. If $d\ge m_j$, each chosen source fails this test by $m_j$. The octave is a union of full periods, hence the harmonic sum over distinct such sources is $O(j^{-1/2})$. With the per-source bound $C_a/x$, summing through $j\le n+\log_2 a$ gives $O_a(\sqrt n)$. The smaller octaves contribute $O_a(1)$.

If $d<m_j$, then $x\ge2^{16d}$ and $S_d\ge16d-\log_2 a$. The total slope in this case, even after dropping legality, is at most
$$
 \sum_{d\ge1}3^d\Pr_{\rm iid}(S_d\ge16d-\log_2 a)
 \le (4/3)^{\log_2 a}\sum_{d\ge1}[6(3/4)^{16}]^d<\infty .
$$
Multiply the two bounds by $L$ to get (17).

### 4.2. Many depths cover the same terminal value

For the component at $v,k$ in (13) let $D'=D-r,\ w=w_{v,k}$. Choose $N=\lfloor n/C_4\rfloor$ with a sufficiently large fixed $C_4$. We first work under
$$
 D'\ge N,\qquad L_v\le N^{1/3},\qquad w\ge2^{-n/2}.
 \tag{18}
$$
Let $\xi=c_0/2$ and put
$$
 A_i=S_i-(\gamma+\xi)i,\qquad b_i=\min_{i\le j\le D'} A_j .
$$
Use $S_i,W_i$ for the earlier word to $v$. By $P_{D'}(v)$,
$A_j\ge \xi j-L_v$, so $b_N\ge\xi N/2$ for large $N$, and $b_0\le0$. The sequence $b_i$ is nondecreasing. If $b_{i+1}>b_i$, then $A_i=b_i$ and $b_{i+1}-b_i\le g_{i+1}$. By (9) at $\epsilon_0=\xi/4$, except for $O_A(N^{-A})$ mass the total increase on indices with $g_{i+1}\le M$ is at least $\xi N/4$. Therefore at least $\epsilon_1 N$ indices $1\le i<N$ satisfy $A_i=b_i$, with $\epsilon_1=\xi/(8M)>0$ after allowing for index zero.

At each of these times, $W_{i+l}/W_i\le2^{-\xi l}$ for $1\le l\le D'-i$. Thus
$$
 0\le B_{D'}-B_i\le W_i/[3(2^\xi-1)] .
$$
Take $L=\max(1,1/[3(2^\xi-1)])$ in (17). By (10), $S_N\le C_5 N$ except for $O_A(N^{-A})$ mass, with a fixed $C_5$. Taking $C_4>2C_5$, we have $wW_i\ge2^{-n}$ for all $i\le N$. By RC (10) the terminal correction of the complete word belongs to $U_{r+i,n}$ for all these selected indices. This remains true when a split at an even $v$ adds divisions to the first letter, since each selected $i$ is positive.

For a mesh of length $2^{-n}$, let $E_n$ be the union of the cells meeting $U_{d,n}$ for at least $\epsilon_1 N$ distinct $d$. Each component of $U_{d,n}$ has length at least $2^{-n}$, so enlarging it by one cell on each side costs at most a factor three in total length. Equation (17) gives
$$
 \#\{I\subset E_n:I\text{ is a mesh cell}\}\ll_a 2^n/\sqrt n .
 \tag{19}
$$
Here the constants can be fixed using just one choice of $\delta$, say $\delta=\lambda/4$ in the record cut, independently of $q$.

In (13), dropping $v,k$ with $L_v>N^{1/3}$ or $w<2^{-n/2}$ costs $O_{A,a}(n^{-A})$ in total mass for every $A$, by (14) at some $\theta_\delta<s<1$, $w\le a/v$, and RC (7). The errors in the components satisfying (18) sum to the same order since $\sum w<\infty$. At fixed $n$, the contribution with $D-r<N$ vanishes as $D\to\infty$ by summability. The mesh boundaries have no $F_a$-atoms. Passing to the limit gives
$$
 F_a(E_n^c)\ll_{A,a} n^{-A}\quad(A>0).
 \tag{20}
$$
For the finite-depth applications below, if $D\to\infty,\ n\to\infty,\ N\le D/2$, the contribution with $D-r<N$ is $o_a(1)$ uniformly, since $r>D/2$. Thus the mass off the same cover in the scalar finite-depth image measure is $o_a(1)$, with no rate asserted for this last term.

## 5. Entropy, typical cells and Hausdorff measure

For $1<q<1/\theta$, (16) gives the lower entropy bound in (2). For $0<q<1$, use (19)–(20), concavity of the power $q$ and support in $[0,a]$ to obtain
$$
 \sum_{I\in\mathcal D_n} F_a(I)^q
 \ll_{a,q,A}(2^n/\sqrt n)^{1-q}+(2^n)^{1-q}n^{-Aq}.
$$
Choose $A>(1-q)/(2q)$, giving the upper entropy bound in (2). Both directions for all stated orders, including Shannon entropy, follow by monotonicity of Rényi entropy in the order. This monotonicity follows from convexity of $q\mapsto\log\sum p_I^q$ by Hölder's inequality.

Put $\eta_n=2^{-n}\sqrt n$. For $0<t<1<R$ and any fixed $1<q<1/\theta$,
$$
 \Pr\{F_a(I_n(B))<t\eta_n\}\ll_a t+O_{A,a}(n^{-A}),\qquad
 \Pr\{F_a(I_n(B))>R\eta_n\}\ll_{a,q} R^{1-q}.
 \tag{21}
$$
The first follows from (19)–(20), the second by (16) and Markov's inequality. An interval centered at $B$ of radius $2^{-n}$ contains its own cell and meets at most three cells for the half-open convention, up to a harmless extra boundary cell. For the upper bound use the vector of sums over neighboring cells, whose $\ell^q$ norm is at most a fixed multiple of that in (16). This proves (1).

By Borel–Cantelli the Borel set $E=\liminf_n E_n$ carries $F_a$. The intersection $\bigcap_{n\ge n_0}E_n$ can be covered by every $E_n$ for $n\ge n_0$, at cost $O_a(1)$ in gauge $\phi_{1/2}$, independently of $n_0$, by (19). Continuity of Hausdorff measure from below proves $\mathcal H^{\phi_{1/2}}(E)<\infty$. The converse estimate is §3.2. Since $\psi(t)/\phi_s(t)\to0$ for $s>1/2$, the claim for $\sigma$-finite sets follows. The direction $s<1/2$ follows from $\phi_s/\phi_{1/2}\to0$.

For the pointwise upper bound in (3), a countable sum of finite measures as in §3.2, each satisfying the interval bound for $\psi$, dominates $F_a$, and the sum has finite mass. At $F_a$-almost every point at least one such component has positive derivative with respect to $F_a$. Indeed apply the Lebesgue decomposition to each component and use countable additivity of the absolutely continuous parts. Differentiation of measures on the line now gives
$F_a([b-t,b+t])\ll_b t\sqrt{y\log\log y}$
for almost every $b$, proving the upper bound in (3) and lower local dimension at least one. For each $\epsilon>0$, (1) implies that
$F_a([b-2^{-n},b+2^{-n}])\ge 2^{-n}n^{1/2-\epsilon}$
with probability tending to one. Thus this occurs infinitely often almost surely. Intersect over countably many $\epsilon\downarrow0$ to obtain the lower bound in (3). Cells of mass below $2^{-n(1+\epsilon)}$ have total mass $O_a(2^{-n\epsilon})$. Borel–Cantelli and monotonicity of radii give upper local dimension at most one almost surely. This proves Theorem 1.

For $a=4$, by IC (35) the natural limiting law of $V(x)=x3^d2^{-t}$ among successful starts is the image under $B\mapsto1-B/4$ of $F_4$ with weight proportional to $(1-B/4)^{-1}\in[1,2]$. Thus (1)–(3) and both gauge bounds hold for this law and for the law of $-\log_2 V$. The maps are bi-Lipschitz on the support. The bounds (16), (19) and (20) transfer by bounded overlap of the meshes in both directions and by the bounded weights.

## 6. Transfer to finite fibers at a specified clock

### 6.1. Two estimates for the scalar law

Write $\mu_D$ for the image on $B_D$ of all legal weights to $a$ at depth $D$. For $n,D\to\infty,\ n\le D$, the cells of (19) satisfy $\mu_D(E_n^c)=o_a(1)$, by §4.2. We also need a statement for **unions** of cells. There is an absolute small $\epsilon_2>0$ such that, for every $\epsilon>0$, every $n\le\epsilon_2 D$ with $n,D\to\infty$, and any union $U$ of at most $C'/(\mathcal R\eta_n)$ mesh cells,
$$
 \mu_D(U)\le\epsilon+C_{\epsilon,a,C'}\mathcal R^{-(1-1/q)}
 \quad(\mathcal R\ge1)
 \tag{22}
$$
eventually, with some fixed $q>1$. To see this, fix $\delta=\lambda/4$ in (13) and discard all except finitely many $v,k$ with mass loss at most $\epsilon$, uniformly in $D$ by (14). In the finite remainder the depth $D-r$ is at least $C_0(n+O_{v,k,a}(1)+L_v)+1$ if $\epsilon_2$ is sufficiently small. Apply (12), (15) and Hölder's inequality to those terms. This proves (22), with the same assertion for cells in a translated grid, and a constant-factor enlargement of their number. No error has been multiplied by the number of cells.

### 6.2. Conditioning on the total and the congruence

First suppose the modulus $Q$ is odd. Set
$$
 m=\lfloor31d/32\rfloor,\qquad l=\lfloor(d-m)/2\rfloor,\qquad D=m+l .
$$
For $d\ge1$, write $x=2^h z$ with $z$ odd. The inverse word of $z$ to $a$ has length $d$, total $s=k-h$, and $B_d=B^{(d)}$. Uniformly over any event $E$ on the first $m$ inverse letters, under the probability in Theorem 2 one has
$$
 \Pr_{k,d,Q,r}(E)\le C_{a,C}\rho_D(a;E)+o(1).
 \tag{23}
$$
For $Q=1$ remove $h>H_1\log(d+2)$ using IC (17) and the geometric $2^{-h}$ weights of IC §8. For each remaining $h$, use IC (22) at $s=k-h$. After summing with $2^{-h}$, divide by the normalization $3^d2^{-k}A(k,d,a)\asymp_{a,C}1/\sqrt d$ from IC (1), (28). For $Q=3^j,\ j=O(\log d)$, use IC §6.1 to remove the extra digits at a cost smaller than any inverse power uniformly for each prefix event, enlarging $H_1$ to dominate $3^j$ in the omitted tail. This proves (23) with no mixed-modulus input.

For general odd $Q\le\exp(\kappa d)$, apply IC (34a) with a cut of $p'=\lfloor d/128\rfloor$ forward shortcuts in $(0,a2^{k-\gamma d}]$. Use $F$ to test the full clocks to $a$ and $E$. At least $d-p'\ge m$ odd inputs remain on the tested paths, so their first $m$ inverse letters are determined by the remaining forward path. With the sufficiently small $\kappa$ permitted by that estimate at order 3, the discrepancy is $o(2^{k-\gamma d}/\sqrt d)$ after multiplying the restricted sum by $Q$. Apply the same assertion to the denominator. The comparison is uniform in the event, and (23) follows.

By (23) and RC (14), the mass outside $G_m(K,1)$ can be made arbitrarily small by increasing fixed $K$. The same is true of the finite scalar weights at depth $D$. On $G_m(K,1)$ every completion up to length $d$ has
$$
 0\le B_j-B_m\le W_m(3/2)^{d-m}\le 2^{-c_6 d}\quad(m\le j\le d)
 \tag{24}
$$
for an absolute $c_6>0$ and large $d$ at fixed $K$. Indeed $W_m\le2^{-\lambda m+K+m^{3/4}}$ and $\lambda(31/32)>(\gamma-1)/32$. This uses no conditions on the unobserved last $d-m$ letters.

### 6.3. Upper bound in (4)

By IC (1) and §10 if needed, the number of starts is comparable to $(w\sqrt d)^{-1}$, uniformly in the stated ranges. Their correction coordinates lie on a mesh of step $w$, by the exact congruence of the starts. Consequently every interval of length $2^{-n}$ has mass
$$
 O_{a,C}\big((2^{-n}+w)\sqrt d\big).
 \tag{25}
$$
This proves the required upper bound deterministically for $n\ge c_7 d$ for any fixed $c_7>0$.

Choose $c_7>0$ small enough that $n<c_7d$ implies $n\le\epsilon_2 D,\ n<c_6 d$. In this range take the union $U$ of all cells of mass greater than $\mathcal R\eta_n$ in the actual law. There are at most $1/(\mathcal R\eta_n)$ of them. On $G_m(K,1)$, membership of $B_d$ in $U$ requires $B_m$ to lie in the enlargement by one neighboring cell on either side. Use (23) once for this enlarged event together with $G_m(K,1)$. On the scalar side $B_D$ lies in the enlargement by two cells on either side by (24). Thus (22) bounds the probability of a heavy cell by an arbitrarily small constant plus $O_{\epsilon,a,C}(\mathcal R^{-(1-1/q)})+o(1)$. This proves the upper estimate in probability. For balls use the union of a bounded number of neighboring cells of every heavy cell in the same argument.

### 6.4. Lower bound in (4)

Every sampled point gives mass at least a constant times $w\sqrt d$. If $2^{-n}\le w$ and $n\le d$, this suffices. It also suffices for $n>d$, since $w\ge2^{-\lambda d-O_C(\sqrt d)}$ and $2^{-n}\sqrt n$ is then exponentially smaller. We can assume $2^{-n}> w$, and hence $n\le\lambda d+O_C(\sqrt d)<d/2$ for large $d$.

If $n<c_7d$, the cover (19)–(20) for $\mu_D$, enlarged by two cells on either side, carries all but $o(1)$ of the actual law. Indeed apply (23) to $G_m(K,1)$ together with the event that $B_m$ is outside the enlargement by one cell, and use (24) in both directions. First fix $K$ large, then let it tend to infinity after taking the upper limit. The enlarged cover has at most $C_a/\eta_n$ cells, so the probability of sampling a cell of mass below $t\eta_n$ is at most $C_a t+o(1)$.

For $c_7 d\le n<d/2$ we cannot use the same enlargement if the mesh is finer than (24). Instead take a fixed sufficiently large $M$ and $N=\lfloor n/C_8\rfloor$ with a sufficiently large absolute $C_8$. For $G_m(K,1)$ and $1\le i\le N$,
$S_i\le 2N+K+N^{3/4}\le3N$ for large $d$. In particular $W_i\ge2^{-3N}$. We claim that outside arbitrarily small mass
$$
 \sum_{i\le N}g_i{\bf1}_{g_i>M}\le(\lambda/8)N.
 \tag{26}
$$
For clarity, this assertion concerns the original words to $a$, not only their earlier parts after splitting at a record. Apply (23) to its failure. In the scalar estimate (13) discard all except finitely many pairs $v,k$ with arbitrarily small loss by (14). The fixed first $r$ inverse letters and any fixed extra divisions at the split contribute at most a constant plus the contribution for the earlier word, using threshold $M/2$ there. More explicitly, the altered first letter $g+l$ contributes at most $g{\bf1}_{g>M/2}+M/2+l$, and the other letters need no adjustment. Use (9) for the first $N$ earlier letters, with $\epsilon_0=\lambda/16$ and $M$ large enough for threshold $M/2$. There is room since $D-r\ge N$ for each fixed pair. This proves (26).

Now on the full length $d$ word use $A_i=S_i-(\gamma+\lambda/2)i$ and take the future minima only up to $m$. On $G_m(K,1)$, $A_j\ge\lambda j/2-K-j^{3/4}$, so $b_N\ge\lambda N/3$ for large $N$. As in §4.2, (26) gives a fixed positive fraction of indices $1\le i<N$ with $A_i=b_i$. At each of them
$$
 B_m-B_i\le W_i/[3(2^{\lambda/2}-1)],\qquad B_d-B_m\le 2^{-c_6d}\le W_i
$$
by choosing $C_8$ large in terms of $c_6$. Thus $B_d\in U_{i,n}$ for at least a fixed positive fraction of the $N$ indices with a fixed enlarged $L$. The slope cap holds by $3N\le n$. Equations (17), (19) again give a cover of at most $C_a/\eta_n$ cells carrying probability $1-o(1)$. This proves the lower bound, also for a ball around the sampled point.

### 6.5. Binary conditions

For $Q=2^p M$ with $M$ odd, write the required class as $x=2^p z+b_0,\ 0\le b_0<2^p,\ z\equiv b_1\bmod M$. Use IC (29) with $e=u_p(b_0),\ v=T^p b_0$. The intermediate starts $3^e z+v$ form exactly one class modulo $3^e M$ with clocks $k'=k-p,\ d'=d-e$. Their correction differs from the original one by a fixed translation, independent of $z$. The step of the mesh is unchanged,
$$
 (3^e M)3^{d-e}2^{p-k}=w .
$$
For $p=O(\log d)$ and $M=3^j$ in the stated range the new exponent remains logarithmic. In the mixed version $p=O(\sqrt d)$ keeps the new clocks central with an enlarged constant, $d'\sim d$, and $3^e M$ remains admissible on decreasing $\kappa$. Since all mesh estimates allow translations, this proves (4).

## 7. Consequence for nearby starts with the same first arrival

Write $R=4/3$. In the slice of first arrivals to 1 at exactly $2d$ shortcuts and $d$ odd inputs, the number of ordinary steps is $3d$. This slice is exactly $T^{2d-2}x=4,\ u_{2d-2}(x)=d$ for large $d$, and $B^{(d)}=4(1-x/R^d)$. Condition on any of the allowed residue classes $r\bmod Q$, and choose $x$ uniformly in that slice and class. For $1\le H=o(R^d)$, (4) gives
$$
 \#\{x':|x'-x|\le H,\ x'\equiv r\bmod Q,\ x'\text{ has the same two first-arrival clocks}\}
 \asymp_{\mathbb P}
 1+\frac H Q\sqrt{\frac{\log_2(R^d/H)}d}.
 \tag{27}
$$
Use the ball version of (4) at the two adjacent dyadic lengths around $4H/R^d$, and multiply by the size of the slice in the class. For $Q=1,\ H=R^{\beta d}$, $0<\beta<1$ fixed, the count has order $H$ in probability. This is a statement about neighborhoods of a **uniformly sampled member of the slice**. It is compatible with a global density of order $d^{-1/2}$ for that slice within its physical range.

These conclusions do not prove termination for any start outside the sets counted, or give a universal stopping-time bound.

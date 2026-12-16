# Simultaneous exact Collatz labels at translated inputs

16 December 2026 · Research manuscript

Write
$$
 \begin{gathered}
 T(2v)=v,\qquad T(2v+1)=3v+2,\qquad
 \mathscr L_k(X)=(u_k(X),T^kX),\\
 R=R(k,d)=2^k3^{-d},\qquad
 \pi_k(d)=2^{-k}\binom kd,\qquad
                      \lambda=4/3 .
 \end{gathered}
$$
The rule applies to all integers and $u_k$ counts odd inputs through $k$ steps. At $\mathscr L_k(X)=(d,a)$ the real coordinate is $y=X/R$. Use the measure $M_a$ of all visits at a fixed positive integer $a$ in this coordinate, as in [Integer clocks](integer-clocks.md), IC. We may also require first entry into a fixed finite set $E$ of positive integers through $a\in E$. The corresponding measure is denoted $\nu_{E,a}$, as in [All dates](all-dates.md), AD (2), after the change of coordinates from $B$ to $a-B$. All these measures are finite and atomless.

For $c>0$ put $\mathcal S_c\mu=c(y\mapsto cy)_*\mu$, and write $\tau_t$ for translation by $t$. Use the local period group
$$
 \mathcal V=\sum_{e\in\mathbb Z,\,b\ge1}\mathcal S_{3^{-e}}M_b,
 \qquad
 G=\{t:\mathcal V(E+t)=\mathcal V(E)
                       \text{ for all Borel }E,E+t\subset(0,\infty)\}.
$$
In the definition of $G$ both the set and its translate must lie in the positive half-line. For a finite family of positive measures $\bigwedge$ denotes their greatest common submeasure. Equivalently take the pointwise minimum of their densities relative to the sum.

## The joint formula

Fix $r\ge0$. For $0\le i\le r$ take positive roots $a_i$, integer offsets $j_i,e_i$ and real shifts $t_i$, with $j_0=e_0=t_0=0$. For each index independently specify a visit or a first entry as above. Write $\mu_i$ for $M_{a_i}$ or $\nu_{E_i,a_i}$ accordingly. Put
$$
 \begin{split}
     c_i&=2^{j_i}3^{-e_i},\qquad
     X_i=X+[t_iR],\\
     \mathcal A_i&=\{\mathscr L_{k+j_i}(X_i)=(d+e_i,a_i)
                  \text{ with the specified visit restriction}\}.
 \end{split}
$$
Here brackets round to nearest integer, with ties upwards. At the finitely many small $k$ where a length would be negative omit that $k$.

**Theorem 1.** As $k\to\infty$, uniformly on $|d-k/2|\le C\sqrt k$ for each fixed $C$, one has
$$
 \boxed{\displaystyle
     \frac1{R\pi_k(d)}
        \#\{X\in\mathbb Z:X/R\in J,\ \mathcal A_i\ (0\le i\le r)\}
         =\left(\bigwedge_{i=0}^r
                       \tau_{-t_i}\mathcal S_{c_i}\mu_i\right)(J)
                                     +o(1) .}                    \tag{1}
$$
The error is absolute, uniform over all intervals $J$ with arbitrary endpoints. If any $t_i\notin G$ the main term is zero. If all $t_i$ are in $G$ the error is uniform when they vary over compact subsets of $G$ in the topology of §1.

The same assertions hold for $X\equiv z\bmod Q$ on multiplying the left side by $Q$, uniformly for
$$
            Q=2^p Q_o,\quad Q_o\text{ odd},\quad
            0\le p\le p_*(k)=o(\sqrt k),\quad Q_o\le e^{\kappa k}
                                                                  \tag{2}
$$
and all classes $z$, with a sufficiently small fixed $\kappa>0$ depending on the list size. Each shift $[t_iR]$ for $i\ge1$ may be changed by a deterministic integer of magnitude at most $\exp(o(k))$, uniformly on each fixed such envelope. It may depend on the clocks and the class, and is fixed before sampling $X$.

For example in the case of two full visits, the total mass in (1) is positive precisely when $(y\mapsto wy+t')_*M_{a_0}$ and $M_{a_1}$ have a nonzero common part, where $w=3^{e_1}2^{-j_1}$ and $t'=w t_1$. Thus at a **specified** triple of slope, intercept and roots in this range, an intersection has a pointwise interpretation on every central pair of clocks. The restriction to these slopes for any overlap is [Affine intersections](terminal-affine.md), TA (1). For a first visit to $1$ the shortcut and ordinary dates in (1) are $k+j_i$ and $k+d+j_i+e_i$, respectively.

The proof uses [A binary criterion](terminal-shift-criterion.md), TSC, and hence its inputs including [Shift boundary](terminal-shift-boundary.md). We use the mutually singular pieces of [Real correction measures](terminal-density.md), TD (1), [Shift energy](terminal-shift-energy.md), TSE (38), and [Joint projection](joint-projection.md), JP (12). We recall the topology of [Translation periods](terminal-periods.md), TP, and give an equivalent binary metric. The new inputs are paper proofs without formal verification or external review. The statements apply regardless of the existence of a nonzero period or of integer orbits avoiding one.

## 1. A strong topology given by the binary experiments

Let $N_i,I_i,\epsilon$ be as in TSC, so $N_i=2^{\lceil(1+\epsilon/8)^i\rceil}$ and $\epsilon=10^{-10}$. Use the series of TSC (4), denoting its terms by $D_l(t)$ at $l=N_i$. For clarity put
$$
  R_l'=2\lfloor l^{1-\epsilon}/2\rfloor,\qquad
  q_l=l-R_l',\qquad J_l=\lceil\sqrt l\log l\rceil .
$$
For each $|j|\le J_l$ the function
$$
    F_{l,j}(U)=
       \exp\!\left(-\frac{(2j+2u_{q_l}(\lfloor U\rfloor)-q_l)^2}
                          {2R_l'}\right)
$$
is periodic with period $2^{q_l}$. Take the $L^2$ norm with respect to uniform real probability on a period. Define
$$
 \begin{split}
 \overline D_l(t)&=\frac1{\sqrt{R_l'}}\sum_{|j|\le J_l}e^{-6j^2/l}
         \left\|F_{l,j}(\cdot+t R(l,l/2-j))-F_{l,j}\right\|_2^2,\\
 d_G(s,t)&=|s-t|+
          \left(\sum_i \overline D_{N_i}(s-t)\right)^{1/2}.
 \end{split}                                                      \tag{3}
$$
The starting index can be taken large enough for $R_l'>0$. We refer to the topology induced by $d_G$ on $G$ as the strong topology.

**Lemma 2.** The metric in (3) is complete and separable on $G$. Its topology is that of ordinary convergence together with convergence in total variation of the translates of every finite positive $\mu\ll\mathcal V$. For $K\subseteq G$ compact in this topology,
$$
 \begin{split}
     &\sup_{t\in K}\sum_{i\ge h} D_{N_i}(t)\longrightarrow0,\\
     &\sup_{\substack{t\in K\\ |j|\le B\sqrt n}}
             \frac{g([t\lambda^n3^j])}{\sqrt n}
                                  \longrightarrow0
                                \qquad(B<\infty),               \tag{4}
 \end{split}
$$
where $g(A)=\lim_m\mathbb E|u_m(X+A)-u_m(X)|$ on fair low bits. In particular $t\lambda^{-m}\to0$ strongly for each $t\in G$.

**Proof.** The integer difference of the two floor inputs in (3) is the shift in TSC (4) up to one, conditionally on the fractional part of $U$. By [Return estimates](shift-entrance.md), SE (13), the two possible shifted inputs give different labels at $q_l$ with probability $O(q_l^{-1/2})$. Hence
$$
    |\overline D_l(t)-D_l(t)|\ll
                     \sqrt{l/R_l'}\,q_l^{-1/2}
$$
uniformly. This error is summable over $l=N_i$. By TSC, finiteness of the series at $t$ is equivalent to $t\in G$.

The metric embeds $G$ isometrically in the direct sum of the real line and a separable Hilbert space, using the sum of the two norms. The Hilbert component has coordinates the translated differences in (3) multiplied by the square roots of their weights. Translation invariance of each $L^2$ norm gives the distance formula. The graph is closed since each coordinate is norm continuous on the real line. This proves completeness and separability. The first limit in (4) follows by uniform approximation of a compact subset of the direct sum by its finite projections, and the summable error.

Here is a verification of the comparison with total variation. If $G=\{0\}$ there is nothing to show. Otherwise take a positive $u\in G$. As in TP §2 extend $\mathcal V$ to the line by repeating its restriction to $(0,u]$ with period $u$. The resulting $\sigma$-finite measure $\mathcal V'$ is invariant under $G$, by moving bounded pieces and their translates far enough to the right by the same multiple of $u$. It is singular to its translate by every $v\notin G$. In fact an overlap would give two pieces shifted to the positive half-line admitting an overlap at $v+nu$ for some integer $n$. Decompose the pieces into the original scaled measures. Undoing the scales gives a nonzero affine overlap with intercept $3^e(v+nu)$, contrary to TSC and the module property.

Take a probability $\nu$ equivalent to $\mathcal V'$. The metric $|s-t|+\|\tau_s\nu-\tau_t\nu\|_{\rm TV}$ is also complete and separable on $G$. Indeed the translated densities give an embedding into $\mathbb R\times L^1(\mathcal V')$. In a convergent sequence in this product the limiting density represents the translate at the limiting real parameter by weak continuity. This translate is absolutely continuous with respect to $\mathcal V'$, so the preceding singularity assertion puts the parameter in $G$. The corresponding graph is closed. The same topology results if one tests all finite $\mu\ll\mathcal V'$ by approximation of their densities relative to $\nu$ by continuous functions of compact support. Testing just the measures on the positive half-line suffices since one can translate bounded pieces of the line into it by multiples of $u$.

The two metric topologies agree. The graph of the identity between them is a closed subgroup of the product, since both metrics imply ordinary convergence. Both projections of the graph are continuous open surjections. To recall the open mapping argument for these complete invariant metrics, the image of any identity neighborhood has closure containing a neighborhood of zero by a countable cover by translates of a smaller neighborhood, Baire's theorem and taking differences. Given any identity ball in the domain, take successive balls whose radii sum to less than its radius. For each, take a target neighborhood of zero inside the closure of its image, with radii tending to zero. Starting inside the first target neighborhood, approximate the point successively by images of elements of the successive domain balls so the residual lies in the next neighborhood. The domain series converges inside the given ball and maps to the target point. This proves openness. TSC (2) now gives the assertion on $t\lambda^{-m}$.

For the second limit in (4), the pointwise assertion for fixed $t$ is TSE (38) under the overlap given by TSC. For fixed $B$ let $f_n(t)$ denote the maximum in that line at $t$. For a difference of parameters the triangle inequality for $g$ gives
$$
         f_n(t-s)\le f_n(t)+f_n(s)+O(n^{-1/2}),
$$
with the last term due to bounded rounding, and likewise for addition. The bound for a unit change follows from SE (13). Given $\delta>0$, the Borel sets $\{t\in G:\sup_{n\ge n_0} f_n(t)\le\delta\}$ cover $G$ as $n_0$ increases. One is nonmeagre. Its difference set contains a neighborhood of zero, since a nonmeagre Borel set is comeagre on some nonempty open set up to a meagre exception, and small translates of that open set intersect it. Thus all sufficiently late $f_n$ are bounded by $3\delta$ on a common neighborhood of zero. Cover a compact $K$ by finitely many translates of this neighborhood and use pointwise convergence at their centers. This proves (4). $\square$

## 2. Tightness at a prescribed pair of clocks

At this stage the initial root is a fixed $a$, the visit is unrestricted, and there is no initial congruence. Use the finite measure on starts
$$
        \mathbb P_{k,d,a}(X)=
            \frac{{\bf1}_{\mathscr L_k(X)=(d,a)}}{R\pi_k(d)} .
$$
Its image under $X\mapsto X/R$ converges to $M_a$ by IC (1), uniformly on the stated central band. All its locations satisfy $0<X/R\le a$. For $s\in\mathbb R$ consider $Y=X+[sR]$, and the relative label
$$
        L_s=(u_k(Y)-d,T^k Y)\quad(Y>0),\qquad
        L_s=\partial\quad(Y\le0).
$$
Here $\partial$ denotes a single additional label. Nonpositive inputs cannot reach a positive integer under $T$, and positive inputs stay positive.

**Lemma 3.** Let $s_k\in G$ tend strongly to $s\in G$. For a compact interval $J\subset(0,\infty)$ of positive length with $J+s\subset(0,\infty)$, and $\mathcal B_A=\{(e,b):|e|\le A,\ 1\le b\le2^{3A}\}$,
$$
   \lim_{A\to\infty}\liminf_{k\to\infty}
       \mathbb P_{k,d,a}\{X/R\in J,\ L_{s_k}\in\mathcal B_A\}
                                =M_a(J)                         \tag{5}
$$
along every sequence $|d-k/2|\le C\sqrt k$. Thus no mass escapes among the positive labels on such an interval.

### 2.1. An initial cut without averaging the top count

Use TSC (13)–(17) with regularity constant $K_0$ fixed, allowing $s_k$ to vary. The long transition TSC (14) also holds at an odd starting length with even new length. In fact $j=k/2-d$ is then half-integral. All projected counts remain integral, and $2j+S_{k-l}$ is of the required parity for $p_l$ at new length $l$. No cut in TSC §3 requires even piece lengths.

Start at the prescribed $d$ and divide the lower bound by $\pi_k(d)\gg_C k^{-1/2}$. Choose the first new length $l$ uniformly from the even integers in $[k/3,k/2]$. Put $A_k=[s_k R]$ and use the fair pair $V,V+A_k$. From (4) we have
$$
                             g(A_k)=o(\sqrt k) .                \tag{6}
$$
For even $k$ take $n=k/2,\ j=n-d$ in (4). For odd $k$ take $n=(k-1)/2,\ j=n-d$ and the parameter $2s_k$. Both the convergent sequence with its limit and its double are compact in $G$.

The initial error term involving a gap in TSC (14), divided by $\pi_k(d)$, is bounded by a constant times the probability of a positive gap at $k-l$, since $p_l\ll k^{-1/2}$. For each departure of the fair pair the upper survival bound of [Shift capacity](shift-capacity.md), CA (10), summed over the endpoint, is $O(h^{-1/2})$ at age $h\ge1$. Sum over the comparison dates, then over departures. Averaging over $l$ gives $O(g_k(A_k)/\sqrt k)=o(1)$ by (6), since $g_k$ counts expected departures before $k$. The remaining power error still tends to zero after division.

After this first cut every count at any later retained length $b\le l$ has incoming coefficient at most
$$
                  \pi_{k-b}(d-d')/\pi_k(d)\ll_C 1 ,            \tag{7}
$$
where $d'$ is the target count there. This is the unrestricted binomial convolution. It is the reason a single initial cut suffices.

### 2.2. The remaining lengths

Let $i$ satisfy $N_i\le l<N_{i+1}$. Extend TSC (11) to these initial lengths using $L=N_{i+2}$ in its proof and $h$ uniform in $I_{i-1}$ as new length. We obtain, in the notation of that estimate,
$$
                \mathbb E_h B(l,h;s_k)
                   \ll D_{N_{i+2}}(s_k)+O(l^{-\eta}).            \tag{8}
$$
Indeed $\sqrt l\log l=o(\sqrt L)$, $L^{1-\epsilon/2}=o(N_{i-1})$, and $N_{i-1}\ge l^{1-\epsilon}$ for large $i$. The relevant strict inequalities are $(1-\epsilon/2)\alpha^3<1$ and $(1-\epsilon)\alpha^2<1$ with $\alpha=1+\epsilon/8$. These are the scale conditions of TSC (5)–(11). All constants there are uniform in $s_k$. The phase affects only the starting shifts, and the canonical reset has rounding error at most one.

From $h$ use independent uniform lengths in $I_{i-2},I_{i-3},\ldots,I_{i_0}$, with $i_0$ fixed and large. Denote the final length by $b_0$. By (7), TSC (18), (8) and TSC (11) for subsequent transitions, the normalized total error after the first cut is bounded in expectation by
$$
         C_{a,J,K_0,C}\sum_{v\ge i_0}
               (D_{N_v}(s_k)+N_v^{-\eta'})
$$
for some $\eta'>0$. This tends to zero uniformly in $k$ by the first line of (4). Here and in (8) the same argument works for any sequence in a fixed strongly compact set.

For $|d_0-b_0/2|\le C_0\sqrt{b_0}$ the unrestricted incoming coefficient is $\pi_{k-b_0}(d-d_0)/\pi_k(d)=1+o(1)$ by Stirling as $k\to\infty$ at fixed $i_0$. The accumulated loss from intermediate restrictions $|d'-b/2|\le J_b$ is at most $C_C\sum_{b\ge b_0}e^{-c\log^2 b}$ for large $b_0$ at fixed $C_0$. Indeed after bounding the incoming coefficient by (7), the lost contribution to a fixed bottom count is bounded by the binomial probability of the violation when reading $b-b_0$ fresh bits backwards from $d_0$. Sum over the possible intermediate lengths.

Take $A=2N_{i_0}$. On the bottom band, $J+s_k$ stays a positive distance above zero for all large $k$. The translated starting position is then positive and at most $C_{s,J}2^{b_0}$, and its final position is at most $(3/2)^{b_0}(C_{s,J}2^{b_0}+1)$. Thus $\mathcal B_A$ retains the entire bottom continuation of the first label. TSC (20) gives the unrestricted limit from below after letting $k\to\infty$, then $i_0\to\infty$, then $K_0\to\infty$ and $C_0\to\infty$. The initial normalization on the integer interval $RJ$ differs from the one here by $|J|$ and an exponentially small error after division by $\pi_k(d)$. The upper bound follows from IC (1). This proves (5). $\square$

## 3. Label partitions and simultaneous limits

By TD (1) choose disjoint Borel sets $C_{e,b}$ carrying $\mathcal S_{3^{-e}}M_b$ for all $e\in\mathbb Z$, $b\ge1$. Define the label function $\Lambda$ on the positive line by $\Lambda(y)=(e,b)$ on $C_{e,b}$ and extend it by $\partial$ at nonpositive points and on the unused null set. For $s\in G$ the latter null set is irrelevant at $y+s>0$ for $M_a$-almost every $y$, since $(\tau_s M_a)|_{(0,\infty)}\le\mathcal V$ by TSC (23).

**Theorem 4 (the joint label law).** For $s_1,\ldots,s_r$ in a strongly compact subset of $G$, write $\mathbf L=(L_{s_i})_{1\le i\le r}$, $\boldsymbol\Lambda(y)=(\Lambda(y+s_i))_{1\le i\le r}$. Then uniformly for these shifts and the central clocks,
$$
 \boxed{\displaystyle
    \sum_{\mathbf b}\sup_{J}
       \left|\mathbb P_{k,d,a}\{X/R\in J,\ \mathbf L=\mathbf b\}
        -M_a\{y\in J,\ \boldsymbol\Lambda(y)=\mathbf b\}\right|
                             \longrightarrow0 .}                \tag{9}
$$
The sum is over all tuples of labels, including $\partial$, and the suprema use all intervals. This gives total variation convergence of the label marginal. The spatial assertion uses intervals, since the finite starting distributions are atomic.

**Proof.** First take a sequence $s_k\to s$ strongly. For each fixed positive label $(e,b)$ any weak limit of the corresponding spatial submeasure is dominated by both $M_a$ and
$$
                         \tau_{-s}\mathcal S_{3^{-e}}M_b.        \tag{10}
$$
The second domination follows by injectivity of $X\mapsto X+[s_kR]$, IC (1) at the target $(k,d+e,b)$, the natural scale $3^{-e}R$ there and $\pi_k(d+e)/\pi_k(d)\to1$. It is supported, up to null sets, on $C_{e,b}-s$. For $\partial$, the spatial submeasure tends to $M_a|_{\{y+s\le0\}}$ by the sign criterion and the absence of atoms.

The complementary region $y+s>0$ can be exhausted up to arbitrarily small $M_a$-mass by compact intervals $J$ as in (5), since $y>0$ almost surely. The boundary at $y=-s$ has zero mass. Thus the positive labels are tight by Lemma 3. For finitely many coordinates the tuple is tight by the union bound. Along a subsequence take weak limits of the spatial submeasures at each fixed tuple. They sum to $M_a$ by tightness. By (10) each is carried by the appropriate intersection of translated label sets and half-lines. Those intersections are disjoint for distinct tuples, up to $M_a$-null sets. Hence each limit is exactly the restriction of $M_a$ to its intersection. The limits are unique. Atomlessness gives convergence uniformly on intervals for each tuple, and the label tails give the sum of the suprema.

To allow moving parameters also in the asserted limit, for each Borel label set $C$ we have
$$
            \int |{\bf1}_C(y+s_k)-{\bf1}_C(y+s)|\,dM_a(y)
                          \longrightarrow0 .
$$
Indeed approximate the indicator in $L^1(\tau_s M_a)$ by a bounded continuous function of compact support. Its integral error against $\tau_{s_k}M_a$ changes by $o(1)$ by Lemma 2. Ordinary convergence of the shifts handles the continuous function. Retain finitely many labels covering all but an arbitrarily small mass at the limit and use a union bound over coordinates. Thus the limit partitions themselves converge in the norm on the left of (9). Taking convergent subsequences in the compact parameter set proves uniformity. $\square$

For a prescribed tuple of positive labels the restriction in (9) is precisely
$$
          M_a\wedge\bigwedge_{i=1}^r
                          \tau_{-s_i}\mathcal S_{3^{-e_i}}M_{a_i}.
                                                                  \tag{11}
$$
In fact all the measures are restrictions of the same $\mathcal V$ where $y$ and the $y+s_i$ are positive, by the local symmetry and the disjoint carriers. The common part is their restriction to the intersection. This proves (1) for full visits on a common date and shifts in $G$.

If one fixed shift $s_i\notin G$, the two dominating measures in (10) are mutually singular by TSC Theorem 1 and the module property, after undoing the scale. Every spatial submeasure for a tuple containing that specified positive label therefore tends to zero in total mass. This proves (1) in this case as well.

## 4. Different dates and first entries

We first perform the reduction without congruences or changes to the rounded shifts. For a finite entry set $E_i$ let $m_i$ be the maximum of the **finite** positive first return times to $E_i$ from its members, taking zero for an empty list. Set $m_i=0$ for an unrestricted visit. Choose a fixed integer $w\le0$ so that
$$
             n=k+w,\qquad p_i=j_i-w\ge m_i\quad(0\le i\le r).
$$
Only existence of these finitely many constants is needed. In particular we need no procedure for deciding nonreturn to a finite set.

At the common date $n$ let $\mathcal P_i$ consist of the positive integers $b$ satisfying $T^{p_i}b=a_i$. For a first entry retain only those for which $T^s b\notin E_i$ for $0\le s<p_i$. Each family is finite since every point has at most two immediate predecessors. These restrictions are exact. If there was an earlier entry, the **last** earlier visit to $E_i$ is followed by a positive first return in at most $m_i$ steps. It must therefore be in the discarded segment, including its left endpoint. This also covers periodic roots and $p_i=0$.

Write $v_i(b)=u_{p_i}(b)$. In the real coordinate we have
$$
       \mu_i=\sum_{b\in\mathcal P_i}
                    \mathcal S_{3^{v_i(b)}2^{-p_i}}M_b .         \tag{12}
$$
Indeed split the single-root counts at this common earlier date. A target with length $k'$ and count $d'$ has predecessor length $k'-p_i$ and count $d'-v_i(b)$. The ratio of the two physical scales is $3^{v_i(b)}2^{-p_i}$ and the ratio of binomial probabilities tends to one on central bands. Apply IC (1) to the predecessors and IC (1) or AD (2) to the target. This proves (12) on intervals and hence on Borel sets. For fixed $i$ its summands are mutually singular by TD (1) at time difference zero, after cancelling their common factor of $2^{-p_i}$.

Fix a tuple $b_i\in\mathcal P_i$, abbreviating $v_i=v_i(b_i)$. The start $X$ now has label $(d-v_0,b_0)$ at time $n$. The relative counts for the other starts are $e_i-v_i+v_0$. Put
$$
     c_*=2^w3^{v_0},\qquad R'=R(n,d-v_0)=c_*R .
$$
The shifts are exactly $[(t_i/c_*)R']$, and the spatial interval is $J/c_*$. Multiplication by any element of $2^{\mathbb Z}3^{\mathbb Z}$ is a homeomorphism of $G$. It is an automorphism by the module property and its graph is closed by ordinary real continuity, so the open mapping argument of Lemma 2 applies. This preserves the compactness condition and membership or nonmembership in $G$.

Apply the common-date result and return to the normalization of (1). Since $\pi_n(d-v_0)/\pi_k(d)\to1$ uniformly, this applies $\mathcal S_{c_*}$ to the common part. Positive rescaling and bijective pushforward commute with taking a common part. The contribution of the tuple is therefore
$$
        \left(\bigwedge_{i=0}^r
             \tau_{-t_i}\mathcal S_{2^w3^{v_i-e_i}}M_{b_i}
              \right)(J)+o(1).                                 \tag{13}
$$
For each $i$, $2^w3^{v_i-e_i}=c_i3^{v_i}2^{-p_i}$. In taking densities of all these measures relative to their finite sum, at most one density per $i$ is positive almost everywhere by the disjointness in (12). The minimum of the sums over $b_i$ is consequently the sum over tuples of the minima. Summing (13) gives (1), also if one family is empty. The nonmembership assertion holds termwise.

## 5. Congruences and perturbations of the shifts

We prove a comparison at one common date, uniform even in arbitrary integer shifts. It will give the last assertions of Theorem 1 by §4 and extend (9).

For an integer vector $\mathbf A=(A_i)_{0\le i\le r}$ with $A_0=0$, form $\mathbf L(\mathbf A)$ as in §2 using inputs $X+A_i$, $1\le i\le r$. Let $\mathcal N_{Q,z,\mathbf A}(J)$ be the measure on label tuples obtained by assigning mass $Q/(R\pi_k(d))$ to each such tuple for every integer $X$ satisfying
$$
                X\equiv z\bmod Q,\qquad X/R\in J,\qquad
                         \mathscr L_k(X)=(d,a).
$$
If $\mathbf A'$ also has $A_0'=0$ and $D=\max_i |A_i-A_i'|$, then
$$
 \boxed{\displaystyle
       \sup_J\|\mathcal N_{Q,z,\mathbf A}(J)-
                   \mathcal N_{1,0,\mathbf A'}(J)\|_{\rm TV}
                                     =o(1) }                    \tag{14}
$$
for the ranges in (2) and $\log(2+D)=o(k)$. The estimate is uniform on each such envelope. The norm sums absolute masses. No bound on the sizes of the common parts of the shifts is required.

### 5.1. The odd part of the class

First fix a bounded interval $J$ of positive length. Let $c\in[0,2^p)$ be the representative of $z$ modulo $2^p$ and write $X=2^p Z+c$. The interval for $Z$ has length $H=|J|R2^{-p}$, and the remaining condition is a single class modulo $Q_o$. At time $p$ the counts and positions are
$$
      h_i=u_p(c+A_i),\qquad
                     3^{h_i} Z+T^p(c+A_i).
$$
Choose $q=\lfloor c_2 k\rfloor$ with $c_2>0$ sufficiently small. Use JP (12) at delay $q$, exponent parameter $\omega=1/4$, $r+1$ branches and remaining length $k-p$. The $h_i$ are at most $p=o(\sqrt k)$, $H\ge2^{2q}$ for all large $k$, and $Q_o\le e^{\kappa_{\rm JP} q}$ on reducing $\kappa$ in (2). The count required on the first branch in the remaining steps is $d-h_0$, within $O_C(\sqrt k)$ of $(k-p)/2$. Every test of modulus at most one on the terminal tuple, multiplied by the required first-label indicator, can be read after this delay. Positivity is preserved in both directions along a path, so the extra state $\partial$ is read from the sign there too. As in JP extend the test by zero wherever the required first continuation fails.

In conditional expectations over $Z$ the cost of removing $Q_o$ is at most
$$
   C_{a,r}\frac{R(k-p,d-h_0)}{3^{h_0}H\sqrt{k-p}}q^{-\xi}
        \ll_{a,r,J} k^{-1/2-\xi},\qquad
              R(k-p,d-h_0)=R2^{-p}3^{h_0}.                     \tag{15}
$$
The cardinalities before and after removal are $H/Q_o+O(1)$ and $H+O(1)$. In the normalized sums both factors become $|J|/\pi_k(d)$ up to exponentially small errors, since $R=2^{(1-\gamma/2)k+O_C(\sqrt k)}$ with $\gamma=\log_2 3$. Thus the TV cost in (14) is $O_{a,r,J,C}(k^{-\xi})$ and we are left with just $c$ modulo $2^p$.

### 5.2. Changing the low bits and the offsets

Compare $X=2^pZ+c$ to $X'=2^p Z+c'$ with any $0\le c'<2^p$, using $\mathbf A'$ on the latter input. We may use the original interval for $Z$ throughout. Its endpoints move by at most one, at exponentially small cost after normalization. First use fair low $q$ bits of $Z$.

For a fixed $i$ compare the two branches after $p$ steps. Denote their counts in increasing order by $h_-\le h_+$ and the positions in that order by $U_-,U_+$. Write $j=h_+-h_-$. We have $U_+=3^j U_-+B$ for an integer $B$ independent of $Z$. In fact the powers on $Z$ cancel, and the affine identity with corrections between $0$ and $(3/2)^p$ gives
$$
    3^{-j}|B|\le 3^{h_-}2^{-p}
                 (|c-c'|+D)+2(3/2)^p .                         \tag{16}
$$
The lower position has an odd coefficient on $Z$. By [Translation law](terminal-shift-law.md), TSL (5), the probability that some pair, including the first pair, has different total counts or different positions at $p+q$ is at most
$$
            C_r\frac{p+\sqrt{1+p+\log(2+D)}}{\sqrt q}=o(1).
                                                                  \tag{17}
$$
This disagreement is determined by the low $q$ bits of $Z$. Indeed if the total counts coincide, the remaining high-bit coefficients in the positions are identical, so equality of positions is already decided. The actual distribution of these low bits differs from the fair law by $O(2^q/H)$ in total variation.

It is essential to retain the price of the exact first label **on** the disagreement. For any fixed low $q$ bits, in either version let $u$ be the first count through $p+q$. As the remaining integer varies, the first position runs through a class of step $3^u$. By JP (13), equivalently TSL (11), the conditional probability of the required first label in that version is at most
$$
      C_a\frac{R(k-p-q,d-u)}{3^u\sqrt{k-p-q}}\,
                        \frac{2^q}{H}\ll_{a,J} k^{-1/2}.         \tag{18}
$$
Here $R(k-p-q,d-u)=R2^{-p-q}3^u$. Choose $c_2$ small enough also for the linear count tolerance and the modulus bound in JP (13) for **every** $0\le u\le p+q$. No conditioning on a terminal event was used to prove (17).

Off the disagreement the tests are identical. On it bound their absolute difference by the sum of the two first-label indicators. Multiplying (17) by (18) before summation gives $o(k^{-1/2})$ in expectation, hence $o(1)$ in the normalized sums. Averaging over uniform $c'$ gives exactly the unrestricted normalized sum with shifts $\mathbf A'$ after restoring the endpoints. This proves (14) for each fixed interval of positive length.

### 5.3. Intervals and all labels

Both measures in (14) live on $0<X/R\le a$. For each fixed interval the total mass of the second tends to $M_a(J)$ independently of the shifts. The same follows for the first by the comparison just proved. Partition $[0,a]$ using a fixed finite grid whose closed cells have arbitrarily small $M_a$-mass. Such a grid exists by atomlessness. Any interval is approximated by one with grid endpoints at a cost bounded by the total masses of at most two boundary cells in both laws. This proves (14) uniformly for all intervals, including intervals of zero length.

In (9) take $A_i'=[s_iR]$. The unrestricted tuple laws are uniformly tight over the compact parameter set. Indeed this follows by taking convergent subsequences in the proof of Theorem 4. By (14) on the full interval the same holds for the restricted tuple laws. First retain a fixed finite set of tuples. For each the supremum over intervals is controlled by (14). For the rest the sum of suprema is bounded by the two total tail masses. This proves (9) with $\mathbb P_{k,d,a}$ restricted to a class and multiplied by $Q$, with the stated perturbations of all nonreference shifts.

For (1) a single tuple in (14) suffices, even if some shift is outside $G$. The reduction in §4 preserves the class of $X$ and all perturbations, and changes the length by a fixed integer. Decrease $\kappa$ once to allow for this change at large lengths. This finishes the proof of Theorem 1. $\square$

## 6. A characterization by coincidence on exact dates

Suppose a fixed visit or first entry through $a$ has nonzero measure $\mu$. For example this holds for every first visit to one positive root prime to three by AD §1. Sample an integer $X$ uniformly among those attaining this event at the exact clocks $(k,d)$, in any class (2). The sample is nonempty for all large $k$ by (1) with $r=0$. In the following assertions $C$ and the envelopes for (2) and the perturbations are fixed, and the probabilities are uniform in the central band and these choices of class and perturbation.

**Corollary 5.** Let $t$ be real. The following two alternatives are exhaustive.

* If $t\in G$, then for **every** sequence of positive integers $m(k)\to\infty$, and
$$
             Y=X+[t\lambda^{-m(k)}R(k,d)]+D_k,\qquad
                        \log(2+|D_k|)=o(k),                     \tag{19}
$$
the probability that $Y$ attains the same event at the very same clocks tends to one.
* If $t\notin G$, there exists a sequence $m(k)\to\infty$, which can be chosen below any prescribed divergent positive integer bound for all large $k$, such that the probability of **any fixed finite list** of possible labels $(u_k(Y)-d,T^kY)$ with positive endpoint tends to zero. Also $\Pr(Y\le0)\to0$.

For the first assertion $s_k=t\lambda^{-m(k)}\to0$ strongly by Lemma 2, so the sequence together with zero is strongly compact. Apply (1) with two copies of $\mu$ and divide by the single-event asymptotic. The resulting probability is
$$
     \frac{\|\,\mu\wedge\tau_{-s_k}\mu\,\|}{\|\mu\|}+o(1)
             =1-\frac{\|\,\mu-\tau_{-s_k}\mu\,\|_{\rm TV}}
                          {2\|\mu\|}+o(1).                       \tag{20}
$$
Here $\mu\le M_a\le\mathcal V$, and the TV term tends to zero by Lemma 2.

For the second assertion fix $m$ first. The module property gives $t\lambda^{-m}\notin G$. By (1), even allowing unrestricted visits on the second input, the probability of a relative label in $\mathcal B_m$ tends to zero. Choose increasing cutoffs $k_m$ so that for $k\ge k_m$ this probability is below $1/m$ uniformly and the prescribed bound is at least $m$. Use $m(k)=m$ on $[k_m,k_{m+1})$. The sets $\mathcal B_m$ exhaust the positive labels. The normalized size of the added shift tends to zero, and the conditional law of $X/R$ tends to $\mu/\|\mu\|$ with no atom at zero. This proves the sign assertion. $\square$

For first arrivals at $1$, the agreement in this characterization means equality of both the shortcut and ordinary first-arrival times, since their difference is the odd count. Thus one may test just this pair of clocks, even just $k=2d$ without a congruence or perturbation. The proof of the second alternative works on that subsequence too. The order of quantifiers matters. For every $t$, taking $m(k)$ sufficiently large makes the rounded shift zero throughout the band, and with $D_k=0$ the two starts then coincide. More generally (17)–(18) imply coincidence for subexponential perturbations alone. An arbitrary sequence of shifts tending to zero in the real topology need not have the conclusion of the first alternative. For any $t\notin G$ the second alternative furnishes such a sequence, and such parameters exist since $G$ has packing dimension zero.

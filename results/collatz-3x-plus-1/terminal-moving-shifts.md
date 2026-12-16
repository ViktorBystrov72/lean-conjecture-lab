# A test for agreement of exact Collatz clocks under arbitrary moving integer shifts

16 December 2026 · Research manuscript

Write $T(2v)=v,\ T(2v+1)=3v+2$, let $u_k(X)$ be the number of odd inputs through $k$ steps, and put
$$
         \mathscr L_k(X)=(u_k(X),T^kX),\qquad
         R=R(k,d)=2^k3^{-d},\quad
         \pi_k(d)=2^{-k}\binom kd,\quad
         \sigma=1-\tfrac12\log_2 3 .
$$
Fix a positive root $a$. Let $\mathcal A_{k,d}$ be the set of positive integers with $\mathscr L_k(X)=(d,a)$, optionally requiring first entry into a fixed finite set $E$ through $a$ at that date. Assume its limiting measure $\mu$ in the coordinate $X/R$ is nonzero. This is $M_a$ or $\nu_{E,a}$ of [Joint labels](terminal-joint-labels.md), TJ. In particular the first arrival at 1 is allowed. Fix $C<\infty$, and take any sequence
$$
                 k\to\infty,\qquad |d-k/2|\le C\sqrt k .
$$
The set has size $(\|\mu\|+o(1))R\pi_k(d)$, by [Integer clocks](integer-clocks.md), IC (1), and [All dates](all-dates.md), AD (2). For an arbitrary integer $A=A_{k,d}$ define
$$
      e_{k,d}(A)=\Pr_{X\ {\rm uniform\ on}\ \mathcal A_{k,d}}
                                \{X+A\notin\mathcal A_{k,d}\}.
$$
In particular at the first arrival at 1 we test both exact dates, shortcut and ordinary, since the latter is $k+d$.

**Theorem.** Take the independent increments of [Random products](terminal-renewal.md), TR (1), and write $H_j,X_j$ for their partial sums, independently of the start in the definition of $e_{k,d}$. Thus $H_0=X_0=0$ and with $p_n(v)=2^{-n}\binom n{(n+v)/2}$ on its support the law is
$$
        \Pr(\Delta H=n,\Delta X=v)=(v/n)^2p_n(v)^2
                                      \qquad(n\ge1).
$$
For $s\in\mathbb R$ put
$$
     b_s(I)=\Pr\{\exists j\ge1:\ H_j\in I,\,
                     \|s\,2^{H_j}3^{(X_j-H_j)/2}\|>1/16\},
$$
where $\|\cdot\|$ denotes distance to the integers. With $s=A/R$ the exact criterion is
$$
       \boxed{\displaystyle
       e_{k,d}(A)\longrightarrow0
          \quad\Longleftrightarrow\quad
       s\longrightarrow0\quad\text{and}\quad b_s([1,k])\longrightarrow0 .}
                                                                    \tag{1}
$$
Each finite probability on the right can be computed by the triangular recursion of TR §7.2. In particular the criterion uses only a bounded range of the product experiment, and the shifts need not come from one fixed real parameter. In the case of agreement with probability tending to one, all fixed nonzero visit and first-entry measures have the same conclusion at the same $k,d,A$.

The left side can also use a uniform $X\in\mathcal A_{k,d}$ in any single prescribed class modulo $2^p Q$, $p=o(\sqrt k)$, $Q$ odd and $Q\le e^{\kappa k}$ with $\kappa>0$ sufficiently small. The shifted input must meet the same visit condition, with no requirement on its class. An arbitrary deterministic change of $A$ by $\exp(o(k))$ or less in magnitude has no effect on convergence in (1). The conclusions hold along any sequences in these ranges.

**Relation to earlier results.** For a fixed $t$ in the local period group of TR, TJ (19) already gives agreement for $A=[t(3/4)^{m(k)}R]$ at every $m(k)\to\infty$. Here $[\,\cdot\,]$ means nearest integer with ties upwards. For any particular sequence of moving parameters, (1) gives both directions whether or not they are local periods. For a fixed integer pair the article does not decide coincidence of a given pair of starts. The assertion is about proportions among starts meeting the first event.

We use TR, TJ, [Shift energy](terminal-shift-energy.md), TSE, [A binary criterion](terminal-shift-criterion.md), TSC, [The critical Gaussian test](terminal-shift-boundary.md), SB, and [Weighted capacity](terminal-weighted-capacity.md), WC. For the projection we also use [Joint projection](joint-projection.md), JP (12), and [Translation law](terminal-shift-law.md), TSL §4.1. The inputs include the two-sided excursion comparison in [Shift capacity](shift-capacity.md), CA. These are manuscript proofs, without a claim of external review or formal verification. No assumption is made about the orbits of all positive starts.

## 1. Reductions and a finite collection of ranges

All proportions in the proof can first be taken without congruences or perturbations. Indeed TJ (14) compares uniformly the normalized joint laws with and without these restrictions, using any integer shift on the second branch. To include a first entry, use the common earlier date in TJ §4, with both date offsets zero. A visit to $E$ preceding the terminal visit, if any, has a last such occurrence at most $m_E$ steps earlier, where $m_E$ is the maximum of the finite positive first return times from members of $E$, or zero for an empty list. Thus the reduction uses only finitely many predecessor labels and a fixed change of the date. The normalizing factors change by bounded ratios, and the denominator tends to positive mass after normalization. Applying TJ (14) to each term and decreasing $\kappa$ if needed gives an $o(1)$ error in the probability. This argument requires no compactness assumption on the shifts. It also shows nonemptiness of the restricted sample for large $k$.

Without these restrictions the event $\mathcal A_{k,d}$ is a finite set in $(0,aR]$, by nonnegativity of the additive correction. Its uniform law $\nu_k$ satisfies
$$
                 \|\tau_A\nu_k-\nu_k\|_{\rm TV}=2e_{k,d}(A),    \tag{2}
$$
with translation acting on the original integer coordinate. The laws of $X/R$ converge weakly to $\mu/\|\mu\|$. Thus agreement implies $s\to0$. Indeed $|s|>a$ gives disjointness, and a nonzero finite limit along a subsequence would give a nonzero period of a finite nonzero measure on the line. Henceforth $s\to0$.

Use the lengths of TSC, with
$$
        \epsilon=10^{-10},\qquad \alpha=1+\epsilon/8,\qquad
                     N_i=2^{\lceil\alpha^i\rceil}.
$$
Start at sufficiently large indices for $2N_{i-1}<N_i$. The following estimate will allow sums of probabilities without a factor for the number of ranges. If $b_s([1,k])\to0$, then
$$
                \sum_{i:N_{i-1}\le k}
                    b_s([N_{i-1},N_i]\cap[1,k])=o(1).           \tag{3}
$$
The same is true for the ordinary dyadic blocks in TR (23). To see it, discard sites $(H,x)$ with $|x|>\sqrt H\log^2 H$ above an initial cutoff $M$, at total cost $o_{M\to\infty}(1)$ by TR (7). The count of retained hit blocks above $M$ has second moment $O(B+B^2)$ for mean $B$, by TR (8) for the wide ranges or TR (25) for dyadic ones. The estimates hold for subsets of the blocks, including a truncated last block. By Cauchy–Schwarz,
$B^2\le C b_s([1,k])(B+B^2)$, giving $B=o(1)$. The bounded initial ranges cost $o(1)$. Send $M$ to infinity.

## 2. Sufficiency

### 2.1. One prescribed starting count

For $r$ steps set $g_r(A)=\mathbb E|u_r(V+A)-u_r(V)|$ on fair bits. Suppose the right side of (1). We claim
$$
                                g_k(A)=o(\sqrt k).              \tag{4}
$$
Let $x_0=k-2d$, so $|x_0|\le2C\sqrt k$, and $A=s2^k3^{(x_0-k)/2}$ exactly. In the sign lattice of TR, take the marks
$$
                       \|s2^H3^{(x-H)/2}\|>1/16,
             \qquad x\equiv H\bmod2 .
$$
For any $D\le k$, TSE (49)–(50), or directly CA (7)–(8) on the path starting at $x_0$, gives
$$
        g_D(A)\ll 1+
          \sum_{v=0}^D\sum_x p_v(x-x_0)\psi(k-v,x),
           \qquad G*\psi\le1 .                                 \tag{5}
$$
Here $G$ is the renewal visit kernel of TR (4), $*$ is forward convolution in the remaining length, and $\psi\ge0$ is supported on the marked sites of these levels. Indeed at elapsed time $v$ the phase is exactly $A3^{u_v}2^{-v}$. The reverse initiation probabilities of CA on this strip give the sum by the dual formula and the bound $G*\psi\le1$ because $G\le K$ for the kernel $K$ in CA. One may set $\psi=0$ outside reachable sites. The bound holds also at earlier starting levels $H>k$, by running the same reverse rule up to them with no further marks. This proof allows either parity of $k$.

Fix $0<\delta<1/4$ and put $D=\lfloor(1-\delta)k\rfloor$. On $v\le\delta k$, $p_v\ll\sqrt{1+\delta k}\,G_v$ by TR (4), so this part of the sum costs $O(\sqrt{\delta k}+1)$. On $\delta k<v\le D$ and $|x|\le B\sqrt k$ we have $p_v\ll_\delta k^{-1/2}$ and $G_{k-v}(x)\gg_{\delta,B}k^{-1}$ by Stirling. Restrict $\psi$ to that region and write $U$ for its mass. By (5) the energy in TR (26) of the restricted array is $O_{\delta,B}(kU)$. Therefore $U\ll_{\delta,B} k b_s([1,k])$, using the upper bound on the quotient by the hitting probability. This part costs $o_{\delta,B}(\sqrt k)$.

For the remaining spatial tails partition the integers into strips of width $\sqrt k$. Each has $\psi$-mass $O(k)$ on the indicated levels. In fact evaluate $G*\psi$ at length $2k$ and the nearest even position to the strip center. The kernel there is $\gg1/k$ for every site of that strip in the sum. The bound $p_v(x-x_0)\ll_\delta k^{-1/2}\exp(-(x-x_0)^2/(2k))$ thus gives a total $o_{B\to\infty}(\sqrt k)$ outside $|x|\le B\sqrt k$, with $C,\delta$ fixed.

The signed count gap on the final $k-D$ steps is a martingale with increments bounded by one. Thus $g_k(A)\le g_D(A)+\sqrt{k-D}$. First let $k\to\infty$, then $B\to\infty$, then $\delta\downarrow0$. This proves (4).

### 2.2. Passing through the remaining lengths

For the first cut use the proof of TJ §2.1 with our prescribed $k,d$ and shift $s$. Choose the new length $l$ uniformly among even integers in $[k/3,k/2]$. In TSC (14), valid with either top parity as in TJ, the gap charge after division by $\pi_k(d)$ is at most $C_C\Pr(u_{k-l}(V)\ne u_{k-l}(V+A))$. Averaging in $l$ makes this $O_C(g_k(A)/\sqrt k)=o(1)$ by CA (9)–(10), summing the survival probabilities over the possible ages of each departure. The power error is $o(1)$ after division. At every subsequent length $n\le l$ each incoming coefficient is at most $C_C$ by the unrestricted binomial convolution TJ (7).

If $N_i\le l<N_{i+1}$, choose the next length uniformly even in $[N_{i-1},2N_{i-1}]$. Continue with independent uniform even lengths in $[N_j,2N_j]$ for $j=i-2,\ldots,i_0$, stopping the iteration at $i_0$ fixed and large. For the first of these steps $N_{i-1}\ge l^{1-\epsilon}$ eventually since $(1-\epsilon)\alpha^2<1$. The proof of TR (14), (22) gives
$$
              \mathbb E_h B(l,h;s)
                     \ll b_s([N_{i-1},l])+O(l^{-1/3})            \tag{6}
$$
for $h$ the new length, with $B(l,h;s)$ as in TR §6. That proof needs only $N_{i-1}\ge l^{1-\epsilon}$ and $2N_{i-1}<l$. In the further steps apply the same bound with the corresponding lengths. All ranges on the right are in $[1,k]$ with bounded multiplicity in the partition of (3). By TSC (18) and the incoming coefficient bound, the total expected cost at fixed reverse regularity constant is $o(1)+O(\sum_{j\ge i_0}N_j^{-\eta})$ for some $\eta>0$, by (3).

For clarity we describe the terminal restriction in this use of TSC. Work on a fixed positive interval containing the possible positive scaled starts up to an arbitrarily small limiting mass, using the same interval at all transitions. For the first branch keep its label and, if required, the fixed last $m_E$ parity steps excluding earlier entries. For the second branch require the same terminal event. These bounded final tests can be retained in TSC (14). At every projection the labels at the delay still determine them, since the remaining length after the delay exceeds $m_E$ for large $i_0$. At a comparison of the two versions of the second branch, agreement after the extra short delay makes their entire final segments common. The error estimates use only the first full label. Equivalently both tests can be split at a common fixed earlier date as in TJ §4, retaining all compatible pairs of predecessors. We use the former description so the same $s$ occurs at every cut.

At the bottom the lengths and counts lie in a fixed finite set while $k\to\infty$, so $[sR(b_0,d_0)]=0$ for every retained bottom pair. The two starting integers there coincide. As in TJ §2.2 the incoming coefficient of each fixed central bottom count tends to one before the intermediate truncations, and their loss is bounded by $C_C\sum_{n\ge b_0}e^{-c\log^2 n}$ at a fixed bottom band width. The lower bound from the first event alone is now TSC (20) with $\mu$ in place of $M_a$. The unrestricted asymptotic for the first event is IC (1) or AD (2), and the loss of regularity is at most that for the unrestricted root. Let $k\to\infty$, then $i_0\to\infty$, then remove the regularity restriction and exhaust the bottom band. Exhausting the positive spatial interval gives the full mass $\|\mu\|$ for the two events together in the normalization $1/(R\pi_k(d))$. This proves sufficiency.


## 3. Keeping regular reverse paths under near coincidence

Assume $e_{k,d}(A)\to0$. In the rest of the proof measures on starts have normalization $1/(R\pi_k(d))$, before or after placing them at $y=X/R$. As in TSE §2, read the reverse letters $g_i$ of the trajectory from the terminal end. In forward order the parity word, after removing initial zeros, consists of runs $10^{g-1}$ of length $g$. Write
$$
     S_i'=g_1+\cdots+g_i,\qquad
     G_r(K)=\{|S_i'-2i|\le K+i^{3/4}\text{ for }1\le i\le r\}.
$$
This $G_r(K)$ is an event, distinct from the kernel $G$ of (5). On the inverse law from $a$ let $P_0$ be identically one for full visits, or the indicator excluding earlier entries in the fixed first $m_E$ reversed steps. For large $d$ it is a function of at most $m_E$ reverse letters. This restriction describes the initial event exactly by §1. The same holds on the infinite inverse law, because any positive backward visit to $E$ has a first such visit, at distance at most $m_E$.

On finite starts keep $G_d(K)$ in addition to $P_0$ and the exact label. Denote the resulting measure at $X/R$ by $\mu_k^K$. Let $\mu^K$ be the image in the real coordinate of the infinite inverse law restricted by $P_0 G_\infty(K)$. Fix $K$ large enough that
$c_K:=\|\mu^K\|>0$, possible by TSE §2. We will use this **fixed** restriction for both translated copies.

### 3.1. The range of accurate smoothing

Put $B=\lfloor k^{1-\epsilon/10}\rfloor$. For some $\eta_0>0$,
$$
 \sup_{\substack{|f|\le1\\\operatorname{Lip}(f)\le2^{\sigma B}}}
     \left|\int f\,d\mu_k^K-\int f\,d\mu^K\right|
                                       \ll_{a,C,K} k^{-\eta_0}.  \tag{7}
$$
The small absolute power here need not dominate $\epsilon$.

Indeed truncate both real coordinates to
$y_B=a-\frac13\sum_{i=1}^B3^i2^{-S_i'}$. On either regular path the error is at most $C_K2^{-2\sigma B+B^{3/4}}$ as in TSE §3.1. The initial even run does not affect this inverse expression. For the prefix weight $P=P_0 f(y_B)$, apply TSE (10) with $d_0=2B$. Since $d_0=o(k)$ and $B\le d_0-3d_0^{4/5}$ eventually, the normalized finite expression, up to a negligible error, is
$$
                \sum_S\rho_{d_0}(P)(S)
                               \frac{\pi_{k-S}(d-d_0)}{\pi_k(d)} .
$$
Here $\rho_{d_0}$ denotes the legal inverse weights with regularity at depth $d_0$, grouped by their total $S$. We may discard $|S-2d_0|>\sqrt{d_0}\log d_0$ at any inverse power cost by TSE (9), since $|\rho_{d_0}(P)|\le\rho_{d_0}(1)$. This averaging is needed for $B$ close to $k$ in exponent. The deterministic $O_K(d_0^{3/4})$ bound alone would not suffice. On the retained band Stirling gives uniformly
$$
         \frac{\pi_{k-S}(d-d_0)}{\pi_k(d)}
             =1+O_C\!\left(\sqrt{d_0/k}\log d_0+
                                     (d_0/k)\log^2 d_0+k^{-1/2}\right).
$$
The powers follow from $d-d_0-(k-S)/2=d-k/2+(S-2d_0)/2$. TSE (8) identifies the sum without the ratio with the infinite prefix integral up to any inverse power. This proves (7), for example with $\eta_0=\epsilon/40$.

### 3.2. Removing a possible discrepancy of the restrictions

We claim
$$
                         \|\mu_k^K-\tau_{-s}\mu_k^K\|_{\rm TV}=o(1).
                                                                    \tag{8}
$$
Let $\mu_k$ be the finite measure without $G_d(K)$. It converges weakly to $\mu$ and satisfies (8) without superscripts by (2) and convergence of the total masses. By [Separation of real measures](terminal-density.md), TD (1) and its inverse uniqueness assertion, $\mu^K$ is a restriction of $\mu$ to a Borel set $D_K$ up to a null set. Indeed the whole infinite inverse word is measurable from the coordinate almost everywhere. On the finite starts the good-word indicator is a function $I_k$ of $X/R$, so $\mu_k^K=I_k\mu_k$. For any compactly supported continuous $0\le f\le1$,
$$
       \int|I_k-f|\,d\mu_k
        =\int(1-f)\,d\mu_k^K+\int f\,d(\mu_k-\mu_k^K)
             \longrightarrow\int|{\bf1}_{D_K}-f|\,d\mu ,
$$
using (7) and weak convergence. Choose such $f$ with arbitrarily small last integral. The measures $f\mu_k$ satisfy (8) by uniform continuity, bounded masses, $s\to0$ and the assertion for $\mu_k$. Approximation proves (8). No uniform regularity parameter tending to infinity with $k$ is required.

## 4. Necessity at lengths comparable with the physical clock

Take $r=2\lfloor k^{1-\epsilon}/2\rfloor,\ q=k-r$. For a fair pair $V,V+A$ set
$$
      x_0=k-2d,\qquad
      Y_v=x_0+2u_v(V)-v,\qquad
      Z_v=x_0+2u_v(V+A)-v,\qquad f_r(x)=e^{-x^2/(2r)} .
$$
Both coordinates have parity $k-v$ modulo two. They start together at $x_0$.

### 4.1. The two exact terminal conditions

For every bounded test $\varphi$ of the two counts at $q$, of modulus at most one, the following formulas hold. On the left evaluate the counts on $X,X+A$ with $X=Ry$, using the indicated lattice measures. On the right evaluate the same test on $V,V+A$ in fair low bits. Then
$$
 \begin{split}
       \int\varphi\,d\mu_k^K
         &=\frac{c_K}{\pi_k(d)}\mathbb E[\varphi\,p_r(Y_q)]+o(1),\\
       \int\varphi\,d\tau_{-s}\mu_k^K
         &=\frac{c_K}{\pi_k(d)}\mathbb E[\varphi\,p_r(Z_q)]+o(1).
 \end{split}                                                       \tag{9}
$$
The errors are uniform over these tests. The second identity is the first one with the target branch exchanged and the offset negated. The reference variable in the fair pair can be shifted by any fixed integer. In particular the potentially translated negative starts in the second formula cause no restriction on the other branch.

Here are the details for the first identity. Use the full sum over the target starts, with coefficient $1/R$ before the normalization by $\pi_k(d)$. Change $G_d(K)$ to $G_{\lfloor0.46k\rfloor}(K)$ by TSL §4.1. Split the interval of $q$ observations as in TSE §3.5, with $f_0=\lfloor c_0r\rfloor$ for a sufficiently small positive $c_0$. First use pieces of length at most $c_1 f_0$ up to $q-f_0$, then a last piece of length $f_0$. At each cut the two positions are affine in the branch of smaller elapsed count with multipliers $3^{h_i}$ and fixed integer offsets, $h_i$ the excess counts over the smaller. With $n$ steps left and count $d'$ still required on the target, the summation coefficient in that minimum position is $3^{h_1}/R(n,d')$. Its interval is determined by the target position lying in $[1,aR(n,d')]$. Grouping by the low bits of a piece of length $v$ gives a fair average and a new class of step $3^{b_0}$ with $0\le b_0\le v$, since
$$
                  \frac{2^v3^{h_1}}{R(n,d')}
                    =\frac{3^{b_0+h'_1}}{R(n-v,d'')}.
$$
This is the normalization of TSE §3.5.

Keep count deviations at the cuts at most $k^{3/5}$. Then $h_i=O(k^{3/5})=o(f_0^{3/4})$. First discarded pieces have total fair probability $O((1+k/r)e^{-c k^{1/5}})$, and their normalized sums with the class multiplier are $O_a(r^{-1/2})$ by JP (13), taking $c_0$ small. Shortening the regularity at each cut from $\lfloor0.46n\rfloor$ to $\lfloor0.46(n-v)\rfloor$ costs $O_{a,K}(r^{-20})$ after IC (34a) on the first progression and TSL §4.1. The fixed first reverse letters of $P_0$ are retained throughout.

On nonfinal pieces apply JP (12) with delay $f_0,\ \omega=1/4$, choosing $c_1$ sufficiently small. The count test at $q$ and the chosen terminal restriction are read from the joint labels after the delay, since at least $f_0$ steps of the observation remain. The interval length is $aR(n-v,d'')/3^{h'_1}$ up to rounding and exceeds $2^{2f_0}$ for large $k$. As in SB §1, the sum of errors after normalization by $\pi_k(d)$ is
$$
             O_{a,C,K}\!\left(\sqrt k\,(1+k/r)
                           r^{-1/2-1/10240}\right)=o(1).
$$
After the last piece the count test is known. Remove the class on the target alone by IC (34a) with a small fixed fraction of $r$ as delay and $c_0$ sufficiently small. This step uses no access to earlier signs from a later label.

Now the target count in the remaining $r$ steps is $d''=d-u_q(V)$. Extend regularity to $G_{d''}(K)$ and apply TSE (10) with prefix length $d_0=\lfloor r^{1/4}\rfloor$ and weight $P_0$. The leading mass is $c_K\pi_r(d'')=c_K p_r(Y_q)$. To check the error uniformly, the prefix total shift is $O_K(r^{1/4})$. On $|d''-r/2|\le\sqrt r\log r$, Stirling changes the binomial mass by relative $O_K(r^{-1/4}\log r+r^{-3/4}\log^2 r)$. Outside this band both masses cost less than any power. TSE (8) identifies the total prefix weight. The mean of $\pi_r(d-u_q(V))$ is exactly $\pi_k(d)$, so the relative error is $o(1)$ after normalization. This proves (9).

Apply (8)–(9) with $\varphi=f_r(Y_q)-f_r(Z_q)$. Uniformly on the relevant parity,
$$
          p_r(x)=\sqrt{2/(\pi r)} f_r(x)+O(r^{-1})
$$
by Stirling and a tail bound. Since $\sqrt k/r=o(1)$ and $c_K>0$, we obtain
$$
                   \sqrt{k/r}\,
                   \mathbb E(f_r(Y_q)-f_r(Z_q))^2=o(1).           \tag{10}
$$

### 4.2. Recovering marked sites from one starting count

Put $H_*=k^{1-\epsilon/2}$. For a departure at elapsed time $v$ of this single pair write $D_v$ for its indicator, and $H=k-v$. The proof of SB (16) holds verbatim for the canonical pair at $x_0=k-2d$, including odd $k$. The lattice then has the other initial parity and the even residual $r$ has the same heat approximation. In particular, by (10) and TR (7),
$$
    \sqrt k\ \mathbb E
       \sum_{\substack{H\ge H_*\\ |Y_v|\le\sqrt H\log^2 k}}
                         D_v G_H(Y_v)=o(1).                      \tag{11}
$$
Indeed the power error of SB (16) multiplied by $\sqrt{k/r}$ still tends to zero.

Fix $0<\delta<1/4$ and $B_1>1$. At a marked site $(H,x)$ with
$$
 H_*\le H\le(1-\delta)k,\qquad
               |x|\le \min(B_1\sqrt k,\sqrt H\log^2 k),
$$
the marginal probability of this coordinate on the first row is at least $c_{\delta,B_1,C}/\sqrt k$ by the local binomial estimate at $k-H$. Apply TR (10)–(13) using just this row and its canonical shift $A$. In detail, at a tie the mark forces the correction difference to exceed $1/16$ in absolute value. The contraction TR (11) and the positive-gap bound TR (10) give the marginal upper bound by the convolution of the departures with the kernel $G$ and the exponentially decaying delay kernel of TR §3.2. The initial rounding error is zero here. Multiplication by the first-hit law of the marked sites and TR (5) bound their total hitting probability by a constant times the left of (11), plus a negligible tail as in TR (13). The factor $\sqrt k$ comes from the lower bound on the single marginal. This probability tends to zero.

The tail $|x|>B_1\sqrt k$ costs $O(e^{-cB_1^2})$ by TR (24), and $|x|>\sqrt H\log^2 k$ is negligible by TR (7). The chance of any renewal time in $[(1-\delta)k,k]$ is $O(\sqrt\delta)$ for large $k$. Indeed the expected number of visits in the enlarged time interval through $(1+\delta)k$ is $O(\delta\sqrt k)$ by TR (4). After a first hit of the shorter interval, the expected number through the end of the larger one is at least $c\sqrt{\delta k}$, including that hit. Divide these bounds. Sending $B_1\to\infty$ and $\delta\downarrow0$ proves
$$
                             b_s([H_*,k])=o(1).                  \tag{12}
$$


## 5. Necessity on all shorter ranges at once

We now show that under the same hypothesis
$$
                           b_s([1,H_*])=o(1).                   \tag{13}
$$
Here $s=A/R$ depends on $k$ and need not be a period. We give the finite-range form of the testing argument. The smoothing comparison is for a sum of tests, and the regular restriction has already been made common in (8).

### 5.1. A consequence of mixed contacts

For each even length $l$ take the experiment of SB §§1–2 at slope one and translation $s$. The definitions below are within this experiment. Write
$$
 R_l=2\lfloor l^{1-\epsilon}/2\rfloor,\quad q_l=l-R_l,\quad
 J_l=\lceil\sqrt l\log l\rceil,\qquad
 R_*'=2^l3^{-l/2-J_l}.
$$
For $U$ uniform on $[0,2^{q_l})$, the two systems at $|j|\le J_l$ have starts
$3^{j+J_l}\lfloor U\rfloor,\ 3^{j+J_l}\lfloor U+sR_*'\rfloor$.
Their sign coordinates start at $2j$ and add $+1$ on an odd input and $-1$ on an even input. Write $Y_j,Z_j$ for the final coordinates at $q_l$, $D_{jm}=(f_{R_l}(Y_j)-f_{R_l}(Z_m))^2$, and $B_{jm}$ for the expectation of this square restricted to at least one contact of the two sign coordinates up to that date. With $w_j=e^{-4j^2/l}$ let
$$
 A_l=\frac1{\sqrt{lR_l}}\sum_{j,m}(w_j+w_m)B_{jm},\qquad
 S_l=\frac1{\sqrt{R_l}}\sum_j e^{-6j^2/l}\mathbb E D_{jj}.
$$
The notation $A_l$ is local to this section, distinct from the integer displacement $A$. Uniformly for $|s|\le1$ and large $i$,
$$
                 b_s([N_{i-1},N_i])
                     \ll A_{N_{i+1}}+O(N_i^{-\eta})              \tag{14}
$$
for some fixed $\eta>0$. No overlap hypothesis enters this estimate.

Here are details of this mixed-pair version of TR (13). Take $l=N_{i+1}$, so $N_{i-1}\gg l^{1-\epsilon/2}$ and $N_i\ll l^{1-\epsilon/12}$ for large $i$. Retain only marked sites with $|x|\le\sqrt H\log^2 H$ as in TR §3.2. For each such site the sum over $|j|,|m|\le\sqrt l$ of the probabilities of first contact by $\lfloor l/4\rfloor$ and first coordinate $x$ at elapsed time $l-H$ is $\gg\sqrt l$, by WC (8). Indeed there are $\gg l$ pairs with starting gap a sufficiently small constant times $\sqrt l$ or less. For each the lost probability before contact is bounded by its no-contact probability at $l/4$ times $O(1/\sqrt l)$ from the remaining marginal. The full marginal has lower bound $c/\sqrt l$.

At a tie on the site the phase error from rounding the two starts is $O(3^{J_l+x/2}2^{-\sigma(l-H)})$ by WC §2.1, exponentially small. Apply WC (11) from the early contact, then use the first-hit mass of these marks for the renewal process. Just as in TR (12)–(13), the convolution with this mass of $K$ in CA is bounded by $2G$ by TR (5), and the exponentially decaying delay kernel changes the bound by at most a constant up to negligible tails. Thus the probability in (14) is bounded by
$$
    \frac{C}{\sqrt l}
       \sum_{|j|,|m|\le\sqrt l}
       \mathbb E\!\!\sum_{\substack{H=l-v\ge N_{i-1}\\
                                    |x|\le\sqrt H\log^2 l}}
                  D^{jm}_v W_H(x)+O_D(l^{-D}),
$$
where $D^{jm}_v$ is a departure of the mixed pair, $x$ its first sign coordinate there, and $W_H$ the weight of TR (7). All these dates precede $q_l$. Apply SB (16) and use $w_j\ge e^{-4}$ on this range. The polynomial error after summation is $O(\sqrt{l/R_l}\,l^{-1/10000})$, proving (14).

### 5.2. A finite bound for the second moments

Write $Q_1,Q_2,C_l$ for the two count weights and the test in SB (2), using the experiment just described. Explicitly, $Q_1=\sum_j p_{R_l}(Y_j)$, $Q_2=\sum_j p_{R_l}(Z_j)$, and
$$
       C_l=\frac1{\sqrt l}\sum_j w_j\big(f_{R_l}(Y_j)-f_{R_l}(Z_j)\big).
$$
Set $L_l=\mathbb E C_l(Q_1-Q_2)$ and $U_l=\mathbb E C_l^2(Q_1+Q_2)$. By SB (7), (11), (17),
$$
 \begin{split}
        L_l&=A_l/\sqrt{2\pi}+O(l^{-\eta}),\\
        U_l&\ll S_l+O(l^{-\eta}),\\
        S_l&\ll A_l+W_{3,2a_0}(s,l/2)+O(l^{-\eta})
 \end{split}                                                       \tag{15}
$$
for a fixed small $0<a_0<1/12$. In the last line use the Gaussian tests of SB (1),
$$
       W_{\delta,c}(s,n)=\frac1n\sum_{v\in\mathbb Z}
          e^{-\delta v^2/n}\,g_{\lfloor cn\rfloor}([s(4/3)^n3^v]).
$$
Each is bounded for fixed $\delta,c$ since $g_h\le\sqrt h$ by the signed-gap martingale. The constants in (15) can be taken independent of $|s|\le1$. The estimates there compare rows before and after contact, using only uniform bounds for arbitrary offsets and the fractional rounding error. In particular (15) does not use a summability conclusion for any fixed parameter.

For $l=N_i$ we have a further comparison
$$
           W_{3,2a_0}(s,N_i/2)
                          \ll A_{N_{i+3}}+O(N_i^{-\eta}).         \tag{16}
$$
In fact $W_{3,2a_0}\le W_{2,1/2}$ by monotonicity in the horizon and the Gaussian weight. Take $n=N_i/2,\ h=2n-\lfloor n/2\rfloor$ and $L=N_{i+3}$. Then $L^{1-\epsilon/2}\le h\le L^{1-\epsilon/4}$ eventually, since $1-\epsilon/2<\alpha^{-3}<1-\epsilon/4$. WC (3) bounds the latter test by $C(\mathcal A+n^{-1/2})$ at the single bottom $h$. By SB (22) we have $\mathcal A/(1+\mathcal A)\ll A_L+O(L^{-\eta})$. Boundedness of the test permits replacing $\mathcal A$ by $\min(\mathcal A,1)$ in the first bound. This proves (16), including parameters where the right side is large.

Consequently for **any finite consecutive index range** $\mathcal I$ at sufficiently large indices,
$$
             \sum_{i\in\mathcal I}U_{N_i}
                       \ll 1+\sum_{i\in\mathcal I} A_{N_i}.      \tag{17}
$$
Only the last three instances of $W_{3,2a_0}$ in (15) need the absolute bound. They do not cost a factor for the length of the range.

### 5.3. Testing the nearly coincident finite measures

Let $i_1$ be the first index with $N_{i_1}\ge H_*$. Then
$$
       N_{i_1+1}\le k^{(1-\epsilon/2)\alpha^2+o(1)}
                            =o(B)
$$
by the choice of $B$ in (7). Take $\mathcal I=[i_0,i_1+1]\cap\mathbb Z$ for $i_0$ fixed and sufficiently large. We can use the projections SB (4)–(5) uniformly over this range at the moving shift $s$. We explain both the normalization and the needed accuracy.

Normalize $\mu^K$ and $\tau_{-s}\mu^K$ to probabilities $\mathbb P_1,\mathbb P_2$, respectively. Smooth $C_l(R_*'y)$ at radius $2^{-\sigma l+2l^{9/10}}$ as in SB §1, giving $\Phi_l(y)$ uniformly bounded with Lipschitz constant $O(2^{\sigma l-2l^{9/10}})$. Under the two probabilities, the difference of the means is $L_l+O(l^{-\eta})$, and the variances are $O(U_l+l^{-\eta})$. The covariance bound SB (5) applies to the earlier test when $l'\le R_l/100$. These statements use the individual projections, prior to any assumption of overlap. They remain true with the fixed factor $P_0$ in both inverse laws. In TSE §3.1 insert it in the weight on the reverse letters and in the count restriction. In §3.2 and the successive projections of §3.5, the fixed letters are always determined by the target continuation when the target is attained. The prefix weights and their squared bounds in TSE (14)–(17) include this indicator, and their limiting total is $c_K$. The normalization divides by this fixed positive number. The two affine coordinates used there are $y$ and $y+s$. All spatial ranges stay bounded for $|s|\le1$, and the integer projection allows arbitrary offsets. This proves uniformity in the parameter.

Set
$$
                  F=\sum_{i\in\mathcal I}\Phi_{N_i},\qquad
                  T_{\mathcal I}=\sum_{i\in\mathcal I}A_{N_i}.
$$
Split indices modulo 32. In each subsequence consecutive sufficiently large lengths satisfy $l_{\rm next}\ge l^{1+2\epsilon}$. The covariance summation in SB §1 and (17) therefore give, for $a'=1,2$,
$$
 \begin{split}
      \mathbb E_1 F-\mathbb E_2 F
           &= T_{\mathcal I}/\sqrt{2\pi}
                       +O\left(\sum_{i\ge i_0}N_i^{-\eta}\right),\\
                  \operatorname{Var}_{a'}F&\ll 1+T_{\mathcal I}.
 \end{split}                                                       \tag{18}
$$
For the variance combine the 32 centered sums by Cauchy–Schwarz. The constants do not depend on $i_0,k$.

Replace $\mathbb P_1,\mathbb P_2$ by the normalized finite measures $\mu_k^K,\tau_{-s}\mu_k^K$. Equations (18) change only by $o(1)$. In fact $|\mathcal I|=O_\epsilon(1+\log\log k)$. The sums $F,F^2$ have bounds $O(1+|\mathcal I|^2)$ and Lipschitz constants $O((1+|\mathcal I|^2)2^{\sigma N_{i_1+1}})$. Apply (7) after division by a fixed multiple of $1+|\mathcal I|^2$, translating the test for the second measure. The power error absorbs all factors of this order, also in the square of the mean. The normalization is legitimate by $c_K>0$ and (7).

The two new probabilities have total variation difference $o(1)$ by (8). If probabilities with common mass $1-\zeta$ have means $m_1,m_2$ and variances $v_1,v_2$ for a test, then
$$
            (1-\zeta)|m_1-m_2|
                             \le\sqrt{\zeta}(\sqrt{v_1}+\sqrt{v_2}).
$$
Indeed integrate the centered tests against the two residual measures of mass $\zeta$ and use Cauchy–Schwarz. Applying this inequality to (18) gives
$$
     T_{\mathcal I}\ll
        \sum_{i\ge i_0}N_i^{-\eta}+o(1)+o(1)\sqrt{1+T_{\mathcal I}} .
$$
First this bounds $T_{\mathcal I}$, then
$$
                \lim_{i_0\to\infty}\limsup_{k\to\infty}
                                      T_{\mathcal I}=0 .          \tag{19}
$$
In (14) use $i=i_0,\ldots,i_1$. These intervals cover all levels between $N_{i_0-1}$ and $H_*$. Below the fixed lower cutoff the finite set of reachable sites has no marks for sufficiently large $k$, because $s\to0$. Thus (19) proves (13). Combining (12) and (13) establishes necessity in (1) and completes the proof. $\square$

The first comparison in §4 tests a single prescribed count. At smaller levels the averaging in the two families of rows in SB is useful again. The argument uses neither independence of the two tests at one level nor any uniform extension of a pointwise limiting formula to arbitrary real shifts.

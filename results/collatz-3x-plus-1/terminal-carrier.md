# The closed set of inverse Collatz values and its Hausdorff measure

16 December 2026 · Research manuscript

Use $T(2x)=x,\ T(2x+1)=3x+2$, and let $u_k(x)$ count odd inputs before shortcut time $k$. Write
$$
      \gamma=\log_2 3,\qquad \sigma=1-\gamma/2,\qquad
      \psi(t)=t\sqrt{n\ln\ln n},\qquad n=\log_2(1/t).
$$
Use this gauge for small $t>0$, with the **diameter** in the definition of Hausdorff measure.

Fix a finite set $E$ of positive integers and $a\in E$. Start at $v_0=a$ and choose positive integers successively subject to
$$
     T v_l=v_{l-1},\qquad v_l\notin E\qquad(l\ge1).
$$
Thus $v_l=2v_{l-1}$ or $v_l=(2v_{l-1}-1)/3$ when the latter is an integer, subject to the exclusion. Allow every infinite sequence satisfying these rules, including eventually even ones. Write
$$
 q_l=\#\{1\le i\le l:v_i\ \text{odd}\},\qquad
 W_l=3^{q_l}2^{-l},\qquad Y_l=v_l W_l,\qquad y=\lim_l Y_l.
$$
The limit exists because $Y_l$ is nonincreasing and positive. Define
$$
 C_{E,a}=\{y:\text{a sequence as above exists}\},\qquad
 K_a=\overline{\{x3^{u_k(x)}2^{-k}:x\ge1,\ k\ge0,\ T^k x=a\}} .
$$
The variables $x,k$ here are integers. For $K_a$ the exclusion of $E$ is dropped. We use the same convention as [Real correction measures](terminal-density.md), TD, for the first-entry measure $\nu_{E,a}$ and the full visit measure $M_a$ in the coordinate $y=a-B$, and for the probability $F_a$ in $B$ when $3\nmid a$. The mass of $M_a$ is $h(a)$.

## Results

**Theorem 1.** The sets $C_{E,a}$ and $K_a$ are compact. The second is exactly the set of limits of all infinite inverse sequences from $a$ with no exclusion. We have
$$
 \boxed{\displaystyle
      \nu_{E,a}=\frac1{\sqrt\sigma}\mathcal H^\psi|_{C_{E,a}},
      \qquad
      M_a=\frac1{\sqrt\sigma}\mathcal H^\psi|_{K_a}.}            \tag{1}
$$
Both identities allow zero measures. The sets differ from the corresponding closed supports by at most countably many points. In particular
$$
 \begin{split}
     \mathcal H^\psi(K_a)&=\sqrt\sigma\,h(a),\\
     p_{E,a}&=\frac1{\sigma^{3/2}\ln2}
                         \int_{C_{E,a}}\frac{\mathcal H^\psi(dy)}y ,
 \end{split}                                                     \tag{2}
$$
where $p_{E,a}$ is the natural density of first entry through $a$.

For $\mathcal H^\psi$-almost every $y\in C_{E,a}$ every sequence representing $y$ has
$$
                   |2q_l-l|=O(\sqrt{l\ln l}).                  \tag{3}
$$
Except on a set of zero $\mathcal H^\psi$-measure the inverse sequence is unique. The same assertions hold on $K_a$ with no exclusion. Neither the mean of the odd indicators nor a condition on the sizes of the inverse values is built into the definition of these compact sets.

**Theorem 2.** For $3\nmid x$, $x>2$, nonnegative integers $j,d$, and $t=2^j3^{-d}$, the following alternatives hold.
$$
 \boxed{\begin{array}{ll}
 K_x\subseteq t\,C_{\{1\},1},
      &\text{if the first arrival at }1\text{ has clocks }(j,d),\\[2pt]
 \mathcal H^\psi(K_x\cap t\,C_{\{1\},1})=0,
      &\text{otherwise}.
 \end{array}}                                                    \tag{4}
$$
The first alternative gives positive intersection measure. The ordinary first-arrival time in that case is $j+d$. More generally, at $3\nmid x$ and any positive target $b$ the analogous dichotomy for $K_x,tK_b$ tests a visit at the specified clocks. A visit need not be a first visit in this latter formulation.

This is an exact geometric criterion. It supplies no complexity bound or decision algorithm for a containment of compact sets. Multiples of three can be reduced to the unit case by removing initial even steps and one odd step. The small initial values 1 and 2 have their known first arrivals.

**Theorem 3 (inverse parities).** For a binary word $w$ of length $b\ge1$ let $N_l(w)$ count all occurrences, overlaps allowed, in the parities of $v_1,\ldots,v_l$ in this order. For $\mathcal H^\psi$-almost every $y$ in either of the compact sets in Theorem 1, every representing sequence satisfies, simultaneously for every such word,
$$
                    N_l(w)=2^{-b}l+O_b(\sqrt{l\ln l}).           \tag{4a}
$$
For each $w$ and $0<\epsilon\le1$, the set of values with **at least one** representing sequence having $\limsup_l |N_l(w)/l-2^{-b}|\ge\epsilon$ has Hausdorff dimension at most
$$
                           1-c\epsilon^2/b                       \tag{4b}
$$
with an absolute constant $c>0$. In particular a fixed positive deviation of the exponential rate of growth of the inverse states from $\sigma$ in base two gives a strict dimension drop. This controls exceptional sets in the real coordinate and does not exclude individual exceptional sequences.

**Inputs.** The density theorem in [Density constant](terminal-density-constant.md), DC (1)–(2), already gives (1) on *some* full carriers. Here we must prove that the extra points in the specified sets cost zero Hausdorff measure. Almost sure results under the inverse probability alone do not suffice. We use [All dates](all-dates.md), AD (2), (20), §8, [Integer clocks](integer-clocks.md), IC (19), (25), TD (1), (6), (7), [Exact gauge](terminal-gauge-exact.md), TGE (2), and [Entrance densities](density-rate.md), DR §4.1. The selection of an odd source of least total time is from the cover of [Terminal gauge](terminal-gauge.md), TG §4, drawing on [rStation 175](https://rstation.ai/problems/collatz/papers/175). We use [Synchronization](synchronization.md), SY (1), and add two bounds on the slope and a weight from much coarser resolutions. The companion manuscripts contain recent paper proofs. They have not been assumed to be externally reviewed or formally checked.

## 1. Compactness and the image of the inverse law

On each inverse step
$$
                    Y_l-Y_{l+1}
                   =\tfrac12 W_l{\bf1}_{v_{l+1}\ {\rm odd}}.    \tag{5}
$$
For a sequence avoiding $E$ the states are distinct. Indeed $v_i=v_j$ with $0\le i<j$ implies $v_{j-i}=a$. Each $v_l$ first enters $E$ through $a$ at date $l$. In particular AD §8, by the product of odd-step corrections along a simple path, gives $c_0a\le Y_l\le a$ for an absolute $c_0>0$.

For each fixed bound $A$ there is a finite upper bound on those $l$ for which some such sequence has $v_l\le A$. Each of the finitely many candidates with a finite first-entry date has only one such date. This argument does not give an effective upper bound. By AD §8 there are at most $C2^{(1-\delta)m}$ states of any simple path in $[2^m,2^{m+1})$ for some absolute $\delta>0$. The same bound holds on the infinite sequence by applying it to finite segments. As $W_l\le a/v_l$, summing (5) over the states at or above $A$ costs $O_a(A^{-\delta})$. Hence $Y_l$ converges uniformly on the space of sequences avoiding $E$. This space is compact, being a closed subset of the product of the finite sets of possible values at each depth. The continuous limit has compact image $C_{E,a}$, possibly empty.

If $a$ has no positive return, the unrestricted image equals $C_{\{a\},a}$. Otherwise let $p$ be its least shortcut period and $w=3^{u_p(a)}2^{-p}<1$. The inequality follows from the positive additive correction in a lap. Before the first positive backward return to $a$ the sequence must follow one reversed lap whenever such a return occurs, by forward determinism. Thus the unrestricted image is
$$
                   \{0\}\ \cup\ \bigcup_{i\ge0} w^i C_{\{a\},a}
                                                                    \tag{6}
$$
in this case, a compact set. Every finite path to $a$ extends backward by even steps forever without changing its value $Y_l$. Conversely every infinite-ray limit is a limit of its finite values. This proves the assertion about $K_a$.

The unnormalized inverse law at $a$ in IC §7 has image $M_a$. Its letters, the durations to successive odd ancestors, specify an infinite inverse sequence with infinitely many odd states. For every $z$ with $T^k z=a$ and $w=3^{u_k(z)}2^{-k}$, the part of this law whose sequence passes through $v_k=z$ has image
$$
                   \mathcal S_w M_z,\qquad
                   \mathcal S_w\mu=w(y\mapsto wy)_*\mu .        \tag{7}
$$
For odd $z$ and $k\ge1$ this is the cylinder identity of TD §2. For general $z$, split by the next odd ancestor at distance $r\ge1$ from $z$. It must be $z'=(2^r z-1)/3$ when integral. The resulting cylinder ends at this odd $z'$ and has image $\mathcal S_w\mathcal S_{3\,2^{-r}} M_{z'}$. Summing over all $r$ gives (7) by the first-letter decomposition at $z$. For $3\mid a$ every ancestor is a multiple of three, and all these masses vanish.

Split off the cylinders of the first positive backward visit to $E$. They are disjoint and indexed by $z\in E$ whose first positive forward return to $E$ is at $a$, with $k$ that return time. By (7) their subtraction from $M_a$ gives precisely $\nu_{E,a}$ by AD (2). Thus $\nu_{E,a}$ is the image of the law on the sequences avoiding $E$.

Any such sequence with infinitely many odd states has all $v_l$ prime to three, since every predecessor of a multiple of three is even and still a multiple of three. Beyond the largest finite first positive return time to $E$ among $z\in E$ (or zero if absent), any prefix already avoiding $E$ can have no extension making a first positive backward visit to $E$. The prefix has positive mass in (7) by IC (19). By uniform convergence the value of the sequence lies in the closed support of $\nu_{E,a}$. The eventually even sequences are countable, being determined by finite prefixes. This proves the support claim for $C_{E,a}$. It also gives it for $K_a$ using (6) and TD (7).

## 2. Controlling all inverse sequences outside a Hausdorff null set

In §§2–4 use only sequences avoiding $E$. We work with Hausdorff covers of their **values**. No probability on sequences is used in this section. For an integer $x\ge1$ let $j(x)=\lfloor\log_2 x\rfloor$. If $x$ first enters $E$ through $a$ at time $k$, let
$$
          W(x)=3^{u_k(x)}2^{-k},\qquad Y(x)=xW(x).
$$
These values are unique for each such $x$.

### 2.1. Last exits and the sum of reciprocal sizes

For integers $m$ with $2^m>a$ define
$$
 \begin{split}
       L_m&=1+\max\{l\ge0:v_l<2^m\},\qquad
                      A_m=[L_m,L_{m+1})\cap\mathbb Z,\\
       d_m&=\sum_{l\in A_m}2^{m-j(v_l)},\qquad
                      R_m=\sum_{k\ge m}2^{m-k}d_k .
 \end{split}                                                     \tag{8}
$$
Distinctness makes the maximum finite. The step bound $v_l\le2v_{l-1}$ gives $2^m\le v_{L_m}<2^{m+1}$, so $L_m$ is strictly increasing. Every state in $A_m$ is at least $2^m$. In particular $d_m\ge1$. The simple-path estimate in §1 and (5) give
$$
    d_m\le R_m\ll 2^{(1-\delta)m},\qquad
    0\le Y_l-y\le (a/2)\,2^{-m} R_m\quad(l\ge L_m).              \tag{9}
$$

We claim that, outside a set of zero $\mathcal H^\psi$-measure, **every** sequence giving the point has
$$
                          d_m\ll m,\qquad R_m\ll m              \tag{10}
$$
for all sufficiently large $m$. The constants are absolute, while the starting level can depend on the sequence and $a$.

An integer $x$ of index $j$ fails the contraction test when
$$
               T^{\lfloor j/4\rfloor}x>2^{(1-\kappa)j}.
$$
For a sufficiently small fixed $\kappa>0$ there are $O(2^{(1-\kappa)j})$ failures at each index by the argument of AD §8. Indeed the fair parity bound gives a multiplier at most $2^{-\lfloor j/4\rfloor/8}$ outside an exponentially small fraction and the additive term is at most $(3/2)^{\lfloor j/4\rfloor}$. Decrease $\kappa$ to absorb both exponents.

In $d_m$ those $l$ with $l-L_m<\lfloor j(v_l)/4\rfloor$ cost $O(m)$ since there are at most $j$ such indices $l$ for each $j\ge m$ and $\sum_{j\ge m} j2^{m-j}=O(m)$. For each remaining nonfailure write $j=j(v_l)$ and $l'=l-\lfloor j/4\rfloor$. Then $l'\in A_m$ and
$$
                2^{m-j}\le 2^{-\kappa j}2^{m-j(v_{l'})}.
$$
For fixed $l',j$ there is at most one $l$. Thus these nonfailures contribute at most $d_m\sum_{j\ge m}2^{-\kappa j}$, less than $d_m/4$ for large $m$. For a sufficiently large absolute $C$, whenever $d_m>Cm$, the failures in this block contribute at least $d_m/2$.

Choose $1-\delta<\alpha<1$. If $d_m>Cm$ infinitely often, infinitely many of those indices may be chosen so that
$$
             d_k\le 2^{\alpha(k-m)}d_m\quad(k\ge m),
                \qquad R_m\le C_\alpha d_m .                    \tag{11}
$$
Indeed maximize $2^{-\alpha k}d_k$ over the tail beginning at a large violating index. The maximum is attained by (9), and $2^{-\alpha k} k$ decreases eventually, so the maximizing index still violates the bound. The second inequality follows by summing a geometric series.

For each $m$ take the finite-mass measure
$$
      \beta_m=\sum_{j\ge m}\ \sum_{\substack{j(x)=j,\ x\ {\rm a\ failure}\\
                        x\ {\rm first\ enters}\ E\ {\rm through}\ a}}
                             2^{-j}\delta_{Y(x)} .
$$
Its mass is $O(2^{-\kappa m})$ by the count of failures. At a violating index satisfying (11), take $p=\lfloor\log_2 d_m\rfloor$ and $r=2^{p-m}$. The sequence supplies **distinct** failing sources, each with its true value $Y(x)=Y_l$. By (9)–(11),
$$
                         \beta_m([y,y+C_a r])\ge r/2.            \tag{12}
$$
Here $0\le p\le (1-\delta)m+O(1)$, so the diameters $r$ go to zero uniformly. At fixed $m,p$ the mesh cells of length $r$ meeting the set in (12) number at most $O_a(2^{-\kappa m}/r)$. Enlarge each cell by $C_a r$ on the right to see this by bounded overlap. Their total gauge cost is $O_a(2^{-\kappa m}\sqrt{m\ln\ln m})$. This is summable over $m$ even with all $O(m)$ choices of $p$. Taking the tail of these covers proves that the set of values having **any** sequence with infinitely many violations is Hausdorff null. The estimate on $R_m$ follows by summing the resulting bound on $d_k$ for $k\ge m$. This proves (10).

In fact the exceptional set for (10) has Hausdorff dimension at most $1-\kappa/2$. For the same cover at fixed $m,p$ the cost with exponent $1-\kappa/2$ is $O_a(2^{-\kappa m}r^{-\kappa/2})=O_a(2^{-\kappa m/2})$ since $r\ge2^{-m}$. This is summable even after summing over $p$.

### 2.2. The clocks and finite parity words along a sequence

For every sequence now under consideration and all sufficiently large $m$,
$$
             0\le Y(v_{L_m})-y\ll_a m2^{-m}
$$
by (9)–(10). Write $N_i^+(x,w)$ for the number of occurrences of $w$ in the forward parities of $x,Tx,\ldots,T^{i-1}x$. In the integer octave of index $m$, each of the first $m$ parity bits is independent and fair by the parity bijection. At any fixed $b$ and all large $m$, the fraction of the octave violating
$$
 \max_{0\le i\le\lfloor m/4\rfloor}
       |N_i^+(x,w)-2^{-b}i|\le C_b\sqrt{m\ln m}                 \tag{13}
$$
is $O_b(m^{-8})$ for $C_b$ sufficiently large. Indeed partition the possible starting indices by their residues modulo $b$. Within each residue the word tests are independent Bernoulli variables of mean $2^{-b}$. For a threshold $D\ge 2b$, the difference between the indicated centering and the mean costs at most $b$. Applying the maximal inequality for bounded independent sums with threshold $D/(2b)$ to each residue gives a bound $2b\exp(-c D^2/(b m))$, with $c>0$ absolute, since there are at most $m/b$ tests per residue for $m\ge 4b$.

The intervals of length $C_a m2^{-m}$ to the left of the associated $Y(x)$ for violations in the first-entry set have total gauge cost $O_{a,b}(m^{-8}m^{3/2}\sqrt{\ln\ln m})$, summable in $m$. Thus outside another Hausdorff null set every such sequence satisfies (13) at $x=v_{L_m}$ for all large $m$ for each fixed word. There are only countably many words. The threshold in $m$ can depend on the word and sequence.

Since $L_m\ge m-\log_2 a$, the tested forward segment is available. By the affine formula and (13) there is a fixed $0<\alpha_0<1$ such that for $m'=\lfloor\alpha_0 m\rfloor$,
$$
             T^{\lfloor m/4\rfloor}v_{L_m}<2^{m'} .
$$
Indeed by (13) for the single bit $1$ the exponent of its linear part is at most $m+1-\sigma\lfloor m/4\rfloor+O(\sqrt{m\ln m})$ and the correction is at most $(3/2)^{\lfloor m/4\rfloor}$. It follows that $L_m-L_{m'}\le\lfloor m/4\rfloor$. Iterating the last inequality down through the geometric scales gives $L_m\le C m$ for all sufficiently large $m$, with an absolute $C$, since the contribution at the fixed stopping levels is absorbed eventually.

For every $L_{m'}\le l\le L_m$ the parities from $v_{l+1}$ to $v_{L_m}$ are the reversal of the first $L_m-l$ forward parities of $v_{L_m}$. Apply (13) to the reversal of $w$, allowing at most $b-1$ occurrences crossing the boundary at $l$. For $D_l=N_l(w)-2^{-b}l$ we have
$$
                 |D_{L_m}-D_l|\le C_b\sqrt{m\ln m}+b .
$$
Sum along the same geometric levels to obtain $|D_{L_m}|=O_b(\sqrt{m\ln m})$. For any large $l$ take the least $m$ with $L_m\ge l$. Then $l\ge L_{m'}$ and $m\le l+O_a(1)$ since $L_{m-1}<l$. The intervening estimate proves (4a), hence also (3).

For the dimension assertion, at a fixed $w,\epsilon$ instead test the single bit $1$ and the reversal of $w$ at threshold $D=c_2\epsilon m$ in (13), with an absolute $c_2>0$ to be fixed. The fraction of failures is $O_b(2^{-c_3 c_2^2\epsilon^2 m/b})$ for absolute $c_3>0$. Using the same intervals for these failures gives a summable cover at exponent $1-c_3 c_2^2\epsilon^2/(2b)$, since the polynomial factor in $m$ is absorbed by the exponential saving. Include also the exceptional set for (10) with its preceding dimension bound. On the remaining sequences the single-bit test implies the same contraction estimate with, for example, $\alpha_0=1-\sigma/8$ if $\gamma c_2<\sigma/16$. The geometric sum now gives
$$
             |D_l|\le \left(1+\frac1{1-\alpha_0}\right)
                         c_2\epsilon m+O_b(\ln m)+O(1),
$$
where the last term can depend on the sequence. Choose $c_2$ small enough to make the resulting upper limit of $|D_l|/l$ less than $\epsilon$. This proves (4b) for $C_{E,a}$ after decreasing $c$ if necessary. Also $\log_2 v_l=l-\gamma q_l+\log_2 Y_l$ and $Y_l\in[c_0a,a]$, giving the growth assertion.

### 2.3. Many odd sources near one value

By $L_m\ll m$ and $d_m\le L_{m+1}-L_m$, for all sufficiently large $n$,
$$
                 \sum_{n/4\le m\le n/2} R_m\ll n.               \tag{14}
$$
Indeed in (8) the part with $k\le n$ costs at most twice the sum of the corresponding $d_k$, and the part with $k>n$ is exponentially small by (10). Thus at least $c n$ indices $m$ in this range have $R_m\le C'$ with fixed positive constants. Write $h=\operatorname{ord}_2(v_{L_m})$. If $h\ge K$ for a fixed large integer $K$, the inverse parity word has a run of $K$ zeros ending at $L_m$. These endpoints are distinct. By (4a) for this word the number of such $m$ is at most $2^{-K}L_{\lfloor n/2\rfloor}+O_K(\sqrt{n\ln n})$. Since $L_{\lfloor n/2\rfloor}\le Cn$, fix $K$ so that for large $n$ at least $c n/2$ indices have both $R_m\le C'$ and $h<K$.

For each remaining index, divide $v_{L_m}$ by $2^h$. The result $x=v_{L_m-h}$ is odd and $Y(x)=Y(v_{L_m})$. Its first entry through $a$ has time $s=L_m-h$ and count $d=q_s=q_{L_m}$. By (3), $L_m\ge m-\log_2 a$, and (9), for all sufficiently large $n$ these sources satisfy
$$
          d\ge n/16,\qquad 2^{-n}\le W(x)\le 2^{-n/8},
                    \qquad y\in [Y(x)-L W(x),Y(x)]              \tag{15}
$$
for a fixed $L\ge1$ depending at most on $a$. Indeed $W(x)=Y(x)/x\asymp_a 2^{-m+h}$ and $0\le Y(x)-y\ll_a2^{-m}$ at these indices.

On a single inverse sequence, an odd source at a given count $d$ has a unique depth $s$, since the count increases at every odd state. For this source the possible $m$ equal $j(x)+h$ with $0\le h<K$. Thus (15) holds with at least $c'n$ **distinct** counts $d$ at each sufficiently large $n$, outside the Hausdorff null sets just obtained.

## 3. A weighted cover

Let $\lambda(dy)=\nu_{E,a}(dy)/(\sigma\ln2\,y)$, possibly zero. For a function $0\le g\le1$ on $[0,a]$ write $G=\{y:g(y)=1\}$. For each $d\ge n/16$ let $U_{d,n}$ be the union of the intervals in (15) for all odd sources $x$ with that first-entry count and the indicated two slope bounds. This is a finite family since $x\le a2^n$. We use mesh cells of length $2^{-n}$. Put
$$
  \mathcal E_n(g)=\bigcup\{I:\ I\text{ is a mesh cell meeting }
       G\cap U_{d,n}\text{ for at least }c'n
                            \text{ distinct }d\}.
$$
For $\operatorname{Lip}(g)\le 2^{n/1000}$ we claim
$$
 \#\{\text{cells in }\mathcal E_n(g)\}
      \ll_{E,a,L} \frac{2^n}{\sqrt n}
                          \left(\int g\,d\lambda+n^{-1/32}\right)
                                                                    \tag{16}
$$
for large $n$ at fixed $E,a,L$. Constants may depend on these fixed choices.

### 3.1. Least time and an upper cap on the slope

For each $y\in G\cap U_{d,n}$ choose a covering word of **least** time $s$ among the allowed sources of that fixed count. Write $x$ for its odd source, $j=j(x)$ and $W=W(x)$. By the support bound on $Y(x)$ and the two caps on $W$,
$$
                  n/8-O_a(1)\le j\le n+O_a(1).
$$
Choose $t_j=\lfloor\rho j\rfloor$ with $\rho>0$ a sufficiently small fixed constant to be specified below, in particular $\rho<1/32$. For all large $n$ we have $t_j<d\le s$. Say that $x,x+1$ are synchronized by $t_j$ when the two labels $(u_{t_j},T^{t_j})$ agree.

If synchronization holds, write $l=\operatorname{ord}_2(x+1)$. Then $1\le l<t_j$, since the odd input $x$ contributes at least one odd step. Both trajectories stay above $\max E$ through $t_j$ by halving. Hence $x'=(x+1)/2^l$ first enters through $a$ at time $s-l$ with the same count $d$, since the common continuation from $t_j$ is unchanged. Its multiplier is $2^l W$, and
$$
   [(x+1)W-L2^l W,\ (x+1)W]\supseteq [xW-LW,\ xW]
$$
because $L\ge1$. As in TG (17), this would contradict least time, except that the upper cap may fail. Thus every selected source either is unsynchronized or has
$$
                    2^l W>2^{-n/8}.
$$
In the latter case $W\le a2^{-j}$ requires $l>j-n/8-\log_2 a$. Counting integers with $x+1$ divisible by the corresponding power of two gives total slope in this case at most
$$
            C_a\sum_{n/8-O_a(1)\le j\le n+O_a(1)}
                       \big(\min(1,2^{n/8-j})+2^{-j}\big)
                     = O_a(1).                                 \tag{17}
$$
Each source has one first-entrance time and count, so the bound already includes summation over $d$.

### 3.2. A weight retained on the unsynchronized sources

If the interval of a selected word meets $G$, then $g(Y(x))\ge 1-L2^{n/1000-n/8}\ge1/2$ for all large $n$. Over the uniform octave of index $j$ set
$$
       H(x)={\bf1}_{\{x\ {\rm first\ enters}\ E\ {\rm through}\ a\}}
                                                     g(Y(x)),
$$
defined to be zero on the complement. Uniformly in the initially prescribed $t_j$ low bits,
$$
             \mathbb E[H(x)\mid x\bmod 2^{t_j}]
                          =\int g\,d\lambda+O_{E,a}(j^{-1/32}).  \tag{18}
$$
Indeed the same progression calculation as TGE (10) applies. Given $u=u_{t_j}(x)$ and the low bits, the remaining position is uniform in a class modulo $3^u$ in an octave of log size $j-t_j+\gamma u$, up to the shift by its additive correction at most $(3/2)^{t_j}$. Removing that shift costs $O((3^u+(3/2)^{t_j})2^{-j+t_j-\gamma u})$. The terminal coordinate changes by $O_a(t_j2^{-j+t_j})$ when read at the cut. These errors, including application of the Lipschitz bound to the latter one, are exponentially small. For the test $v\mapsto g(av)$ at the new position use DR §4.1 at $A=C_*2^{n/1000}$ for a fixed sufficiently large $C_*$ depending on $E,a$. Its log gap is at least $j/2$ for all large $n$ in our range of $j$. We choose $\rho$ so small that $3^{t_j}\le\exp(\kappa j/2)$ with the constant of the odd progression bound there at exponent $1/32$. This proves (18).

The unsynchronized event depends only on those same low bits and has probability $O(j^{-1/2})$ by SY (1). Thus (18) and $W\le a2^{-j}$ bound the sum of the selected slopes at index $j$ in this case by
$$
                  O_{E,a}\left(j^{-1/2}
                         \left(\int g\,d\lambda+j^{-1/32}\right)\right).
$$
Together with (17), summing in $j$ gives a bound $O_{E,a}(\sqrt n(\int g\,d\lambda+n^{-1/32}))$ for the sum of all selected slopes, counting each distinct source once. The product of the two savings here is important.

Each interval selected at any point meets $O_L(2^n W)$ mesh cells by the lower cap. Sum this over sources, then divide by the number $c'n$ of distinct counts required of a cell. This proves (16).

## 4. Excluding extra Hausdorff mass on the compact set

For any $y$ as in §2.3 which satisfies $g(y)=1$, the point lies in $\mathcal E_n(g)$ for every sufficiently large $n$. The threshold depends on the point and its representation and works for every admissible $g$ with $g(y)=1$. Equation (16) gives
$$
        \sum_{I\text{ in the cover}}\psi(|I|)
             \ll_{E,a,L}\sqrt{\ln\ln n}
                       \left(\int g\,d\lambda+n^{-1/32}\right). \tag{19}
$$
First, if $\nu_{E,a}=0$, use $g=1$. The cost tends to zero. Every point outside the preceding exceptional sets lies in the liminf of the covers, so $\mathcal H^\psi(C_{E,a})=0$.

Now let $\nu=\nu_{E,a}\ne0$. Use the weighted lower bound TGE (2), with the probability there multiplied by its total density to use $\lambda$ here. We recall its consequence with an explicit error for (19). Take $n_i=Q^i$ and $z_i=\epsilon\sqrt{\ln i}$ with $\epsilon>0$ sufficiently small. The integer $Q$ is so large that $2/Q<\min(1/1000,\eta)$ for $\eta$ in TGE (2). There are functions $0\le F_i\le1$ with Lipschitz constants $O(2^{2n_i})$, equal to one on the event in TGE (2), and positive only if
$$
       \nu([y-C_1 2^{-n_i},y+C_1 2^{-n_i}])
                               \ge c_1 z_i2^{-n_i}\sqrt{n_i}.   \tag{20}
$$
For example take the cutoff functions of TGE §4, obtained by integrating a fixed Lipschitz enlargement of an interval indicator and applying a linear truncation. Constants $c_1,C_1$ here are positive and fixed.

For any large $i_0$ use $g_i=\prod_{i_0\le j<i}(1-F_j)$ and $a_i=\int g_i\,d\lambda$. The sum of the earlier Lipschitz bounds gives $\operatorname{Lip}(g_i)\le 2^{n_i\min(1/1000,\eta)}$ for large $i$. As in TGE §4, choosing $\epsilon$ small first and its window parameter $K$ large afterwards, we get
$$
             a_{i+1}\le (1-c i^{-\alpha})a_i
                     +C(n_i^{-\delta_1}+i^{-8})
                        \quad(0<\alpha<1,\ \delta_1>0).
$$
Indeed the weighted probability in TGE (2) is at most $\int g_i F_i\,d\lambda$ and the exponent of the second error there can be made arbitrarily large by $K$ at fixed $\epsilon$. Iteration over the last half of the indices gives
$$
             a_i\ll e^{-c' i^{1-\alpha}}+i^{-7}.                \tag{21}
$$
The initial value for that half is bounded by one, the product of the remaining coefficients is at most the displayed exponential, and the sum of the errors over the half is $O(i^{-7})$.

On the set where $F_j=0$ for every $j\ge i_0$, all these $g_i$ equal one. For $n=n_i$, (21) makes (19) tend to zero, since $\ln\ln n_i=\ln i+O(1)$. Thus the part of this set in $C_{E,a}$ is $\mathcal H^\psi$-null, by §2.3 and the liminf covers. Taking a countable union over $i_0$, we have proved that (20) holds infinitely often for $\mathcal H^\psi$-almost every $y\in C_{E,a}$. In particular its centered upper density for $\nu$ is positive in the gauge $\psi$.

The covering estimate TGE (15) now gives
$$
                        \mathcal H^\psi|_{C_{E,a}}\ll\nu .        \tag{22}
$$
Here $\ll$ denotes absolute continuity of measures. Indeed at the points in question the centered upper density has a fixed positive lower bound from (20), since $\ln\ln n_i=\ln i+O(1)$. For a $\nu$-null subset apply the estimate in open neighborhoods of arbitrarily small $\nu$-mass. This step rules out Hausdorff mass on sets that could be invisible under sampling from the inverse law.

By §1, $\nu$ is carried by $C_{E,a}$. DC (2) gives its exact multiple of $\mathcal H^\psi$ on a full carrier, and (22) permits taking that carrier to be the entire $C_{E,a}$. This proves the first identity of (1).

## 5. The unrestricted image and uniqueness

For any fixed $w>0$ and Borel set $A$,
$$
                         \mathcal H^\psi(wA)=w\mathcal H^\psi(A).
$$
This follows by scaling the covers in both directions and using $\psi(wt)/\psi(t)\to w$. At a nonperiodic target $K_a=C_{\{a\},a}$ and $M_a=\nu_{\{a\},a}$. In the periodic case use (6) and TD (7). Different copies of $\nu_{\{a\},a}$ under the lap scalings are mutually singular by TD (6), so by the first identity of (1) their scaled compact sets have pairwise intersections of zero $\mathcal H^\psi$-measure. The point zero is null as well. Summing over (6) proves the identity for $M_a$.

For (3) and Theorem 3 on $K_a$ in the periodic case, any representing sequence of a positive value has only finitely many initial backward laps at $a$. The remaining sequence avoids $a$. Adding a fixed initial segment does not change the discrepancy bound or the limiting upper deviation for any word. The countable union over the possible numbers of laps of the scaled exceptional sets, together with the point zero, preserves both the null set assertion and the bound on Hausdorff dimension. This completes Theorem 3. Formula (2) follows from (1) and AD (20).

For uniqueness fix a shortcut depth $k\ge1$. The unrestricted sequences passing through a given $z$ at this depth have image $w K_z$, $w=3^{u_k(z)}2^{-k}$. For different $z,z'$ at the same depth these sets have $\mathcal H^\psi$-null intersection by TD (1) with its date difference zero, followed by (1) here. Indeed the ratio of the two scalings is a power of three, and the targets differ. Countably many depths suffice to exclude every pair of distinct representing sequences. This proves uniqueness even among sequences which might themselves have been invisible to the inverse probability. The same conclusion for $C_{E,a}$ follows by inclusion in $K_a$. This completes Theorem 1. $\square$

## 6. Reading a specified clock from the compact sets

For a positive target $b$, $j,d\ge0$, and $t=2^j3^{-d}$, if $T^j x=b$ and $u_j(x)=d$, concatenate this segment with any inverse sequence from $x$. Its terminal value at $b$ is $1/t$ times the value at $x$. Thus $K_x\subseteq t K_b$. If either equality fails, TD (1) gives $M_x\perp\mathcal S_t M_b$. By (1) and the scaling of Hausdorff measure this gives $\mathcal H^\psi(K_x\cap t K_b)=0$.

For first entry take $x$ outside the forward orbit of $E$, including the points of $E$ in that orbit. In particular this condition holds for $E=\{1\}$ and $x>2$. No inverse sequence from $x$ can meet $E$, since a visit to $z\in E$ would give a forward path from $z$ to $x$. Thus if $x$ first reaches $E$ through $a$ with pair $j,d$, concatenation gives
$$
                             K_x\subseteq t C_{E,a}.
$$
If $x$ never enters, the preceding visit argument gives null intersection with $tK_a$ for every $j,d$. Otherwise write $b,j',d'$ for the actual first entrant and clocks, and $t'=2^{j'}3^{-d'}$. We have $K_x\subseteq t'C_{E,b}$. If $(a,j,d)\ne(b,j',d')$, the two scaled entrance measures are singular by TD (6) and uniqueness of the exponents of two and three. By (1) the intersection of the scaled compact sets is null. This proves the dichotomy, including (4).

When $3\nmid x$, the positive alternative has measure $\sqrt\sigma h(x)>0$ by IC (19). In fact it is bounded below by an absolute positive constant by IC (13) and (19). For a positive multiple of three $x=2^l v$ with $v$ odd, the first $l$ even steps and the odd step take it to $(3v+1)/2$, prime to three. None of the preceding states is 1. Thus to recover first-arrival clocks from that new start one adds $(l+1,1)$. This proves Theorem 2. $\square$

The compact sets in (4) depend only on the integer predecessor rule. Compactness in §1 uses the finiteness of the set of finite first-entry dates at each bounded size, with no quantitative estimate of its largest element. In particular the geometric criterion alone does not make the absence of a visit effectively detectable.

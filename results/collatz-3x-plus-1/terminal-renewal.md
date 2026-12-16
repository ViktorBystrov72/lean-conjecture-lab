# An independent random product criterion for translation symmetries of the Collatz measures

16 December 2026 · Research manuscript

Let $T(2x)=x,\ T(2x+1)=3x+2$, and let $u_k(x)$ count odd inputs in the first $k$ steps. Use the full visit measures $M_a$ of [Integer clocks](integer-clocks.md) in the coordinate $x3^d2^{-k}$ at $T^k x=a,\ u_k(x)=d$. For $c>0$ write $\mathcal S_c\mu=c(y\mapsto cy)_*\mu$. Define
$$
 \mathcal V=\sum_{e\in\mathbb Z,\ a\ge1}\mathcal S_{3^{-e}}M_a,\qquad
 \mathcal P=\{t\in\mathbb R:\mathcal V(A+t)=\mathcal V(A)
                     \text{ for all Borel }A,A+t\subset(0,\infty)\}.
$$
For the simple symmetric sign walk let
$$
       p_n(v)=2^{-n}\binom n{(n+v)/2}
$$
on its support, zero elsewhere. Consider independent identically distributed pairs $(\Delta H_i,\Delta X_i)$ with mass function
$$
 \boxed{\displaystyle
       P(n,v)=\frac{v^2}{n^2}\,p_n(v)^2
             \qquad(n\ge1,\ v\in\mathbb Z).}                    \tag{1}
$$
Write $H_j=\sum_{i=1}^j\Delta H_i,\ X_j=\sum_{i=1}^j\Delta X_i$, starting from $(0,0)$. The first coordinate increases strictly. The normalization of (1) is part of the proof.

**Theorem.** For every real $t$,
$$
 \boxed{\displaystyle
     t\in\mathcal P\quad\Longleftrightarrow\quad
       \left\|t\prod_{i=1}^j\frac{2^{\Delta H_i}}{3^{(\Delta H_i-\Delta X_i)/2}}\right\|
                                  \longrightarrow0
                         \quad\text{almost surely as }j\to\infty .} \tag{2}
$$
Here $\|x\|$ is distance to the nearest integer. Equivalently, almost surely there are only finitely many $j$ with distance greater than $1/16$. If $t\notin\mathcal P$, such indices occur infinitely often with probability one.

By [A binary criterion](terminal-shift-criterion.md), TSC, Theorem 1, (2) characterizes the intercepts $t$ for which some pair $M_a,M_b$ has nonzero overlap under an affine map $y\mapsto wy+t,\ w\ne0$. It also characterizes convergence in total variation of the small translates by $t(3/4)^m$ to the original measure for every finite positive $\mu\ll\mathcal V$, or for one such nonzero measure. The product experiment in (2) uses only the explicit independent increments in (1). In particular it requires no Collatz paths. We do not settle whether any nonzero $t$ passes this test.

For another formulation put $\epsilon=10^{-10},\ \alpha=1+\epsilon/8,\ N_i=2^{\lceil\alpha^i\rceil}$, as in TSC. The event of visiting a marked site in a set of lengths $I$ has probability
$$
  b_t(I)=\Pr\{\exists j\ge1:\ H_j\in I,\quad
             \|t\,2^{H_j}3^{(X_j-H_j)/2}\|>1/16\}.
$$
Then (2) is equivalent to
$$
                    \sum_i b_t([N_{i-1},N_i])<\infty .           \tag{3}
$$
The first finitely many ranges can be omitted. We use this spacing to relate (2) to the tests of TSC.

**Inputs.** Besides TSC we use the canonical squares and departure estimate of [The critical Gaussian test](terminal-shift-boundary.md), SB (8), (16), as recorded in TSC (6)–(7), the two-sided survival comparison and elementary drift bounds in [Shift capacity](shift-capacity.md), CA (8a), (10)–(12), §§4–6, and the bounded-offset consequence of [Return estimates](shift-entrance.md), SE (13). The argument at marked sites is related to [Weighted capacity](terminal-weighted-capacity.md), WC §2. We include details for the weights and stopping times here. These recent manuscript proofs have no external review or formal verification. No general convergence hypothesis for integer trajectories is used.

## 1. A renewal kernel

Work on the lattice of pairs $(n,v)\in\mathbb Z^2$ with $n\equiv v\bmod 2$, using ordinary space-time convolution and kernels zero for negative time. Write $\delta$ for the unit mass at the origin. Let $S_n=\sum_{i\le n}\xi_i$ for independent fair signs, let $A_i$ be independent fair bits independent of the signs, and put $Y_n=\sum_{i\le n} A_i\xi_i$. Define
$$
       G_n(v)=\Pr(S_n=v,\ Y_i\ne0\text{ for }1\le i\le n).
$$
At $n=0$ this gives the unit mass. At positive times survival forces $A_1=1$, so $G_n=K_n/2$ for the kernel in CA (4). By CA (8a), with $S'_n$ an independent sign sum,
$$
       G_n(v)=\frac{p_n(v)}{2n}\,\mathbb E|v+S'_n|
        \asymp p_n(v)(n^{-1/2}+|v|/n) \qquad(n\ge1).             \tag{4}
$$
For example the lower bound on the absolute moment follows from convexity, symmetry and $\mathbb E|S'_n|\gg\sqrt n$. The formula itself follows by conditioning on $S_n$ and $2Y_n-S_n$, two independent sign sums. Given their totals the selected increments in $Y$ are exchangeable, and the cyclic ballot count for increments in $\{-1,0,1\}$ gives survival probability $|Y_n|/n$.

**Lemma 1.** The renewal process of (1) visits $(n,v)$ with probability $G_n(v)$.

Indeed the joint mass of $S_n=v,Y_n=0$ is $U_n(v)=p_n(v)^2$, using the two independent sums. Splitting at the last zero of $Y$ gives $p=U*G$. Let $p^{(1)}$ denote the law of one sign at time one. Then $(\delta-p^{(1)})*p=\delta$. At $n\ge1$,
$$
 \begin{split}
    (p^{(1)}*U-U)_n(v)
      &=\tfrac14\big(p_{n-1}(v-1)-p_{n-1}(v+1)\big)^2\\
      &=(v/n)^2p_n(v)^2.
 \end{split}
$$
Consequently $(\delta-P)*G=\delta$. All operations are finite at a prescribed time. To see that $P$ has total mass one, sum over $v$ after multiplying the last identity by $z^n,\ 0<z<1$. The generating function for the masses of $G$ tends to infinity as $z\uparrow1$, by (4) and $\sum_v G_n(v)\asymp n^{-1/2}$. The one for $P$ therefore tends to one. Thus $G=\sum_{j\ge0}P^{*j}$ is the visit probability, since there is at most one visit to each level. $\square$

For a finite set $E$ of sites of positive time, write $b(E)$ for its hitting probability from the origin. The first-hit mass $\eta_E(y)$ at $y\in E$ satisfies
$$
             (G*\eta_E)(z)\le G(z),\qquad
                     (G*\eta_E)(z)=G(z)\quad(z\in E).            \tag{5}
$$
This is the Markov property at the first visit to $E$. For $f\ge0$ write
$$
                      G^* f(z)=\sum_y G(y-z) f(y).
$$
A useful exact dual formula is
$$
       b(E)=\max\left\{\sum_{y\in E}G(y) f(y):
               f\ge0,\ \operatorname{supp} f\subseteq E,\
                              G^* f\le1\right\}.                 \tag{6}
$$
Indeed (5) bounds the sum by $\langle\eta_E,G^* f\rangle\le b(E)$. Equality is attained with $f(y)$ on $E$ equal to the probability from $y$ of no **later** visit to $E$, and zero elsewhere. By counting the last visit, $G^* f(z)$ is then the probability from $z$ of visiting $E$, including the start. These formulas permit sites unreachable from the origin. In fixed finite time windows all sites with $|v|>n$ can also be omitted from a hitting event.

For later use the uniform Gaussian bound on $p_n$ and its lower estimate in the central range give
$$
 G_n(v)\ll W_n(v),\qquad
 W_n(v)=\frac{1+|v|/\sqrt n}{n}\,e^{-v^2/(2n)},\qquad
 G_n(v)\asymp W_n(v)\quad (|v|\le\sqrt n\log^3 n)                \tag{7}
$$
on the indicated parity. These follow by Stirling, using $v^4/n^3=o(1)$ in the last range and the strict entropy improvement outside $|v|\le n/2$, as in WC §1.1.

## 2. The series and the almost sure condition

Consider the events in (3), temporarily keeping only sites with $|X_j|\le\sqrt{H_j}\log^2 H_j$. The probability of a discarded site at time $H$ is smaller than every inverse power of $H$, by (7). The sum of these errors is finite.

Let $E_i$ be the retained marked sites in the $i$-th interval, $b_i=b(E_i)$. For $k\ge i+2$ and large $i$, let $y\in E_i,\ z\in E_k$. Then
$$
                            G(z-y)\ll G(z) .                     \tag{8}
$$
Indeed for $y=(h,x),\ z=(H,v)$ we have $h\le H^{1/\alpha+o(1)}$, and
$$
        \left|(v-x)^2/(H-h)-v^2/H\right|
                        \ll\sqrt{h/H}\log^4 H=o(1).
$$
Use the upper bound in (7) on the difference and the lower bound on $z$. By the last-visit representation of (6), the chance from $y$ of visiting $E_k$ is $O(b_k)$. Thus the probability of both events is $O(b_i b_k)$ by stopping at the first hit of $E_i$.

If the series diverges, restrict to one parity of indices on which it diverges. On any tail the count of events on a sufficiently long finite segment has second moment bounded by a constant times the square of its mean, by (8). Cauchy–Schwarz gives a fixed positive probability of some event on that tail. Hence the event of infinitely many hits has positive probability. It is unchanged by every finite permutation of the independent identically distributed increments, since all sufficiently late partial sums stay the same. The Hewitt–Savage zero-one law gives probability one. For completeness, an invariant event can be approximated in probability to error $\delta$ by one using the first $m$ increments. Swapping these with the next $m$ gives an independent approximation with the same error. Letting $\delta\downarrow0$ shows that the event probability equals its square. Convergence of the series implies only finitely many events by the union bound on a tail. This proves the asserted dichotomy for the fixed threshold.

If the distances exceed some fixed $0<\eta<1/16$ infinitely often, there are almost surely infinitely many distances above $1/16$. Indeed $P(1,1)=1/4$. A fixed run of $k$ such increments multiplies the current value successively by two, crossing the threshold if it started above $\eta$, for $2^k\eta>1/16$. Up to the first crossing there is no wrap beyond distance $1/2$. Use successive first exceedances of $\eta$ after disjoint trials of length $k$. At each such stopping time the trial succeeds with conditional probability at least $4^{-k}$. The probability of $r$ successive defined failures is at most $(1-4^{-k})^r$. Apply this argument after each deterministic index and use a countable sequence of $\eta$'s decreasing to zero. This proves the equivalence of the right side of (2) with (3).


## 3. The integer experiment and necessity

### 3.1. Occupation of a site at a departure

For an even integer $l$, an integer $j$ and the sign coordinate $x$ at a remaining length $H$, write
$$
 \Theta(H,x)=t\,2^H3^{(x-H)/2},\qquad A_j=[\Theta(l,2j)] .
$$
Here $[\,\cdot\,]$ is the nearest integer, with ties rounded upwards. A site is marked if $\|\Theta(H,x)\|>1/16$. Use inputs $X,X+A_j$ with fair low bits in $X$. They may be integers of either sign, as only residues matter. Let
$$
 H=l-d,\quad x_d=2j+2u_d(X)-d,\quad
 J_d=|u_d(X+A_j)-u_d(X)|,\quad
                         y_d=(l-d,x_d).
$$
Use the filtration $\mathcal F_d$ of the first $d$ bits. The first sign $x_{d+1}-x_d$ is conditionally fair. The event that the next parities differ is known before the sign and is called an active step. Let $D_d$ be the indicator of an active step at $J_d=0$, a departure.

Sum over any subset of the indices $|j|\le J_l^*=\lceil\sqrt l\log l\rceil$, and optionally restrict the dates of departures. Set
$$
                  F(H,x)=\sum_j\mathbb E[D_{l-H}{\bf1}_{x_{l-H}=x}]
$$
on the retained dates and zero elsewhere. We have the uniform bound
$$
                            G^* F\ll1 .                          \tag{9}
$$
In fact for any fixed $j$, the departures can be convolved forward in elapsed time with $K$ of CA (10)–(11), with result bounded by a constant times the marginal sign law. This follows by the lower survival estimate at all large ages and uniqueness of the surviving excursion, using $K\le p$ at bounded ages. All offsets of odd difference at a departure can be treated by a positive representative modulo the required power of two. Reversing the time coordinate from $d$ to $H$ gives $G^*$, since $G\le K$ and the spatial kernel is symmetric. Summing the marginals gives at most $\sum_j p_d(x-2j)\le1$. The bound holds on the whole lattice. For negative remaining lengths one may extend the integer experiment by the necessary fair bits. At lengths greater than $l$ the sum is empty.

The contribution of the surviving excursions similarly gives at every date
$$
 \sum_j\Pr(J_d>0,\ x_d=x)
        \le C(G^* F)(l-d,x)                                    \tag{10}
$$
if $F$ includes every departure before $d$. Indeed use the upper bound of CA (10) and $K\le2G$.

We will need the elementary contraction for additive errors, including an initial rounding error in the second branch. Write the two positions as
$$
 T^d X=3^{u_d(X)}2^{-d}X+Z_d^{(1)},\qquad
 T^d(X+A_j)=3^{u_d(X+A_j)}2^{-d}(X+\Theta(l,2j))+Z_d^{(2)} .
$$
Thus $Z_0^{(1)}=0,\ |Z_0^{(2)}|\le1/2$, and both follow $Z\mapsto3^b Z/2+b/2$ at parity $b$. Order by current counts, with either tie rule, and put
$$
        V_d=|3^{-J_d}Z_d^{(\mathrm{high})}-Z_d^{(\mathrm{low})}|^{1/2},
        \qquad I_d={\bf1}_{J_d>0}+D_d .
$$
At a tie the position difference is exactly $\Theta(l-d,x_d)+Z_d^{(2)}-Z_d^{(1)}$. The order cannot reverse strictly in one step. The update in CA §4 gives
$$
 V_{d+1}\le c_d V_d+I_d,\qquad
 \mathbb E(c_d\mid\mathcal F_d)\le\vartheta
                       =\frac{1+\sqrt3}{2\sqrt2}<1 .             \tag{11}
$$
At a positive gap take $c_d=3^{b/2}/\sqrt2$ with $b$ the parity of the lower branch, and at a tie of equal parities use the common one. At a departure take the even branch first in the update, giving $c_d=1/\sqrt2$. In particular $\sup_{j,d}\mathbb E V_d\ll1$.

### 3.2. Bounding a first mark by actual departures

Suppose $t\in\mathcal P$. Use $l=N_{i+1}$, $|j|\le\sqrt l$, and all departures at $0\le d\le l-N_{i-1}$. Let $E$ be the marked sites in $N_{i-1}\le H\le N_i$ with $|x|\le\sqrt H\log^2 H$. Here $H=o(l)$ and $\sqrt H\log^2 H=o(\sqrt l)$. For $y=(H,x)\in E$, the local binomial bound gives
$$
               \sum_{|j|\le\sqrt l} \Pr(x_{l-H}=x)\gg1 .
$$
On this site a tie requires $V_{l-H}>1/4$, since the position difference is integral. For $a\ge1$ set
$$
     R_a(v)=\vartheta^{a-1}{\bf1}_{|v|\le a,\ v\equiv a\ (2)},
                     \qquad R_0(v)={\bf1}_{v=0}.
$$
For the positive gap use (10). For the ties iterate (11), as in WC §2.2. A term from $I_{d-a}$ can arrive only from $x-v$ with the indicated displacement. Drop the subsequent restrictions on the signs. Conditional expectation of the product of the remaining $a-1$ factors given the history at $d-a+1$ is at most $\vartheta^{a-1}$. The initial errors contribute $O(\sqrt l\,\vartheta^{l-H})$. Equations (9)–(11), with the unit term of $G$ for a departure itself, therefore give
$$
                      1\ll ((R*G)^*F)(y)
                                \qquad (y\in E) .               \tag{12}
$$
The negligible initial term has been absorbed on the left for large $i$.

Multiply by the first-hit mass in (5), sum, and commute the two convolutions. It follows that
$$
           b(E)\ll\sum_y F(y)(R*G)(y).
$$
At $H\ge N_{i-1}$, $|x|\le\sqrt H\log^2 l$, this last kernel is $O(G_H(x))$ up to an error smaller than every inverse power of $l$. Indeed truncate $a\le\log^2 l$ in $R$, then use (7) and
$$
        (|x|a+a^2)/H+x^2a/H^2=o(1).
$$
For $|x|>\sqrt H\log^2 l$ the whole kernel is smaller than every inverse power, by the same truncation. The number of indices, dates and possible positions of the integer experiment is polynomial in $l$. Hence, including the discarded marks by (7),
$$
 b_t([N_{i-1},N_i])
   \ll \sum_{|j|\le\sqrt l}
       \mathbb E\!\!\sum_{\substack{0\le d\le l-N_{i-1}\\
                          |x_d|\le\sqrt{l-d}\log^2 l}}
                  D_d W_{l-d}(x_d)+O_A(l^{-A})                  \tag{13}
$$
for every fixed $A>0$.

To finish necessity we spell out which estimate of SB is needed. Put $R'=2\lfloor l^{1-\epsilon}/2\rfloor,\ q=l-R'$ and $f(x)=\exp(-x^2/(2R'))$. For the canonical pair from $2j$ set
$$
 D_l(t)=\frac1{\sqrt{R'}}\sum_{|j|\le J_l^*} e^{-6j^2/l}
      \mathbb E\left[
       \left(f(x_q)-f(2j+2u_q(X+A_j)-q)\right)^2\right] .
$$
This is TSC (4), and $\sum_i D_{N_i}(t)<\infty$ by that theorem. Since $(1-\epsilon/2)\alpha^2<1$, we have $N_{i-1}\ge l^{1-\epsilon/2}$ eventually. Apply SB (16) to these already matched canonical pairs as in TSC (7), with the start at the full length $l$. The sum in (13) is $O(D_l(t)+l^{-\eta})$ for some $\eta>0$. Indeed $e^{-6j^2/l}\ge e^{-6}$ there and the per-pair additive error $O(l^{-1/10000})$ is summed with factor $O(\sqrt{l/R'})$. Thus (3) follows.

## 4. A weighted estimate at ties

We now work towards sufficiency. Take large even $l$, an integer $b$ with
$$
                   l^{1-\epsilon}\le b<l,
                   \qquad p=l-b,
$$
and the canonical pairs of §3 for $|j|\le J_l^*$. The aim of §§4–5 is the uniform inequality
$$
         Z:=\sum_j\mathbb E\sum_{d<p}D_d\,G_{l-d}(x_d)
                           \ll b_t([b,l])+O(l^{-1/3}).           \tag{14}
$$
Weights are evaluated at the first coordinate of the pair. In estimates throughout these sections an error $O_A(l^{-A})$ for every fixed $A>0$ can absorb any fixed polynomial number of terms. We denote such errors by $\mathcal E_l$, with no requirement that the same error occurs at different uses.

### 4.1. The weight on a moving path

Set $\omega_d=G_{l-d}(x_d)$ for $d\le p$, and $H=l-d$. We have
$$
 \begin{split}
    \sum_j\mathbb E\omega_d&\ll H^{-1/2},\qquad
                          \omega_d\ll H^{-1},\\
    \mathbb E((H-1)\omega_{d+1}\mid\mathcal F_d)
                       &\le H\omega_d\qquad(d<p).
 \end{split}                                                     \tag{15}
$$
The first line follows from (4), (7) and the aggregate marginal bound of §3.1. For the second put $m_H(x)=\mathbb E|x+S'_H|$. The two successor masses $p_{H-1}(x\pm1)$ average to $p_H(x)$ and, on the support, are $p_H(x)(1\mp x/H)$. The two values $m_{H-1}(x\pm1)$ average to $m_H(x)$. Their ordering is opposite to that of the first two masses, by symmetry and convexity. Thus the average of the products is at most the product of the averages. Equation (4) proves (15), including sites outside the support.

We also have the following pathwise comparison for $0\le k\le l^{1/5}$ with $d+k\le p$:
$$
       |\omega_{d+k}-\omega_d|
              \le o(1)\,\omega_d+\mathcal E_l .                  \tag{16}
$$
The error here can be chosen deterministic. If $|x_d|\le\sqrt H\log^2 l$, the one-step ratios for $p_H(x)$ just given differ from one by $O(\log^2 l/\sqrt b)$ along the whole stretch. The $m$-factors differ by at most two per step and are $\gg\sqrt b$. The factors $1/H$ have relative variation $O(1/b)$ per step. Hence even the product of the ratios tends to one uniformly. If $|x_d|$ is larger, all the weights are $\mathcal E_l$ by (7) and the bound on the displacement. This proof also works for a bounded number of reversed steps, and for every prescribed displacement of the correct parity bounded by the number of steps.

### 4.2. Weighted time at positive gaps

Write $A_d^*$ for the indicator of an active step. Fix
$$
                        \vartheta<w<z<1 .
$$
We first claim
$$
 \sum_j\mathbb E\sum_{d<p}\omega_d
        {\bf1}_{J_d>0}z^{J_d} A_d^*
                             \ll Z+b^{-1/2}.                    \tag{17}
$$
Use the bounded nonnegative function $F_0(r)=1-z^r$ of the absolute gap. On a positive active step the conditional mean increment is
$$
              -\big((z+z^{-1})/2-1\big)z^{J_d}.
$$
The absolute increment is $O_z(z^{J_d})$. At a departure the increment is $1-z$ and otherwise it vanishes. In the product $\omega_d F_0(J_d)$, (15) bounds the conditional mean increment from the change of weight alone by $\omega_d/(H-1)$. On an active step (16) bounds the cross term in absolute value by $o(1)\omega_d z^{J_d}+\mathcal E_l$. Absorb it into the negative drift at positive gaps and charge departures by $O(\omega_d D_d)$. The initial product is zero and the terminal one nonnegative. Summing and using $\sum_{H>b} H^{-3/2}\ll b^{-1/2}$ proves (17).

It follows that
$$
       \sum_j\mathbb E\sum_{d<p}\omega_d
                      w^{J_d}{\bf1}_{J_d>0}\ll Z+b^{-1/2}.        \tag{18}
$$
Indeed, at entry to a positive gap $r$, the waiting time through the next active step has conditional mean $O(w_r)$, $w_r=2+v_2(3^r-1)$, by CA (12). The same bound holds given any history in this wait, extending with fresh bits if necessary. Iterating Markov's inequality on blocks of length $\lceil C w_r\rceil$ gives a tail $O(\exp(-c k/w_r))$ at $k$. Here $w_r\ll\log(l+2)$ for $1\le r\le l$, by CA (12). Thus waits past $\log^3 l$ cost $\mathcal E_l$ even when charged through $p$ and summed over all possible entries. Up to that cutoff use (16). At an entry at date $s$ the conditional expected cost of the stay, truncated at $p$, is at most
$C w^r w_r \omega_s+\mathcal E_l$. Every such entry follows a departure or a positive active step. Since $w^r w_r\ll z^r$, $|J_{s-1}-r|=1$ and (16) compares the adjacent weights, (17) proves (18).

### 4.3. Weighted additive errors

We obtain the counterpart of CA (20):
$$
     \boxed{\displaystyle
      \sum_j\mathbb E\sum_{d\le p}\omega_d
              {\bf1}_{J_d=0}V_d\ll Z+b^{-1/2}.}                  \tag{19}
$$
Multiply (11) by $w^{J_{d+1}}\omega_{d+1}$, using $w^{J_{d+1}}\le w^{J_d-1}$. For the main term (16) and conditional expectation give contraction coefficient at most $(1+o(1))\vartheta/w<1$. The other terms cost $O(\omega_d w^{J_d} I_d)$, up to an error bounded in mean by $\mathcal E_l$ since $\mathbb E V_d\ll1$. The initial sum is $O(l^{-1/2})$ by (15), including the rounding error. Sum the contraction and apply (18). This proves (19).

## 5. Locating the weighted departures

We show that a fixed fraction of $Z$, up to a power error, is at departures within a bounded number of steps of marks. The weighting by the residual length requires care when two successive departures are far apart.

### 5.1. Long intervals between departures

For each index $j$ order the departures before $p$. Consider consecutive ones $s<d$ with gap greater than a fixed integer $R_0$. We claim
$$
 \begin{split}
 &\sum_j\mathbb E
    \sum_{\substack{s<d\ {\rm consecutive},\ d-s>R_0\\
                        y_{d+1}\ {\rm unmarked}}} \omega_d\\
 &\hspace{15mm}\ll
      (R_0^{-1/2}+\vartheta^{R_0/2})(Z+b^{-1/2})
                     +o(1) Z+\mathcal E_l .                     \tag{20}
 \end{split}
$$
The implicit constant in the first term is independent of $R_0$.

Let $v$ be the return time to zero after the departure at $s$. At $v$ the signed position difference is a known integer $B$. If it vanishes there is no next departure. Otherwise $d-v=v_2(B)$, since an equal-parity step multiplies the difference by an odd number and divides by two. Thus given the history at this return, the length $m=d-v$ of the wait and whether $d<p$ are known. A departure at $d$ has odd position difference. If $V_d^2<1/4$, then $\Theta(l-d,x_d)$ is within $1/4$ of that odd integer. Either possible multiplier $1/2$ or $3/2$ then puts the next phase at distance greater than $1/8$ from the integers. In (20) we must therefore have $V_d\ge1/2$.

If $m>R_0/2$, use the equal-parity updates through the wait. Conditionally at $v$,
$$
              \mathbb E(V_d\mid\mathcal F_v)=\vartheta^m V_v .
$$
For $m\le L_0=\lfloor l^{1/5}\rfloor$ compare $\omega_d$ with $\omega_v$ by (16), and for $m>L_0$ use $\omega_d\ll1$. Hence the cost for these waits is
$O(\vartheta^{R_0/2}(Z+b^{-1/2}))+\mathcal E_l$ by (19). For the longer waits the bound follows by summing $\vartheta^{L_0}\mathbb E V_v$ over all deterministic $v,j$. Each return is used at most once.

In the remaining case $m\le R_0/2$, survival after $s$ is required for more than $R_0/2$ steps. If $d-s\le L_0$, (16) and the conditional survival bound $O(R_0^{-1/2})$ from CA (10) give $O(R_0^{-1/2}Z)+\mathcal E_l$. For $d-s>L_0$ we require survival to $s+a$, $a=\lfloor L_0/2\rfloor$, for large $l$. The event of that survival is known at $s+a$, and the next departure after $s$, capped at $p$, is a stopping time. On the survival event it is at least $s+a$. By (15) the conditional expected weight there is at most $(l/b)\omega_{s+a}$. Apply (16) on the first $a$ steps and the survival bound $O(a^{-1/2})$ at $s$. The total contribution is at most
$$
                  C(l/b)a^{-1/2}Z+\mathcal E_l=o(1)Z+\mathcal E_l .
$$
Only $s$ with $s+a\le p$ can contribute. The stopping argument may equivalently use the maximum of $s+a$ and the capped time throughout. This proves (20).


### 5.2. A fixed window about a mark

Choose a large constant $K_0$. At a departure $s$ with $V_s\le K_0$, start a further branch at the first position plus $[\Theta(l-s,x_s)]$, at the count of the first branch. The new and the actual second positions differ by a fixed integer of magnitude at most $1+K_0^2$. Given the history at $s$, both have the same odd coefficient on the unused bits. By SE (13), for any fixed $\delta>0$ there is a fixed positive integer $h_0$ such that they agree in position and count after $h_0$ further steps except with conditional probability at most $\delta$. This estimate is taken before imposing any condition on the following marks.

On a run $s,\ldots,d+1$ of unmarked sites let $m_i=[\Theta(l-i,x_i)]$. For the next parity $b_i$ on the first branch,
$$
                       |3^{b_i}m_i-2m_{i+1}|\le5/16<1,
$$
so the integer on the left is zero. In particular $m_i$ is even through $i=d$. The further branch follows exactly the first parities on this run. If the comparison succeeds, the actual second branch cannot depart at $d\ge s+h_0$ during the run.

Put $C_0=h_0 R_0$. A departure at $d$ will be called near a mark if at least one site $y_i$ with $(d-C_0)_+\le i\le d+1$ is marked. Skipping the first $h_0$ departures of each row costs
$$
               O(h_0\sqrt l\log l/b)=O(l^{-1/3})
$$
at fixed $h_0$ by (15). For every other departure not near a mark, inspect the last $h_0$ gaps between consecutive departures, including the one ending at $d$.

If all are at most $R_0$, the departure $s$ earlier by $h_0$ places is in the window and $d\ge s+h_0$. Either $V_s>K_0$ or the comparison starting there failed. Each $s$ is used at most once. By (16), (19) and the conditional probability bound their total cost is
$$
                O(K_0^{-1})(Z+b^{-1/2})+2\delta Z+\mathcal E_l .
$$
If some gap is longer, take the last one of these. Its ending departure and the next sign are within the window, so (20) applies. The ending weight is comparable by (16) up to $\mathcal E_l$, and each such gap can be counted at most $h_0$ times. First choose $K_0$ large and $\delta$ small to make the short-gap coefficient less than $1/4$, then fix $h_0$, and finally take $R_0$ large to make the long-gap coefficient less than $1/4$ for all sufficiently large $l$. We conclude that
$$
       Z\ll \sum_j\mathbb E\sum_{d<p}
            \omega_d D_d {\bf1}_{d\ {\rm near\ a\ mark}}
                        +O(l^{-1/3}).                            \tag{21}
$$

### 5.3. Moving each source by a bounded vector

Replace the condition in (21) by the deterministic requirement that from the site $y_d$ some displacement $(a,v)$, $-1\le a\le C_0,\ |v|\le |a|,\ v\equiv a\bmod2$, leads to a marked site of length in $[b,l]$. Recall that the first coordinate decreases along the integer trajectory. This relaxation only increases the sum. For each such vector translate the array $F$ of (9) by the vector, retaining only those sources that land on marks in the interval. By translation invariance of the convolution on the whole lattice and positivity, the translated restricted array $F'$ satisfies $G^* F'\ll1$. In particular we have not conditioned a departure probability on a future sign. The weights at the original and translated sites are comparable up to $\mathcal E_l$ by (16). There are only a bounded number of vectors. By (6) each contributes
$$
                        \sum_y G(y)F'(y)\ll b_t([b,l]).
$$
The time and position ranges of the translated arrays are finite. This argument proves (14).

## 6. From marked sites to the binary comparison

Fix $l\in[N_i,2N_i]\cap 2\mathbb Z,\ b=N_{i-1}$. Then $b\ge l^{1-\epsilon}$ for large $i$. For even $h\in[b,2b]$ let $B(l,h;t)$ be the probability for a uniform residue $X\bmod 2^l$ that
$$
                 u_{l-h}(X)\ne u_{l-h}
                           (X+[t\,2^l3^{-u_l(X)}]).
$$
The fixed-$j$ experiments in §3 give the exact identity of TSC (8)
$$
             B(l,h;t)=\sum_{j\in\mathbb Z}
                 \mathbb E[{\bf1}_{J_{l-h}>0}\,p_h(x_{l-h})].
$$
Indeed insert the indicator of $u_l(X)=l/2-j$, then condition at $l-h$ on the first branch. The terms with $|j|>J_l^*$ are negligible by the binomial tail, dropping the gap condition.

Use the unique departure of the surviving excursion. For a departure with $H=l-d>h,\ x=x_d$, its conditional cost given the history just before its sign is bounded by CA (10) and (4) by
$$
       C\sum_v G_{H-h}(v)\,p_h(x+v)
                   \ll \sqrt{\frac H{H-h}}\, G_H(x).              \tag{22}
$$
In detail, put $r=H-h$. If $p_H(x)>0$, the weights $p_r(v)p_h(x+v)/p_H(x)$ are the probabilities for the sum of the first $r$ signs of a walk conditioned to end at $-x$ at $H$. The mean is $-rx/H$, and the variance is at most $r$ by sampling without replacement. Thus (4) bounds the sum by $C p_H(x)(r^{-1/2}+|x|/H)$, proving (22). If $p_H(x)=0$ both sides vanish.

For each fixed $H$, the average over the stated even $h$ of ${\bf1}_{h<H}\sqrt{H/(H-h)}$, taken to be zero for $h\ge H$, is bounded absolutely. For $H>4b$ this is immediate, and for smaller $H$ sum the inverse square roots of the possible positive ages. The same canonical pairs are used for all $h$. Therefore (14) yields
$$
      \mathbb E_h B(l,h;t)\ll b_t([N_{i-1},2N_i])+O(N_i^{-1/3}).
$$
The enlarged interval is covered by two consecutive intervals of (3) for large $i$. Under (3) the bound is summable in $i$, even after the supremum in $l$. Averaging over $l$ gives precisely the convergent series in TSC (1). The sufficient direction of TSC implies $t\in\mathcal P$. Together with §§2–3 this proves (2) and (3). $\square$

The proof uses a fixed white-site threshold in the integer comparison. Once the renewal law is established, the passage to distance converging to zero uses only independence and the atom $(1,1)$ of (1). It makes no assumption about a distribution of fractional parts of deterministic powers of $4/3$.


## 7. Ordinary dyadic intervals and a deterministic energy

The wide spacing of (3) serves only to connect the proof to TSC. In the statement one can instead use
$$
          \boxed{\displaystyle
           t\in\mathcal P
                \quad\Longleftrightarrow\quad
                \sum_{k\ge1}b_t([2^k,2^{k+1}))<\infty .}          \tag{23}
$$
This assertion uses a maximal bound on the spatial coordinate of the renewal process. We give the proof since the walk can visit a marked site with very atypical displacement.

### 7.1. A maximal estimate and correlations

For $N\ge1$ and $u\ge1$,
$$
         \Pr\left(\max_{j:H_j\le N}|X_j|\ge u\sqrt N\right)
                                      \le C e^{-c u^2}.           \tag{24}
$$
Condition first on all time increments. For one increment of length $n$, the conditional spatial law is symmetric with tails bounded by $C\exp(-c v^2/n)$ at absolute displacement $v$. Indeed the normalizing mass of that time in (1) is $\asymp n^{-3/2}$, by summing on $\sqrt n\le |v|\le2\sqrt n$ for the lower bound at large $n$ and using the binomial upper bound for the upper bound. The finitely many smaller $n$ have positive masses. Thus the conditional $2r$-th moment is at most $r!(C_1 n)^r$ for $r\ge1$. Expanding the exponential and using $(2r)!\ge (r!)^2$, its conditional moment generating function is at most $\exp(C_1 n\theta^2)$. Given the lengths, the spatial increments are independent. Stop $\exp(\theta X_j-C_1\theta^2 H_j)$ at the first upper crossing before level $N$ or at the last index up to that level. Optimize over $\theta>0$, and apply the same argument to the negative. This proves (24).

In the dyadic block $i$ let $E_i$ be the marked sites with $|x|\le\sqrt H\log^2 H$, and let $b_i=b(E_i)$. As before the omitted sites have summable probabilities. For all $k-i$ larger than a fixed constant we claim
$$
       \Pr(\text{hit both } E_i,E_k)
                 \ll b_i b_k+2^{-(k-i)/2}\sqrt{b_i b_k}.         \tag{25}
$$
Write $y=(h,x)\in E_i,\ z=(H,v)\in E_k,\ X=|x|/\sqrt h,\ Y=|v|/\sqrt H$ and $r=2^{-(k-i)/2}$. The ratio of the bounds in (7) gives
$$
 \frac{G(z-y)}{G(z)}
        \le C(1+C r X)\exp(C r X Y)
        \le C'\big(1+r\exp(c_0(X^2+Y^2))\big).
$$
In the exponential use $v^2/(2H)-(v-x)^2/(2(H-h))\le C r XY$. In the second inequality choose $c_0>0$ sufficiently small for (24), then $r$ small enough and use $e^a-1\le a e^a$ for $a\ge0$. Constants accommodate a fixed initial cutoff on block indices.

Take the first-hit law $\eta_i$ on $E_i$ and the last-hit law $\zeta_k(z)=G(z)f_k(z)$ on $E_k$, with $f_k$ from (6). The joint probability is the sum of the ratio above against $\eta_i(y)\zeta_k(z)$ by the Markov property at the first hit. By (24), the integrals of $e^{2c_0 X^2}$ and $e^{2c_0 Y^2}$ against these two laws are bounded absolutely, since each chosen displacement is dominated by a maximum up to the upper end of its block. Cauchy–Schwarz now proves (25). For the remaining bounded separations use simply the smaller of the two probabilities.

On any finite range of indices put $B=\sum b_i$. By (25) the second moment of the number of hit blocks there is $O(B+B^2)$. Indeed use $2\sqrt{b_i b_k}\le b_i+b_k$ and sum the geometric coefficients. As in §2, a divergent series gives infinitely many hits almost surely, while convergence gives only finitely many. This proves (23).

### 7.2. A deterministic expression on one block

Let $E$ be the marked sites $N\le H<2N,\ |x|\le H$ on the sign lattice. One may use the same fixed threshold $1/16$. For nonnegative arrays supported on $E$ define
$$
 \mathcal I_E(\rho)=
        \sum_{y,z\in E}
                     \frac{G(z-y)}{G(z)}\,\rho(y)\rho(z).
$$
The denominator is positive. The summation has only one nonzero time ordering for distinct sites of distinct times. Use value zero for the supremum below when $E$ is empty. Then
$$
  \boxed{\displaystyle
   \tfrac12 b(E)\le\sup_{0\ne\rho\ge0}\frac{(\sum_y\rho(y))^2}
                 {\,2\mathcal I_E(\rho)-\sum_y\rho(y)^2/G(y)\,}
                  \le b(E).}              \tag{26}
$$
For the upper estimate, the random variable
$\sum_y(\rho(y)/G(y)){\bf1}_{\text{visit }y}$
has mean $\sum_y\rho(y)$ and second moment exactly the denominator, by the two-point visit formula. Apply Cauchy–Schwarz on hitting $E$. For the lower estimate take $\rho=\eta_E$. Then (5) gives $\mathcal I_E(\rho)=\sum_y\rho(y)=b(E)$. This proves the estimates. In particular convergence of the sum of these deterministic suprema at $N=2^k$ characterizes $\mathcal P$.

The hitting probability itself is recovered exactly by a triangular recursion. In order of increasing $H$ set
$$
             \eta_E(z)=G(z)-
                    \sum_{\substack{y\in E\\H(y)<H(z)}}
                              G(z-y)\eta_E(y)
                    \qquad (z\in E).
$$
Here $H(y)$ is the first coordinate of the site. This is (5) with the diagonal term isolated. The answer is $\sum_{z\in E}\eta_E(z)$. Thus (23) tests only the positions of the marked sites in each block and fixed explicit rational kernel values.

## 8. The topology from the random product

For $r\in\mathbb R$ define
$$
        d_*(r)=|r|+
          \mathbb E\sup_{j\ge1}
                 \|r\,2^{H_j}3^{(X_j-H_j)/2}\| .
$$
On $\mathcal P$ the distance $d_*(r-t)$ is complete and separable. If $\mathcal P\ne\{0\}$ its topology is the translation topology of [Periods](terminal-periods.md), (11).

Indeed let $\mathbb T=\mathbb R/\mathbb Z$ and use the complete separable group of sequences $c_0(\mathbb T)$ tending to zero with the supremum distance. By (2), the map sending $r$ to its real value and its sequence of product phases modulo one is an isometry into
$$
                  \mathbb R\times L^0(\Omega,c_0(\mathbb T))
$$
with the sum of the ordinary distance and the expected bounded supremum distance, on the countable product space of the increments. This function space modulo almost sure equality is complete by extracting a subsequence with summable successive expected distances, and separable by approximation by simple functions on finite-coordinate events. Its indicated graph is closed. From any convergent sequence of pairs one can extract a subsequence converging almost surely in the second component. Each coordinate then agrees with the phase at the real limit by continuity. This limit belongs to $\mathcal P$ by (2).

For the topology assertion the graph of the identity between the two complete separable groups is closed, since each topology implies ordinary real convergence. The two projections from that graph are continuous bijective homomorphisms. They are open by the open mapping argument for complete separable groups. In the present translation-invariant metrics the argument is short. Countably many translates of any ball cover the domain. By Baire's theorem the closure of its image has interior. Taking differences shows that the closure of the image of every ball about zero contains a neighborhood of zero. For a given radius $\delta$, apply this fact to balls of radii $\delta/2^{i+1}$, $i\ge1$, taking the image neighborhoods of radii decreasing to zero. Starting with an element of the first neighborhood, successively approximate each remainder by an image from the current ball so that the new remainder belongs to the next neighborhood. The domain series converges inside the ball of radius $\delta$ by completeness, and its image is the required element. This proves openness and equality of the topologies.

In particular for every compact subset of this group the expected supremum of the distances to integers over $j\ge m$ tends to zero uniformly as $m\to\infty$. The functions are bounded, decrease pointwise to zero by (2), and are Lipschitz with constant one in $d_*$. A finite covering by small balls gives uniformity. This statement concerns compactness in the group topology.

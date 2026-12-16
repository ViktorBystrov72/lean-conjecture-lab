# Exceptional slopes for intersections of Collatz measures

16 December 2026 · Research manuscript

Write $T(2x)=x,\ T(2x+1)=3x+2$, let $u_k(x)$ count the odd inputs before shortcut date $k$, and set $\gamma=\log_2 3,\ \sigma=1-\gamma/2$. At an arrival $T^k x=a$ with $u_k(x)=d$ use the real coordinate $y=x3^d2^{-k}$. Denote by $M_a$ the full visit measure of [Integer clocks](integer-clocks.md), IC, namely $h(a)F_a$ transported from $B$ to $y=a-B$ for $3\nmid a$, and zero for $3\mid a$. In this coordinate a first-entry measure $\nu_{E,a}$ from [All dates](all-dates.md), AD, is bounded by $M_a$.

**Theorem.** There is a Borel set $\mathcal E\subset\mathbb R$ of Hausdorff dimension zero, independent of the endpoints and of the map below, with the following property. Let $f:J\to J'$ be a $C^{1,\theta}$ diffeomorphism between compact intervals in the positive half-line, $0<\theta\le1$. Both orientations are allowed. For any positive integers $a,b$, every measure dominated by both $M_a|_J$ and $(f^{-1})_*(M_b|_{J'})$ is concentrated on
$$
                 \boxed{\ \{y\in J:f'(y)\in\mathcal E\}.\ }       \tag{1}
$$
The same holds for submeasures, including first entries for two possibly different target sets. The conclusion concerns the common part of the measures.

In particular the following statements hold.

* For **every** slope $s\ne0$ outside a single set of Hausdorff dimension zero, $y\mapsto sy+t$ gives mutually singular measures for **every** real translation $t$.
* Every non-affine real analytic function on a connected open interval gives mutually singular measures wherever the coordinates are positive. More generally for $C^2$ diffeomorphisms the common part is concentrated where $f''=0$. For example there is mutual singularity on positive intervals for $f(y)=cy^\alpha$, $c>0,\ \alpha\notin\{0,1\}$.
* With the additional carrier identification of [The closed set of inverse values](terminal-carrier.md), TC (1), the same exceptional-set statement holds for the Hausdorff measure of $K_a\cap J\cap f^{-1}(K_b)$ with gauge $\psi(t)=t\sqrt{n\ln\ln n}$, $n=\log_2(1/t)$, and for the corresponding first-entry compact sets. No assertion of empty intersection is made.

The companion [Dilations](terminal-dilations.md) treats all pure positive dilations by a separate argument, including exceptional slopes in (1). Here we do not classify general affine maps at those exceptional slopes.

**Inputs.** We use IC (1), (32), (34a), hence the mixed-modulus estimate [MM](mixed-moduli.md) for small exponential powers of three, the expected label count [Clock multiplicity](clock-multiplicity.md), CM (4), the elementary shift bound [Universal return law](shift-entrance.md), SE (13), and the coalescing count comparison of [Separation by an early meeting](terminal-separation.md), TS §4.2, also following from [Pair activity](shift-collisions.md), CL (1). The experiment follows the window method of [Short prefixes](short-prefix.md), SH §2, TS and the comparison of two scales in [Dilations](terminal-dilations.md). We use a single exact pair of clocks and include the needed precision below. AD §7 enters the consequences involving dimension. The proof of (1) itself does not use the separation theorems or the identification of Hausdorff measure. These are paper arguments in the project, without independent external review or formal verification. The arithmetic inputs and the role of [Tao's published work](https://doi.org/10.1017/fmp.2022.8) are detailed in IC.

## 1. A small set of bad frequencies

Write $\mathscr L_m(x)=(u_m(x),T^m x)$. Put
$$
    v_m=\lfloor m/500\rfloor,\qquad H=2^{v_m},\qquad M=2^m .
$$
Use large integers $m$. Divide the integers in $[0,M)$ into aligned blocks $B$ of length $H$. In each $B$ partition the starts by equality of $\mathscr L_m$, with classes $\mathcal P_B$. The same partitions apply in any translate of $[0,M)$ by a multiple of $M$, since adding $c2^m$ to the start adds $c3^u$ to the endpoint at count $u$. Define, with $e(x)=e^{2\pi i x}$,
$$
 G_m(\alpha)=\frac1M\sum_B\sum_{A\in\mathcal P_B}
             \left|\sum_{x\in A} e(\alpha (x-\min B))\right|.
$$
For **any** complex function $F$ of $\mathscr L_m$, bounded by one, the absolute normalized sum of $F e(\alpha x)$ on any such translate is bounded by $G_m(\alpha)$. On each class the subtracted origin changes only a phase. We have
$$
 0\le G_m\le1,\qquad \operatorname{Lip}(G_m)\le2\pi H,\qquad
 \int_0^1 G_m(\alpha)^2\,d\alpha\ll \sqrt m/H .                  \tag{2}
$$
Indeed CM (4) at $b=v_m,\ n=2v_m,\ t=m$ bounds the mean of $\#\mathcal P_B$ over these blocks by $O(1+v_m/\sqrt m)$. Its hypotheses $2^b H\le2^n,\ 2b\le n,\ t\ge200n$ hold. By Cauchy–Schwarz over all classes and Parseval for each inner sum, the integral is at most the total number of classes divided by $M$. The use of small blocks gives both the small Lipschitz constant and the small mean square.

Fix $0<\epsilon<1/20$ and put $q=\lfloor\epsilon v_m/8\rfloor$. Call a real number $s$ bad at $(m,\epsilon)$ if
$$
 \max_{\substack{1\le j\le 2^{3q}\\0\le r\le m^{2/3}}}
       G_m(j\,2^{-q}3^{-r}s)>H^{-\epsilon}                     \tag{3}
$$
with integer indices. Let $B_\epsilon$ consist of slopes bad for infinitely many $m$. Then
$$
                      \dim_{\rm H} B_\epsilon\le 6\epsilon.      \tag{4}
$$
In a period of the frequency variable, the set $G_m>H^{-\epsilon}$ is covered by $O(\sqrt m H^{3\epsilon})$ intervals of length comparable to $H^{-1-\epsilon}$. Use a grid of that mesh with a small constant factor. On each cell meeting the set, (2) gives $G_m\ge H^{-\epsilon}/2$, and its squared integral pays for the cell. At fixed $\epsilon$ and large $m$, the multipliers in (3) lie between $H^{-\epsilon/4}$ and $H^{\epsilon/4}$, and there are at most $H^{\epsilon/2}$ of them. On a bounded interval of slopes each multiplier uses $O(H^{\epsilon/4})$ periods. Pull back the covers. The resulting intervals have length at most $H^{-1}$ for large $m$, and their number is $O(\sqrt m H^{4\epsilon})$ with an interval-dependent constant. Summability at every dimension larger than $6\epsilon$ proves (4).

Take $\epsilon_i=1/(i+21)$, $i\ge1$, and set
$$
 B_*=\bigcup_{n\ge1}\bigcap_{i\ge n}B_{\epsilon_i},\qquad
 \mathcal E=\{0\}\cup B_*\cup\{s\ne0:1/s\in B_*\}.
$$
These sets are Borel. By (4) and local Lipschitz continuity of inversion away from zero, $\dim_{\rm H}\mathcal E=0$. In particular outside $\mathcal E$ the reciprocal slope is good for all sufficiently large $m$ at arbitrarily small fixed choices of $\epsilon_i$.

## 2. One exact pair and a late cut

Write $\varphi$ for the standard normal density and $\pi_n(i)=2^{-n}\binom ni$, taken as zero for invalid indices. Let $k=2d\to\infty$ be even, and put $R=2^k3^{-d}=2^{\sigma k}$. Use $J,J'$ also for any fixed smaller compact interval of positive length and its image by $f$. Set $\phi=f^{-1}$ and fix $K\ge1$ bounding both derivatives in absolute value on the original intervals. Partition $J$ into $2^h$ cells $J_P$ of equal length $\Delta=2^{-h}|J|$. Use half-open cells, assigning any remaining endpoint to one of them. Let $P$ be uniform among the cells. For each $P$ define
$$
 \begin{array}{rl}
 w^a(P)&=\Pr\{\mathscr L_k(x)=(d,a):x\text{ uniform in }R J_P\},\\
 w^b(P)&=\Pr\{\mathscr L_k(x)=(d,b):x\text{ uniform in }R f(J_P)\},
 \end{array}
$$
where the samples are integers. As $k\to\infty$ for fixed $h$, IC (1) gives
$$
 \frac{w^a(P)}{\pi_k(d)}\longrightarrow\frac{M_a(J_P)}{\Delta},
 \qquad
 \frac{w^b(P)}{\pi_k(d)}\longrightarrow
                         \frac{M_b(f(J_P))}{|f(J_P)|}.           \tag{5}
$$
Indeed $3^{-d}\binom kd=R\pi_k(d)$. Endpoints have zero limiting mass. The order of limits in what follows is $k\to\infty$ for fixed $h$, then $h\to\infty$.

Put
$$
 B=h^{3/4},\quad l=2\left\lceil\frac{h+B}{2\sigma}\right\rceil,\quad
 S=k-l,\qquad u_c=S/2,\quad \xi(u)=\frac{2(u-u_c)}{\sqrt l}.
$$
For fixed $L>1$ use
$$
 \mathcal I=\{u\in\mathbb Z:|\xi(u)|\le L\},\quad
 u_0=\min\mathcal I,\quad
 R_u=2^l3^{u-d}=R3^u2^{-S},\qquad R_0^*=R_{u_0}.
$$
For sufficiently large $k$ we have $\mathcal I\subseteq\{0,\ldots,S\}$. For fixed $h$ the quantities $R_u$ at a given $u-u_c$ are independent of $k$, and
$$
 \log_2 R_u=h+B+O_L(\sqrt h),\qquad
 \frac{\pi_S(u)}{\pi_k(d)}\longrightarrow1,\qquad
 \pi_l(d-u)=\frac2{\sqrt l}\big(\varphi(\xi(u))+o_h(1)\big).      \tag{6}
$$
The last error tends to zero with $h$, uniformly on the fixed range.

For the two systems with endpoints $z=a,b$ take $I_P=J_P,f(J_P)$ respectively. The superscript distinguishes systems even when $a=b$. Define
$$
 w^z_u(P)=\Pr\{\mathscr L_l(x)=(d-u,z):x\text{ uniform in }R_u I_P\},
 \qquad
 \widetilde w^z(P)=\sum_{u\in\mathcal I}\pi_S(u)w^z_u(P).
$$
Two comparisons will be needed. With $x_+=\max(x,0)$ and $Z$ a standard normal variable,
$$
 \begin{split}
 \limsup_{h\to\infty}\limsup_{k\to\infty}
   \sup_P\frac{(\widetilde w^z(P)-w^z(P))_+}{\pi_k(d)}&=0,\\
 \limsup_{h\to\infty}\limsup_{k\to\infty}
   \mathbb E_P\frac{(w^b(P)-\widetilde w^b(P))_+}{\pi_k(d)}
    &\le\frac{K M_b(J')}{|J|}\Pr(|Z|>L).
 \end{split}                                                     \tag{7}
$$

### 2.1. The one-sided comparison

Here are the changes to the one-step argument of TS §3. At date $i\le S$ put $D=S-i,\ H_D=B+\sigma D$. In a fair count history keep at every cut the counts $v$ satisfying
$$
 \min\mathcal I-D\le v\le\max\mathcal I,\qquad
                 |v-u_c+D/2|\le H_D/(16\gamma).
$$
Start at date zero, where the conditions hold. At the current cut $i$, after these restrictions on the fair history, take an integer uniform in $R3^v2^{-i}I_P$ and test the exact final label by actual iteration for the remaining $k-i$ steps with initial count $v$. The log length of this interval is
$$
 B+\sigma D+\gamma(v-i/2)+O_{J,K}(1).
$$
In particular it is between $7H_D/8$ and $9H_D/8$ for large $h$. Comparing the law to the next cut, replace the next bit by a fair one with error $O(2^{-7H_D/8})$ and discard outcomes violating the restrictions at $i+1$. This decreases the integral of the nonnegative test. On retained outcomes the image is uniform in the new interval translated by $0$ or $1/2$, in one class modulo $1$ or $3$ respectively. Removing the translation costs exponentially little. Remove the class by IC (34a) with delay $\lfloor H_{D-1}/8\rfloor$, since this is less than $k-i-1=l+D-1$ and the exact final label is determined by the delayed label. The cost per surviving history is $O_A(H_D^{-A})$ for any fixed $A>0$.

For $i\ge S/2$ the first count restriction alone has probability $O_L((D+\sqrt l)/\sqrt k)$ by the maximum binomial mass. The same upper bound is trivial earlier when $k$ is large relative to fixed $h$. Hence for $A>2$ the total cost is at most
$$
 \frac{C_{A,L,J,K}}{\sqrt k}
     \sum_{D\ge1}(D+\sqrt l)(B+\sigma D)^{-A}
               \ll_{A,L,J,K} B^{2-A}/\sqrt k=o(\pi_k(d)).
$$
The little-oh here uses the indicated successive limits. At the final cut, given a fair final count $u\in\mathcal I$, the first restriction is automatic at every earlier date. The conditional mean at $i$ differs from $i/2$ by at most $L\sqrt l/2=o(B)$. Sampling without replacement on the last $D$ steps gives probability $O(\exp(-cH_D^2/D))$ of violating the second restriction for $D\ge1$. Their sum is $O(e^{-c' B})$. Restoring all histories to these final counts therefore costs $O_L(e^{-c'B}\sqrt l\,\pi_k(d))$ for large $k$. This proves the first line of (7). In particular the error is small at one exact pair, before any averaging over output dates.

### 2.2. Recovering the opposite error on average

By (5) and the change of length in each cell,
$$
 \lim_{h\to\infty}\lim_{k\to\infty}\frac{\mathbb E_P w^b(P)}{\pi_k(d)}
   =C_b(J):=\frac1{|J|}\int_{J'}|\phi'(y')|\,M_b(dy').
$$
Indeed on $f(J_P)$ the step weight $\Delta/|f(J_P)|$ differs uniformly from $|\phi'|$ by $o(1)$. For $w^b_u$ the same weight occurs. The relative error in replacing the integer denominator by $R_u |f(J_P)|$ is $O_{J,K}(2^{-B+O_L(\sqrt h)})$. The full exact count on $R_u J'$, divided by $R_u\pi_l(d-u)$, converges as a measure in the coordinate $x/R_u$ to $M_b|_{J'}$ by IC (1), uniformly over $u\in\mathcal I$. For a fixed continuous weight this follows by approximation by finitely many interval indicators. Thus
$$
                  \mathbb E_P w^b_u(P)=
                       \pi_l(d-u)(C_b(J)+o_h(1)).
$$
By (6) the modeled total normalized by $\pi_k(d)$ tends to $C_b(J)\Pr(|Z|\le L)$. Subtract the totals and use the first line of (7) to recover the second line, since $C_b(J)\le K M_b(J')/|J|$.

## 3. An event with many central counts

Fix $\epsilon=\epsilon_i$ as in §1, sufficiently small as specified below. Take
$$
 m=\lfloor\theta\sigma l/16\rfloor,\quad
 H=2^{\lfloor m/500\rfloor},\quad M=2^m,\quad
 q=\lfloor\epsilon\lfloor m/500\rfloor/8\rfloor,\qquad
 \rho=\lim_{h\to\infty}q/l>0.                                   \tag{8}
$$
All constants in the following limits may depend on this choice, unless indicated otherwise. Draw a real variable $U$ uniformly on $R_0^* J$, put $X=\lfloor U\rfloor$, and let $P$ be determined by $U/R_0^*\in J_P$. This induces the prescribed uniform law on cells. At the cut use the reference positions
$$
 A_u=3^{u-u_0}X,\qquad
 w(u)=u_q(A_u),\qquad
 \xi'(u)=\xi(u)+2(w(u)-q/2)/\sqrt l .
$$
The count increments use only the low $q$ bits of $X$. They have the fair-input law up to an exponentially small total variation error, since $R_0^*|J|\gg 2^q$ by an exponential factor.

Fix $1<A<L$. Use the counts $u_-,u_+$ nearest to $\xi=-A,A$, respectively, and the event
$$
      \mathcal C=\{|\xi'(u_-)|\le1/2,\quad |\xi'(u_+)|\le1/2\}.
$$
Write $\mathcal C_0\subset\{0,\ldots,2^q-1\}$ for the corresponding set of residues of $X$. We shall use
$$
 \begin{split}
   2^{-q}\#\mathcal C_0\ \longrightarrow\ p_A>0,\qquad
 &\Pr(\mathcal C)\longrightarrow p_A,\\
 \Pr(\mathcal C,\ |\xi'(u)|>1)&\longrightarrow0
              \qquad\text{if }\xi(u)\longrightarrow \xi\in(-A,A).
 \end{split}                                                     \tag{9}
$$
Here $p_A$ depends only on $A,\rho$. Indeed the normalized counts at time $q$, taking the time unit $l$, converge for any two or three distinct limiting initial coordinates to coalescing standard Brownian motions at time $\rho$. This is precisely the early comparison in TS §4.2. To recall the argument, before the first equality of counts the twice-centered increments are martingale signs. The predictable cross variations are the elapsed steps minus twice the active steps, hence $o_{\mathbb P}(l)$ up to contact by CL (1), and each diagonal variation is the elapsed time. Continue independently upon stopping to obtain the free Brownian limit by the martingale functional central limit theorem. Brownian differences cross immediately at contact, with no atom at the fixed terminal time. Keep one original representative at each contact and apply the same stopped comparison on the fresh bits. At a tie the linear parts agree. With probability $1-o(1)$ all individual affine corrections through $q$ are at most $l^6$ by their bounded square-root expectations. For a first tie before $q-\lceil l^{3/4}\rceil$, the probability of subsequent disagreement at $q$ is $o(1)$ by SE (13) applied at that tie, using the correction bound there. Later first ties have probability $o(1)$ by the stopped limit. A union over the finitely many original pairs justifies the coalescing limit. Each marginal has a continuous distribution at $\pm1/2$. The limiting extremes can meet by time $\rho/2$ and end together inside the specified interval with positive probability. Order preservation places every interior path between them. This proves (9).

We claim the following lower bound with an absolute $c_*>0$:
$$
 \liminf_{h\to\infty}\liminf_{k\to\infty}
 \frac{\mathbb E[{\bf1}_{\mathcal C} w^a(P)]}{\pi_k(d)}
              \ \ge\ c_* A p_A\,\frac{M_a(J)}{|J|}.             \tag{10}
$$
The normalization in (10) requires keeping the probability of an **exact** clock pair when replacing a reference.

### 3.1. A central residual pair conditional on early digits

At each $u$ keep only
$$
                    \mathcal D_u=\{|\xi'(u)|\le1\}.
$$
Given the low $q$ digits of $X$, write
$$
 n'=l-q,\qquad d'=d-u-w(u),\qquad
 Q=3^{u-u_0+w(u)},\qquad R'=2^{n'}3^{-d'}=R_0^* Q2^{-q}.
$$
On $\mathcal D_u$, $|2d'-n'|\le\sqrt l$. The position $T^q A_u$ is uniform on one class modulo $Q$ in the interval $R'J$ translated by its affine correction, up to rounding of the endpoints and partial end masses. Indeed writing $X=b+2^q z$ gives slope $Q$ on $z$. Rounding changes the law by $O_J(2^q/R_0^*)$. Removing the translation of size at most $(3/2)^q$ costs $O_J(((3/2)^q+Q)/R')$, exponentially small on the central range. We have $\log Q\le(q+O_L(\sqrt l))\ln 3$. Take $\epsilon$ small enough that IC (32) applies with a fixed power, say 3, and a fixed positive gap between $n'/d'$ and $\gamma$ for large $l$. This requirement is independent of $A,L,J$. IC (32) and IC (1) then give, on every retained early history,
$$
 \Pr\{\mathscr L_l(A_u)=(d-u,a)\mid X\bmod2^q\}
        =\pi_{n'}(d')\left(\frac{M_a(J)}{|J|}+o_h(1)\right).
                                                                    \tag{11}
$$
The errors are uniform for the fixed data. By the central binomial estimate, $c/\sqrt l\le\pi_{n'}(d')\le C/\sqrt l$ with absolute constants.

### 3.2. Replacing the reference inside one cell

Given $P$ take $x_u$ uniform on $R_u J_P$ independently of $U$ within that cell. Given $U$, the shift $c=x_u-A_u$ satisfies $|c|\le 2R_u\Delta$ for large $h$, and each particular value has conditional probability at most $2/(R_u\Delta)$. For each fixed shift in this range, the event
$$
 \mathcal H_c=\{\mathscr L_q(A_u+c)\ne\mathscr L_q(A_u)\}
$$
depends only on $X\bmod2^q$. By SE (13) and the odd coefficient in $A_u$,
$$
 \Pr(\mathcal H_c)\ll\sqrt{\log(2+|c|)/q}+O_J(2^q/R_0^*)=o(1)
$$
uniformly, since $\log(2+R_u\Delta)=O_{L,J}(B)$ and $B=o(q)$. By (11) it follows that
$$
 \Pr(\mathcal D_u,\ \mathcal H_c,\ \mathscr L_l(A_u)=(d-u,a))
                         =o(l^{-1/2}).
$$
This is proved before using the actual shift probabilities. Multiply by $2/(R_u\Delta)$ and sum over the indicated integers $c$. Agreement at $q$ implies equality of the entire final labels. Consequently
$$
 \mathbb E[{\bf1}_{\mathcal C} w^a_u(P)]
  \ge \frac c{\sqrt l}\frac{M_a(J)}{|J|}
                     \Pr(\mathcal C\cap\mathcal D_u)-o(l^{-1/2}).  \tag{12}
$$
No law for the individual shift conditional on a successful continuation is assumed.

Sum (12) only over $-A<\xi(u)<A$, with weights $\pi_S(u)$, and apply the first line of (7). There are $A\sqrt l+O(1)$ such counts. By (9) their average probability tends to $p_A$, since convergence holds along all converging sequences of coordinates in the open interval and arbitrarily short boundary strips cost arbitrarily little. This proves (10) by (6).

## 4. Decorrelation on the second interval

Suppose $D\subset J$ is compact and for every $y\in D$ the slope $\phi'(f(y))$ is good in (3) for the fixed $\epsilon$ and **all** $m\ge m_0$, with one $m_0$ for $D$. Write $P\sim D$ if $J_P\cap D\ne\varnothing$. We claim
$$
 \limsup_{h\to\infty}\limsup_{k\to\infty}
 \frac{\mathbb E[{\bf1}_{P\sim D}{\bf1}_{\mathcal C}w^b(P)]}{\pi_k(d)}
 \le \frac{K M_b(J')}{|J|}
                      \big(4p_A+\Pr(|Z|>L)\big).                 \tag{13}
$$
The key distinction from (10) is the absence of a factor $A$ on $p_A$.

### 4.1. A bound on a complete block

Take $u\in\mathcal I$. On $x'\in R_u J'$ write $F_u(x')={\bf1}_{\mathscr L_l(x')=(d-u,b)}$, a function of $\mathscr L_m(x')$ because $m<l$. For $|z|\le\Delta$ put
$$
                  V_z(x')=2^{-q}R_0^*(\phi(x'/R_u)+z).
$$
Let $\mathcal U\subset[0,1)$ be the union of $[i2^{-q},(i+1)2^{-q})$ for $i\in\mathcal C_0$, and set $p_h=|\mathcal U|=2^{-q}\#\mathcal C_0$. Consider a complete aligned block $\mathcal B$ of $M=2^m$ consecutive integers in $R_u J'$ meeting $R_u f(J_P)$ for at least one $P\sim D$. For some $y_*\in D$ and all $x'$ in the block,
$$
             |x'/R_u-f(y_*)|\le K\Delta+M/R_u .
$$
For $1\le j\le 2^{3q}$ approximate $jV_z$ by an affine function on the block of slope
$$
                     j\,2^{-q}3^{-(u-u_0)}\phi'(f(y_*)).
$$
Matching the value at one end, the uniform error is at most
$$
     C_f\,2^{2q}M(K\Delta+M/R_u)^\theta\ll H^{-2\epsilon}.       \tag{14}
$$
Indeed $m\le\theta\sigma l/16$, $q\le m/500$, $\log_2 R_u=\sigma l+O_L(\sqrt l)$ and $h=\sigma l-o(l)$. The exponential decay on the left is stronger than needed. Also $0\le u-u_0\le m^{2/3}$ for large $h$ at fixed $L$. By (2)–(3) and the uniform hypothesis on $D$,
$$
 \max_{1\le j\le2^{3q}}\frac1M
       \left|\sum_{x'\in\mathcal B}F_u(x')e(j V_z(x'))\right|
                      \ll H^{-\epsilon}.                         \tag{15}
$$
Apply the Erdős–Turán discrepancy inequality to the phases with $F_u=1$, normalizing by $M$. If the set is empty the bound is immediate. For each interval of phases the error from its length times the total retained mass is $O(2^{-3q}+qH^{-\epsilon})$ after this normalization. Summing over at most $2^q$ intervals gives
$$
 \frac1M\sum_{x'\in\mathcal B} F_u(x')
       {\bf1}_{\{\{V_z(x')\}\in\mathcal U\}}
 \le p_h\,\frac1M\sum_{x'\in\mathcal B}F_u(x')+O(e^{-c_\epsilon m}).
                                                                    \tag{16}
$$
This holds uniformly even if $\mathcal U$ has no regularity beyond being a union of the stated intervals.

### 4.2. Removing the cell boundaries

For each $P\sim D$ expand $w^b_u(P)$ by its integer sample $x'$. Its denominator is at least $R_u\Delta/(2K)$ for large $h$. In the integral of ${\bf1}_{\mathcal C}$ over $y=U/R_0^*\in J_P$, write $y=\phi(x'/R_u)+z$. Since $\phi(x'/R_u)\in J_P$, we can enlarge the integral to $|z|\le\Delta$ by positivity. The result gives
$$
 \begin{split}
 \mathbb E[{\bf1}_{P\sim D}{\bf1}_{\mathcal C}w^b_u(P)]
 &\le \frac{2K}{|J|\Delta R_u}\int_{-\Delta}^\Delta
       \sum_{x'\in\mathcal X}F_u(x')\,
             {\bf1}_{\{\{V_z(x')\}\in\mathcal U\}}\,dz ,
 \end{split}                                                      \tag{17}
$$
where $\mathcal X$ is the union of $R_u f(J_P)$ over the selected cells, intersected with the integers. The cells are disjoint with their inherited endpoint conventions, so every such integer is used only once. The periodic test is defined for all real arguments, also after the enlargement.

Enlarge $\mathcal X$ once more to all the $M$-blocks it meets, keeping the two possible incomplete blocks at the endpoints of $R_u J'$. Their contribution after normalization is $O_{K,J}(M/R_u)$, exponentially small. On complete blocks apply (16), and bound the main term by the sum of $F_u$ over all of $R_u J'$. Use IC (1) on that interval to deduce
$$
 \mathbb E[{\bf1}_{P\sim D}{\bf1}_{\mathcal C}w^b_u(P)]
 \le \frac{4K}{|J|}p_h\,\pi_l(d-u) M_b(J')+o(l^{-1/2}).         \tag{18}
$$
The error is uniform for fixed $L$. This argument enlarged a nonnegative test on the second system. It imposed no condition on the future of the first reference beyond the early event $\mathcal C$. Sum against $\pi_S(u)$, use (6), (9) and $\sum_{u\in\mathcal I}\pi_l(d-u)\le1$, and restore the true probabilities by the second line of (7). This proves (13).

## 5. Localization of a hypothetical common part

Return to the original intervals and suppose a common part of positive mass lies where $f'\notin\mathcal E$. Write $\mu=M_a$ there, and $\nu=\phi_* M_b$ with the original domain restrictions understood. By restricting the densities of both measures relative to $\mu+\nu$, there is a Borel set of positive $\mu$-mass in that region where each restricted measure is bounded by $C$ times the other for some $C\ge1$. Since the inverse derivative at $f(y)$ equals $1/f'(y)$, the construction following (4) permits an arbitrarily small fixed $\epsilon=\epsilon_i$ and a common threshold $m_0$ on a further subset of positive measure. Indeed one takes a countable union over $i$ and over integer thresholds. By inner regularity take a compact such subset $D_0$ in the interior. Thus
$$
           \mu|_{D_0}\le C\nu|_{D_0},\qquad
           \nu|_{D_0}\le C\mu|_{D_0}.                            \tag{19}
$$
Choose $\epsilon$ small enough for §3.1 before continuing.

For any $0<\delta<1/2$ there is a smaller interval $J$ with $\mu(J)>0$ such that, writing $D=D_0\cap J,\ J'=f(J)$,
$$
         \mu(J\setminus D)\le\delta\mu(J),\qquad
         M_b(J')=\nu(J)\le 2C\mu(J).                             \tag{20}
$$
Use a point of $D_0$ in the support at which the relative density of $D_0$ for both finite measures is one. Such points have full restricted measure by (19) and differentiation of measures on the line. Take a sufficiently small closed interval centered there. In particular the constants $K,C$ do not depend on its length.

Put $C_0=CK$ and
$$
 \mathcal H_{k,h}=
  \frac{\mathbb E_P[{\bf1}_{P\sim D}(w^a(P)-C_0w^b(P))_+]}
       {\pi_k(d)}.
$$
For each fixed $h$, by (5) and (19),
$$
 \limsup_{k\to\infty}\mathcal H_{k,h}
       \le\mu(J\setminus D)/|J|.
$$
In fact $|f(J_P)|\le K\Delta$, so the second term covers the portion of the first coming from $D$. Also
$$
 \limsup_{k\to\infty}
     \frac{\mathbb E_P[{\bf1}_{P\not\sim D}w^a(P)]}{\pi_k(d)}
       \le\mu(J\setminus D)/|J|.
$$
On the other hand, multiply the signed difference on the selected cells by ${\bf1}_{\mathcal C}$ in the coupled experiment of §3. Its integral cannot exceed the integral of the positive part. Extend the first term to all cells at the cost of the last bound. Using (10), (13), (20) gives
$$
         2\delta\ \ge\ c_* A p_A
             -2C^2K^2\big(4p_A+\Pr(|Z|>L)\big).                 \tag{21}
$$
Here we have canceled the positive factor $\mu(J)/|J|$. Fix $A>1$ large enough that $c_* A>8C^2K^2+1$. With this fixed $A$ we have $p_A>0$, independent of $L$ and of the small interval $J$. Take $L$ sufficiently large, then choose $\delta$ sufficiently small and the fixed interval $J$ as in (20). Equation (21) becomes impossible. All limits in its derivation are taken for those fixed choices. This proves (1). $\square$

## 6. Consequences and scope

AD §7 shows that $M_a$ gives zero mass to every Borel set of Hausdorff dimension less than one. On each compact interval where $|f''|$ is bounded below by a positive constant, $f'$ has a Lipschitz inverse on its image. Thus $(f')^{-1}(\mathcal E)$ has dimension zero there. A countable covering proves the assertion for $C^2$ maps in the theorem. For a real analytic non-affine map the zeros of the first and second derivatives are isolated in the open interval. Remove these countably many points of zero mass and use a countable cover by regular intervals. Equivalently, for the direct image form of the statement, $f_* M_a$ and $M_b$ are singular there, with the appropriate restrictions. The image of the removed null part contributes zero mass.

On compact intervals of a diffeomorphism, both $f,\phi$ are Lipschitz. For the gauge in TC (1), $\psi(ct)/\psi(t)\to c$ for every $c>0$. Hence on these intervals the transported Hausdorff measure is comparable to the original Hausdorff measure on the corresponding set. TC (1) now gives the asserted exceptional-set property of the intersections, including first-entry compact sets. A change of sign and translation of coordinates gives the corresponding versions for affine corrections $B=a-y$.

The exceptional set in §1 is common to all endpoints and translations. The singularity for every map separately need not give a single separating carrier valid simultaneously for an uncountable family of maps. A zero-dimensional exceptional set need not be countable. In particular this proof alone does not settle all translations of a fixed visit measure at slope one.

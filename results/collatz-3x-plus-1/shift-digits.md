# A one-dimensional covering test for integer Collatz shifts

16 December 2026 · Research manuscript

For $T(2x)=x,\ T(2x+1)=3x+2$ let $u_t(x)$ count odd inputs in the first $t$ shortcuts, using a uniform residue $x$ at every binary level. For an integer shift $a\ge1$ put
$$
 g_t(a)=\mathbb E|u_t(x+a)-u_t(x)|,\qquad g(a)=\lim_t g_t(a).
$$
We compare this metric to the arrangement along a **single real sequence** of the indices
$$
 E(a)=\{j\ge1:\|a(3/4)^j\|>1/8\},
$$
where $\|x\|$ denotes distance to the nearest integer. For a dyadic $T=1,2,4,\ldots$, let $H=\sqrt T$ and $E_T=E(a)\cap[T,2T)$. For $0<s\le1$ define
$$
 D_s(T)=\sqrt T\inf\left\{\sum_I (|I|/T)^s:
            E_T\subseteq\bigcup I,\quad H\le |I|\le T\right\},     \tag{1}
$$
where the cover is finite and $|I|$ is interval length. Use zero cost for the empty set. Only $T\ll\log(1+a)$ occur because $a(3/4)^j\to0$ geometrically.

**Theorem.** Put $\gamma=\log_2 3,\ d=\gamma-1$. For every fixed
$$
 0<\alpha<\frac{3d}{2+4d}
$$
we have
$$
 \boxed{\displaystyle
 \sup_T D_{1-\alpha}(T)\ll_\alpha g(a)
       \ll\sum_{T\ {\rm dyadic}}D_{1/2}(T).}                      \tag{2}
$$
Consequently
$$
 g(a)\ll \sum_T D_{1/2}(T)
       \ll_\alpha (\log(1+a))^{\,1/4-\alpha/2}\,g(a).             \tag{3}
$$
The exponent of the loss can be taken strictly below $1/20$, since $d>7/12$ and hence $\alpha>2/5$ is allowed.

In particular $g(a)\asymp\sqrt{\log(1+a)}$ for any family of shifts having $D_{1-\alpha}(T)\gg\sqrt T$ at some $T\asymp\log(1+a)$, with constants allowed to depend on those in the hypothesis and on $\alpha$. This follows from (2) and the elementary upper bound on $g(a)$ in [Rational approximations](shift-rational.md) (RA). For instance it suffices that a fixed positive fraction of the intervals of length $H$ in this range meet $E_T$, using the regular consecutive partition starting at $T$. The condition in terms of $D_{1-\alpha}$ also permits much sparser sets. Neither the covering condition nor the maximal order is asserted for all shifts.

**Inputs.** We use RA §2 for triadic shifts, [Phase content](shift-content.md) (SC), [Directional estimates](shift-strips.md) (SS) and [Shift capacity](shift-capacity.md) (CA). In particular (2) does not need the survival asymptotic in [Typical shifts](shift-typical.md). The proofs concern finite parity words and limits of their averages. These research manuscripts have no claimed formal verification or external review.

## 1. Upper bound by grouping coefficients

Write $y_j$ for the nearest integer to $a(3/4)^j$, with any prescribed tie rule, starting at $j=0$. Let $c_j=3y_j-4y_{j+1}$. Then
$$
 |c_j|\le3,\qquad
 a=\sum_{j\ge0} \frac{c_j}{3}(4/3)^j .                            \tag{4}
$$
The first estimate uses that $c_j$ is integral of magnitude at most $7/2$, and the second telescopes with $y_j=0$ eventually. If both adjacent distances to the nearest integer are at most $1/8$, then $|c_j|\le7/8$ and the coefficient vanishes. Thus for each nonzero $c_j$ we can assign one of $j,j+1$ belonging to $E(a)$, because the distance at zero is zero.

Fix covers in (1), and assign each nonzero coefficient to a covering interval of the chosen index in its dyadic range. In an interval of length $h$ at scale $T$, let $j_0$ be the smallest assigned coefficient index, omitting empty groups. Then $j_0\le2T$ and each assigned $j$ has $0\le j-j_0\le h+1$. Its group sum in (4) has the form
$$
 (4/3)^{j_0} z,\qquad
 z=\sum_{j\ {\rm assigned}}\frac{c_j\,4^{j-j_0}}{3^{j-j_0+1}},
 \qquad H_{\rm tri}(z)\ll h .
$$
Here $H_{\rm tri}(b/3^k)=k+\log_2(1+|b|)$ in lowest terms. To check the bound take a common denominator $3^{m+1}$ for $m=\max(j-j_0)$ in the group. The numerator has magnitude at most $3\sum_{i=0}^m4^i3^{m-i}\ll4^{m+1}$.

The metric extends to $\mathbb Z[1/3]$. By RA (12), (14), its value on the group sum is
$$
 g((4/3)^{j_0}z)
   =\mathbb E_U g(3^{U-j_0}z)
   \ll \sqrt h+j_0^{1/4}\ll\sqrt h ,
 \qquad U\sim\operatorname{Bin}(2j_0,1/2),                       \tag{5}
$$
since $h\ge H$. Apply the triangle inequality, sum over the covering intervals and take the infima. Their costs in (1) for $s=1/2$ are precisely $\sqrt h$. This proves the upper bound.

## 2. A local measure near one index

We record the part of SS needed at small scales. A packing consists of finitely many triangles with disjoint interiors given by $x\ge X_i,\ y\ge Y_i,\ x+y\le X_i+Y_i+h_i$. Write $W$ for the complement of their open interiors, in coordinates
$$
 z=x+\gamma y/2,\qquad t'=-y.
$$
Choose $\alpha<\alpha'<\alpha_0<3d/(2+4d)$ with $\alpha_0=d(1-\delta)/(1+d-2\delta)$ for some $0<\delta<1/4$. This is possible by taking $\delta$ close enough to $1/4$. For $P\in W$ and large $H$ there is a probability $\mu$ on $W$ within distance $H$ of $P$ in these coordinates such that
$$
 \mu\{z\in I,\ t'\in J\}
 \ll_\alpha (v/H)^{1+\alpha'}(w/v)^{2\alpha'},
 \qquad |I|=w,\quad |J|=v,\quad 1\le w\le v\le H .                \tag{6}
$$

Here is the adjustment to SS (12) that removes the absolute power loss in that estimate. Use the two local constructions in SS §4 at scales decreasing by the fixed factor $B$ there, starting with $H$ divided by a sufficiently large absolute constant. The two runs of necessary constraints have lengths $\log_B(H/v)+O(1)$ and $\log_B(v/w)+O(1)$. The first run uses square estimates, the second strip estimates. Their respective averaged exponents are $1+\alpha_0,2\alpha_0$. No constraints on subsequent choices need be imposed once the scale falls below $w$. Thus the accumulated constants are at most $C^{\log_B(H/w)+O(1)}$ times a fixed power of $B$ from rounding, with $C$ independent of large $B$. Take $B$ large so that $\eta=\log_B C<\alpha_0-\alpha'$. The loss $(H/w)^\eta=(H/v)^\eta(v/w)^\eta$ is absorbed in both exponents. For widths exceeding the starting scale one uses zero steps in the corresponding run or enlarges the fixed constant. This proves (6).

Write $a=2^\nu b$ with $b$ positive odd. Each $j\in E_T$ satisfies $2j>\nu$ because the phase otherwise is integral. Discard for now the indices with $2j-\nu\le10H$. Their contribution to $D_{1-\alpha}(T)$ is $O_\alpha(H^\alpha)$ by one interval of length $O(H)$, using the whole range if necessary. For nonempty $E_T$, $T\ll\log(1+a)$, so this cost is $O_\alpha(g(a))$ by SS (1) with $q=\alpha/2$. Bounded $T$ can be treated directly since $g(a)\ge1$ by the first departure. We henceforth assume $T$ large.

Take the lattice rectangle $0\le u\le 4T,\ 1\le t'\le 6T$ and the cells
$$
 [\gamma u,\gamma(u+1)]\times[-t',1-t'].
$$
A cell is black when $\|3^u b/2^{t'}\|\le2^{-8}$. Use the packing of SS (14) for the black cells in this rectangle. The disjointness and cell-containment arguments work at every aspect ratio. Specifically for each distinct $(v,c)$ obtained from a black cell as in SC §2.1, with $d_i=\min(6T,v_2(3^v b-c))$, the triangle has inequalities
$$
 x\ge\gamma v-1/4,\qquad y\ge-d_i-1/4,\qquad
 x+y\le\gamma v-\log_2|c|-3 .                                    \tag{7}
$$
Each closed black cell lies in one of the open interiors. Every retained index $j$ gives a point
$$
 P_j=(\gamma j,-(2j-\nu))\quad\text{in the original }(x,y)\text{ coordinates}
$$
outside all these triangles. Indeed membership would imply $v\le j,\ d_i\ge2j-\nu$ by the integer coordinates of the data. Hence $3^j b$ is congruent to $3^{j-v}c$ modulo $2^{2j-\nu}$. The last inequality of (7) bounds the absolute value of this representative by $2^{2j-\nu}/8$, contradicting $j\in E_T$.

For each retained $j$ take the measure (6) at $P_j$. It stays in the lattice rectangle by the margins above. Round its points to the sites of containing cells, resolving ties arbitrarily, and translate $t=t'+\nu$. This gives a probability $\mu_j$ on integer sites $(u,t)$ with
$$
 |t-2j|\le H+2,\quad |z_*|\le H+3,\quad z_*=\gamma(u-t/2),\qquad
 \|a3^u2^{-t}\|>2^{-8}.                                         \tag{8}
$$
Here $z_*$ differs from $z-\gamma\nu/2$ by a bounded amount due to rounding. All sites are reachable, $0\le u\le t$, since $t\asymp T$ and $|u-t/2|\ll\sqrt T$. Estimate (6) holds in $(z_*,t)$ for the rounded measure up to fixed constants, by covering a bounded enlargement by a bounded number of translated rectangles of the original dimensions.

## 3. A measure on the indices and the combined weight

Partition $[T,2T)$ into consecutive intervals of length $H$, cutting the last one short if needed. For each interval containing a retained index choose one such representative $j_i$. Let $\widetilde D$ denote the cost (1) with $s=1-\alpha$ using only retained indices. There are numbers $0\le w_i\le1$ with
$$
 \sum_i w_i\gg_\alpha H^{-\alpha}\widetilde D,\qquad
 \sum_{j_i\in I}w_i\ll_\alpha (|I|/H)^{1-\alpha}
       \quad(|I|\ge H).                                        \tag{9}
$$
To see this, place the intervals in a binary tree with leaves in the given order, padding with empty leaves to the next power of two. Give a leaf capacity one if occupied and zero otherwise. The capacity at a node of $m$ leaves is the smaller of $m^{1-\alpha}$ and the sum of the two child capacities. The root capacity equals the minimum covering cost by tree nodes with costs $m^{1-\alpha}$. Each such cover gives an interval cover of all retained indices with cost at most $H^\alpha$ times that amount, replacing a node of width exceeding $T$ by $[T,2T]$. This is the first bound after sending the root mass down the tree within capacities. The second follows by covering the met leaves with a bounded number of nodes of comparable width, or using the root.

Put
$$
 W_T(u,t)=H^{1+\alpha}\sum_i w_i\,\mu_{j_i}(u,t).
$$
For the first branch alone $u_t(x)$ is binomial with parameters $t,1/2$. At every site in (8) its point probability is $\gg 1/H$ by Stirling's bounds. Consequently
$$
 \mathbb E\sum_t W_T(u_t(x),t)
      \gg H^\alpha\sum_i w_i\gg_\alpha \widetilde D .              \tag{10}
$$

Write $\beta=\alpha'-\alpha>0$. The weight of a rectangle of widths $\sqrt v$ in $z_*$ and $v$ in $t$ is at most a constant depending on $\alpha$ times
$$
 \begin{cases}
 v H^{-\beta}, &1\le v\le H,\\
 v(v/T)^\beta, &H\le v\le T,\\
 T, &v\ge T.
 \end{cases}                                                     \tag{11}
$$
In the first range, (8) allows only $O(1)$ indices and (6) gives at most $vH^{-1-\alpha'}$ per probability. In the second range ignore the time restriction within each probability. Its support has time length $O(H)$, so (6) gives $O((\sqrt v/H)^{2\alpha'})$. The centers meeting the rectangle lie in a time range of length $O(v)$ by (8), so (9) bounds the total mass by
$$
 C_\alpha H^{1+\alpha}(v/H)^{1-\alpha}(\sqrt v/H)^{2\alpha'}
       = C_\alpha v(v/T)^\beta .
$$
The last range uses the entire weight, at most $C_\alpha H^2$ by (9). In particular $W_T\ll_\alpha1$ pointwise.

## 4. Expected cost per departure

Write $J_t=|u_t(x+a)-u_t(x)|$. For equal counts the difference of positions is an integer of the form
$$
 a3^{u_t(x)}2^{-t}+\Delta_t,\qquad
 \Delta_t=Z_t(x+a)-Z_t(x),\quad
 Z_t(y)=T^t y-3^{u_t(y)}2^{-t}y .
$$
Here $T^t y$ denotes iteration of the shortcut map, independently of the dyadic scale bearing the same letter. At a site of positive weight (8) forces $|\Delta_t|>2^{-8}$. The pointwise weight bound and CA (20) bound the contribution of all equal-count times to (10) by $O_\alpha(g(a))$.

For positive gap use the excursion estimate of SC §3.1. Condition just after a departure, at time $b_1$ and height one. The term at age zero is bounded. For dyadic ages $v\le t-b_1<2v$ the probability of survival to time $i=b_1+\lfloor v/2\rfloor$ is $O(v^{-1/2})$ by SC (11). Conditional on the history at $i$, drop subsequent survival for an upper bound. The increment $u_t-u_i$ then has a free binomial law, so the point probability at $u$ is at most
$$
 C v^{-1/2}\exp\big(-c\,(u-t/2-(u_i-i/2))^2/v\big).
$$
Split the transverse coordinate $z_*$ into intervals of width $\sqrt v$ about $\gamma(u_i-i/2)$. Their Gaussian factors are summable uniformly in this random center. Including survival to $i$, the expected cost per age range is therefore at most $C/v$ times the corresponding bound in (11).

The sum over dyadic ages is bounded independently of $T$. Indeed $H^{-\beta}(1+\log H)$ is bounded, the middle range sums a geometric progression, and the last range sums $T/v$. Since the expected number of departures equals $g(a)$ by SC (10) and monotone convergence, all positive-gap terms of (10) together cost $O_\alpha(g(a))$. This gives $\widetilde D\ll_\alpha g(a)$. Adding the removed interval of §2 proves the lower bound in (2).

Finally, on every permitted interval
$$
 (|I|/T)^{1/2}\le T^{1/4-\alpha/2}(|I|/T)^{1-\alpha}.
$$
Take the infimum at each scale and sum using (2). The dyadic series up to $T\ll\log(1+a)$ is bounded by a constant times its largest term in the power $T^{1/4-\alpha/2}$. This proves (3). $\square$

## 5. Interpreting the test

If a positive fraction of the $H$-intervals meets $E_T$, a cover with lengths at least $H$ has total length $\gg T$, since an interval of length $h\ge H$ meets $O(h/H)$ partition intervals. This implies the full-order lower bound for $D_{1-\alpha}(T)$ from (1). More generally, it suffices to have $\gg H^{1-\alpha}$ occupied intervals with a chosen point in each and at most $C(v/H)^{1-\alpha}$ chosen points per interval of length $v\ge H$. Summing this bound over a cover proves the assertion directly.

All site tests for $E(a)$ are integer comparisons, since $a(3/4)^j=a3^j/4^j$ and only $O(\log(1+a))$ indices are needed. For the single quantity $D_{1/2}$ one may use the tree of §3 with costs $\sqrt m$ on $m$ consecutive leaves. Multiplying its root capacity by $\sqrt H$ gives $D_{1/2}(T)$ up to absolute factors. The reverse comparison to the tree follows by covering every admissible interval by a bounded number of nodes of comparable width. To avoid irrational comparisons one can use a dyadic partition width between $H$ and $2H$ and round each node's square-root cost upward to a power of two. The effect is bounded on the whole cover, since each node cost changes by at most a constant factor. Thus the upper estimate of (3) admits an elementary evaluation at a number of sites linear in the bit length. The two-dimensional construction in CA has constant-factor accuracy for $g_N(a)$ itself.

By [Prefix error](prefix-error.md) (11) and §5.4, for $a\le2^{\eta N}$ with sufficiently small absolute $\eta>0$, estimates for this metric give the corresponding bounds divided by $\sqrt N$ for first-clock discrepancies at two successful inputs in an octave, as specified there. This application uses the analytic inputs of that manuscript. The phase test does not determine the first-visit time of an individual integer.

# Finiteness from the gaps between mismatches of a Collatz exponent word

Consider a positive integer cycle of the odd-only map, with distinct odd inputs
$$
 2^{e_j}X_{j+1}=3X_j+1,\qquad e_j\ge1,\qquad j\bmod q .
$$
Here $q$ is the least odd period. Write $\gamma=\log_2 3$ and $\rho=\gamma-1$.

**Corollary 1.** There are only finitely many such cycles with even $q$ and
$$
 \#\{j\bmod q:e_j\ne e_{j+q/2}\}\le10 .
$$
There are also only finitely many such cycles with **any nonidentity rotation** having at most five mismatches. In particular, apart from finitely many cycles, every nonidentity rotation has at least six mismatches, and a half-turn has at least twelve. The proof does not give a computable upper bound for the exceptional periods.

More generally take any $0<h<q$ and mark the positions where $e_j\ne e_{j+h}$. There is at least one mark. In fact equality of the two words would give two different fixed points of the same full affine lap, whose slope is $3^q/2^{\sum e_j}\ne1$. For $2h=q$ work modulo $q/2$ and use one representative of each opposite pair of marks. Otherwise work modulo $q$. Denote the working period by $n$ and the number of marks on it by $k$. Let $l_i$ be the positive distances from the $i$th mark to the next, in cyclic order. Thus $\sum_i l_i=n$.

For a cyclic real list $w$ write
$$
 \mathcal D(w)=\max_i w_i-\sum_i(-w_i)_+,\qquad a_+=\max(a,0).
$$

**Theorem 2.** Fix $k\ge1$ and $\epsilon>0$. Only finitely many cycles have a shift of this type with $k$ marks and
$$
 \mathcal D\big((l_i-\rho l_{i-1})_i\big)\ge\epsilon n.            \tag{1}
$$
For instance this gives finiteness for each fixed $k$ if $l_i\ge \rho l_{i-1}$ for all $i$, since the sum of the differences is $(1-\rho)n$. More generally, the negative differences in (1) can have positive total magnitude proportional to the period. No bound on the individual letters $e_j$ is assumed. The result holds for long shifts as well as short ones.

We give two stronger versions using the letters at the marks. In the block of $l_i$ letters beginning at the $i$th mark, compare the word with its translate. They differ just at the first letter. Write $\mu_i$ for the smaller first letter, $\delta_i>0$ for the difference of the larger and smaller, and $b_i,b_i+\delta_i$ for the two totals. In particular $b_i\ge l_i$. Put
$$
 w^{(2)}_i=b_i-\rho l_{i-1},\qquad
 w^{(3)}_i=\gamma l_i-(b_{i+1}+\delta_{i+1}-l_{i+1}).              \tag{2}
$$

**Theorem 3.** The same finiteness conclusion holds with (1) replaced by
$$
 \max\{\mathcal D(w^{(2)}),\mathcal D(w^{(3)})\}\ge\epsilon n.      \tag{3}
$$
Theorem 2 follows by monotonicity in every coordinate. For small lags there is also a [different effective estimate](odd-lag-growth.md), independent of the distribution of the marks. Neither estimate proves that the least mismatch count over all shifts tends to infinity.

The point of the proof is to incorporate **all exact linear dependencies** of the auxiliary products in the Subspace Theorem. The two sets of linear forms chosen at infinity and at one finite place can use different bases. At the finite place we insist on keeping the entire set of products from one chosen index. At infinity a triangular system is used on a basis of minimum weight. A rank loss from an unanticipated identity is allowed throughout.

## 1. The cases with at most three marks

Here is the deduction of Corollary 1. With at most six mismatches the half-lap has $k\le3$. For nonnegative lengths of sum 1, set $w_i=l_i-\rho l_{i-1}$. If no entry is negative then $\mathcal D(w)\ge(1-\rho)/k$. If exactly one entry is positive then $\mathcal D(w)=1-\rho$. The remaining case requires three indices with two positive entries and one negative. Write their cyclic lengths as $a,b,c$ with the negative entry at $a$. Then
$$
 \mathcal D(w)=\max(b-\rho a,c-\rho b)-(\rho c-a).
$$
If this were nonpositive, we would have $b\le\rho c-(1-\rho)a\le\rho c$ and $(1-\rho)c+a\le\rho b\le\rho^2 c$. This is impossible because $c>0$ and $1-\rho-\rho^2>0$, the latter following already from $\rho<3/5$. By continuity on the compact simplex the minimum is strictly positive for each of these $k$. Homogeneity now gives (1) with one fixed $\epsilon>0$. The total number of mismatches at a half-turn is even.

For $k=4$ the gap criterion alone is insufficient on the half-lap. Sections 5–6 treat four marks on either type of lap by allowing some of the marked blocks to be skipped. Sections 7–8 use a separate [minor inequality](unit-minors.md) in rank one to reach five marks.

## 2. Equal additive terms on two tracks

Use $P_j=3X_j+1$, so the update is $P_{j+1}=3\cdot2^{-e_j}P_j+1$. At mark $i$ call the two values $A_i,B_i$, putting the one with smaller outgoing exponent first. Put
$$
 r_i=3^{l_i}2^{-b_i},\qquad f_i=2^{-\delta_i},\qquad t_i=1-f_i .
$$
In the order of these two tracks their values at the next mark are
$$
 A'_i=r_i A_i+\alpha_i,\qquad B'_i=r_i f_i B_i+\alpha_i,\qquad
 1\le\alpha_i\le\sum_{a=0}^{l_i-1}(3/2)^a<2\cdot 2^{\rho l_i}.    \tag{4}
$$
The additive terms coincide because only the first exponent differs. Write $\sigma_i=1$ if $(A'_i,B'_i)=(A_{i+1},B_{i+1})$, and $-1$ if the order is reversed. This also handles the return around the half-lap, where it is the unordered pair that returns.

Use two sets of nonzero variables
$$
 W_i=A_i-B_i,\qquad Y_i=A_i-f_i B_i,\qquad W_{i+1}=\sigma_i r_iY_i .      \tag{5}
$$
The $W_i$ are nonzero by distinctness, so the $Y_i$ are nonzero as well. Since $\nu_2(A_i)=\mu_i$, $\nu_2(B_i)=\mu_i+\delta_i$, both $Y_i,W_i$ are integers, with
$$
 \nu_2(Y_i)=b_i+\mu_{i+1},\qquad \nu_3(W_{i+1})\ge l_i.           \tag{6}
$$
The first equality follows from $\nu_2(W_{i+1})=\mu_{i+1}$ and (5). The second follows from (5) and integrality of $Y_i$.

We shall use bounds linear in $n$ for all binary logarithms of sizes here. In fact $p=\sum_{j\bmod q}e_j\le2q$ by multiplying $2^{e_j}X_{j+1}\le4X_j$. The positive integer $2^p-3^q$ divides the intercept in a full lap. More precisely
$$
 (2^p-3^q)X_j=\sum_{a=0}^{q-1}3^{q-1-a}2^{e_j+\cdots+e_{j+a-1}} .
$$
An empty sum of exponents is zero. Thus every $X_j\le q3^q2^p$, and every $|Y_i|,|W_i|$ is at most $2^{O(n)}$. For fixed $q$ the same formula gives only finitely many cycles.

Solving (5) gives $t_i A_i=Y_i-f_i W_i$ and $t_i B_i=Y_i-W_i$. Let $d_i=f_{i+1}$ if $\sigma_i=1$, and $d_i=1$ otherwise. Then $t_{i+1}A'_i=Y_{i+1}-d_i W_{i+1}$. Substituting in the first equation of (4) gives the key identity
$$
 t_iY_{i+1}-r_i(t_{i+1}+\sigma_i d_i t_i)Y_i
      +\sigma_{i-1}r_i r_{i-1} f_i t_{i+1}Y_{i-1}
      =t_it_{i+1}\alpha_i .                                      \tag{7}
$$
In particular the first term has coefficient $1-f_i$, while the other two coefficients contain $r_i$ and $r_i r_{i-1}$ respectively. All their other factors expand into fixed signed sums of products of the $f$'s.

There is a second form, with $Z_i=W_{i+1}$. Substitute $Y_i=\sigma_i Z_i/r_i$ in (7), shift by one, and divide by $r_{i+1}f_{i+1}$. This gives
$$
 t_{i+2}Z_i
 -\frac{\sigma_{i+1}(t_{i+2}+\sigma_{i+1} d_{i+1}t_{i+1})}{r_{i+1}f_{i+1}}Z_{i+1}
 +\frac{\sigma_{i+2}t_{i+1}}{r_{i+1}f_{i+1}r_{i+2}}Z_{i+2}
 =\frac{t_{i+1}t_{i+2}\alpha_{i+1}}{r_{i+1}f_{i+1}} .             \tag{8}
$$
The right side has absolute value at most $2\cdot2^{b_{i+1}+\delta_{i+1}-l_{i+1}}$ by (4).

## 3. Preparing the products

Suppose there is a sequence violating the finiteness conclusion, with $n\to\infty$. Pass to a subsequence with one fixed choice of $p_0=2$ or 3 in (3), with the same signs $\sigma_i$, and on which the bounded ratios $l_i/n,b_i/n,\delta_i/n,\mu_i/n$ all converge. These choices can be made with a fixed cyclic numbering of the $k$ marks in each configuration.

We use the following notation. In the case $p_0=2$, use (7) with index $i-1$ to define $F_i$ as its left side, and take
$$
 U_i=Y_i,\qquad \beta_i=b_i,\qquad a_i=\rho l_{i-1}.
$$
In the case $p_0=3$, use (8) at index $i$ for $F_i$ and take
$$
 U_i=Z_i,\qquad \beta_i=\gamma l_i,\qquad a_i=b_{i+1}+\delta_{i+1}-l_{i+1}.
$$
In either case the $U_i$ are nonzero integers, the $F_i$ are linear forms with coefficients that are Laurent polynomials in $r_j,f_j$, and
$$
 \log_2|F_i(U)|\le a_i+1,\qquad
 \log_2|U_i|_{p_0}\le-\beta_i,\qquad \mathcal D(\beta-a)\ge\epsilon n.   \tag{9}
$$
We use $|p|_p=p^{-1}$. Write $\bar a_i=\lim a_i/n$, $\bar\beta_i=\lim\beta_i/n$. Let $\Gamma=\langle2,3\rangle$ be the multiplicative group of positive rational units outside 2 and 3.

### 3.1. Removing constant ratios

The finite list of unit sequences $r_i,f_i$ can have exact multiplicative relations. Pass to a subsequence on which each Laurent monomial in them is either constant or takes each prescribed value at most finitely often. For example, enumerate the countably many monomials. At each stage, if possible, pass to an infinite subsequence with the current monomial constant. Otherwise continue on the current sequence. Take a diagonal subsequence. Statements about constants here and below are eventual statements, allowing a finite initial segment to be discarded.

The exponent group modulo the subgroup of constant products is a free abelian group of some rank $D$. Indeed it is finitely generated, and torsion is excluded by positivity of the units. Choose unit sequences $g_1,\ldots,g_D$ given by monomials representing a basis. Each coefficient monomial in (7) or (8) can be written as a fixed rational constant times
$$
 u_{\mathbf d}=g_1^{d_1}\cdots g_D^{d_D}\qquad (\mathbf d\in\mathbb Z^D).
$$
The representation is fixed on the chosen subsequence. In particular $D\ge1$ since $\nu_3(\prod_i r_i)=n$ is unbounded. For each fixed $\mathbf d$, all exponents in $u_{\mathbf d}$ are $O_{\mathbf d}(n)$ and have limits after division by $n$.

For an integer $L\ge1$ form the box $\mathcal B=[-L,L]^D\cap\mathbb Z^D$, of size $M=(2L+1)^D$, and use the vector with $kM$ coordinates
$$
 x_{i,\mathbf d}=u_{\mathbf d}\,U_i,\qquad 1\le i\le k,\quad \mathbf d\in\mathcal B.       \tag{10}
$$
These are rational numbers integral outside $S=\{\infty,2,3\}$. Let $\mathcal B^\circ$ be the set of indices for which every shift by an exponent vector of a coefficient monomial in the $F_i$ stays in the box. Only $O(L^{D-1})$ indices are outside $\mathcal B^\circ$. The implied constant may depend on the chosen basis and $k$. For $\mathbf d\in\mathcal B^\circ$ the expression $u_{\mathbf d} F_i(U)$ is a **fixed rational linear form** $G_{i,\mathbf d}$ in the coordinates (10). The finitely many rational constants above are used as coefficients, with all varying factors incorporated in the coordinates.

**Independence within an index.** On any infinite subsequence the $M$ coordinate functions at each fixed $i$ satisfy no fixed nonzero rational linear relation. Indeed such a relation could be divided by $U_i$. Take a minimal nonempty vanishing subsum that occurs infinitely often in the resulting sum of monomials. After division by one term, the [unit equation theorem of Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2) gives only finitely many tuples of ratios of the monomials, since the group is contained in a finite direct power of $\Gamma$. A subsum of two terms already fixes a ratio. Some nontrivial ratio would therefore be constant on an infinite subsequence, contrary to the basis choice. This argument makes no independence assertion for products with different indices $i$.

### 3.2. A triangular order

For a unit $u$ put $v_p(u)=\nu_p(u)\log_2 p$. Choose $0<\eta<1$ so small that $\eta\sum_i\bar\beta_i<\epsilon/4$. Set
$$
 c_i=(1-\eta)\min(\bar a_i,\bar\beta_i),\qquad
 \lambda_{i,\mathbf d}=\lim \frac{v_{p_0}(u_{\mathbf d})}n+c_i .        \tag{11}
$$
We will order the coordinate labels by increasing $\lambda$, breaking ties as specified below. For each interior label the linear form $G_{i,\mathbf d}$ has a **nonzero coefficient at that label, and uses only earlier labels besides it**.

Here are the details for $p_0=2$. In $F_i$ from (7) the main term is $(1-f_{i-1})Y_i$. If $f_{i-1}$ is constant, the coefficient is a nonzero rational. Otherwise the term with $f_{i-1}$ shifts by a strictly negative order at 2, tending to $-\infty$. If this order is sublinear in $n$ we will break the tie by the unscaled order. The terms on $Y_{i-1}$ contain $r_{i-1}$ times products of $f_j$, and those on $Y_{i-2}$ contain $r_{i-1}r_{i-2}$ times products of $f_j$. In a move from $i$ back to $i-1$ the order drops by at least $b_{i-1}$.

The constants used when passing to the chosen representatives $u_{\mathbf d}$ do not affect the limits. Since $c_{i-1}\le(1-\eta)\bar\beta_{i-1}$, the weight in (11) cannot increase on this move. It strictly decreases if $\bar\beta_{i-1}>0$. The two-step move has the same property, with strict decrease if either crossed index has positive $\bar\beta$.

For $p_0=3$, the main term in (8) is $(1-f_{i+2}) Z_i$. The other terms go forward one or two indices. Each move to $i+1$ brings a factor $r_{i+1}^{-1}$, which lowers the order $v_3$ by $\gamma l_{i+1}$. The factors $f_j^{\pm1}$ have zero order at 3. As before, the weight cannot increase, with strict decrease if any crossed index has positive $\bar\beta$.

Thus for equal weights order the indices $i$ so that all moves to different indices that might have equal weight go earlier. This is possible because at least one $\bar\beta_j$ is positive, and no tied move can cross such an index. Cut the directed circle at the edge entering that index and order each remaining move toward the beginning of the resulting list. This also treats a move of two indices in cycles of length one or two, since a complete circuit cannot preserve weight. Within the same index and weight, order by increasing $\nu_2(u_{\mathbf d})$, passing to a subsequence for a fixed order and breaking any remaining ties arbitrarily. A nonconstant $f_j$ in the main term has $\delta_j\to\infty$ and shifts earlier in this order even after an additive constant in the valuation. This proves the triangular assertion.

## 4. Two bases on an arbitrary subspace

Fix $L$ sufficiently large as specified below. Write $V\subseteq\mathbb Q^{kM}$ for a rational linear subspace of smallest dimension containing the vectors (10) for infinitely many configurations of the sequence. Restrict to these configurations. Let $E_{i,\mathbf d}$ denote coordinate projection restricted to $V$.

* In the order of §3.2, greedily retain each coordinate form independent of those already retained. The resulting list of labels $I$ is a basis of $V^*$ in the sense that its projections form a basis. It minimizes $\sum_{I}\lambda_{i,\mathbf d}$ among such bases. Indeed for every initial segment the chosen count equals its rank, hence the $j$th selected weight is at most the $j$th smallest weight of any basis.
* At infinity use $G_{i,\mathbf d}|_V$ for the labels in $I$ with interior $\mathbf d$, and $E_{i,\mathbf d}$ for its other labels. This is a basis, because all earlier terms of a triangular form are combinations of earlier retained coordinates and the diagonal coefficient is nonzero.
* At the other prime in $\{2,3\}\setminus\{p_0\}$ use the projections indexed by $I$. At $p_0$, choose an index $j$ maximizing $\bar\beta_j-\bar a_j$. Use a basis of projections with labels $J$ containing **all** $(j,\mathbf d)$, $\mathbf d\in\mathcal B$. This is possible by the independence within a single index proved in §3.1. In particular $\dim V\ge M\ge2$.

Let $\Pi$ be the product of the absolute values of these forms evaluated at (10), using the three specified places. The sum of the terms $v_2(u)+v_3(u)$ equals $\log_2 |u|$ for a unit. The contribution from the unaltered prime cancels its part of $\log_2|u|$ at infinity exactly. For the boundary labels of $I$ use $\log_2|U_i|=O(n)$ instead of the bound for $F_i$. Consequently (9) gives
$$
 \limsup\frac{\log_2\Pi}{n}
 \le \sum_{(i,\mathbf d)\in I}(\lambda_{i,\mathbf d}+\bar a_i-c_i)
     -\sum_{(i,\mathbf d)\in J}(\lambda_{i,\mathbf d}+\bar\beta_i-c_i)
     +O_k(L^{D-1}).                                               \tag{12}
$$
The constant in the last term may also depend on the fixed exponent vectors of the coefficient monomials. It is independent of $V$ and $L$. In particular no factor growing like $L$ is charged per boundary label, since the unit contributions are already accounted for.

The $\lambda$-terms have nonpositive total by minimality. Each index occurs at most $M$ times in $I$. All the numbers $\bar\beta_i-c_i$ are nonnegative, and $j$ occurs $M$ times in $J$. Hence the right side of (12) is at most
$$
 M\left(\sum_i(\bar a_i-\bar\beta_i)_+
       +\eta\sum_i\bar\beta_i
       -\max_i(\bar\beta_i-\bar a_i)\right)+O_k(L^{D-1})
 \le -3\epsilon M/4+O_k(L^{D-1}).
$$
Here we used $\bar a_i-c_i\le(\bar a_i-\bar\beta_i)_++\eta\bar\beta_i$. Choose $L$ so large that this is at most $-\epsilon M/2$. All choices preceding $V$ are independent of $V$, so such a fixed choice is legitimate.

In the coordinates indexed by $I$ the vector $y$ of the point of $V$ is integral outside $S$, with logarithmic projective height $\log_2 H(y)=O_L(n)$ by (10) and §2. The three bases are fixed rational linear forms in these coordinates. For some fixed $\xi>0$ and all sufficiently large $n$ we have $\Pi<H(y)^{-\xi}$. Since
$$
 H(y)=\prod_v\|y\|_v\le\prod_{v\in S}\|y\|_v,\qquad
 \|y\|_v=\max_i|y_i|_v,
$$
division by the latter product raised to $\dim V$ gives the usual Subspace Theorem inequality, as in [Evertse and Ferretti, (1.1)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=1). The solutions lie in finitely many proper rational linear subspaces of $V$. One must contain infinitely many of our points, contradicting the choice of $V$. This proves Theorem 3. $\square$

## 5. Keeping only selected marked blocks

A block in this section consists of a mark and all the matching letters up to but excluding the next mark. Select $r\ge1$ of these blocks. Relabel just the selected blocks in cyclic order. Use $l_i,b_i,\mu_i,\delta_i$ for their original data and $s_i\ge0$ for the total length skipped between the end of selected block $i$ and the beginning of the next selected block. Then $\sum(l_i+s_i)=n$. The number of skipped marks need not be bounded.

Call a gap **active** if the exponent totals on the two tracks, over the skipped letters and the first letter of the next selected block together, are different. A gap of zero length is always active.

**Theorem 4.** For fixed $r$ and $\epsilon>0$, only finitely many cycles admit a shift and such a selection satisfying one of the following conditions.

* All gaps are active and
  $$
    \mathcal D\big((l_i-\rho(s_{i-2}+l_{i-1}+s_{i-1}))_i\big)\ge\epsilon n .
                                                                    \tag{13}
  $$
* All gaps are inactive and
  $$
    \mathcal D\big((l_i-\rho s_{i-1})_i\big)\ge\epsilon n .           \tag{14}
  $$
* For a mixture of active and inactive gaps, $\mathcal D((l_i-a_i)_i)\ge\epsilon n$, where $a_{i+1}=\rho s_i$ for an inactive gap $i$. For an active gap $i$, let $j$ be the preceding active gap in the periodically extended list, strictly before $i$. Set
  $$
      a_{i+1}=\rho\left(s_j+\sum_{u=j+1}^{i}(l_u+s_u)\right).
  $$
  In particular $j=i-r$ if just one gap is active.

For $r=2$, $\mathcal D(w)>0$ holds exactly when $w_1+w_2>0$. If any gap is active then $\sum_i a_i=\rho\sum_i(l_i+2s_i)$. Indeed each length occurs once, each active gap occurs at both ends of a sum, and each inactive gap is counted once inside a sum and once on its own. In the all-inactive case the sum of costs is even smaller. Thus **regardless of activity**, two blocks with $l_1+l_2$ exceeding $2\rho n/\gamma$ by a fixed positive fraction of $n$ suffice for finiteness.

**Proof.** Use the output formulas (4) and the definitions of $W_i,Y_i$ in (5) within each selected block. Its output need not be the next selected input. Write $P_i,Q_i$ for its two outputs $A'_i,B'_i$ ordered according to the tracks that will reach $A_{i+1},B_{i+1}$ after the skipped gap. In this section $P_i$ is a local name for an output. Write $\sigma_i=1$ if $P_i=A'_i$ and $-1$ otherwise. With $\tau_i=(1-\sigma_i)/2$ we have
$$
 P_i-Q_i=\sigma_i r_iY_i,\qquad P_i=r_i A_i+\alpha_i-\tau_i r_iY_i .
$$
In particular $2^{b_i}\mid Y_i$, since $P_i-Q_i$ is an integer. No assertion about the valuation of the next selected input is needed.

Compose the two affine maps across the gap. With $u_i,v_i$ the two totals of its $s_i$ skipped letters in the order of $P_i,Q_i$, write
$$
 \begin{aligned}
 A_{i+1}&=h_iP_i+\xi_i,& h_i&=3^{s_i}2^{-u_i},\\
 f_{i+1}B_{i+1}&=k_iQ_i+\zeta_i,& k_i&=3^{s_i}2^{-v_i-\delta_{i+1}}.
 \end{aligned}
$$
Both additive terms have absolute value at most $2\cdot2^{\rho s_i}$ by the same geometric series as in (4). The two multipliers belong to $\Gamma$, have orders at 2 at most $-s_i$, and have real sizes at most $2^{\rho s_i}$. Put
$$
 h_i^*=h_i/\max(h_i,k_i),\qquad k_i^*=k_i/\max(h_i,k_i),\qquad T_i=h_i^*-k_i^* .
$$
Both starred quantities are nonpositive powers of 2, and at least one equals 1. Activity is exactly $T_i\ne0$. Subtraction gives
$$
 Y_{i+1}=(h_i-k_i)P_i+\sigma_i k_i r_i Y_i+\xi_i-\zeta_i .       \tag{15}
$$
If all gaps are inactive this already gives the required triangular forms, with diagonal 1 and real logarithmic costs $\rho s_i+O(1)$ at $Y_{i+1}$.

For the active case subtract again to get
$$
 T_{i-1}A_i=h_{i-1}^*Y_i-\sigma_{i-1}h_{i-1}^* k_{i-1}r_{i-1}Y_{i-1}
                 +h_{i-1}^*\zeta_{i-1}-k_{i-1}^*\xi_{i-1}.        \tag{16}
$$
Multiply (15) by $T_{i-1}$, insert the expression for $P_i$, and use (16). Moving the terms in the $Y$'s to the left gives
$$
 \begin{aligned}
 T_{i-1}Y_{i+1}
 &-r_i\big((h_i-k_i)(h_{i-1}^*-\tau_i T_{i-1})+\sigma_i k_i T_{i-1}\big)Y_i\\
 &+\sigma_{i-1}(h_i-k_i)h_{i-1}^* k_{i-1}r_i r_{i-1}Y_{i-1}\\
 &=(h_i-k_i)\big(r_i(h_{i-1}^*\zeta_{i-1}-k_{i-1}^*\xi_{i-1})
                  +T_{i-1}\alpha_i\big)+T_{i-1}(\xi_i-\zeta_i).
 \end{aligned}                                                    \tag{17}
$$
The absolute value of the right side is at most $8\cdot2^{\rho(s_{i-1}+l_i+s_i)}$. The diagonal $T_{i-1}$ is up to sign 1 minus a strictly negative power of 2. Every monomial besides those on the diagonal contains $r_i$ for a one-index move and $r_i r_{i-1}$ for a two-index move. All additional factors have nonpositive valuation at 2.

For mixed gaps keep (15) whenever $i$ is inactive. Otherwise start with (16) for $T_jA_{j+1}$, using the preceding active gap $j$. Carry this expression forward to $T_jA_i$ by
$$
  T_j A_{u+1}=h_u r_u T_j A_u-\tau_u h_u r_u T_j Y_u
              +T_j(h_u\alpha_u+\xi_u),\qquad j<u<i .
$$
Insert it in $T_j$ times (15) at $i$, again using the displayed expression for $P_i$. The diagonal coefficient on $Y_{i+1}$ is $T_j$. Every other monomial on $Y_v$, $j\le v\le i$, contains $r_v\cdots r_i$ and further factors of nonpositive 2-adic order. The error in (16) has size at most $4\cdot2^{\rho s_j}$. Each propagation step multiplies the bound by at most $2^{\rho(l_u+s_u)}$ after adding an absolute constant to its prefactor. The last substitution obeys the same bound with $u=i$, so the total error is at most $O_r(1)2^{a_{i+1}}$. All subscripts are reduced modulo $r$ after this expansion. A term returning to the same index by a full circuit still contains every $r_v$ on that circuit.

Thus §§3–4 apply with $p_0=2$, $\beta_i=b_i$ and the stated logarithmic costs, replacing the additive 1 in (9) by a constant depending only on $r$. In forming the unit group include the new gap multipliers and the starred quantities. They still have exponents $O(n)$ since $q\le2n$. Pass to a subsequence with fixed statuses, signs and limiting normalized exponents. The rank is positive under any of the strict margin conditions, since $\sum l_i\ge\epsilon n$ then, and $\nu_3(\prod r_i)=\sum l_i$. For triangularity a move back across several indices lowers the 2-adic order by at least the sum of their $b_v$. This is the same argument as for the two-index moves of §3.2. The box and both basis arguments therefore apply unchanged. This proves Theorem 4. $\square$

## 6. Four marks

Suppose there is an infinite sequence with four marks on the working lap, taking a subsequence with limiting normalized lengths. Use $a,b,c,d$ for these lengths in cyclic order, of sum 1. All the following comparisons are of the limits. Strict inequalities giving $\mathcal D>0$ imply a fixed positive margin along a further tail of the sequence. For each of the finitely many selections fix the activity pattern by a further subsequence.

Let $w$ be the original list of lengths minus $\rho$ times their predecessors, and $D=\sum_i(-w_i)_+$. By Theorem 2 we may assume $\max w_i\le D$. Since $\sum w_i=1-\rho>0$, there must be either one or two negative entries. We use
$$
 0<\rho<10/17,\qquad \rho+\rho^2<1,\qquad \rho+2\rho^3<1,
$$
which follow from $3^{17}<2^{27}$.

### One negative entry

Let the negative entry be at $a$, so $D=\rho d-a$. Thus
$$
 b\le\rho d-(1-\rho)a,\qquad c\le\rho b+\rho d-a,\qquad
 c\ge\frac{1-\rho}{\rho}d+\frac a\rho .                          \tag{18}
$$
Consider keeping just $c,d$. By (18), $a+b\le\rho(d+a)$ and $c+d\ge(d+a)/\rho$. Hence
$$
 c+d\ge\frac1{1+\rho^2}>\frac{2\rho}{\gamma},
$$
contradicting the two-block conclusion of Theorem 4.

### Two negative entries

If they are adjacent, say at $a,b$, then $D=\rho d-(1-\rho)a-b$. Hence $c\le D+\rho b\le\rho d$ and $d\le D+\rho c\le\rho(1+\rho)d<d$, impossible.

They therefore alternate. Take them at $a,c$. Put $S=a+c$, $L=b+d$ and $D=\rho L-S$. The two positive entries are each at most $D$, so $L-\rho S\le2D$. This gives
$$
 S\le\frac{2\rho-1}{2-\rho}L,\qquad \rho(L+2S)<L ,
$$
since $3\rho^2<2-\rho$. Keeping just $b,d$ again contradicts the two-block conclusion of Theorem 4. This proves the cases with at most four marks. $\square$

## 7. Independent sets and parallel indices

In a hypothetical infinite sequence with fixed $k$, refine the subsequence from §3 to include in the unit group all the individual powers of 2 and 3 occurring in §§2 and 5 for any selection. Include the powers used in the gap multipliers and their starred versions after fixing the relevant orderings. There are only finitely many such sequences. The construction in §3.1 and the independence argument there identify the field $K=\mathbb Q(g_1,\ldots,g_D)$ of unit evaluations with a rational function field. As in §1 of [the minor inequality](unit-minors.md), pass also to a subsequence on which all $K$-linear combinations of the $Y_i$ are either eventually zero or have only finitely many zeros.

Now use $l_i$ for the limiting lengths divided by $n$ in numerical comparisons, reserving the original integers for powers and identities. Write
$$
 w_i=l_i-\rho l_{i-1},\qquad B=1-\rho,\qquad
 P=\{i:w_i>0\},\qquad D_-=\sum_i(-w_i)_+ .
$$
All independence and parallelism of indices below refer to the nonzero vectors $Y_i$ over $K$. Parallel means that the ratio belongs to $K$.

**Lemma 5.** Every independent set $I_0\subseteq P$ satisfies
$$
         \sum_{i\in I_0} w_i\le D_-,
     \qquad
         \sum_{i\in P\setminus I_0} w_i\ge B .                    \tag{19}
$$

**Proof.** Repeat §§3–4 with $p_0=2$ and $\beta_i$ equal to the original integer length, which also satisfies (9)'s divisibility estimate. In the basis $J$ at 2 take all $M$ copies of every index in $I_0$. They are independent over $\mathbb Q$ on every infinite subsequence, since a relation would be a $K$-linear combination with polynomial coefficients in the $g_j$. Therefore (12) is bounded above by
$$
    M\left(D_-+\eta-\sum_{i\in I_0}w_i\right)+O(L^{D-1}).
$$
If the first inequality in (19) failed, first take $\eta$ small and then $L$ large to get the same contradiction. The second follows from $\sum_i w_i=B$. $\square$

Here is a useful rule for a group of parallel indices. Suppose $Y_i$ has $\nu_3(Y_i)=o(n)$. Consider an identity
$$
    E=T Y_i+\sum_j C_jY_j                                      \tag{20}
$$
on this group, where $T$ is $1$ or, up to sign, one minus a strictly negative power of 2. Assume each $C_j$ is a sum of a fixed number of signed unit monomials with 3-orders bounded below by a fixed positive multiple of $n$. If $|E|\le 2^{an+o(n)}$ then
$$
                        l_i\le a .                               \tag{21}
$$
Indeed $T$ has 3-order $o(n)$ by the elementary lifting formula $\nu_3(2^{2u}-1)=1+\nu_3(u)$ for $u\ge1$, and $\nu_3(2^v-1)=0$ for odd $v$. Thus $E$ is nonzero eventually, and all these sequences are $S$-integral with logarithmic heights $O(n)$. The remainder after dividing (20) by $Y_i$ has strictly positive formal 3-weight if nonzero, by integrality of the $Y_j$ and [the evaluation rule (7)](unit-minors.md). The coefficient $T$ has formal weight zero at infinity and all its monomials have 3-weight zero. Now [Corollary 2 of the minor inequality](unit-minors.md) with $b=l_i$ gives (21). Here and in (20) the unscaled 3-order can equivalently be multiplied by the fixed factor $\gamma$.

**Lemma 6.** The following restrictions hold.

1. Three consecutive indices in $P$ cannot be parallel.
2. Suppose four consecutive positions have lengths $e,a,b,c$ in order, and the positions of $e,b,c$ belong to $P$ and are parallel. Then
   $$
        c\le\rho(a+b),\qquad w_b+w_c\le b .                       \tag{22}
   $$
   Here a letter used as a subscript refers to its position, even if two lengths coincide.

**Proof.** Whenever the preceding length has positive limit, $Y_i=t_iA_i+f_iW_i$ has 3-order $o(n)$ by (6), the lifting formula above and $A_i\equiv1\bmod 3$. Apply (20) to (7) at the last position of a consecutive triple in $P$. The other terms contain the multiplier of the middle block, which has 3-order proportional to $n$. The cost at infinity is at most $\rho$ times the middle length. This contradicts positivity of the last $w_i$.

For the second assertion select the blocks at $e,b,c$, skipping $a$. If the gap from $e$ to $b$ is inactive, (15) becomes
$$
         Y_b-\sigma_e k_e r_e Y_e=(1-f_b)\alpha_a .
$$
In fact the skipped portion is just one original block, whose two additive terms are equal before the second track is scaled by $f_b$. The right side has 3-order $o(n)$ because $\alpha_a\equiv1\bmod 3$ in $\mathbb Z[1/2]$. Since $e>0$, the other term on the left has 3-order proportional to $n$. Thus $\nu_3(Y_b)=o(n)$, also when $a=0$ in the limit. Rule (21) now gives $b\le\rho a$, contrary to $w_b>0$.

The gap from $e$ to $b$ is therefore active. The gap from $b$ to $c$ is empty. Apply (17) at $Y_c$. Its other coefficients contain $r_b$ and its diagonal coefficient is $T_e$. Since $b>0$ the 3-order condition at $Y_c$ holds. Rule (21) gives $c\le\rho(a+b)$, and adding $w_b=b-\rho a$ to $w_c=c-\rho b$ gives the last bound in (22). $\square$

## 8. Five marks

Assume $k=5$. Every pair of lengths has sum at most $2\rho/\gamma$ by Theorem 4. Write $p=|P|$ and $r_P=\operatorname{rank}_K P$. By (19), $P$ is dependent and in fact
$$
                          p-r_P\ge2 .                            \tag{23}
$$
Otherwise take a minimal dependent subset of $P$. It has at least two elements because the $Y_i$ are nonzero. Removing any one of them leaves an independent set in $P$ since the space of relations has dimension one. By (19) each removed weight is at least $B$. Two lengths would then have sum at least $2B>2\rho/\gamma$, using $1-\rho-\rho^2>0$.

There is a negative weight by (19) applied to one positive index, so $3\le p\le4$. We claim there must be a parallel triple in $P$ for which the sum of the weights of **any two** members is at least $B$, unless Lemma 6 already gives a contradiction.

For $p=3$, (23) forces rank one, and (19) applied to the remaining singleton proves the claim. For $p=4$ there is just one negative entry. Call its length $a$ and the preceding length $e$. Thus $D_-=\rho e-a$. By (19) the weight at $e$ is at most $D_-$, so the length preceding $e$ is at least $(1-\rho)e/\rho$. This gives $e\le\rho$ and $D_-\le\rho^2<B$.

If these four positive indices have rank one they contain three consecutive parallel indices, impossible. Thus they have rank two by (23). If every parallel class has size at most two, we can partition the four indices into two independent pairs. Indeed pair the members of any double class with the remaining two indices, or pair arbitrarily when all classes are singletons. Summing (19) over the two pairs yields $B+D_-\le 2D_-$, impossible. Thus there is a parallel triple and a fourth index outside its class. The complement in $P$ of each pair inside the triple is independent. Another application of (19) proves the claim.

By Lemma 6 the three parallel indices cannot be consecutive. On a circle of five, after cyclic relabeling the triple occurs at $b,c,e$ in a list $a,b,c,d,e$. Apply (22) across $e,a,b,c$ to get
$$
           b\ge w_b+w_c\ge B .
$$
On the other hand $w_c+w_e\ge B$ gives $c+e\ge B+\rho(b+d)$. Consequently
$$
          1\ge B+(1+\rho)b\ge(2+\rho)(1-\rho)>1 ,
$$
where the last strict inequality is again $1-\rho-\rho^2>0$. This contradiction proves Corollary 1. $\square$

## 9. Scope and sources

The use of a minimal subspace in §4 is qualitative. The quantitative unit equation theorem in §3.1 alone does not give a period bound. No effective version of Vojta's conjecture is used.

The condition (1) need not hold for arbitrary length lists. For example the normalized limiting list $(1/2,0,1/2,0)$ has $\mathcal D=(1-2\rho)/2<0$. Positive lengths can approach this list. This observation concerns the condition alone and does not construct a cycle.

* The Subspace Theorem is used in the rational, multiple-place form stated in J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), Annals of Mathematics **177** (2013), 513–590, pp. 513–514.
* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, [*Linear equations in variables which lie in a multiplicative group*](https://arxiv.org/abs/math/0409604), Annals of Mathematics **155** (2002), 807–836, Theorem 1.1, supplies the unit equation input.
* The Armstrong project [asks for growth of the least mismatch count](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/questions/rotation-distance-growth.md). Its [chain criterion](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/mismatch-chain-ridout-criterion/README.md) and [four-mismatch finiteness result](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-four-mismatch-finiteness/README.md) use common additive terms and rational approximation. These are versioned research notes. For a fixed candidate period, [the six-mismatch analysis](half-six.md) gives an explicit large-jump obstruction. The finiteness result here does not decide that particular period.

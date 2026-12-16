# Simultaneous sparse divisibility conditions for a long delay

We strengthen [A sparse divisibility obstruction to long delays before a Collatz meeting](gap-obstruction.md), abbreviated GO. We retain its notation and use its construction through Section 4. The present argument forces the identity permutation in a transition. This gives a common exponent of three in the divisors, two partitions of complete ordered lists of positions and a denominator estimate of order $2^{O_\delta(\sqrt M)}$. There is an exact divisibility condition when only one class remains.

Everything through Section 4 is unconditional. The Diophantine input is the same published count of solutions to unit equations as in GO. No height estimate for those solutions is needed.

## 1. Statement

Let $T(2z)=z$ and $T(2z+1)=3z+2$ and let $u_i(z)$ count the odd inputs before step $i$. Fix rational $0<\delta\le1$, put
$$
   s=\lceil384/\delta\rceil,\qquad
    \beta=1/(s+1),\qquad \eta=\beta/64,\qquad \theta=\eta/(16s).
$$
Suppose $x,y$ are positive integers, $b,t,M$ nonnegative integers, and
$$
 \begin{gathered}
   |x-y|\le2^b,\qquad u_t(x),u_t(y)\le M,\qquad
           (T^t x,u_t(x))\ne(T^t y,u_t(y)),\\
                              t-b\ge\delta M^2.                  \tag{1}
 \end{gathered}
$$
We use $\log$ for the binary logarithm and $\gamma=\log 3$.

**Theorem 1.** There are effective $M_0,C,c>0$ depending only on $\delta$ such that for $M\ge M_0$ satisfying (1) the following data exist.

* There are at least $cM$ cuts separated by at least $20M$ in $[b,t]$ with the same signed difference of odd counts. Label the rows so the difference is positive, of value $h$ with $\beta M/3\le h\le M$. On either side of each cut there are at least $\beta M$ simultaneous halvings.
* For two of these cuts the distance $L$ and the common number $k$ of odd inputs per row between them satisfy $20M\le L\le CM$, $1\le k\le C$. Let $u_1<\cdots<u_k$ and $v_1<\cdots<v_k$ be the actual odd input positions from the first cut in the leading and trailing rows respectively. These are integers in $[\beta M,L-\beta M)$.
* There are distinct integers $\Delta_1,\ldots,\Delta_m$ with $|\Delta_i|\le\theta M$, $1\le m\le\min(k,s)$, and two partitions $(I_i)_{i\le m},(J_i)_{i\le m}$ of $\{1,\ldots,k\}$ into nonempty parts. Put
  $$
   \begin{split}
      \ell_i&=L+\Delta_i,\qquad Q_i=2^{\ell_i}-3^k,\\
      U_i&=\sum_{r\in I_i}2^{u_r}3^{k-r},\qquad
      V_i=\sum_{r\in J_i}2^{v_r}3^{k-r},\qquad
      Z_i=\frac{3^h V_i-U_i}{Q_i}.
   \end{split}                                                    \tag{2}
  $$
  Then
  $$
                 Z_i>0,\qquad \sum_i Z_i\in\mathbb Z,\qquad
            \sum_i 2^{\Delta_i}Z_i\in\mathbb Z.                  \tag{3}
  $$
  In fact the two sums are the respective values of $3^h Y-X$ at the initial and terminal cut, with $X$ the leading row.
* A common denominator for the $Z_i$ divides
  $$
               D_0=\prod_{1\le i<j\le m}\gcd(Q_i,Q_j),           \tag{4}
  $$
  and
  $$
     \log D_0\le
     \sum_{i<j}\left(2\sqrt{\gamma k\,|\Delta_i-\Delta_j|}
                                 +\gamma k+1\right)
                         \ll_\delta \sqrt M .                   \tag{5}
  $$
  Thus each $\gcd(Q_i,3^h V_i-U_i)$ is at least $Q_i/D_0$. If $m=1$ both lists of positions are complete and $Q_1\mid 3^h V_1-U_1$. With several classes the denominators in (4) may be needed.

We prove more individual divisibility restrictions in Section 3. An explicit construction in Section 4 gives delays from the same rational data when consecutive translates of the two lists stay in order. Neither the upper nor the lower argument gives an effective uniform last budget for delays in (1).

## 2. Forcing the identity permutation

We recall the parts of GO that will be used. Sections 2–3 there give at least $\delta M/64$ cuts with the indicated separation and the simultaneous halvings. Their count differences satisfy $h_i\ge\beta M/3$ in absolute value and their orientations are included in the types. There are effectively boundedly many types, each carrying a representation
$$
  g_i=3^{h_i}Y_i-X_i
   =\sum_{l=1}^r A_l 2^{p_{il}}3^{\sigma_l(h_i-h_0)},\qquad
         1\le r\le s,\qquad 0\le p_{il}\le\theta M .             \tag{6}
$$
Here $X$ denotes the row with larger count, $Y$ the other row and subscripts are cut times. The coefficients, $h_0$ and the labels $\sigma_l\in\{0,1\}$ are fixed within a type. A fixed type in the terminology of GO has a prescribed $h_i=h$ with the powers of three in (6) absorbed in $A_l$. The two permissible refinements are to fix the count difference on a type where it is free, or to combine two terms having equal labels when their relative binary exponent is fixed. In a fixed type every pair of terms has equal labels for this purpose. The integer $2r+{\bf1}_{\{\text{type not fixed}\}}$ strictly decreases in either refinement. The denominator and size bounds of GO are preserved.

### 2.1. What a transition supplies

Take two cuts $i<i'$ of the same type with at most $K$ odd inputs in total between them for a fixed $K$. Write $L=i'-i$. For a fixed type both rows have the same number $k$ of odd inputs in this transition, with $1\le k\le K$. GO, Section 4, expands the equation for the two cuts and chooses a partition into minimal vanishing subsums. At either endpoint a refinement may result, with boundedly many possible added data per old type. Otherwise the type is fixed and every part contains exactly one initial and one terminal term. They give a permutation $\pi$ of $1,\ldots,r$ with initial label $l$ paired to terminal label $\pi(l)$. In each such part there is a trailing row event, and every cycle of $\pi$ has a part containing a leading row event. The $A_l$ are positive. These facts follow from GO, §§4.2–4.3.

For fixed old type the data of the two event counts, partition and all projective ratios within its parts have at most
$$
        P_K=(K+1)^2 N^N R(N)^N,\qquad N=2s+K,\qquad
                  R(N)=2^{\,2(6N)^{3N}(2N+1)}                  \tag{7}
$$
possibilities. This is GO, §4.1, by [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2). It applies in the fixed and unfixed cases alike. In the permutation case, these data specify each integer
$$
                    \kappa_{ii',l}=L+p_{i',\pi(l)}-p_{il}.       \tag{8}
$$
Indeed the absolute ratio of the terminal and initial terms in that part of GO (8) is $2^{L+p_{i',\pi(l)}-p_{il}} A_{\pi(l)}/(3^k A_l)$. Take its order at two and subtract the known order of $A_{\pi(l)}/A_l$. Neither $L$ nor an individual $p_{il}$ is needed to compute the difference in (8) from the ratio.

### 2.2. Three cuts

Suppose there are three cuts $i_0<i_1<i_2$ of one fixed type for which all three transitions give the **same** permutation $\pi$. For any $l$, (8) gives
$$
        \kappa_{i_0 i_1,l}+\kappa_{i_1 i_2,l}-\kappa_{i_0 i_2,l}
                           =p_{i_1,\pi(l)}-p_{i_1,l}.           \tag{9}
$$
The three lengths cancel. Thus if $\pi$ moves a label, there is a refinement at the middle cut with at most $sP_K^3$ choices of the added data. If $\pi$ is the identity, use any of the three transitions. We do not need to assume compatibility of the partitions chosen on different transitions.

### 2.3. Keeping linearly many cuts

Let $q=s!$ and choose $R_*$ so that every $q$-coloring of the pairs of $R_*$ ordered vertices has a monochromatic triangle. For example $R_*=(q+1)^{q+2}$ suffices. Successively take the first remaining vertex and keep a largest class of its later neighbors with a common edge color. From at least $(q+1)^a$ remaining vertices with $a\ge1$ this leaves at least $(q+1)^{a-1}$. After choosing $q+1$ vertices there is a later vertex left. Two of the chosen vertices have the same outgoing color and form the required triangle with the later vertex.

At a stage suppose at least $d_0 M$ cuts remain in at most $B_0$ types. Take a most frequent type, with at least $d_0 M/B_0$ occurrences, and split its successive occurrences into disjoint batches of $R_*$ consecutive occurrences, discarding any incomplete last batch. The time intervals from first to last cut of the batches are disjoint. Put
$$
                  K=\lceil 8B_0 R_*/d_0\rceil .
$$
At most $2M/K$ batches have more than $K$ odd inputs between their ends. Hence for $M\ge4 B_0 R_*/d_0$ there are at least $d_0M/(2B_0R_*)$ batches where every pair admits the analysis of Section 2.1.

In each such batch take a refinement if any edge permits one. Otherwise color every edge by its permutation and apply Section 2.2 to a monochromatic triangle. Thus either we obtain an identity transition or each retained batch supplies at least one refined cut. In the latter case take one per batch. They are distinct and have boundedly many refined types. For example valid new bounds are
$$
     d_0'=\frac{d_0}{2B_0R_*},\qquad
     B_0'=B_0\big((4s^2+4)P_K+sP_K^3\big).
$$
The added factor in the first term counts the choice of endpoint and refinement within one edge. When (9) is used no transition lengths have to be recorded. Since each retained cut undergoes a strict refinement, at most $2s$ stages of this procedure are needed to find an identity transition. Start with $d_0=\delta/64$ and the bound on the number of types from GO (7). All thresholds in GO, §§2–4, can be imposed for the finitely many values of $K$ so obtained. This makes the constants effective. At success the chosen type has at least $d_0 M/B_0$ cuts with the same signed count difference.


## 3. Grouping by length and bounding the denominators

For an identity transition write $p_l=p_{il},\ p'_l=p_{i'l}$ and $z_l=A_l2^{p_l}>0$. Its $l$th part gives
$$
      (2^{L+p'_l-p_l}-3^k)z_l=3^h C_{Y,l}-C_{X,l}.              \tag{10}
$$
Here $C_{X,l}, C_{Y,l}$ are taken from the two full lists of events in the transition with the original ternary exponents $k-r$. Every label is a cycle of length one. Thus each list in each part is nonempty by GO, §4.3, and no event-only part occurs. The actual positions still have their original strict order in each row. Group (10) by common value of $\Delta=p'_l-p_l$. This gives (2), with $Z_i$ the sum of the $z_l$ in class $i$. The two equalities of (3) now follow from (6) at the two cuts. The bound on $L$ is GO (9) with the effective $K$ from Section 2.3.

Let $d_i$ denote the reduced positive denominator of $Z_i$. We have $d_i\mid Q_i$. At each prime $p$ with $e=\max_i\nu_p(d_i)>0$, the maximum must be attained at least twice because $\sum Z_i$ is integral. Consequently
$$
    \operatorname{lcm}_i d_i
       \mid \operatorname{lcm}_{i<j}\gcd(Q_i,Q_j)\mid D_0.        \tag{11}
$$
An empty lcm is one. For each $i$ one can even use $d_i\mid\operatorname{lcm}_{j\ne i}\gcd(Q_i,Q_j)$, by considering each prime separately. These bounds do not use the size bound on the old denominator in GO.

For $i\ne j$ put $d=|\ell_i-\ell_j|=|\Delta_i-\Delta_j|$ and $G=\gcd(Q_i,Q_j)$. Then
$$
                       2^d\equiv1,\qquad
                 2^{\ell_i}\equiv3^k\pmod G .
$$
Here $G$ is prime to six. Take $H=\lceil\sqrt{d/(\gamma k)}\rceil$. Two of the $H+1$ residues of $0,\ell_i,\ldots,H\ell_i$ modulo $d$ lie in the same one of $H$ intervals of length $d/H$ in $[0,d)$. For their index difference $1\le w\le H$ take an integer $r\equiv w\ell_i\bmod d$ with $|r|\le d/H$. We have $2^r\equiv3^{kw}\bmod G$. If $r\ge0$ then $G$ divides the nonzero difference $2^r-3^{kw}$. If $r<0$ it divides $2^{-r}3^{kw}-1$. Hence
$$
           \log G\le d/H+\gamma k H+1
                          \le2\sqrt{\gamma k d}+\gamma k+1 .
$$
This proves (5) and completes Theorem 1. $\square$

The differences enter directly. For example, if all the $\ell_i$ differ by at most two then the $Q_i$ are pairwise coprime, since $2^1-1=1$, $2^2-1=3$ and $3\nmid Q_i$. In this case every $Z_i$ is an integer. This does not make every class a complete word when $m>1$.

## 4. A converse while the shifted positions stay in order

The following statement gives an exact lower construction that allows more than one length. Define $F(M)$ as the supremum of $(t-b)_+$ over the first line of (1) with that budget, without imposing its second line.

Take positive integers $k,h,\ell_i$ with $2^{\ell_i}>3^k$, two partitions $I_i,J_i$ and two strictly increasing lists of nonnegative integers $u_r,v_r$ as in (2). Use $i_X(r)$ and $i_Y(r)$ for the indices of the parts containing $r$ in the respective partitions. Define $U_i,V_i,Q_i,Z_i$ by (2) with these lengths. Suppose only
$$
                  g=\sum_i Z_i\in\mathbb Z,\qquad
                       |g|\le 3^{h}\cdot(3/4).                  \tag{12}
$$
The bounds and positivity of Theorem 1 imply (12) for its data once $M$ is sufficiently large. Indeed $3^{-h}g\le\sum_i V_i/Q_i\ll_\delta 2^{-(\beta-\theta)M}$ by the endpoint margins and bounded $k$.

For an integer $j\ge1$ consider the two lists
$$
     u_r+l\ell_{i_X(r)},\qquad v_r+l\ell_{i_Y(r)}
              \qquad (0\le l<j,\ 1\le r\le k),                 \tag{13}
$$
each in lexicographic order of $(l,r)$. Put
$$
        T_j=\min_{1\le r\le k}
                  \{u_r+j\ell_{i_X(r)},\ v_r+j\ell_{i_Y(r)}\}.
$$

**Proposition 2.** If each list in (13) is strictly increasing and all its entries are $<T_j$, then
$$
                              F(h+kj)\ge T_j.                   \tag{14}
$$

*Proof.* Use the lists (13) as the one-positions in two words of length $T_j$, with affine constants $C_X,C_Y$. The $l$th pass through the slots contributes with the common additional factor $3^{k(j-1-l)}$. Thus
$$
 \begin{split}
   3^h C_Y-C_X
      &=\sum_i(3^h V_i-U_i)
              \sum_{l=0}^{j-1}2^{l\ell_i}3^{k(j-1-l)}\\
      &=\sum_i(2^{j\ell_i}-3^{kj})Z_i .
 \end{split}
$$
Each $Q_i$ is odd, so $\nu_2(Z_i)$ is at least the least position among the slots in its two parts, with $\nu_2(0)=+\infty$. Consequently the integer
$$
                  3^{kj}g+3^h C_Y-C_X
                            =\sum_i2^{j\ell_i}Z_i
$$
is divisible by $2^{T_j}$. Choose an arbitrarily large positive integer $Y$ with $3^{kj}Y+C_Y\equiv0\bmod2^{T_j}$ and put $X=3^hY-g$. We have $3^{kj}X+C_X\equiv0\bmod2^{T_j}$. These congruences force the indicated input parities. Indeed reducing modulo two forces the first input parity, and substitution of the corresponding step gives the congruence for the remaining word. Both starts are positive when $Y$ is sufficiently large.

There is exactly one $i$ with $k\in I_i$. Its $Z_i$ is a unit at three and every other $Z_i$ has positive order there, since $h>0$ and each $Q_i$ is prime to three. Thus $3\nmid g$ and $3\nmid X$. Prepend $4h$ steps containing $h$ odd inputs to $X$. This is possible by choosing at each odd inverse step $1\le e\le4$ with $2^e X'\equiv1\bmod3$ and $2^e X'\not\equiv1\bmod9$ for the current target $X'$. The two candidates satisfying the first condition have ratio four before subtraction of one, so one satisfies both. The positive odd predecessor $(2^e X'-1)/3$ is again prime to three. Pad by initial halvings to the specified length. For $Y$ prepend $4h$ halvings.

For the resulting starts $x,y$, the affine constant of the word prepended to $X$ is at most $2^{4h}(3^h-1)/4$ by bounding all its binary powers by $2^{4h-1}$. Hence
$$
                 2^{-4h}|x-y|\le3^{-h}|g|+1/4\le1 .
$$
At time $4h+T_j$ the counts are $h+kj$ and $kj$, so the two pairs still differ. Taking $b=4h$ proves (14). $\square$

### 4.1. A spacing condition

Set $W=\max_i\ell_i-\min_i\ell_i$ and let $G_*$ be the minimum of all consecutive gaps within either list $u_r,v_r$ and
$$
           \min_i\ell_i+\min(u_1,v_1)-\max(u_k,v_k).
$$
For $k=1$ use just this last quantity. If $G_*>(j-1)W$, the hypotheses on (13) hold. Indeed the $l$th pass loses at most $lW$ on each gap and on the gap from its last position in either row to the first position of the next pass in either row. This also gives the terminal bound using the next pass. Thus
$$
                  F(h+kj)\ge j\min_i\ell_i
                     \quad\text{if }G_*>(j-1)W.                 \tag{15}
$$
When $W=0$ and $G_*>0$ there is no restriction on $j$. More generally, for an unbounded family with $k,W=O(1)$, $h=O(M)$, $\min_i\ell_i\gg M$ and $G_*\gg M$, one can take $j\asymp M$ to obtain quadratic delays on a sequence of budgets. Theorem 1 alone does not guarantee this spacing condition.

### 4.2. Fractional classes with an integral total

Here is an infinite family of data for Proposition 2 with two nonintegral classes. Take
$$
 \begin{gathered}
 k=m=2,\quad (\ell_1,\ell_2)=(7,10),\quad h=39+336a,\quad
 a\in\mathbb Z_{\ge0},\\
 (u_1,u_2)=(3,4),\quad(v_1,v_2)=(0,6),\quad
 I_1=J_2=\{1\},\qquad I_2=J_1=\{2\}.
 \end{gathered}
$$
Then
$$
      Z_1=\frac{64\cdot3^h-24}{7\cdot17},\qquad
      Z_2=\frac{3^{h+1}-16}{7\cdot145}.
$$
We have $3^h\equiv11\bmod17$ and $3^{h+1}\equiv16\bmod145$. For the second congruence reduce modulo five and use $3^6\equiv4\bmod29$ and $h+1\equiv12\bmod28$. Both $7Z_i$ are therefore integers. Since $3^h\equiv-1\bmod7$, their residues modulo seven are respectively $1,6$. Both $Z_i$ are positive with reduced denominator seven and their sum is integral. Moreover
$$
             (Z_1+Z_2)/3^h<64/119+3/1015<3/4 .
$$
For $j=2$ the two lists are $(3,4,10,14)$ and $(0,6,10,13)$ with $T_2=17$. Thus $F(h+4)\ge17$. For $j=3$ the last entry in the first list equals $T_3=24$, so this particular construction stops at two passes. The example illustrates cancellation of denominators in the converse. Its fixed lengths do not meet the growing length hypothesis of Theorem 1.

## Sources

* [GO, A sparse divisibility obstruction to long delays before a Collatz meeting](gap-obstruction.md), §§2–4. We use the rational representations, their two refinements and the permutation conclusion there.
* [Quantitative meeting times for two Collatz paths with an odd-step budget](gap-scales.md), §6.2. The inverse construction in Proposition 2 extends the repeated-word construction there.
* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, [*Linear equations in variables which lie in a multiplicative group*](https://arxiv.org/abs/math/0409604), Annals of Mathematics **155** (2002), 807–836, Theorem 1.1.

This is a research manuscript pending independent review. The count of ratios is used as a cardinality bound only. The argument retains the multiplicative order obstruction from the single-slot case.

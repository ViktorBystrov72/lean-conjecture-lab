# Counting exceptional Collatz starts with perfect-power restrictions

This note gives unconditional, effective **upper bounds on counts**. A bound on the number of exceptional starts does not locate them or bound their heights. In particular, the results do not make the sporadic lists in [the note on long zero runs](end-gap-powers.md) computable.

We use the shortcut $T(2n)=n$, $T(2n+1)=3n+2$. Start at an odd $x>1$ with first visit to 1 of input word
$$
 1^{a_1}0^{b_1}\cdots1^{a_k}0^{b_k},\qquad
 a_i,b_i\ge1,\qquad b_k\ge3 .
$$
Use $B=\sum b_i$, $d=\sum a_i$, $t=B+d$, $S_i=\sum_{l\le i}(a_l+b_l)$, $A_i=\sum_{l\le i}a_l$, $S_0=A_0=0$, $y_i=T^{S_{i-1}}x$ and $y_{k+1}=1$. Write
$$
 U_i=(2/3)^{a_i},\quad W_i=2^{b_i},\quad V_i=\prod_{l\le i}U_lW_l,\quad V_0=1,\qquad
 q=\frac{x+1}{2^{a_1}},\qquad G=3^{a_1}q.
$$
For a fixed finite set $S$ of primes containing 2 and 3, $[N]_{\bar S}$ is the part of a positive integer $N$ outside $S$ with multiplicities. We allow the value 1 as a perfect power. In particular $[G]_{\bar S}=[q]_{\bar S}=[x+1]_{\bar S}$.

For the $G$ condition, a **class** fixes $(b_1,\ldots,b_k,a_2,\ldots,a_k)$ and allows $a_1$ to vary. A class is equivalently specified by the value of $G$. Indeed, $G=1+2^{b_1}y_2$ determines $b_1=\nu_2(G-1)$ and $y_2$, and the suffix from $y_2$ is unique. For fixed $G$ one can use only $1\le a_1\le\nu_3 G$. If $3\nmid x+1$, then $a_1=\nu_3 G$ is forced.

## The bounds

Fix $k\ge1$. All constants below, including the exponents in polynomial bounds, are effectively computable from the indicated fixed data.

**Theorem 1.** Fix an integer $m\ge2$. Among starts with $t\le H$, $H\ge2$, the following upper bounds hold.

| Condition | Quantity counted | Bound |
| --- | --- | --- |
| $[q]_{\bar S}$ an $m$th power | classes | $O_{k,S,m}(H^{\lfloor2(k-1)/3\rfloor})$ |
| $[q]_{\bar S}$ an $m$th power | starts | $O_{k,S,m}(H^{\lceil(2k-1)/3\rceil})$ |
| $[x]_{\bar S}$ an $m$th power | starts | $O_{k,S,m}(H^{\lfloor(2k-1)/3\rfloor})$ |
| $27x+16$ a square, outside (1) below | starts | $O_k(H^{\lfloor2(k-1)/3\rfloor})$ |

The excluded family is precisely
$$
 x=((2^r-1)^2-16)/27,\qquad r=5+18j,\quad j\ge0 . \tag{1}
$$
Its clock and exact membership test are elementary, as shown in [the polynomial classification](polynomial-shifts.md).

**Theorem 2.** Fix rational $\epsilon>0$. Even with **no cutoff $H$**, there is a computable upper bound depending on $k,S,\epsilon$ for each of the following counts.

* Classes with $[q]_{\bar S}$ a perfect power of any exponent and $\max(b_1,b_k)\ge\epsilon t$.
* Starts with $[x]_{\bar S}$ a perfect power of any exponent and $b_k\ge\epsilon t$.
* Starts off (1) with $27x+16$ a square and $\max(b_1,b_k)\ge\epsilon t$.

For the first and third counts the extra condition is automatic at $k\le2$ with $\epsilon=1/6$, since $B\le t\le3B$. In the first count one also obtains an effective bound on the sum of $1/t$ over the individual starts. Each class contributes at most $\nu_3 G/B\ll1$ by $G\le1+2^B$.

**Theorem 3.** There exists $\eta=\eta(k,S)>0$ computable such that the number of starts with $t\le H$ and **either** $[q]_{\bar S}$ **or** $[x]_{\bar S}$ a perfect power of any exponent is
$$
 O_{k,S}(H^{k-\eta}).
$$
All three theorems with a cutoff remain valid with $x<2^H$ in its place, since then $t\ll_k H$. The total number of starts in either sampling set is asymptotic to $3H^k/(2^{k+1}k!)$ by [the odd-run census](mantissa-runs.md). Thus Theorem 3 gives a power saving in the relative frequency in each set. No statement about all odd integers or the convergence of their trajectories is needed.

The key uniform estimate in Section 3 holds with a single fixed prefix or suffix, with a constant independent of its height. The distinction between *number* and *height* enters through the quantitative subspace theorem and the quantitative unit equation theorem.

## 1. Rigidity under changes of both signs

The identities
$$
 y_i=U_i(1+W_i y_{i+1})-1,\qquad
 \mathcal X=V_k-\sum_{i=1}^k V_{i-1}(1-U_i)=x,\qquad
 \mathcal G=(\mathcal X+1)/U_1=G \tag{2}
$$
follow by substitution. They give $3\nmid y_{i+1}$. We consider three polynomials $F$ in these parameters:
$$
 \mathcal G,\quad \mathcal X,\quad 27\mathcal X+16 .
$$
In the third case we use only square paths off (1), so that $a_1=2$, $U_1=4/9$, by reduction modulo 8. In the first case $U_1$ drops out. In the second case it remains a variable.

**Lemma 1.** At any of the indicated paths, replace $W_i$ by $W_i Z^{r_i}$ with arbitrary integers $r_i$, not all zero, and leave $U_i$ unchanged. For the first two polynomials the resulting Laurent polynomial cannot be a nonzero scalar times a Laurent monomial times a rational Laurent $m$th power for any $m\ge2$. For the third polynomial this holds for $m=2$. The same assertions hold with the $W_i$ fixed and any nonzero integer vector of shifts of the exponents of the variable $U_i$.

**Proof for the $W_i$.** First consider $\mathcal X$ and $\mathcal G$. Since $U_1$ is fixed in this specialization it suffices to treat $\mathcal X+c$, $c=0,1$. Let $s_i=\sum_{l\le i}r_l$ and let $j$ be the last index with $r_j\ne0$. Grouping the suffix in (2), the specialization is
$$
 c-\sum_{i=1}^j V_{i-1}(1-U_i) Z^{s_{i-1}}+V_j y_{j+1}Z^{s_j}. \tag{3}
$$
Before collecting equal powers the orders at 3 of the negative terms are $-A_i$, strictly decreasing. The final term has order $-A_j$, and $s_{j-1}\ne s_j$. The scalar $c$, if present, joins the term of index 1 and has order 0. Thus after multiplication by $3^{A_j}$ exactly two coefficients are units at 3, and at most one coefficient has order 1. For the latter assertion, each other nonempty group has a unique summand of smallest order, and these minima are distinct.

It is enough to exclude prime exponents. If the normalized polynomial were a scalar times a monomial times a rational Laurent $m$th power, rescale its root so all root coefficients are integral at 3 with at least one unit. The scalar is then a unit, since reduction of a nonzero Laurent polynomial modulo 3 commutes with taking powers and remains nonzero. The reduction of (3) after normalization is a binomial whose two exponents differ by $|r_j|$. Each nonzero root over $\overline{\mathbb F}_3$ has multiplicity $3^{\nu_3(r_j)}$, by factoring out a monomial and the Frobenius power. Thus the only possible prime exponent is 3. But then the reduced cube root must itself be a binomial, as cubing in characteristic 3 cubes each monomial separately. Modulo 9 its cube is the cube of a lift with just those two terms, since replacing a polynomial $R$ by $R+3Q$ does not change $R^3\bmod9$. Both cross terms have order exactly 1 at 3 at two distinct intermediate exponents. This contradicts the coefficient count above.

For $27\mathcal X+16$ consider $\mathcal X+16/27$ in (3). If $A_j>3$, the constant cannot change either minimum, so the binomial reduction alone excludes squares. If $j=1$, the polynomial $27\mathcal X+16$ is $1+12 W_1 y_2 Z^{r_1}$, which has simple nonzero roots. Otherwise $A_j\le3$ forces $j=2$, $a_2=1$, and
$$
 27\mathcal X+16=1-2^{S_1} Z^{r_1}+2^{S_2}y_3 Z^{r_1+r_2}. \tag{4}
$$
Coincident exponents give a binomial with nonzero coefficients. For three distinct exponents the polynomial is positive at 1. If the negative coefficient is at a smallest or largest exponent, there is a simple positive root by Descartes' rule. In the other case all nonzero exponents point in the same direction along the two successive gaps, so $r_1,r_2$ are of the same sign. Reverse $Z$ if necessary. A square times a scalar and a monomial would have no simple nonzero root, excluded by [Lemma 1 and Section 5 of the polynomial classification](polynomial-shifts.md) outside (1).

**Proof for the $U_i$.** Expand (2) in the other order:
$$
 \mathcal X=-1+
 \sum_{i=1}^{k-1} V_{i-1}U_i(1-W_i)+V_{k-1}U_k(1+W_k).
$$
For $\mathcal G$ omit the $-1$ and divide by $U_1$. For $27\mathcal X+16$ the initial constant becomes $-11$ and the other terms are multiplied by 27. In each expression all terms except the last are negative and the value at 1 is positive. A nonzero direction of change of the variable $U_i$ makes at least one exponent differ from that of the last term, since the consecutive differences are exactly the successive changes, including the initial difference from the constant for $\mathcal X$. For $\mathcal G$ the first exponent is zero, and for $27\mathcal X+16$ the fixed $U_1$ also has exponent zero. On collecting equal powers there is just one positive coefficient, at the exponent of the last term. There is a negative extreme coefficient, so there is a sign change on the positive real axis between 1 and one end of that axis. Descartes' rule gives at most two positive roots with multiplicity. The sign-changing root is therefore simple, excluding all the claimed powers. $\square$

In contrast to a mere finiteness proof using a nonnegative direction in an infinite set of parameters, a count bound must also separate two parameter vectors which are not ordered coordinatewise.


## 2. Uniform approximation by monomials

Fix $0<\rho\le1$ rational. In this section let $b_h\ge\rho B$. For the condition on $F=\mathcal X$ or $\mathcal G$ let $[F]_{\bar S}$ be an $m$th power with $m\ge2$ prescribed. For $F=27\mathcal X+16$ impose an actual square off (1), $m=2$. We allow **either** of the following data to be fixed, with no bound on their sizes.

* Fix the suffix $y_{h+1}$.
* Fix the coefficients through $U_h$, that is $b_i$ for $i<h$ and the variable odd lengths through $a_h$. For $\mathcal G$ this omits $a_1$.

In any one of these sets $F$ can be written as $C W^m$ where $W\ge1$ is an integer, $C=\prod_{p\in S}p^{e_p}$ with $0\le e_p<m$ in the first two cases and $C=1$ for the square. Fix $C$ and all the length residues modulo $m$. Denote by $\mathbf z=(\mathbf Z,\mathbf R)$ the parameters
$$
 Z_i=2^{\lfloor b_i/m\rfloor},\qquad
 R_i=(2/3)^{\lfloor a_i/m\rfloor}
$$
with the latter list restricted to the variable odd lengths of Section 1. The polynomial $F$ in these new parameters has degrees $O_k(m)$ in each variable.

### 2.1. One of two local estimates

For the fixed suffix take the place $v=\infty$ and set
$$
 D= V_h y_{h+1}\times
 \begin{cases}
  1/U_1 & (F=\mathcal G),\\
  1 & (F=\mathcal X),\\
  27 & (F=27\mathcal X+16).
 \end{cases}
$$
By [(7) of the note on long zero runs](end-gap-powers.md), $|F/D-1|_\infty\le\exp(-cB)$ for large $B$, with $c=c(k,\rho)>0$ effective and independent of the suffix. The growth bound there uses only the gap size. It also gives $\log x\gg_{k,\rho} B$ for large $B$. In fact $\log x\gg_k B$ without specifying $h$, by taking a largest gap and $\rho=1/k$.

For a fixed prefix set $\alpha_h=-\sum_{i\le h}V_{i-1}(1-U_i)$ and take $v=2$, with
$$
 D=
 \begin{cases}
  (\alpha_h+1)/U_1 & (F=\mathcal G),\\
  \alpha_h & (F=\mathcal X),\\
  27\alpha_h+16 & (F=27\mathcal X+16).
 \end{cases}
$$
Each $D$ is a nonzero unit at 2. Indeed $\alpha_h$ is odd at 2 and $(\alpha_h+1)/U_1$ is 1 plus terms of positive order, independent of $U_1$. Since $x-\alpha_h=V_h y_{h+1}$, we have $\nu_2(F/D-1)\ge b_h$. Thus the same exponential estimate holds at $v=2$.

In either case
$$
 W^m=\theta M(\mathbf z)^m(1+f(\mathbf z)),\qquad
 f=F/D-1,\qquad |f(\mathbf z)|_v\le\exp(-cB). \tag{5}
$$
Here $D/C=\theta M^m$ with a fixed rational $\theta\ne0$ and a fixed Laurent monomial $M$. The function $f$ is a Laurent polynomial with a bounded number of terms depending only on $k$ and with exponents $O_k(m)$. The subscripts in $V_h/U_1$ ensure the omitted variable $a_1$ is never needed for $\mathcal G$. The case $f=0$ would cause no difficulty.

### 2.2. Height and uniformity details

Choose a sufficiently large effective $B_0=B_0(k,S,\rho)$ and first restrict to $B\ge B_0m$. We have
$$
 c_1 B/m\le\log W\le C_1 B/m,\qquad
 \max_i\{h(Z_i),h(R_i)\}\ll B/m,
$$
with $h$ the absolute logarithmic height, since $\log F\gg_k B$ and $\log C=O_S(m)$. The upper bounds use $t\le3B$ and $F\ll2^B$.

Fix one of at most $m$ branches of $\theta^{1/m}$. The binomial expansion in [Section 3.1 of the note on long zero runs](end-gap-powers.md) gives a list of Laurent monomials $M_i$ including 1, with algebraic coefficients $c_i$, such that
$$
 \left|W-\sum_{i=1}^l c_i M_i(\mathbf z)\right|_v\le\exp(-A B),
 \qquad A>C_1+2. \tag{6}
$$
Here $l\le l_0(k,S,\rho)$ and the exponents of every $M_i$ are bounded by $C_2 m$, with $C_2$ independent of $m$. Indeed, the real binomial coefficients have absolute value at most 1, and the cost per degree at 2 is at most $(1+\nu_2 m)\log2$. The latter is at most $cB/2$ by the choice of $B_0$. The leading factor $\theta^{1/m}M$ has local absolute value at most $\exp(O(B))$, so one fixed truncation order works for all $m$. The chosen branch at a point is the quotient of $W$ by the monomial and the convergent binomial series. No prior uniform choice of a branch is assumed.

The coefficients $c_i$ are in a single number field of degree at most $m$. For every nonempty subset of the points with the fixed data and any one of its points of size $B_*$,
$$
 h(c_i)\ll B_*,\qquad h(M_i(\mathbf z))\ll B \quad\text{at each point of size }B. \tag{7}
$$
To see the first estimate, the fixed rational suffix value satisfies $\log y_{h+1}\le B_*\log 2$ and all fixed prefix lengths are $O(B_*)$ at that point. Thus the fixed constants in $D$, in $F$ after removing $m$th powers from the parameters and in $C$ have height $O(B_*+m)$. A fixed number of products and sums, the fixed-order binomial coefficients of height $O(\log(2m))$, and a single $m$th root give the asserted height bound. The second estimate in (7) follows from the bounds on the monomial exponents. All implied constants through the next section depend at most on $k,S,\rho$.

## 3. A bounded list of rational linear expressions for the root

We show that the points just considered are covered by
$$
 O_{k,S,\rho}((1+\log(2m))^{C_3}) \tag{8}
$$
sets on each of which $W$ is a fixed rational linear combination of the monomials $M_i$. Here $C_3$ is computable, and (8) applies after the choices of residues, $C$ and branch in Section 2. This is a **bound on the number** of expressions. Their coefficients are not provided by the argument.

A reason for care is that if a hyperplane relates only the monomials, eliminating a monomial may introduce coefficients of arbitrarily large height. A direct reiteration with a large-solution version of the subspace theorem would leave its new small solutions unaccounted for.

### 3.1. Points of comparable sizes

Let $T\le B<2T$, $T\ge B_0m$. Partition the vectors of integer floors defining $\mathbf z$ into boxes of side length $\delta T/m$ in each coordinate. Since all floors are between 0 and $6T/m$, the number of boxes is bounded in terms of $\delta,k$. Within one box the logarithms of the absolute values of each monomial at $2,3,\infty$ vary by at most $C_4\delta T$ by the exponent bound. Choose $\delta$ sufficiently small, independent of $T,m$.

On the entire set of points in one box take a basis of the monomial columns, of size $r\le l_0$. If $W$ is not in their rational span, some $r+1$ rows form a nonsingular rational square matrix with columns $W$ and the chosen monomials. Let its determinant be $D_0$. All entries are $\{2,3,\infty\}$-integers. At $v$ subtract the full sum in (6) from the first column, without changing the determinant. This is allowed even for omitted monomials because their columns are in the span of the basis on the chosen points. At the other two places use the original columns.

In the determinant bounds, each monomial contributes at most the product of its three absolute values at a reference row times $\exp(3C_4\delta T)$. This product is 1 by the unit property. The first column contributes at most $\exp(-AT+2C_1 T/m)$ since $W$ is integral. Thus
$$
 \prod_{p\in\{2,3,\infty\}} |D_0|_p
 \le (r+1)!\exp((-A+2C_1/m+3rC_4\delta)T)<1
$$
after choosing $\delta$ and increasing $B_0$. This contradicts the product formula since $D_0$ is an integer away from 2 and 3. Therefore $W$ is in the indicated span throughout that box. For an infinite set of rows the same argument applies since rank of a finite number of columns is witnessed by finitely many rows.

### 3.2. Points much larger than a first basis

We use [Evertse and Ferretti, *A further improvement of the Quantitative Subspace Theorem*, Theorem 3.1, pp. 13–14](https://arxiv.org/pdf/1008.2340#page=13). In our application the base field is $\mathbb Q$, with the three places $2,3,\infty$. In dimension $n\ge2$ the three lists of forms have determinant of absolute value 1, degrees of their coefficient fields at most $m$ and inhomogeneous multiplicative heights at most $H_*$. For a fixed array $d_{ip}\le0$ with $\sum d_{ip}=-n-\sigma$, $0<\sigma\le1$, the rational vectors satisfying
$$
 |L_{ip}(\mathbf v)|_p/\|\mathbf v\|_p\le H(\mathbf v)^{d_{ip}}
$$
and $H(\mathbf v)\ge\max(H_*,n^{2n/\sigma})$ lie in at most $O_{n,\sigma}((1+\log(2m))^2)$ proper rational subspaces, with effective constants by formula (3.10) there. Here $\|\cdot\|_p$ is the maximum norm, $H(\mathbf v)=\prod_p\|\mathbf v\|_p$ over all places, and the number of distinct forms is at most $3n$. The exponent cutoff used here is at least as large as (3.9) in the cited paper. The Galois maximum there is immaterial for rational vectors.

Consider any nonempty subset of our points, and let $r$ be the rank over $\mathbb Q$ of all monomial columns on it. Let $T_0$ be the first integer such that the points with $B\le T_0$ already witness this rank. Choose $r$ independent rows there and $r$ independent monomial columns including the constant 1. Every monomial is a rational linear combination of the basis on the full subset. By Cramer's rule and (7) the coefficients of these combinations have logarithmic height $O(T_0)$, as $r\le l_0$. Substituting in (6) still gives coefficients of logarithmic height $O(T_0)$ in the same number field.

Take the vector $\mathbf v$ of $W$ and the $r$ basis monomials, $n=r+1$. At the place $v$ take the new approximation form with first coefficient 1 together with the last $r$ coordinate forms. At the other places take all coordinate forms. These lists have determinant 1 and $H_*\le\exp(C_5 T_0)$. By inclusion of the constant 1 and (7) we have
$$
 c_1 B/m\le\log H(\mathbf v)\le C_6 B,\qquad
 \prod_{p\in\{2,3,\infty\}}\prod_i |L_{ip}(\mathbf v)|_p\le \exp(-B).
$$
The latter inequality follows from (6), the product formula for the monomials and integrality of $W$. The maximum norms are at least 1 everywhere and equal 1 outside these three places. All normalized form values are at most 1, including the approximation form by (6). Their product is at most $H(\mathbf v)^{-n-2\sigma}$ with a fixed sufficiently small $\sigma>0$.

For precision, take the logarithms of the normalized values to base $H(\mathbf v)$, replacing each below $-n-2$ by $-n-2$, also for zero values. Their sum is still at most $-n-2\sigma$ for $\sigma\le1$. Round each up on a mesh of width at most $\sigma/(3n)$ ending at 0, then increase entries as needed, without exceeding 0, to make the sum $-n-\sigma$. This gives a finite list of admissible arrays of size bounded in terms of $n,\sigma$ alone. For $B\ge C_7 m T_0$ with sufficiently large effective $C_7$, the height cutoff holds. The theorem therefore gives $O((1+\log(2m))^2)$ proper rational subspaces on this part of the subset. Enlarge them to hyperplanes.

### 3.3. Rank induction

The points with $B<T_0$ have strictly smaller monomial rank. The points with $T_0\le B<C_7mT_0$ are covered by $O(1+\log(2m))$ intervals of Section 3.1. For the remaining points, a hyperplane with nonzero $W$ coefficient gives the desired rational expression for $W$ directly. A hyperplane without it lowers the monomial rank on the subset it covers, since it gives a nontrivial relation among the previously selected basis monomials.

Apply the same construction to each smaller-rank subset, always starting with the **original** approximation (6) on that subset. In particular (7) is valid with its new first basis size. Rank zero is empty by the constant coordinate. The depth is at most $l_0$, so this gives (8). Neither $T_0$ nor any coefficient height produced by a hyperplane needs to be computed. The constants in the count are independent of these unknown values.


## 4. Counting points for each expression

Take one expression $W=R(\mathbf z)$ from (8). At the points it covers,
$$
 P(\mathbf z)=F(\mathbf z)-C R(\mathbf z)^m=0 . \tag{9}
$$
The Laurent polynomial is rational and all its exponents are bounded in absolute value by $C_8m^2$. We give two bounds with different dependence on $m$.

### 4.1. All lengths allowed, $m$ fixed

Use [Evertse, Schlickewei and Schmidt, *Linear equations in variables which lie in a multiplicative group*, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2). In each expression collect equal powers, and partition the nonzero terms into minimal vanishing subsums at a solution. For each part divide by one term to obtain a nondegenerate unit equation in ratios of the monomials, with the rational coefficients outside the variables. A part of size two gives a single fixed ratio. With $N$ supported terms one may use the group $\langle2,3\rangle^N$ or the corresponding smaller direct power, of rank at most $2N$. The number of possible partitions and ratio tuples is bounded effectively in terms of $N$ alone by the cited theorem. For a Laurent identity one would have a single empty list of requirements.

There is at most **one** parameter vector per such choice. Indeed take two points and consider a ratio of monomials in the same part. Since its value agrees at the two points, taking $\nu_2+\nu_3$ shows that the difference vector of the floors of $b_i/m$ annihilates the $\mathbf Z$-exponent difference of this ratio. Taking $\nu_3$ does the same separately for the floors of $a_i/m$ and the $\mathbf R$-exponent difference. Thus if the $\mathbf Z$ vectors differ, multiplying their respective coordinates at the first point by an indeterminate raised to the differences of the floors preserves every ratio in each part, keeping $\mathbf R$ fixed. Equation (9) becomes a Laurent identity along that direction. In (2) the direction multiplies each $W_i$ by the indeterminate to $m$ times the chosen difference. This contradicts Lemma 1. If the $\mathbf R$ vectors differ, use only that second group in exactly the same reasoning. The fixed residues then establish equality of the parameter vectors. This is where mixed signs in Lemma 1 matter.

Consequently there are $O_{k,S,\rho,m}(1)$ parameter vectors for every fixed prefix or suffix as in Section 2. The constant is uniform in those data. In this count we include the $O_{k,m,S,\rho}(1)$ possibilities with $B<B_0m$ and the finitely many choices of residues, $C$ and branch.

### 4.2. Prescribed odd lengths, $m$ allowed to grow

Now prescribe **all** the $a_i$, including $a_1$. Substitute the corresponding rational constants in (9), retaining only $\mathbf Z$. For a nonempty set of solutions the resulting polynomial cannot vanish identically by Lemma 1. There are at most
$$
 N\le (2C_8m^2+1)^k
$$
monomials. The following elementary elimination costs only a polynomial in $m$.

Write $f_i=\lfloor b_i/m\rfloor$. In a vanishing sum $\sum_{u} c_u2^{u\cdot f}=0$ with the like exponents combined, at least two terms attain the smallest order at 2. Each possible pair gives an affine equation
$$
 (u-u')\cdot f=\nu_2 c_{u'}-\nu_2 c_u.
$$
It has rank one. On each resulting integer affine lattice reparametrize by a basis of its differences and combine like terms again. The number of terms never increases. If the restriction is identically zero on a lattice of positive rank containing one of the desired points, any nonzero lattice direction through that point contradicts Lemma 1 by (9). To justify this, the parametrization substitutes monomials times rational constants into $P$, so the identically vanishing restriction is an identity along the entire Laurent direction, not merely along the positive integer lengths. Empty branches and a single nonzero term give no points. Within at most $k$ cuts this bounds the number of parameter vectors by $N^{2k}\ll m^{4k^2}$.

For fixed odd lengths there are at most $m^k$ residue choices remaining, at most $m^{|S|}$ choices for $C$ and at most $m$ branches of the root. The bound in (8) costs $O_{k,S,\rho}(m)$, by absorbing a fixed power of $\log(2m)$ into $m$. The $B<B_0m$ part has $O_{k,S,\rho}(m^k)$ vectors. Thus for prescribed odd lengths the total per fixed prefix or suffix, uniformly in the specified lengths and $m$, is at most
$$
 O_{k,S,\rho}(m^D),\qquad D=4k^2+k+|S|+2. \tag{10}
$$

## 5. Consequences at fixed exponent and at the ends

For Theorem 1 choose a largest $b_h$, so $\rho=1/k$. The number of suffixes $y_{h+1}$ with $t\le H$ is $O_k(H^{k-h})$, by [the time census, Sections 1–3](mantissa-runs.md) applied to $k-h$ runs, and is 1 when $h=k$. For the other alternative, the number of prefixes that have to be fixed in Section 2 is at most $H^{2h-2}$ for $\mathcal G$ and for $27\mathcal X+16$, and at most $H^{2h-1}$ for $\mathcal X$. Taking the smaller bound and using Section 4.1 gives the exponents
$$
 \begin{aligned}
 \max_{1\le h\le k}\min(2h-2,k-h)&=\lfloor 2(k-1)/3\rfloor,\\
 \max_{1\le h\le k}\min(2h-1,k-h)&=\lfloor (2k-1)/3\rfloor.
 \end{aligned}
$$
For instance, in the first line a minimum at least $j$ requires and suffices that $(j+2)/2\le h\le k-j$ admit an integer, which is equivalent to $3j\le2k-2$. The second line is the same with $j+1$ on the left. For $\mathcal G$ multiplying the class count by at most $H$ possible $a_1$ gives the stated start count because $1+\lfloor2(k-1)/3\rfloor=\lceil(2k-1)/3\rceil$. This proves Theorem 1.

For Theorem 2 at a final gap the suffix is $y_{k+1}=1$. At a first gap for $\mathcal G$ or the square there are no prefix lengths to prescribe. The weighted logarithmic estimates in [Lemma 1 and Section 2 of the note on long zero runs](end-gap-powers.md) give a computable bound on the prime exponent, with the choice 2 when the outside part is 1. For $\mathcal X$ at the final gap the exact equality $\mathcal X=V_k$ is impossible by (2). The square already has prescribed exponent. Use Section 4.1 with the resulting finite list to prove Theorem 2. The hypothesis $b_h\ge\epsilon t$ implies $b_h\ge\epsilon B$ and is empty for $\epsilon>1$.

## 6. A power saving for exponents of arbitrary size

Write $A_H=1+\lfloor\log_3 H\rfloor$. The number of starts under the cutoff $t\le H$ with some $a_i>A_H$ is $O_k(H^{k-1/2})$. This follows directly by summing [(10) in Section 3.2 of the time census](mantissa-runs.md) over the partitions containing at least one pair. All its constants are effective. For the remaining starts at most $A_H^k$ odd vectors are possible.

For these shorter odd runs, prescribing the odd lengths first leaves at most $H^{h-1}$ choices for a fixed prefix or $H^{k-h}$ for a fixed suffix. Thus at any given $m$ equation (10) with $\rho=1/k$ bounds the number of starts for either of the two power conditions by
$$
 O_{k,S}\left(m^D H^p(\log(2H))^k\right),\qquad
 p=\lfloor(k-1)/2\rfloor. \tag{11}
$$
In this estimate $a_1$ has been prescribed, even for $\mathcal G$.

We also need a uniform upper bound on the last gap for a large prime exponent. If $[F]_{\bar S}=w^m$ with $w\ge2$ and $F=\mathcal X$ or $\mathcal G$, then
$$
 b_k\ll_{k,S} B\,\frac{\log(2m)}{m}. \tag{12}
$$
Indeed the growth argument of Section 2 with the actual last gap gives $\min_i y_i\ge 2^{b_k/\gamma^k}-1$, $\gamma=\log_2 3$. In the product for $V_k/x$ the sum of the errors $1/(3v)$ over odd inputs $v$ of one run is at most $1/y_i$, since consecutive odd inputs grow by a factor at least $3/2$. Therefore for $b_k$ sufficiently large in terms of $k$,
$$
 0<|F/D-1|_\infty\ll_k \exp(-c_k b_k),
 \qquad D=V_k\ \text{or}\ V_k/U_1,
$$
respectively. Nonvanishing follows from (2) for $x$ and the order at 3 of $3^d(x+1)/2^t$ for $G$. Use [(28) of the weighted logarithmic estimates](smooth-shift-runs.md) with the base $w$ last, height $H_w=\max(1,\log w)\ll B/m$ and all the other bases in $S$. All weighted exponents are $O(B)$. As $H_w(1+\log^+(B/H_w))$ increases with $H_w$, this gives (12). Bounded $b_k$ obeys it too, since $m\ll B$.

Choose $u=1/(4(D+1))$ with $D$ from (10) and $M=\max(2,H^u)$. Sum (11) over $2\le m\le M$, including $m=2$ for the outside part 1. This costs
$$
 O_{k,S}(H^{p+1/4}(\log(2H))^k).
$$
For prime exponents $m>M$, (12) implies $b_k\ll_{k,S} H^{1-u}\log(2H)$. Counting the $k$ zero lengths and the possible short odd lengths directly now costs $O_{k,S}(H^{k-u}(\log(2H))^{k+1})$. Every nontrivial perfect power has a prime exponent, so the two bounds and the cost for long odd lengths prove Theorem 3 with, for example,
$$
 \eta=\frac1{8(4k^2+k+|S|+3)} .
$$

Finally $t\ll_k\log(x+1)$ follows by iterating $y_{i+1}+1\le(y_i+1)^\gamma$, $a_i\le\log_2(y_i+1)$ and using $2^t\le4^d x$. This proves the stated transfer to the size cutoff. The constants can be very large. No effective estimate of the largest possible sporadic perfect power is asserted.

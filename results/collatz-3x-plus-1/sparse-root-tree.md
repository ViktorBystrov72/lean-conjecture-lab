# A valuation tree for exponential interpolation and multiple roots of sparse polynomials

Let $L(x)$ be the least number of applications of the binary logarithm needed to reach a number at most one, starting from $x\ge1$. In particular $L(1)=0$. Set
$$
           D(x)=4+3L(x),\qquad s(x)=\lceil\log_3 D(x)\rceil .
$$
We consider
$$
       P(Z)=\sum_{i=0}^l c_i Z^{e_i},\qquad c_i\in\mathbb C^\times,\quad
       0=e_0<e_1<\cdots<e_l=n,\qquad \gcd(e_1,\ldots,e_l)=1.
$$
Let $N$ be the number of distinct complex roots of $P$. If the positive exponents have a common factor, divide them by their gcd first. Substitution of $Z^g$ multiplies $n$ and $N$ by $g$ and preserves the presence of a simple root.

**Theorem 1.** Over $\mathbb C$ the following bounds hold.

1. Without a hypothesis on simple roots,
   $$
               \frac{n}{Nl}\le\frac12+\frac12
                                  N^{-1/(3s(n)+1)}.               \tag{1}
   $$
2. If $P$ has a simple root and $l\le k$, then
   $$
        \boxed{\displaystyle
               \frac{n}{Nk}\le\frac12+\frac12
                              (64/k)^{1/(6s(k^2)+5)}.}              \tag{2}
   $$
   In particular, when $k\ge64$ and $L(k^2)\le7$ the exponent in (2) can be taken to be $1/23$.

These estimates are unconditional. The proof of (1) uses only the interpolation and product identity of [SM, §2](sparse-root-mean.md), recalled below, a local argument and elementary sumset estimates. For (2) we additionally use the coefficient window estimate of SM, §1. The ratio in (2) can tend to $1/2$ when $l=k$, as seen by taking $(1+Z)(1-2Z^h)^m$ with $h,m$ tending to infinity. We make no optimality claim for the error or for the more restricted polynomials of runs.

The key point is that the algebraic number in the local argument need have no prescribed degree. Its nonzero valuation may have an arbitrarily large denominator. Within each piece of the valuation tree this denominator only shifts the initial depth. Successive depth differences still grow at least as fast as a tower of powers of two.

## 1. Interpolating the values of an exponential

**Lemma 2.** Let $U,V\in\mathbb C[X]$ be coprime with $U(0)=V(0)=1$, and suppose
$$
    V(e_i)\ne0,\qquad F(e_i)=\lambda^{e_i},\qquad F=U/V,\qquad
                         \lambda\in\mathbb C^\times
$$
at the nodes of Theorem 1. If $F$ is nonconstant and $b=\deg U+\deg V$, then
$$
                              l\le D(n)b .                         \tag{3}
$$

It suffices to treat $l>2b$, so $n\ge l\ge3$. We give the reduction to the local case in this section. The local estimate is in Section 2.

### 1.1. Algebraicity and the archimedean test

Put $a=\deg U$ and $c=\deg V$. In the linear system for the coefficients of $U,V$ use any $b+2$ nodes. Its rows consist of
$$
              (1,e,\ldots,e^a,-\lambda^e,-\lambda^e e,\ldots,
                                      -\lambda^e e^c).
$$
The determinant vanishes. As a polynomial in $\lambda$ it is nonzero. The term of highest degree comes from using the $c+1$ largest nodes in the final columns. Its coefficient is, up to sign, a product of two nonzero Vandermonde determinants. Thus $\lambda$ is algebraic.

The full system has a one-dimensional kernel. In fact any other solution $(U',V')$ satisfies $U'V-UV'=0$ at all $l+1$ nodes, hence identically by the degree bound $b$. Coprimality and the given degree limits force a scalar multiple. The normalization therefore gives $U,V\in\mathbb Q(\lambda)[X]$.

Apply any embedding of $\mathbb Q(\lambda)$ into $\mathbb C$, keeping the notation for the images. If $|\lambda|\ne1$, let $\alpha=2\ln|\lambda|$. The real function
$$
        U(X)\overline U(X)-\exp(\alpha X)V(X)\overline V(X)
$$
where the bar conjugates coefficients has $l+1$ distinct real zeros. After $2a+1$ differentiations it is an exponential times a nonzero polynomial of degree $2c$ and has at least $l-2a$ distinct zeros by Rolle's theorem. This contradicts $l>2b$. Hence every conjugate of $\lambda$ has modulus one.

If $\lambda$ is a unit at every finite place, it is an algebraic integer. Positive powers of $\lambda$ then have monic integral minimal polynomials of bounded degree and bounded coefficients, by the bound on their conjugates. Only finitely many such powers are possible, so $\lambda$ is a root of unity. We next treat this case. In every other case choose a finite place with nonzero valuation of $\lambda$.

### 1.2. Roots of unity

Let $q$ be the order of $\lambda$. If $q\mid6$, the nonzero polynomial $U^q-V^q$ vanishes on all nodes, whence $l+1\le6b\le D(n)b$.

Otherwise choose units $u,v$ modulo $q$ with
$$
                 u+v\equiv2\pmod q,\qquad u\not\equiv1\pmod q.
$$
If $p^2\mid q$ for a prime $p$, take $1+q/p$ and $1-q/p$. If $q$ is squarefree it has a prime factor $p\ge5$, and one takes $3,-1$ modulo $p$ and $1,1$ at the other prime factors.

Write $\sigma_u,\sigma_v$ for the automorphisms taking $\lambda$ to $\lambda^u,\lambda^v$. On all nodes we have $(\sigma_u F)(\sigma_v F)=F^2$. Clearing denominators gives a polynomial identity since the degree bound $2b$ is less than $l+1$. Take the vector of orders of zeros and poles of each rational function on a common finite list of complex points, using negative entries for poles. The two vectors on the left are permutations of the vector for $F$, by lifting the automorphisms to a common normal extension. Their average is the vector for $F$. Equality in the Euclidean norm bound forces both to equal this average, by the parallelogram identity. Since all the functions have value one at zero, $\sigma_u F=F$. Thus $\lambda^{(u-1)e_i}=1$ for every $i$, contradicting the gcd hypothesis and the choice of $u$.

## 2. A nonzero finite valuation

Let $\nu$ be a valuation extending the $p$-adic valuation, normalized by $\nu(p)=1$, on a number field containing $\lambda$ and all the zeros of $U,V$. Suppose $\eta=\nu(\lambda)\ne0$. This is a nonzero rational number. In expressions such as $\nu_p(\eta)$ below, $\nu_p$ denotes the usual integer-valued valuation of a rational number. Write $E=\{e_0,\ldots,e_l\}$.

Factor $U,V$ over the number field. A zero $\xi$ with $\nu(\xi)<0$ contributes a constant to $\nu(F(e))$ for $e\in E$. Using all other zeros with repetitions gives
$$
            \eta e=c_0+\sum_\xi \epsilon_\xi\nu(e-\xi),
                    \qquad \epsilon_\xi\in\{1,-1\}.               \tag{4}
$$
There are at most $b$ terms. If there are none, (4) is impossible at distinct nodes.

For each such $\xi$ choose a node $y_\xi$ maximizing $h_\xi=\nu(y_\xi-\xi)$, and put $S=\{y_\xi\}_\xi$. These heights are finite because no node is a zero or pole. Discard the at most $b$ nodes of $S$. For every remaining node,
$$
              \nu(e-\xi)=\min\{\nu_p(e-y_\xi),h_\xi\}.              \tag{5}
$$
When the two arguments coincide the ultrametric inequality gives a lower bound by their common value, and the maximizing property gives the upper bound. For unequal arguments the formula is immediate.

### 2.1. A linear formula on at most $3b$ pieces

To each remaining node assign
$$
        t(e)=\max_{y\in S}\nu_p(e-y),\qquad
        C(e)=\{y\in S:\nu_p(e-y)=t(e)\}.
$$
Here $0\le t(e)\le\log_2 n$ since $e,y$ are distinct integers in $[0,n]$. For any $y\in C(e)$ the cluster $C(e)$ consists exactly of the centers in $S$ congruent to $y$ modulo $p^{t(e)}$. These nonempty sets form a laminar family, meaning that two of them are disjoint or nested. There are at most $2|S|-1$ distinct clusters. Indeed one may adjoin $S$ and all singletons, after which every nonleaf in the inclusion tree has at least two children.

Fix a cluster $C$ and a point $y\in C$. For $y_\xi\notin C$ we have $\nu_p(e-y_\xi)=\nu_p(y-y_\xi)$ on this cluster. For $y_\xi\in C$ we have $\nu_p(e-y_\xi)=t(e)$. Hence the only cuts needed in the ordered depths of this cluster are at the thresholds $h_\xi$ for centers $y_\xi\in C$, separating $t\le h_\xi$ from $t>h_\xi$.

Each $\xi$ contributes at most one actual cut across all clusters. Indeed for a fixed center $y_\xi$ the sets of centers congruent to it modulo $p^t$ decrease by inclusion as $t$ increases. Distinct clusters containing that center therefore occupy disjoint intervals of integer depths, even after taking the interval from the first to the last occupied depth of each cluster. Only one of these intervals can straddle $h_\xi$.

Consequently there are at most $2|S|-1+b\le3b-1$ nonempty pieces. On each, (4) and (5) take the form
$$
                       \eta e=c+m t(e),\qquad m\in\mathbb Z       \tag{6}
$$
for a fixed rational $c$. In particular different nodes on one piece have different depths. A piece with $m=0$ has at most one node.

### 2.2. Successive depths

On a piece with at least two nodes list the depths as $t_1<\cdots<t_r$ and the nodes as $x_1,\ldots,x_r$ in this order. Comparing with a common center of the cluster gives
$$
                         \nu_p(x_{i+1}-x_i)=t_i .
$$
Subtract (6) at these two nodes and take the valuation of the resulting rational equality. This yields
$$
            \nu_p(t_{i+1}-t_i)=t_i+\nu_p(\eta)-\nu_p(m)
                              \ge t_i-t_1.                        \tag{7}
$$
The inequality uses that the first difference $t_2-t_1$ is a positive integer. Thus $t_{i+1}-t_i\ge2^{t_i-t_1}$. In particular $t_r-t_1$ is at least the $(r-2)$-fold iteration of $u\mapsto2^u$ starting at one. Since $t_r\le\log_2 n$ we get $r\le1+L(n)$.

Adding all pieces and the discarded nodes gives
$$
             l+1\le b+(3b-1)(1+L(n))\le D(n)b .
$$
This completes the proof of Lemma 2. $\square$


## 3. Sums of vectors of factors

For the products we recall the argument of SM, §2. Let $m_z$ be the multiplicity of a root $z$, set $D_i=\prod_{j\ne i}(e_i-e_j)$, and define a polynomial $A_z$ of degree at most $l$ by
$$
                 A_z(e_i)=D_i c_i z^{e_i}/(D_0c_0).
$$
The partial fractions
$$
      \frac{D_0c_0A_z(X)}{\prod_i(X-e_i)}
                       =\sum_i \frac{c_i z^{e_i}}{X-e_i}
$$
give $\deg A_z=l-m_z$. Indeed in the expansion at infinity the coefficient of $X^{-1-j}$ on the right is the result of applying $(Z\,d/dZ)^j$ to $P$ at $z$ and is first nonzero at $j=m_z$. In particular $n\le Nl$. The interpolants have value one at zero, are pairwise distinct by the gcd assumption and never vanish at the nodes.

Use a common list of linear factors normalized to have constant one, and let $\mathbf a_z$ be the vector recording their multiplicities in $A_z$. For $0<x\le l/2$ put
$$
             \mathcal A_x=\{\mathbf a_z:m_z\ge l/2+x\}.
$$
Every pair of distinct elements in one level set has $\ell^1$ distance strictly less than $l$, by the degree bounds. The distance is at least $l/D(n)$ by Lemma 2. Indeed the sum of the degrees of the reduced numerator and denominator of $A_z/A_w$ is exactly this distance, and their ratio has value $(z/w)^{e_i}$ at each node.

For two roots at the same level the interpolant at $zw$ of the polynomial
$$
                           J(Z)=\sum_i D_i c_i^2 Z^{e_i}
$$
equals $A_z A_w$. This follows by evaluating at the nodes and using $\deg(A_z A_w)<l$. Hence $zw$ is a root of $J$ of multiplicity $m_z+m_w-l\ge2x$. Different sums of vectors give distinct polynomial products and therefore distinct roots of $J$. If a sum is present at more than one level it contributes at least twice the largest such level to the degree. Integration gives
$$
                n\ge2\int_0^{l/2}|\mathcal A_x+\mathcal A_x|\,dx,
      \qquad U=\int_0^{l/2}|\mathcal A_x|\,dx
             =\sum_z(m_z-l/2)_+\ge n-Nl/2.                       \tag{8}
$$

### 3.1. An estimate for sets with bounded diameter and positive separation

**Lemma 3.** Suppose a finite set $\mathcal A$ in a real normed space has diameter strictly less than $l$ and distinct points have distance at least $l/D$. Let $h_1,\ldots,h_s$ be positive integers with product at least $D$ and sum $M>0$. Then
$$
                        |\mathcal A+\mathcal A|
                             \ge |\mathcal A|^{1+1/M}.             \tag{9}
$$

We prove this for nonempty sets. Write $hY$ for a sum of $h$ copies of $Y$ and $h\cdot Y$ for the set of scalar multiples. Choose a nonempty $X\subseteq\mathcal A$ minimizing
$$
                 u=\frac{|X+\mathcal A|}{|X|}
                        \le \frac{|\mathcal A+\mathcal A|}{|\mathcal A|}.
$$
By the minimal growth argument of Petridis,
$$
                |C+X+\mathcal A|\le u|C+X|
$$
for every nonempty finite $C$. Indeed add the translates $c+X$ in any order, and for each translate write $Y\subseteq X$ for the points whose translates were already covered. Then $c+Y+\mathcal A$ was already covered in the enlarged union. The contribution to the enlarged union is at most $|X+\mathcal A|-|Y+\mathcal A|\le u(|X|-|Y|)$. Sum these bounds. In particular,
$$
             |X+h\cdot\mathcal A|\le|X+h\mathcal A|\le u^h|X|.
$$

The triangle inequality of Ruzsa says $|U-W||V|\le|U-V||V-W|$ for finite nonempty sets in an abelian group. For each $t\in U-W$ fix a representation $a_t-b_t=t$ and use the injection $(t,v)\mapsto(a_t-v,v-b_t)$. Set $q_0=1$ and $q_i=-h_i q_{i-1}$. Apply the triangle inequality along the sequence
$$
       X,\quad q_1\cdot X,\quad\ldots,\quad q_{s-1}\cdot X,\quad
                                                  q_s\cdot\mathcal A .
$$
Each adjacent difference set has size at most $|X+h_i\cdot\mathcal A|\le u^{h_i}|X|$. This includes the last step, where the full set is dilated. Therefore
$$
                     |X-q_s\cdot\mathcal A|\le u^M|X| .
$$
The left side equals $|X||\mathcal A|$. Indeed, if $x-x'=q_s(y-y')$ with $x,x'\in X$, $y,y'\in\mathcal A$ and $y\ne y'$, then the right side has norm at least $l$ and the left side has norm strictly less than $l$. Consequently $|\mathcal A|\le u^M$, proving (9). $\square$

### 3.2. From sums to mean multiplicity

Apply Lemma 3 with $s=s(n)$ and every $h_i=3$, so $M=3s(n)$. The levels in (8) have the required separation. By convexity of $r^{1+1/M}$ on $r\ge0$,
$$
             n\ge2\int_0^{l/2}|\mathcal A_x|^{1+1/M}\,dx
                        \ge l\left(\frac{2U}{l}\right)^{1+1/M}.
$$
Thus
$$
          \frac{2n}{l}-N\le \frac{2U}{l}
                  \le(n/l)^{M/(M+1)}\le N^{M/(M+1)}.
$$
This proves (1).

## 4. A bound in terms of the number of terms

Suppose $P$ has a simple root and $l\le k$. It suffices to treat $k>64$. Put $s_0=s(k^2)$ and $\Delta=n/(Nk)-1/2$, assumed positive. By (1) and the window estimate $2n\le Nl+4Nn^{2/3}$ from SM, (1), we have
$$
             \Delta\le\frac12 N^{-1/(3s(n)+1)},\qquad
             \Delta\le2N^{2/3}k^{-1/3},                           \tag{10}
$$
where the second inequality uses $n\le Nk$.

If $N\le k$, we have $n\le k^2$, so we may replace $s(n)$ by $s_0$ in (10). Raise the first inequality to the power $2(3s_0+1)$ and the second to the power three and multiply. This gives
$$
                \Delta^{6s_0+5}\le2^{1-6s_0}/k ,
$$
as desired.

If $N>k$, write $A=\log_2 k$, $B=\log_2 N$ and choose $h\ge0$ with $2^h A\le B<2^{h+1}A$. Then $n\le Nk\le(k^2)^{2^{h+1}}$. Since $L(y^2)\le L(y)+1$ for $y\ge2$, we have $s(n)\le s_0+h+1$. For the assertion about $L$, note that the successive thresholds $2,4,16,\ldots$ have each next threshold at least the square of the preceding one. Each increment of $L$ increases $s$ by at most one. Now
$$
     \frac{B}{3s(n)+1}\ge\frac{2^h A}{3s_0+3h+4}
                              \ge\frac{A}{6s_0+5},
$$
where the last bound follows from $2^h\ge1+h$. The first inequality of (10) proves (2) in this case as well. This completes the proof of Theorem 1. $\square$

## 5. Application and scope

For the first visit of an odd $x>1$ to one with word $1^{a_1}0^{b_1}\cdots1^{a_k}0^{b_k}$ under $T(2u)=u$, $T(2u+1)=3u+2$, put $q=(x+1)/2^{a_1}$. In the run sum [SP, (2)](run-prime-support.md) replace $2^{b_i}$ by $2^{b_i}Z^{r_i}$ with integral $r_i\ge0$ of positive sum. The resulting polynomial has nonzero constant, at most $k+1$ terms, degree $\sum_i r_i$ and a simple root by SP, Lemma 2. The estimate (2) therefore applies to the degree divided by the number of distinct roots, including when some exponents coincide in this specialization.

In [RP, §4](run-root-products.md), this allows the additional choice
$$
                  c_k=\frac{k}{2}\left(1+
                        (64/k)^{1/(6s(k^2)+5)}\right)
$$
in the radical estimate
$$
           H_{\rm run}\le(c_k+\epsilon)\ln\operatorname{rad}(6q)
                                   +O_{k,\epsilon}(1),
$$
where $H_{\rm run}$ is the logarithmic projective height of the signed terms in the first line of SP, (2). One may take the minimum with the applicable coefficients in RP and SM. As in RP, use an upper rational approximation within $\epsilon/2$ in the linear programs of the descent. This arithmetic statement remains **conditional on the unverified input V** in RP. The constants are effective under V for each fixed $k$ and rational $\epsilon>0$. No uniform bound in $k$ on the exceptional sets or the height thresholds is asserted.

## References and status

* [SM, Mean root multiplicity of a sparse polynomial with a simple root](sparse-root-mean.md), in particular §1 for the coefficient window estimate and §2 for the product argument.
* [SP, Simple prime divisors of Collatz starts with a bounded number of runs](run-prime-support.md), and [RP, Products of multiple roots and prime divisors of starts with few odd runs](run-root-products.md), for the motivating polynomials and conditional arithmetic descent.
* Giorgis Petridis, [*New proofs of Plünnecke-type estimates for product sets in groups*](https://arxiv.org/abs/1101.3507), Proposition 2.1 and Theorem 3.1. For a general upper bound for sums of dilates with logarithmic dependence on the dilating integers see Boris Bukh, [*Sums of dilates*](https://arxiv.org/abs/0711.1610), Theorem 3. Lemma 3 includes the special estimate used here.

This is a research manuscript pending independent review. The proofs use no numerical verification.

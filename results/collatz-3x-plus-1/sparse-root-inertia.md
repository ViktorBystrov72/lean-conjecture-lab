# Inertia and interpolation at the exponents of a sparse polynomial

We strengthen the asymptotic estimate of [Mean root multiplicity of a sparse polynomial with a simple root](sparse-root-mean.md), abbreviated SM. The new input is a lower bound on the distance between multiplicity vectors at any level of small affine dimension. It uses one prime of size linear in that dimension. We include the local argument and the zero estimate in full, apart from standard facts about prime decomposition and completions. All the polynomial statements in this note are unconditional.

Use binary logarithms. Let
$$
 P(Z)=\sum_{i=0}^l c_i Z^{e_i},\quad c_i\in\mathbb Q^\times,\quad
  0=e_0<\cdots<e_l=n,\quad \gcd(e_1,\ldots,e_l)=1 .
$$
Let $N$ count the distinct complex roots, and $m_z$ their multiplicities. Define for $B\ge32$
$$
    H(B)=\log B-\log\log B+9,\qquad
    E(B)=\frac{H(B)}{4(B-2\log B)}+\frac2{B^2}.
$$

**Theorem 1.** If $B=\log N\ge32$, then
$$
                         \frac n{Nl}\le\frac12+E(B).              \tag{1}
$$
If $P$ has at least one simple root and $l\le k$, set $A=\log k$. For $A\ge128$ we have
$$
            \frac n{Nk}\le\frac12+E(A/2-2\log A)
                 =\frac12+
                   \frac{\log A-\log\log A+8+o(1)}{2A}
                           \qquad(A\to\infty).                   \tag{2}
$$
The first argument uses only dimension and packing. Section 5 gives a stronger asymptotic estimate through sums of dilates. In the same two settings the respective errors $E(B)$ and $E(A/2-2\log A)$ can also be replaced by
$$
           16\cdot 2^{-\sqrt{B\log_2(3)/3}},\qquad
           32\cdot 2^{-\sqrt{A\log_2(3)/6}} .                    \tag{2a}
$$
One may take the minimum of the applicable bounds here and in SM. The extra simple root assumption is needed in our proof of (2) and its improvement only when $N$ is small. The leading constant $1/2$ in (2) is optimal for the general class with $k=l$ by the example in SM.

## 1. The lattice and its character

As in SM, §2, use
$$
   D_i=\prod_{j\ne i}(e_i-e_j),\qquad
   A_z(e_i)=D_i c_i z^{e_i}/(D_0c_0),\qquad \deg A_z=l-m_z .
$$
Let $\mathbf a_z$ be the multiplicities of the linear factors of $A_z$ on a common list, with each factor $L_i(X)$ normalized to have constant one. We recall that $\deg A_z<l$ for a root $z$ and $n\le Nl$. Fix a level set and its lattice
$$
  \mathcal A_x=\{\mathbf a_z:m_z\ge l/2+x\},\qquad
  \Lambda=\langle u-v:u,v\in\mathcal A_x\rangle_{\mathbb Z},
                            \qquad x>0 .
$$
Let $j$ denote the rank of $\Lambda$, equal to the affine dimension of the level set when nonempty. We need only consider $j\ge1$. Since the coefficients of $P$ are rational, a common finite Galois extension containing all factors has a Galois action on $\Lambda$ by permutations of the factor coordinates. In particular the $\ell^1$ norm is invariant.

For $v\in\Lambda$ set $F_v(X)=\prod_i L_i(X)^{v_i}$. This rational function is a product of quotients of interpolants. Thus
$$
                          F_v(e_i)=\chi(v)^{e_i}
$$
for a nonzero algebraic number $\chi(v)$, uniquely specified since the node gcd is one. The map $\chi$ is a Galois-equivariant homomorphism to the multiplicative group. Let $K$ be the fixed field of the kernel of the lattice action in the common Galois field. The extension $K/\mathbb Q$ is Galois, its group acts faithfully on $\Lambda$ and $\chi(v)\in K^\times$ for all $v$. For $v\ne0$ write $F_v=U/V$ using positive and negative coordinates. The polynomials are coprime, their total degree is $b=\|v\|_1$, and none of the nodes is a zero of either. If $\chi(v)=1$ then $b\ge l+1$ by counting the zeros of $U-V$.

**Lemma 2.** Every nonzero $v\in\Lambda$ satisfies
$$
          l\le b\max\{80j,\ 4\log(2\log N+4)+14\}.                \tag{3}
$$
In particular this estimate needs no bound on the heights of the rational coefficients of $P$.

## 2. Two estimates at a single prime

Use valuations $\nu_p(p)=1$ and extend them to finite extensions as necessary.

### 2.1. A valuation of absolute value at least one

Suppose $\lambda=\chi(v)$ satisfies $|\nu_p(\lambda)|\ge1$. We repeat the argument of SM, (15), on a restricted set of nodes. Absorbing constants from the linear factors into a real number $c$, one has
$$
 \nu_p(\lambda)(e_i-c)=
      \sum_{\xi}\epsilon_\xi \nu_p(e_i-\xi),\qquad
                      \epsilon_\xi\in\{-1,1\}.
$$
Here $\xi$ lists the integral zeros of $U,V$ with repetitions, at most $b$ in all. Zeros of negative valuation contribute only constants.

For any subset of nodes in an interval of length $Tl$ with $T\ge1$, discard a closest node to each $\xi$ in the $p$-adic distance, so at most $b$ nodes. At every remaining node $\nu_p(e_i-\xi)\le\nu_p(e_i-e_*)$, where $e_*$ is the node discarded for that $\xi$. Counting integers congruent to $e_*$ modulo $p^r$ in the given interval proves
$$
   \sum_{\rm remaining}|e_i-c|
       \le b\sum_{r\ge1}\min(l,\lfloor Tl/p^r\rfloor)
       \le bl(\log T+2).                                        \tag{4}
$$

First use all nodes with $T=N$. Discard also those left with $|e_i-c|>l(\log N+2)$, of which there are at most $b$ by (4). The remaining nodes lie in an interval of length $(2\log N+4)l$. Apply (4) again with $T=2\log N+4$. If $l\le3b$ the desired bound already holds. Otherwise at least $l+1-3b$ distinct integers remain, giving by pairing the extremes
$$
            (l-3b)^2/4\le bl(\log(2\log N+4)+2).
$$
Expand the square and drop its last positive term to obtain $l/b\le4\log(2\log N+4)+14$.

### 2.2. A unit sufficiently close to one

Suppose $w\in\Lambda$ is nonzero, $b'=\|w\|_1$, and $\mu=\chi(w)$ satisfies
$$
                         \nu_p(\mu-1)>2/(p-1)
$$
with the value $+\infty$ allowed. We claim
$$
                                  l\le4b'.                      \tag{5}
$$
We have already treated $\mu=1$. Otherwise let $\beta=\log_p^{\rm an}(\mu)$ denote the $p$-adic power series logarithm. It satisfies $\nu_p(\beta)=\nu_p(\mu-1)$, and $\exp(\beta)=\mu$. Indeed the first term in the logarithm is strictly dominant since $\nu_p(r)\le(r-1)/(p-1)$ for integers $r\ge1$. The exponential converges since $\nu_p(r!)\le r/(p-1)$, and the formal inverse identity holds in this domain.

For $F_w=U_1/V_1$ write $a=\deg U_1$, $c=\deg V_1$, $m=a+c+2=b'+2$. Over a completion containing the coefficients consider
$$
         f(X)=U_1(X)-\exp(\beta X)V_1(X)=\sum_{k\ge0} a_k X^k .
$$
Every node $e_i$ is a zero. This series is nonzero, since after $a+1$ differentiations the exponential has a nonzero polynomial multiplier with leading coefficient $-\beta^{a+1}$ times the leading coefficient of $V_1$. Let $\partial=d/dX$. The equation
$$
                      \partial^{a+1}(\partial-\beta)^{c+1} f=0
$$
implies, for $d_k=k!a_k$, a recurrence
$$
       d_k=\sum_{r=1}^{c+1}(-1)^{r+1}\binom{c+1}{r}
                               \beta^r d_{k-r}\qquad(k\ge m).
$$
With $H=\min_{k<m}\nu_p(d_k)$, finite by the recurrence and nonvanishing, induction gives
$$
                   \nu_p(d_k)\ge H+(k-m+1)\nu_p(\beta)
                                                     \quad(k\ge m).
$$
Thus $\nu_p(a_k)>H$ for $k\ge2m$, whereas some earlier coefficient has valuation at most $H$. The valuations tend to infinity.

For clarity, the last index attaining the largest absolute value of a coefficient bounds the number of distinct zeros in the closed unit disk. Indeed if $t$ is such a zero, division by $X-t$ gives coefficients $\sum_{j\ge0}a_{k+1+j}t^j$ at $X^k$. If the last maximizing index was positive, this decreases it by one. If it was zero, the constant term was strictly dominant and no such zero existed. This proves the needed form of Strassmann's theorem.

Consequently $l+1<2m=2b'+4$, which gives $l\le2b'+2\le4b'$ as asserted.


## 3. Obtaining a suitable unit by the Galois action

Choose a prime $2j+1<p<4j+2$ by Bertrand's postulate. We have $p\nmid [K:\mathbb Q]$. Otherwise Cauchy's theorem gives an element of order $p$ in the faithful representation on $\Lambda\otimes\mathbb Q$. This would require dimension at least $p-1$, the degree of the cyclotomic polynomial $\Phi_p$.

At a prime $\mathfrak p$ of $K$ over $p$ write $D_{\mathfrak p}$ for its decomposition group, $I$ for its inertia group and $\kappa$ for its residue field. We use the standard exact sequence
$$
   1\longrightarrow I\longrightarrow D_{\mathfrak p}
       \longrightarrow \operatorname{Gal}(\kappa/\mathbb F_p)
       \longrightarrow 1
$$
and the equality of the ramification index $e$ with $|I|$, as in [Sutherland, Corollary 7.11 and Proposition 7.12](https://math.mit.edu/classes/18.785/2025/LectureNotes7.pdf#page=4). In particular $p\nmid e$ and $e\nu_p$ is integer valued on $K^\times$.

Take a uniformizer $\pi$ at $\mathfrak p$. The homomorphism
$$
                I\longrightarrow\kappa^\times,\qquad
                     \tau\longmapsto\overline{\tau(\pi)/\pi}
$$
is injective. Indeed if $\tau$ lies in the kernel, then $\tau(y)/y$ has residue one for every $y\ne0$, by factoring out a power of $\pi$. If $y=\tau(x)-x\ne0$, the sum of $\tau^i(y)$ over $0\le i<\operatorname{ord}(\tau)$ telescopes to zero. Dividing by $y$ and reducing gives the nonzero residue of $\operatorname{ord}(\tau)$, a contradiction. Therefore $I$ is cyclic. Fix a generator $\tau$ with image $\zeta$ of order $e$. Every element of $K^\times$ fixed by $I$ has integral $\nu_p$, since the residue of $\tau(y)/y$ is $\zeta^{e\nu_p(y)}$.

### 3.1. The first nonzero term at a principal unit

Suppose $u\in\Lambda$ and $\mu=\chi(u)$ has residue one, $\mu\ne1$. We claim
$$
                           \nu_p(\mu-1)\ge1/(2j^2).               \tag{6}
$$
Write $r=e\nu_p(\mu-1)>0$ and let $f(T)=\sum_i c_i T^i$ be the characteristic polynomial of $\tau$ on the rank $j$ lattice. The identity $f(\tau)u=0$ gives
$$
                            \prod_i \tau^i(\mu)^{c_i}=1
$$
by equivariance and multiplicativity. Modulo $\mathfrak p^{r+1}$ the product is one plus $\sum_i c_i\tau^i(\mu-1)$, also for negative $c_i$ by expansion of inverses. Divide the resulting congruence for the sum by $\mu-1$ and reduce modulo $\mathfrak p$. The result is
$$
                                f(\zeta^r)=0\quad\text{in }\kappa .
$$
The characteristic polynomial is a product of cyclotomic polynomials $\Phi_t$ with $t\mid e$ and $\varphi(t)\le j$. In the residue field a root of such a factor still has exact order $t$, since $T^e-1$ is separable there. Thus $e/\gcd(e,r)\le2j^2$ by $\varphi(t)\ge\sqrt{t/2}$. This bounds the denominator of the positive rational $r/e$ and proves (6).

### 3.2. The two cases

Take the vector $v$ of Lemma 2 and put $\lambda=\chi(v)$.

If $\tau v\ne v$, let $u=(\tau-1)^2v$. This vector is nonzero. Otherwise $\tau v-v$ would be fixed by $\tau$ and summing its translates would give $e(\tau v-v)=0$. The number $\tau(\lambda)/\lambda$ is a unit at $\mathfrak p$, even when $\lambda$ is not. Thus $\mu=\chi(u)$ has residue one since it is the ratio of the inertia translate of this unit to the unit itself. If $\mu\ne1$, apply (6). With $c=\nu_p(\mu-1)$ the binomial theorem gives
$$
        \nu_p(\mu^p-1)\ge\min(1+c,pc)>2/(p-1)
$$
by $p>2j+1$. The same strict bound holds if $\mu=1$. Now $w=pu$ is nonzero of norm at most $4pb$, so (5) gives $l\le16pb\le80jb$.

If $\tau v=v$, then $\nu_p(\lambda)$ is integral. A nonzero value is handled by Section 2.1. Otherwise take $\sigma\in D_{\mathfrak p}$ inducing the $p$th power on $\kappa$, and set $w=(\sigma-p)v$. This vector is nonzero since a finite-order linear transformation cannot have eigenvalue $p$. It is fixed by $I$, using the normality of $I$ in $D_{\mathfrak p}$. Now $\chi(w)=\sigma(\lambda)/\lambda^p$ has residue one and is fixed by $I$. Thus $\nu_p(\chi(w)-1)\ge1>2/(p-1)$, allowing infinity. By (5) we have $l\le4(p+1)b\le80jb$.

This proves Lemma 2 in all cases. $\square$

## 4. Counting the products and choosing the dimension

For $B=\log N\ge32$ put
$$
                 d=1+\left\lfloor\frac{B-2\log B}{H(B)}\right\rfloor .
$$
This is at least two. Indeed at $B=32$ the numerator exceeds the denominator and increases faster thereafter. Since $\log\log B\le(\log B)/2$ we have $d-1\le2B/\log B$. At every nonempty level of dimension $j<d$, (3) supplies the separation bound for any two distinct points. The diameter is less than $l$. As in SM, (16), place disjoint balls of half the separation in the affine span and compare with one ball containing them all. This gives
$$
 \begin{split}
 |\mathcal A_x|
    &\le \big(1+2\max\{80j,4\log(2B+4)+14\}\big)^j\\
    &\le (512 B/\log B)^{d-1}\le N/B^2 .                         \tag{7}
 \end{split}
$$
The singleton case is immediate. For the second inequality use $80j\le160 B/\log B$ and $4\log(2B+4)+14\le9\log B\le9B/\log B$, as $(\log B)^2\le B$ for $B\ge32$. For the last, $\log(512B/\log B)=H(B)$.

For convenience we recall the rest of the argument in SM, §§2 and 4. A pair of roots $z,w$ from the level gives the product $zw$ of multiplicity $m_z+m_w-l\ge2x$ in the polynomial $\sum_i D_i c_i^2 Z^{e_i}$. Its normalized interpolant is $A_z A_w$, so different sums of factor vectors give different products of roots. Hence
$$
            n\ge 2\int_0^{l/2}|\mathcal A_x+\mathcal A_x|\,dx,
   \qquad   \int_0^{l/2}|\mathcal A_x|\,dx\ge n-lN/2 .
$$
Freiman's dimension inequality, proved in SM, (13), gives the lower bound $(d+1)|\mathcal A_x|-\binom{d+1}2$ on the sumset size for dimensions at least $d$. Subtracting a further $(d+1)N/B^2$ makes this valid at every level by (7). Integration and rearrangement yield
$$
     \frac n{Nl}\le \frac12+\frac1{4d+2}
                +\frac{d+1}{2d+1}\left(\frac1{B^2}+\frac{d}{2N}\right)
              \le\frac12+E(B).
$$
Here $d>(B-2\log B)/H(B)$ and $d\le B$, so $d/(2N)\le1/B^2$. This proves (1).

Now suppose $A=\log k\ge128$ and there is a simple root. Put $B_*=A/2-2\log A\ge32$. If $\log N\ge B_*$, apply (1) and use that $E$ decreases on $[32,\infty)$. Indeed $H'(B)\le1/(B\ln2)$, whereas $B-2\log B$ has derivative at least $9/10$ and $H(B)\ge9$. If $\log N<B_*$ we have $N<k^{1/2}/A^2$. Using SM, (1), and $n\le Nk$ gives
$$
                  \frac n{Nk}\le\frac12+2n^{2/3}/k
                           \le\frac12+2A^{-4/3}
                           \le\frac12+E(B_*).
$$
Finally $H(B_*)=\log A-\log\log A+8+o(1)$ and $4(B_*-2\log B_*)=2A+O(\log A)$. This proves (2). $\square$


## 5. Sums of dilates

The following argument amplifies (3). We distinguish $hX=X+\cdots+X$ with $h$ summands from $h\cdot X=\{hx:x\in X\}$. For any nonempty level set $\mathcal A$ of positive affine dimension $j$ put
$$
   K_0(\mathcal A)=\frac{|\mathcal A+\mathcal A|}{|\mathcal A|},
   \qquad D=\max\{80j,4\log(2B+4)+14\}.
$$
In this section abbreviate $K_0(\mathcal A)$ to $K'$. Freiman's dimension inequality and $|\mathcal A|\ge j+1$ give $j+1\le 2K'$. We claim
$$
               |\mathcal A|\le (K')^{1+3s},
             \qquad s=\lceil\log_3 D\rceil .                     \tag{8}
$$

Choose a nonempty $X\subseteq\mathcal A$ minimizing $u=|X+\mathcal A|/|X|$. Then $u\le K'$ and $|\mathcal A|\le u|X|$. By Petridis's minimal growth argument, for every nonempty finite $C$,
$$
                     |C+X+\mathcal A|\le u|C+X|.
$$
Indeed add the translates $c+X$ in any order. If the points from a subset $Y\subset X$ are precisely those covered earlier in this translate, then $c+Y+\mathcal A$ was covered earlier in the enlarged union. The contribution to its size is at most $|X+\mathcal A|-|Y+\mathcal A|\le u(|X|-|Y|)$. Summing proves the assertion. Hence
$$
              |X+3\cdot X|\le |X+3\mathcal A|\le u^3|X|.
$$

For finite nonempty sets in an abelian group the triangle inequality of Ruzsa reads
$$
                    |U-W||V|\le |U-V||V-W|.
$$
Fix one representation $t=a_t-b_t$ for each $t\in U-W$. The injection $(t,v)\mapsto(a_t-v,v-b_t)$ proves this bound. Use it along $X,(-3)\cdot X,\ldots,(-3)^s\cdot X$. Each adjacent difference set has size $|X+3\cdot X|$, giving
$$
                      |X-(-3)^s\cdot X|\le u^{3s}|X| .
$$
On the other hand this left side is $|X|^2$. If $x-x'=(-3)^s(y-y')$ for elements of $X$ with $y\ne y'$, the right hand side has norm at least $3^s l/D\ge l$ by (3), while the left hand side has norm strictly less than $l$. This proves (8).

### 5.1. Explicit constants

Set $g=\log_2 3$, $\alpha=3/g$ and $b_0=\sqrt{B/\alpha}$. For $b_0\le5$ the bound $n\le Nl$ proves the first estimate of (2a). If $5<b_0<6$, then $B>25\alpha>32$ and (1) gives an error at most $E(32)<1/4<16\cdot 2^{-b_0}$. Hence we may suppose $b_0\ge6$. Put $L=2^{b_0-5}\ge2$. If $K'\le L$, then $D\le160L$. Indeed $j\le2K'$ and
$$
             4\log(2B+4)+14\le24+8\log b_0\le160L
$$
using $B<2b_0^2$. Now (8) implies
$$
 \begin{split}
      \log(L|\mathcal A|)
       &\le (5+\alpha\log(160L))\log L\\
       &\le \alpha(b_0+5)(b_0-5)=B-25\alpha .
 \end{split}
$$
The second inequality is equivalent to $160^3\,3^5\le2^{30}$. The same conclusion holds for a singleton level since $B=\alpha b_0^2$ and $b_0\ge6$. Thus at every level, including the empty set,
$$
           |\mathcal A_x+\mathcal A_x|
                  \ge L|\mathcal A_x|-2^{-25\alpha}N .
$$
Integrating as in Section 4 gives
$$
     \frac{n}{Nl}\le\frac12+\frac{1/2+2^{-25\alpha}}{2L-1}
                     \le\frac12+\frac1{2L}
                     =\frac12+16\cdot2^{-b_0}.
$$
The first bound of (2a) in fact holds for all $B\ge0$.

For the second put $v=\sqrt{Ag/6}$, and suppose $v\ge6$ since otherwise the assertion is trivial. When $B<A/2-3v/2$ the estimate SM, (1), yields the error $2n^{2/3}/k\le 2\cdot2^{-v}$, using $n\le Nk$. Otherwise
$$
                      b_0\ge\sqrt{v^2-gv/2}\ge v-1 .
$$
The first bound of (2a) now gives the claimed error $32\cdot2^{-v}$. $\square$

## 6. Application to first visits

Let $x>1$ be odd, with first visit to one under $T(2u)=u$, $T(2u+1)=3u+2$ and parity word $1^{a_1}0^{b_1}\cdots 1^{a_k}0^{b_k}$. Set $q=(x+1)/2^{a_1}$. The run polynomial of [SP, (2)](run-prime-support.md) is obtained by replacing each $2^{b_i}$ with $2^{b_i}Z^{r_i}$ for nonnegative integers $r_i$ of positive sum. It has rational coefficients, nonzero constant, at most $k+1$ terms, degree $\sum_i r_i$ and a simple root by SP, Lemma 2. Dividing all exponents by their gcd preserves the presence of a simple root and the ratio of degree to number of distinct roots. Thus (2) applies uniformly to these polynomials.

In particular, for $A=\log_2 k\ge128$ the coefficient in [RP, (1)](run-root-products.md) can be taken to be
$$
        c_k=k\left(\frac12+\min\left\{\frac3{20},
                     A^{-1/2},E(A/2-2\log_2 A),
                     32\cdot 2^{-\sqrt{A\log_2(3)/6}}\right\}\right).
$$
Here the first two alternatives are from SM. In the notation of RP the resulting estimate for the logarithmic projective height of the signed terms of SP, (2), is
$$
       H_{\rm run}\le(c_k+\epsilon)\ln\operatorname{rad}(6q)
                            +O_{k,\epsilon}(1).
$$
This last height assertion is **conditional on the unverified input V** of RP. For each fixed $k$ it follows by using the improved bound on the degree divided by the number of distinct roots in RP, §4, (17), at every node of the descent. A rational upper approximation within $\epsilon/2$ suffices for the linear programs. The additive constant is effective under V for each fixed $k$ and rational $\epsilon>0$. There is no assertion of uniformity in $k$ for the arithmetic descent.

## References and status

* [SM, Mean root multiplicity of a sparse polynomial with a simple root](sparse-root-mean.md), §§1–4, for the window estimate, interpolation, the dimension lemma and the packing argument.
* [SP, Simple prime divisors of Collatz starts with a bounded number of runs](run-prime-support.md), and [RP, Products of multiple roots and prime divisors of starts with few odd runs](run-root-products.md), for the algebra of runs and the conditional descent.
* Andrew V. Sutherland, [*Galois extensions, Frobenius elements, and the Artin map*](https://math.mit.edu/classes/18.785/2025/LectureNotes7.pdf#page=4), MIT 18.785, Fall 2025, Lecture 7, Corollary 7.11 and Proposition 7.12. See also Jean-Pierre Serre, [*Local Fields*](https://doi.org/10.1007/978-1-4757-5673-9), GTM 67, Springer, 1979, Chapter IV, §1. We use a lift of residue Frobenius, since the chosen prime may ramify.
* Paul Erdős, [*Beweis eines Satzes von Tschebyschef*](https://users.renyi.hu/~p_erdos/1932-01.pdf), Acta Sci. Math. Szeged **5** (1932), 194–198, for Bertrand's postulate.
* Giorgis Petridis, [*New proofs of Plünnecke-type estimates for product sets in groups*](https://arxiv.org/abs/1101.3507), Proposition 2.1 and Theorem 3.1, for the minimal growth argument. See Boris Bukh, [*Sums of dilates*](https://arxiv.org/abs/0711.1610), Theorem 3, for the logarithmic dependence on the dilating integers in a general sumset estimate. We give the special argument for powers of $-3$ above.
* R. Straßmann, [*Über den Wertevorrat von Potenzreihen im Gebiet der p-adischen Zahlen*](https://doi.org/10.1515/crll.1928.159.13), J. reine angew. Math. **159** (1928), 13–28. Section 2.2 includes the required zero bound.

This is a research manuscript pending independent review. Theorem 1 and Lemma 2 are unconditional and require no computation.

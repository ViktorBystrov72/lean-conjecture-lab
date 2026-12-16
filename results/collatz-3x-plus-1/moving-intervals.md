# A quantitative interval bound for varying rational linear forms

We bound the number of scales of small twisted height when both the linear forms and the weights can change with the point. We work over $\mathbb Q$ at the three places $\infty,2,3$. The coefficient heights must be sufficiently small compared with the logarithm of the parameter. The exceptional subspace belongs to the individual system. We need no enumeration of systems, of weights, or of the possible exceptional subspaces.

The proof uses two results of Evertse and Ferretti, their height estimate for the distinguished subspace and their nonvanishing proposition for a polynomial on a product of hyperplanes. We give the argument for the varying systems, including the passage to the quotient, the rational lattices and the multihomogeneous polynomial. The second moment for the weights of a uniform monomial saves a factor of the exterior dimension in the number of blocks.

This is a research manuscript pending independent review. It is unconditional. In particular it uses no effective Vojta inequality. The conclusion counts scales and does not bound the largest exceptional parameter.

## 1. Statement

All logarithms without a subscript are natural. Put $S=\{\infty,2,3\}$ and normalize $|p|_p=p^{-1}$. Given a rational matrix $A$, denote the logarithmic height of the list consisting of $1$ and all entries of $A$ by $h^*(A)$. Equivalently, if $D$ is the least common positive denominator, this is the logarithm of the maximum of $D$ and the absolute entries of $DA$.

Fix $n\ge2$. At $v\in S$ use the rows $L_{iv}$ of any $A_v\in\mathrm{GL}_n(\mathbb Q)$, and real weights $c_{iv}$ satisfying
$$
       \sum_i c_{iv}=0\quad(v\in S),\qquad
                       \sum_{v\in S}\max_i c_{iv}\le1 .          \tag{1}
$$
At all other places use the coordinate forms and zero weights. Define
$$
       H_Q(x)=\prod_v\max_i\bigl(|L_{iv}(x)|_v Q^{-c_{iv}}\bigr),
       \qquad H=1+\sum_{v\in S}h^*(A_v).
$$
For a rational subspace $U$ of $\mathbb Q^n$ set $w(0)=0$ and otherwise
$$
        w(U)=\sum_v w_v(U),\qquad
        w_v(U)=\min_I\sum_{i\in I}c_{iv},
$$
where the minimum uses bases of $U^*$ obtained by restricting the $L_{iv}$. Let $T$ be the distinguished proper subspace of [Evertse and Ferretti (EF), (2.21)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=10). In particular it is rational and maximizes $w(T)/(n-\dim T)$ over proper rational subspaces. We use EF's choice in case of a tie.

**Theorem 1.** Fix $0<\lambda\le1$, and put
$$
           U_0=2^{10} n/\lambda,\qquad P=2^n U_0^{100}.
$$
Among **all** $Q>1$, systems as above, and rational vectors $x$ with
$$
      \log Q\ge 2^P H,\qquad x\notin T,\qquad
                             H_Q(x)\le Q^{-\lambda},              \tag{2}
$$
at most $P$ distinct integers $\lfloor\log_2\log Q\rfloor$ occur. In particular the bound applies when a different normalized weight list and a different rational system are used at every $Q$. Both $T$ and $H$ in (2) are computed from that system.

**Special case.** If the forms are always chosen from the coordinates and their sum, it suffices that $x$ have no nonempty vanishing subsum of its coordinates. This follows from [EF (1.7) and Lemma 15.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=55). In this case $H=1$. Including the range $1\le \log Q<2^P$ costs at most $\lceil P\rceil$ additional indices.

The constants in this note are deliberately generous. The salient features are $\log_2 P=n+O(\log(n/\lambda))$ and the height restriction in (2). In particular if a fixed positive quantity $E$ bounds $H$, one may count the discarded indices with $1\le\log Q<2^P E$ at a cost of at most $1+P+\log_2 E$ when $E\ge1$.

## 2. The quotient and its coefficients

Use Euclidean projective height $H_2$ on subspaces, measured on the primitive Plücker vector. We use $H_2(0)=1$. By [EF, Proposition 17.5, p. 579](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=67),
$$
              \log H_2(T)\le4^n\max_{i,v}\log H_2(L_{iv})
                         \le4^n(H+\tfrac12\log n).              \tag{3}
$$
The theorem concerns the distinguished subspace over the algebraic closure. EF's rationality over the coefficient field makes it available for the rational quotient here.

Put $k_0=\dim T$ and $d=n-k_0$. Take a rational basis matrix $B$ of $T$, with signed primitive Plücker coordinates as entries, so that on some pivot rows $J$ it equals $\Delta I_{k_0}$ with a nonzero integer $\Delta$. This is the graph representation over a nonzero minor multiplied by the corresponding primitive Plücker entry. Use the standard coordinate complement on $J^c$. The quotient projection in these coordinates is
$$
                  \pi(x)=x_{J^c}-\Delta^{-1}B_{J^c}x_J.
$$
When $T=0$ take $\pi$ to be the identity.

At each $v\in S$ choose a minimizing set $I_v$ for $T$. On $T$ express $L_{jv}=\sum_{i\in I_v} a_{ji} L_{iv}$ for each $j\notin I_v$. If $a_{ji}\ne0$, the exchange of $i$ for $j$ is permitted, so $c_{iv}\le c_{jv}$. Use on the quotient the basis of forms
$$
       L'_{jv}=L_{jv}-\sum_{i\in I_v}a_{ji}L_{iv},\qquad
       c'_{jv}=(c_{jv}-\mu_v)/n,\qquad
       \mu_v=\frac1d\sum_{j\notin I_v} c_{jv}.
$$
The forms are evaluated on the chosen coordinate complement. Outside $S$ use the coordinates of the quotient and weights zero.

These weights satisfy (1) in dimension $d$. Indeed at a place the original range is at most $n\max_i c_{iv}$, and this bounds the maximum after centering before division by $n$. Further,
$$
       \sum_v\mu_v=-w(T)/d\le0 .
$$
Here and below the zero space is a competitor in the defining maximum for $T$. For every rational $W$ containing $T$ the quotient weight satisfies
$$
          n w'(W/T)=w(W)-w(T)+(\dim W-k_0)\,w(T)/d\le0.          \tag{4}
$$
For the equality, replacing each nonpivot form by $L'_{jv}$ preserves the span at every threshold of the original weights. Only forms of no larger weight are subtracted. Thus the minimum basis weight on $W$ is unchanged by greedy selection. In the modified system the pivot forms restrict independently to $T$ and the other forms vanish on $T$. The minimizing weight therefore splits into the pivot sum and the minimum for $W/T$. Centering gives (4). Its inequality follows from the maximizing property of $T$, with equality for $W=\mathbb Q^n$.

Let $A'_v$ be the resulting quotient matrices, and $H'=1+\sum_{v\in S}h^*(A'_v)$. With parameter $Q'=Q^n$, the quotient height satisfies
$$
        H'\le 2^{20n} H,\qquad
             H'_{Q'}(\pi(x))\le \exp(2^{20n}H)\,H_Q(x).          \tag{5}
$$
For detail, put $L=H+\log H_2(T)+2\log(n+1)$. After clearing one common denominator in $A_v$ the entries of the product with $B$ are bounded by $\exp(L)$. Cramer's rule uses a common denominator for all $a_{ji}$ at a place and integers bounded by $n!\exp(nL)$. Taking the differences defining $A'_v$ costs at most another $H+2\log(n+1)$ in logarithmic height. This gives the first bound by (3). At $v\in S$ the norm of the projected vector in the new system is at most the old one times
$$
                Q^{\mu_v}n\max(1,\max_{ji}|a_{ji}|_v)
$$
by the exchange inequality. The product of the $Q^{\mu_v}$ is at most one. Outside $S$ the extra factors from $\pi$ have product at most $|\Delta|$ by its formula. These estimates give the second bound of (5), also when the pivot list is empty.

Write
$$
          t=n\log Q,\qquad \delta=\lambda/(4n).
$$
It suffices to consider systems of dimension $1\le d\le n$ satisfying the following conditions, dropping the primes on the quotient matrices and forms:
$$
  \begin{gathered}
      \text{(1) holds in dimension }d,\quad w(W)\le0
                                  \text{ for every rational }W,\\
      H'=1+\sum_{v\in S}h^*(A_v)\le t\,2^{-P/2},\\
      H_{e^t}(y)\le e^{-2\delta t}
                                  \quad\text{for some }0\ne y\in\mathbb Q^d .
  \end{gathered}                                                 \tag{6}
$$
This follows from (2), (4) and (5), since the original $x$ is outside its own $T$. If $d=1$, the weights vanish and the product formula gives $H_{e^t}(y)\ge e^{-H'}$, contrary to (6).

## 3. Obtaining a hyperplane at a single parameter

In this section all constructions are made separately for an individual instance of (6). The control of coefficients uses the common denominator convention of §1. In particular
$$
       h^*(A^{-1})\le d\,h^*(A)+\log(d!),\qquad
       h^*(\wedge^j A)\le j\,h^*(A)+\log(j!)
$$
for a $d$ by $d$ invertible rational matrix and $1\le j\le d$. These follow by clearing the common denominator and using cofactors and minors.

### 3.1. Successive minima

Take the lattice $\Lambda$ of rational $z$ with
$$
          |L_{iv}(z)|_v\le e^{c_{iv}t}
                     \quad\text{at every finite place and every }i .
$$
For the real norm use $\|z\|=\max_i e^{-c_{i\infty}t}|L_{i\infty}(z)|$. Denote its successive lattice minima by $\lambda_1\le\cdots\le\lambda_d$. The local lattices are the completions of $\Lambda$, for instance by enclosing them between the completions of $a\mathbb Z^d$ and $a^{-1}\mathbb Z^d$ for one integer $a$ and applying the Chinese remainder theorem to this finite quotient.

Rescale $y$ in (6) by a rational scalar to make the weighted maximum at every finite place at most one and greater than $1/p$ at $p=2,3$, with equality to one elsewhere. Each scalar valuation can be prescribed independently at the finitely many relevant primes. The product formula gives $\lambda_1\le6e^{-2\delta t}\le e^{-\delta t}$.

Put $C_0=20 n^3 H'$. Minkowski's second theorem on the real cube gives
$$
           \left|\sum_i\log\lambda_i\right|\le C_0,\qquad
                              \log\lambda_1\ge -t-C_0.           \tag{7}
$$
For the first inequality the covolume in the weighted real coordinates is
$$
        |\det A_\infty|\prod_{p=2,3}
           |\det A_p|_p\,p^{-\sum_i\lfloor c_{ip}t/\log p\rfloor}.
$$
Indeed these are the real determinant and the inverse volumes of the finite unit balls. Each rounding factor belongs to $[1,p^d]$ by (1). The log absolute values of the determinants are bounded in absolute value by $d h^*(A_v)+\log(d!)$. The product of the minima is between the covolume divided by $d!$ and the covolume. For the second inequality apply the inverse matrices to a nonzero shortest lattice vector. The product of its ordinary coordinate maxima is at least one and at most $\lambda_1\exp(t+C_0)$ by (1) and the inverse height bound.

We have $\log\lambda_d\ge0$ by (7) and $\log\lambda_1\le-\delta t$. Consequently there is $1\le k<d$ with
$$
       \log(\lambda_k/\lambda_{k+1})\le-\delta t/n,\qquad
                         \sum_{i\le k}\log\lambda_i\le-\delta t/(3n).
                                                                    \tag{8}
$$
Indeed choose a largest consecutive gap. The second bound follows from the first by comparing the means on the two sides and using $k(d-k)/d\ge1/2$, with $C_0\le\delta t/(6n)$ by (6).

Choose independent vectors $b_i\in\Lambda$ with $\|b_i\|\le\lambda_i$. Let $W$ be the rational span of the first $k$. We need
$$
                         \log H_2(W)\ge\delta t/(20n).           \tag{9}
$$
Write $b_1\wedge\cdots\wedge b_k=a\omega$ with $\omega$ the primitive integer Plücker vector, $a\in\mathbb Q^*$. Then $\prod_{v\in S}|a|_v\ge1$ by integrality elsewhere. At each $v\in S$ take a minimizing nonzero minor for $w_v(W)$. Applied to $\omega$ its absolute value at $v$ is at least $\exp(-\log H_2(W)-4n^2 H')$, by the rational height bound for the exterior matrix and expansion in the coordinates of $\omega$. Applied to $a\omega$ the product of these three absolute values is at most
$$
                k!\, e^{w(W)t}\prod_{i\le k}\lambda_i .
$$
Equations (6) and (8) imply (9).


### 3.2. An integral change of the short vectors

Use the normalized real rows $e^{-c_{i\infty}t}L_{i\infty}$ on the column matrix with columns $b_j$. Eliminate the columns in their given order. For the current column choose a row $\pi(j)$ of maximum absolute value, then subtract multiples of the current column from all later columns to clear that row. The current column is nonzero by independence. No earlier pivot row can be chosen. Each clearing at most doubles the sup norm of any later column. The resulting real vectors satisfy
$$
       \widetilde b_j\in b_j+\sum_{i<j}\mathbb R b_i,\qquad
       \|\widetilde b_j\|\le 2^{j-1}\lambda_j,\qquad
               L_{\pi(i),\infty}(\widetilde b_j)=0\quad(i<j).
$$

For each $j$ replace $b_j$ by $h_j=b_j+\sum_{i<j} m_{ij}b_i$ with integers $m_{ij}$ so that in the basis of the $\widetilde b_i$ the coefficients below index $j$ have absolute value at most $1/2$. This is possible by rounding successively for $i=j-1,\ldots,1$, since $b_i$ has coefficient one at index $i$ and zero at larger indices. These vectors are rational, remain in $\Lambda$, and preserve the span of each initial segment. Since in row $\pi(i)$ only indices up to $\min(i,j)$ can contribute, we obtain
$$
        e^{-c_{\pi(i),\infty}t}|L_{\pi(i),\infty}(h_j)|
                              \le 2^n\min(\lambda_i,\lambda_j).   \tag{10}
$$

### 3.3. Passing to the exterior power

Write $p=d-k$, $N=\binom d p$ and use coordinates indexed by $p$-subsets in $\bigwedge^p\mathbb Q^d$. Put
$$
       J_*=\{k+1,\ldots,d\},\quad
       \nu_I=\prod_{i\in I}\lambda_i,\qquad
       \nu_-=\nu_{J_*}\lambda_k/\lambda_{k+1}.
$$
The largest product is $\nu_{J_*}$, and the largest remaining one is $\nu_-$. Take
$$
               y_J=\bigwedge_{j\in J}h_j\qquad(J\ne J_*).
$$
These $N-1$ rational vectors form a basis of the hyperplane $\widehat W$ given by wedging with $h_1\wedge\cdots\wedge h_k$ and setting the result equal to zero. Its defining coefficients are the complementary Plücker coordinates of $W$ up to signs and a common scalar. Thus
$$
                       \log H_2(\widehat W)=\log H_2(W)
                                             \ge\delta t/(20n). \tag{11}
$$

For finite $v$ take $B_v=\bigwedge^p A_v$ and $b_{Iv}=\sum_{i\in I}c_{iv}$, using the identity matrix and zero weights outside $S$. At infinity first permute the rows of $A_\infty$ into pivot order, then take the $p$-th exterior power $B_\infty$. Set
$$
       b_{I\infty}=\sum_{i\in I} c_{\pi(i),\infty}
             +t^{-1}\log\bigl(d!\,2^{d^2}\min(\nu_I,\nu_-)\bigr).
$$
Writing $B_{v,I}$ for row $I$, we have
$$
       |B_{v,I}y_J|_v\le\exp(b_{Iv}t)\qquad(J\ne J_*).            \tag{12}
$$
At finite places this follows by expanding the determinant. At infinity, (10) bounds the normalized determinant by $d!\,2^{d^2}$ times either the row product $\nu_I$ or the column product $\nu_J\le\nu_-$.

The data satisfy, with $\overline b_v=N^{-1}\sum_I b_{Iv}$,
$$
  \begin{gathered}
       h^*(B_v^{-1})\le4n^3H',\qquad
       |b_{Iv}|\le B:=8n^2,\qquad
       \sum_{v\in S}\overline b_v\le -g,\qquad
                                   g:=\delta/(2nN).
  \end{gathered}                                                 \tag{13}
$$
Indeed the inverse is the exterior power of the inverse with a possible permutation. By (1) the absolute values of the original weights are at most $n$. Equations (6) and (7) give $e^{-2t}\le\lambda_i\le e^{3nt}$, which suffices for the second bound. For the last one, the sums of the original exterior weights are zero at each place, while
$$
       t\sum_{v,I} b_{Iv}
           =N\log(d!\,2^{d^2})
              +\binom{d-1}{p-1}\sum_i\log\lambda_i
              +\log(\lambda_k/\lambda_{k+1}).
$$
The last term is at most $-\delta t/n$ and the other two together are at most $N(2n^2+C_0)\le\delta t/(2n)$ by (6). This proves (13). There is no requirement that the matrices, pivot sets or weights agree at different parameters.


## 4. One polynomial for a list of different systems

Fix a pair $d,k$. From now on, $h$ indexes separate instances of (6) with that pair, and $B_{hv}$, $b_{hIv}$, $\widehat W_h$, $y_{hJ}$, $H'_h$ are their individual data. Set
$$
 E=\lceil100B/g\rceil,\qquad \epsilon=1/E,\qquad
 m=\lceil48E^2/N\rceil,\qquad \omega=4m^2 E .
$$
Suppose $m$ instances have parameters $t_1,\ldots,t_m$ with $t_{h+1}\ge\omega t_h$. We will derive a contradiction. Choose $A$ sufficiently large, and take $r_h=\lceil A/t_h\rceil$, so that
$$
       r_h\ge N,\quad A\le r_ht_h\le(1+1/E)A,\quad
                         r_h/r_{h+1}\ge 2m^2 E.                  \tag{14}
$$
Write
$$
  R=\sum_h r_h,\qquad D=\sum_h r_h H'_h,\qquad
                             R\le D\le 2m A\,2^{-P/2}.           \tag{15}
$$

Consider polynomials $F$ in $m$ blocks of $N$ variables $X_h$, homogeneous of degree $r_h$ in block $h$. The dimension $V$ of this space is at most $N^R$, by representing each monomial as a product of variables. At each $v\in S$ expand $F$ in the block coordinates
$$
                       Y_h=B_{hv}X_h .
$$
For a monomial with block exponent lists $j_h=(j_{hI})_I$ require its coefficient to vanish if
$$
          \sum_h \frac{\langle b_{hv},j_h\rangle}{r_h}
                              >\sum_h\overline b_{hv}+mB/E .     \tag{16}
$$
These are rational linear equations on the coefficients of $F$. Only their selection depends on real weights.

### 4.1. Number of conditions

For a uniformly random weak composition $j$ of $r$ into $N$ parts, and real numbers $|\beta_i|\le B$, let $Z=\langle\beta,j\rangle/r$. If $r\ge N$, then
$$
  \mathbb E Z=\overline\beta,\qquad
  \operatorname{Var}(Z)=
         \frac{r+N}{r(N+1)}\frac1N\sum_i(\beta_i-\overline\beta)^2
                                           \le 2B^2/N.           \tag{17}
$$
For the mean use symmetry. For the second moment, the sums of $j_i(j_i-1)$ and $j_i j_l$ for $i\ne l$ over the compositions are the coefficients of $z^r$ in $2z^2(1-z)^{-N-2}$ and $z^2(1-z)^{-N-2}$ respectively. After division by the number of compositions these give $2r(r-1)/(N(N+1))$ and $r(r-1)/(N(N+1))$. Expanding the square with centered weights gives (17).

A uniform monomial of the multidegree in question is obtained by choosing these compositions independently across blocks. At any one place the variance of the sum on the left of (16) is therefore at most $2mB^2/N$. Chebyshev's inequality bounds the fraction of monomials in (16) by $2E^2/(Nm)\le1/24$. The total number of equations is at most $V/8$, even though their coefficient bases may differ at all three places.

### 4.2. Size of a solution

At place $v$ substitute $X_h=B_{hv}^{-1}Y_h$. Clear the common denominator of each inverse matrix to power $r_h$. For any one original monomial, the sum of the absolute values of its new coefficients after clearing denominators is bounded by
$$
        \prod_h\bigl(N\exp(4n^3H'_h)\bigr)^{r_h}
                                     \le \exp(6n^3 D)
$$
by (13). In particular the equations have integral coefficients of this size.

Here is a pigeonhole version of Siegel's lemma sufficient for our constants. Put $C=\exp(6n^3D)$ and $L=\lceil4VC\rceil$. Coefficient lists with entries $0,\ldots,L$ have at most $(1+2VCL)^{V/8}<(L+1)^V$ different images under all equations. The difference of two lists with equal image gives a nonzero integral $F$ satisfying (16). Writing $H_2(F)$ for the Euclidean projective height of its coefficient list, we have
$$
        \max\bigl(\log H_2(F),\log\max_i |F_i^{\rm coeff}|\bigr)
                              \le\log(\sqrt V L)\le 20n^3 D .    \tag{18}
$$


## 5. A nonzero derivative and the product formula

For clarity, the constants used in applying the nonvanishing result satisfy
$$
 \begin{split}
       E&\le N U_0^6,\qquad m\le N U_0^{14},\qquad
                 \log_2\omega\le U_0^3,\\
       1000 n^4 m(1+\log E)\,2^{-P/2} N(3m^2E)^m
                               &<\delta/(100nN).                \tag{19}
 \end{split}
$$
For the first line use $E=\lceil6400n^4 N/\lambda\rceil$, $N\le2^n$ and $U_0\ge2048$. For the second, the base-two logarithm of $N(3m^2E)^m$ is at most $n+mU_0^3\le2^nU_0^{18}$. The logarithm to base two of $10^5 n^5 m(1+\log E)N/\delta$ is bounded by $U_0^3$ by the first line and $\delta=256/U_0$. Their sum is less than $P/2$.

Use [EF, Proposition 12.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=40), over the algebraic closure, with the hyperplanes $\widehat W_h$, the polynomial $F$ and $\epsilon=1/E$. Its degree ratios hold by (14). The required height inequality is
$$
      H_2(\widehat W_h)^{r_h}
       \ \ge\ \bigl(e^R H_2(F)\bigr)^{(N-1)(3m^2E)^m}.
$$
The logarithm of the left side is at least $\delta A/(20n)$ by (11) and (14). The logarithm of the right side is at most $21 n^3 D\,N(3m^2E)^m$, which suffices by (15) and (19).

Consequently there exist nonzero rational points
$$
       x_h=\sum_{J\ne J_*} z_{hJ}y_{hJ},\qquad
                       z_{hJ}\in\mathbb Z,\quad |z_{hJ}|\le NE,
$$
and a multi-index $\mathbf i=(i_h)_h$ with
$$
      \sum_h |i_h|/r_h\le 2m/E,\qquad
      a=F_{\mathbf i}(x_1,\ldots,x_m)\ne0 .                       \tag{20}
$$
Here $|i_h|$ is the sum of the entries in block $h$, and $F_{\mathbf i}$ is the divided derivative, equivalently the coefficient of $Z^{\mathbf i}$ in $F(X+Z)$. In particular $F_{\mathbf i}$ has integral coefficients and $a$ is rational.

Fix $v\in S$ and express this derivative in the coordinates $Y_h$. Each surviving monomial of exponent lists $j_h$ comes from a monomial in the $Y$-expansion of $F$ by deleting $|i_h|$ exponents, counted with multiplicity, in each block. Indeed one may substitute $Y_h+B_{hv}Z_h$ before extracting the coefficient of $Z^{\mathbf i}$. Equations (13), (16) and (20) give
$$
       \sum_h \frac{\langle b_{hv},j_h\rangle}{r_h}
           \le \sum_h\overline b_{hv} +3mB/E .
$$
The summands on the left have absolute value at most $B$. Replacing $A/r_h$ by $t_h$ costs at most $mBA/E$ by (14), so
$$
           \sum_h t_h\langle b_{hv},j_h\rangle
                         \le A\Bigl(\sum_h\overline b_{hv}+4mB/E\Bigr).
                                                                    \tag{21}
$$
At the grid points, (12) bounds each $|B_{hv,I}x_h|_v$ by $e^{b_{hIv}t_h}$ times $N^2E$ at infinity and times one at finite places. The subscript $I$ again denotes the row.

We record the coefficient cost in evaluating (21). In the original variables, each coefficient of the divided derivative is bounded at infinity by $2^R\exp(20n^3D)$, from (18) and the binomial factors, and is integral at every finite place. Substitution of $B_{hv}^{-1}Y_h$ gives at infinity an absolute coefficient sum at most
$$
           V\,2^R\exp(20n^3D)\prod_h(N\exp(4n^3 H'_h))^{r_h}.
$$
At $2$ and $3$ the coefficient maximum at either place is at most $\exp(4n^3D)$ by (13) and the ultrametric inequality. Including $(N^2 E)^R$ from the grid, the total logarithmic cost is at most $100n^3(1+\log E)D$, since $\log V\le R\log N$ and $R\le D$.

Outside $S$ the points are integral by construction, hence $|a|_v\le1$. Now apply the product formula to (20), using (21) at each of the three places. This yields
$$
  0\le \sum_{v\in S}\log|a|_v
       \le -mgA + 12mBA/E +100n^3(1+\log E)D <0.
$$
The strict inequality follows from $E\ge100B/g$, (15) and (19). This contradiction excludes the proposed list of $m$ instances.

## 6. Counting the scales

Assign one witness to each occupied index $\lfloor\log_2\log Q\rfloor$ and separate them by $(d,k)$. For a fixed pair split the indices into residue classes modulo $2+\lceil\log_2\omega\rceil$. Witnesses at increasing indices within any class have successive $t$-ratios at least $\omega$, since $t=n\log Q$ throughout. Thus at most $m-1$ indices lie in each class. By (19) we have at most
$$
            n^2(3+U_0^3)\,2^n U_0^{14}\le P
$$
indices in total. This proves Theorem 1.

In particular there is no common exceptional subspace in the proof. Condition (2) permits projection of each witness using its own minimizing pivot sets and its own $T$. Only $d$ and $k$ have to agree in a list. The product formula uses the same three places for all blocks, while the equations defining the polynomial use a different coordinate substitution in each block.

## Reference

J.-H. Evertse and R. G. Ferretti, [*A further improvement of the quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), Annals of Mathematics **177** (2013), 513–590. The external Diophantine inputs here are the distinguished subspace from (2.21), Lemma 15.3 for the coordinate-sum case, the height bound of Proposition 17.5 and the nonvanishing result of Proposition 12.1. The estimates for the list of varying rational systems are proved above.

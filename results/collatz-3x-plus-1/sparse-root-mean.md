# Mean root multiplicity of a sparse polynomial with a simple root

Let
$$
     P(Z)=\sum_{i=0}^{l}c_i Z^{e_i}
          =\sum_{j=0}^n p_jZ^j,\qquad
       0=e_0<e_1<\cdots<e_l=n,\qquad c_i\ne0,\qquad
       \gcd(e_1,\ldots,e_l)=1 .
$$
Write $N$ for the number of distinct complex roots, $m_z$ for their multiplicities and $S$ for the number of simple roots. All these roots are nonzero. The mean multiplicity is $n/N$. All unmarked logarithms in this note are to base two.

**Theorem 1.** Suppose $S\ge1$.

1. Over $\mathbb C$ we have
   $$
                         2n\le Nl+4Nn^{2/3}.                         \tag{1}
   $$
2. Over $\mathbb Q$ we have, for $\log N\ge64$,
   $$
              \frac{n}{Nl}\le\frac12+
                         \frac{3}{5\sqrt{\log N}}.                 \tag{2}
   $$
   In particular, as $l\to\infty$,
   $$
                   \frac{n}{Nl}\le\frac12+O((\log l)^{-1/2}) .     \tag{3}
   $$
   For $l\ge2^{44}$ the error in (3) may be taken to be $(\log l)^{-1/2}$.
3. Over $\mathbb Q$, let $k\ge7$ and $l\le k$. In case $l=k$ and some root has multiplicity at least three, assume also $S\ge2$. Then
   $$
       \boxed{\quad
         \frac nN\le k\left(\frac12+\min\left\{\frac3{20},
                                  \frac1{\sqrt{\log k}}\right\}\right).
       \quad}                                                     \tag{4}
   $$
   The extra simple root condition holds for the polynomials of [Products of multiple roots and prime divisors of starts with few odd runs](run-root-products.md), abbreviated RP. That note also treats $3\le k\le6$ by separate arguments.

These are unconditional statements about polynomials. All bounds are uniform in the heights of the rational coefficients. If the exponents have a common divisor $g>1$, one applies the theorem after division by $g$. Restoring $Z^g$ multiplies both $n$ and $N$ by $g$, leaving $n/N$ invariant. The $N$ in (2) is the number after the division.

The limiting coefficient $1/2$ in (3) is best possible for general rational polynomials with a simple root. For integers $h,m\ge2$ take $(1+Z)(1-2Z^h)^m$. Here $N=h+1$, $l=2m+1$ and $n=hm+1$, so $n/(Nl)$ tends to $1/2$ when both parameters tend to infinity. This example does not assert sharpness for the special coefficient signs or arithmetic in RP.

The two arguments address different ranges. In (1) the order of the recurrence for the coefficients is $N$, so gaps in the support are at most $N$. If many windows of length $N$ contain exactly one coefficient, a repeated spacing gives an identity in a free parameter. We use residues of a rational function to determine the shape of $P$ in this case. For (2) we use interpolation at the exponents and look at the linear factors of the interpolants. The dimension of their multiplicity vectors gives a lower bound for the number of distinct products of roots. A small dimension bounds the Galois orbit of a shortest lattice vector and leads to a separation estimate at a finite prime.

## 1. Windows with one coefficient

In this section the coefficients can be complex. Put $D=Z\,d/dZ$ and define
$$
       Q=\prod_{P(z)=0}(1-Z/z),\qquad R=Q\, DP/P .
$$
Both are polynomials of degree $N$. We have $Q(0)=1$, $R(0)=0$ and their leading coefficients satisfy $R_N=nQ_N$. We use subscripts for coefficients and the notation $Q_{\le a},R_{\le a}$ for truncations through degree $a$.

Every gap between consecutive exponents of $P$ is at most $N$. Otherwise, at the lower exponent $s$ of the gap the coefficient of $Z^{s+N}$ in $Q DP-RP$ would be $(s-n)Q_Np_s\ne0$. Extend $p_i$ by zero outside $[0,n]$. Every window of $N$ consecutive coefficients starting at any of the $n+N$ positions $1-N,\ldots,n$ therefore has a nonzero entry. Each nonzero coefficient lies in exactly $N$ of the windows. If $B$ is the number of windows with exactly one nonzero coefficient, then
$$
                         B\ge 2(n+N)-N(l+1).                       \tag{5}
$$

Fix $a\in\{0,\ldots,N-1\}$, write $b=N-1-a$, and let $\Sigma_a$ consist of those $s$ for which $p_s\ne0$ is the unique nonzero coefficient from $s-b$ through $s+a$. Thus $B=\sum_a|\Sigma_a|$. For $s\in\Sigma_a$ let $P_s=\sum_{j\ge s}p_j Z^j$. We have
$$
       (Q D-R)P_s=p_s Z^s U_s,\qquad
                U_s=sQ_{\le a}-R_{\le a}.                         \tag{6}
$$
In fact the omitted terms have exponents at most $s-b-1$, so they can only affect exponents up to $s-b-1+N=s+a$. Through that degree only $p_s Z^s$ in $P_s$ contributes.

**Lemma 2.** Suppose $1\le L$, $L(L+1)\le n$, and for some $a$ at least $L+2$ distinct integers $s$ have $s,s+L\in\Sigma_a$. Then $2n\le N(l+1)$.

### 1.1. An identity in a free parameter

Write $X$ for a parameter and set $f_0(X)=1$, $f_j(X)=0$ for $j<0$ or $1\le j\le a$. For $a<j\le L$ use
$$
  f_j(X)=-\frac1{X+j}
        \sum_{i=1}^{N}\big((X+j-i)Q_i-R_i\big)f_{j-i}(X).
$$
Here $L>a$ by the hypotheses. At each of the indicated $s$ we have $f_j(s)=p_{s+j}/p_s$ for $0\le j\le L$. This follows from $Q DP=RP$, since $j-i\ge-b$ in the recurrence. Induction gives a representation of $f_j$ with denominator $\prod_{v=1}^j(X+v)$ and numerator of degree at most $j$. In particular $f_L$ is not identically zero.

Let $\Psi_X(Z)=\sum_{j=0}^{L-1} f_j(X) Z^j$. Subtract (6) at $s+L$ from (6) at $s$ and divide by $p_sZ^s$. This gives, initially at $X=s$,
$$
            \big(Q(D+X)-R\big)\Psi_X
                        =U_X-Z^L f_L(X) U_{X+L}.                  \tag{7}
$$
After multiplication by $\prod_{v=1}^L(X+v)$ every coefficient in this equality is a polynomial of degree at most $L+1$ in $X$. Thus (7) holds identically.

### 1.2. Residues at the roots

Define
$$
 \begin{split}
       V&= Q_{\le a}(DQ+R)-Q(DQ_{\le a}+R_{\le a}),\\
       F&= V/(Q^2P).
 \end{split}
$$
We have $Z^{a+1}\mid V$ and $\deg V\le N+a$. The polynomial $V$ is nonzero. Indeed $R(z)=m_z DQ(z)$ at every root of $P$, so
$$
                  V(z)=(1+m_z)DQ(z)Q_{\le a}(z).
$$
The polynomial $Q_{\le a}$ is nonzero of degree less than $N$. Consequently if $v_z=\operatorname{ord}_z V$, then
$$
                           \sum_z v_z\le N-1.                     \tag{8}
$$

For nonnegative integers $s$, multiplying the left side of (7) by $Z^{s-1}/(QP)$ at $X=s$ gives the derivative of $Z^s\Psi_s/P$. We also have
$$
 \frac{Z^{s-1}U_s}{QP}
        =\frac{d}{dZ}\left(\frac{Z^s Q_{\le a}}{QP}\right)+Z^{s-1} F .
$$
Derivatives have zero residue. For each root $z$ write
$$
            \operatorname{Res}_{Z=z} Z^{s-1} F(Z)= z^s W_z(s).
$$
Here and below the residue denotes the coefficient of $(Z-z)^{-1}$. The function $W_z(s)$ is polynomial in $s$. A term $c_j/(Z-z)^j$ of the principal part of $F$ contributes $c_j z^{-j}\binom{s-1}{j-1}$. Thus $W_z$ vanishes identically exactly when $v_z\ge m_z+2$. Otherwise its degree is $m_z+1-v_z$. In the latter case call $z$ active. At least one root is active by (8).

Taking residues in (7) now gives a rational identity in $X$,
$$
                     W_z(X)= f_L(X) z^L W_z(X+L).                 \tag{9}
$$
It holds first at all nonnegative integers, where the denominators do not vanish. For two active roots $z,w$, cross multiplication and comparison of leading coefficients show $z^L=w^L$. The quotient $W_z/W_w$ is then a rational function of period $L$, hence constant. Indeed a pole would have infinitely many translates, and a periodic polynomial is constant in characteristic zero.

Let $h$ be the number of active roots. All their polynomials $W_z$ are nonzero multiples $c_z W$ of a common polynomial of degree $M$. In particular
$$
 n=h(M-1)+E,\qquad
 E=\sum_{z\ {\rm active}}v_z+\sum_{z\ {\rm inactive}}m_z
                 \le N-1-2(N-h)\le h-1.                           \tag{10}
$$
Since $n\ge N$ and $E<h$, we have $M\ge2$.


### 1.3. The active roots form a regular polygon

Fix one active root $z_0$. Set
$$
         G_s=\sum_{z\ {\rm active}} c_z(z/z_0)^s
                          \qquad (s\in\mathbb Z).
$$
By (9) this sequence has period $L$, possibly nonminimal. It cannot have $h$ consecutive zeros, by the Vandermonde determinant of the $h$ distinct nonzero bases and the nonzero coefficients. Write $g$ for its number of nonzero entries in a period of length $L$. Then $gh\ge L$ by the cyclic gaps between nonzero entries.

For every integer $-a\le s<n+N-a$, the rational function $Z^{s-1}F$ has no pole at zero and is $O(Z^{-2})$ at infinity, by the two degree properties of $V$. Thus the sum of its finite residues is zero. This elementary identity also follows by comparing the coefficient of $Z^{-1}$ in its partial fraction expansion at infinity. The residue formula above is valid for negative $s$ as well, by the binomial expansion at $z\ne0$. Hence
$$
                      W(s)G_s=0\qquad (-a\le s<n+N-a).
$$
There are $n+N$ consecutive integers here, so $M\ge g\lfloor(n+N)/L\rfloor$. If $gh\ge L+1$, then (10) gives
$$
      n+h\ge hM\ge (L+1)\left\lfloor\frac{n+N}{L}\right\rfloor
                >(L+1)\left(\frac{n+N}{L}-1\right)\ge n+N,
$$
where the last inequality uses $n\ge L(L+1)$. This contradicts $h\le N$. Therefore $gh=L$. Every cyclic gap must be exactly $h$. There is some $s_0$ such that $G_s$ is supported on $s\equiv s_0\bmod h$.

Let $\omega$ be a primitive $h$th root of unity. Then $\omega^s G_s=\omega^{s_0}G_s$ for all integers $s$. Independence of the distinct exponential sequences by Vandermonde implies that multiplying the bases by $\omega$ preserves their set. There are $h$ bases, so the active roots form a single orbit under this multiplication. By (10) we obtain
$$
                 P(Z)=A(Z)\big(1-(Z/z_0)^h\big)^{M-1},
                       \qquad \deg A=E<h .
$$
If $h>1$ the gcd hypothesis implies $A$ is nonconstant, and $A(0)\ne0$. Its terms have distinct exponents modulo $h$. Thus $l+1\ge2M$ and $2n<2hM\le N(l+1)$. If $h=1$, then $E=0$, $N=1$, and the simple root assumption gives $n=l=1$. This proves Lemma 2. $\square$

### 1.4. Counting gaps between windows

For $n\ge2$ take $J=\lfloor n^{1/3}\rfloor$, so $J(J+1)\le n$. If the conclusion of Lemma 2 holds, (1) follows. Otherwise for each $1\le L\le J$ there are at most $L+1$ successive pairs at distance $L$ in the increasing list $\Sigma_a$. There are at most $n/(J+1)$ larger gaps. Thus
$$
               |\Sigma_a|\le 1+\frac{n}{J+1}+\frac{J(J+3)}2
                         \le 4n^{2/3}.
$$
Sum over the $N$ phases $a$ and use (5) to get (1). The case $n=1$ is immediate.

## 2. Products of multiple roots

We include the interpolation argument to make subsequent estimates self-contained. For a root $z$, put
$$
       u_z=m_z-l/2,\quad D_i=\prod_{j\ne i}(e_i-e_j),\qquad
               A_z(e_i)=\frac{D_i c_i z^{e_i}}{D_0 c_0},
$$
where $A_z$ is obtained by interpolation of degree at most $l$. Each $A_z$ has constant term one. The partial fraction identity
$$
          \frac{D_0 c_0 A_z(X)}{\prod_i(X-e_i)}
                    =\sum_i\frac{c_i z^{e_i}}{X-e_i}
$$
gives $\deg A_z=l-m_z$ by expanding at infinity. In fact the coefficient at $X^{-1-j}$ on the right is $D^jP(z)$, which first becomes nonzero at $j=m_z$. In particular $m_z\le l$ and $n\le Nl$. The $A_z$ are distinct since the positive exponents have gcd one.

For $u_z,u_w>0$ the product $A_z A_w$ has degree less than $l$. Applying the same interpolation identity to
$$
                          J(Z)=\sum_i D_i c_i^2 Z^{e_i}
$$
at $zw$ shows that $zw$ has multiplicity exactly $u_z+u_w$ in $J$, with normalized interpolant $A_z A_w$. In particular distinct polynomial products give distinct products of roots.

Factor all the $A_z$ into linear factors of constant term one. Index by a common list of these factors and let $\mathbf a_z$ be the vector of multiplicities of the factors in $A_z$. For $x>0$ set
$$
    \mathcal A_x=\{\mathbf a_z:u_z\ge x\},\qquad
    U=\sum_z (u_z)_+,\qquad V_*=\sum_z(-u_z)_+,\qquad
    u_*=\max_z(u_z)_+ .
$$
The notation $S+S$ for a finite set of vectors means all pair sums, including doubles. The product count gives
$$
             n\ge 2\int_0^{u_*}|\mathcal A_x+\mathcal A_x|\,dx,
      \qquad U=\int_0^{u_*}|\mathcal A_x|\,dx=n-lN/2+V_* .      \tag{11}
$$
Indeed a sum of vectors included at level $x$ gives a root of $J$ of multiplicity at least $2x$. All the integrands are step functions. Since $|\mathcal A+\mathcal A|\ge2|\mathcal A|-1$ for nonempty sets by ordering the vectors lexicographically and taking consecutive pair sums and doubles, we recover
$$
            n\ge4U-l,\qquad
            3n\le2lN+l-4V_* .                                    \tag{12}
$$
This is the general product bound of RP, §1.

We also use the following elementary dimension bound, often called Freiman's dimension lemma. If a finite set $\mathcal A$ spans an affine space of dimension at least $d\ge1$, then
$$
                   |\mathcal A+\mathcal A|\ge
                           (d+1)|\mathcal A|-\binom{d+1}2 .     \tag{13}
$$
Project linearly to $\mathbb R^d$ with distinct images and full affine span. Triangulate the convex hull using all these points as vertices. One can start with any $d$-simplex and add the remaining points successively. An exterior point cones off the strictly visible boundary facets and adds at least $d$ edges. A point inside the current hull lies in the relative interior of a face of the triangulation. Subdivide that face and all incident simplices by joining the point to the opposite faces. In one containing $d$-simplex the point acquires $d+1$ incident edges, and at most one old edge is lost, when the subdivided face was an edge. This gives at least $d|\mathcal A|-\binom{d+1}2$ edges. Midpoints of distinct edges are distinct and different from every vertex. Counting these and the vertices proves (13).


## 3. Separation of the interpolants over the rationals

From now on suppose $P$ has rational coefficients and put
$$
                           L_N=4\log N+10 .
$$

**Lemma 3.** Suppose $\lambda\ne0,1$ is algebraic of degree at most $A\ge1$. Let $U_0,V_0$ be nonzero polynomials with algebraic coefficients such that $V_0(e_i)\ne0$ and $U_0(e_i)/V_0(e_i)=\lambda^{e_i}$ for every $i$. Write $b=\deg U_0+\deg V_0$. Then
$$
             l/b\le A\max\{L_N,\,2+2\log A\}.                   \tag{14}
$$
If the degree is at most two, the stronger bound $b\ge l/L_N$ holds.

*Proof.* The gcd hypothesis and $\lambda\ne1$ rule out a constant ratio. We may assume $2b<l$.
If $|\lambda|\ne1$, let $\alpha=2\ln|\lambda|$ with $\ln$ the natural logarithm. The function
$$
           U_0(X)\overline{U_0}(X)
                      -\exp(\alpha X)V_0(X)\overline{V_0}(X)
$$
vanishes at the $l+1$ real nodes. Here the bar conjugates coefficients. After $2\deg U_0+1$ differentiations the result is an exponential times a nonzero polynomial of degree $2\deg V_0$, with at least $l-2\deg U_0$ distinct real zeros by Rolle's theorem. This contradicts $2b<l$. Applying the argument after every field embedding shows that all conjugates of $\lambda$ have modulus one. Each embedding of $\mathbb Q(\lambda)$ extends to the field of all coefficients in this interpolation, preserving degrees and the displayed identities.

If $\lambda$ is a root of unity of order $q$, every residue class of the $e_i$ modulo $q$ contains at most $b$ nodes. Indeed $U_0-\lambda^j V_0$ is a nonzero polynomial for every $j$. Thus $l+1\le qb$. We have $q\le2A^2$ since the Euler totient satisfies $\varphi(q)\ge\sqrt{q/2}$ and the degree of a primitive $q$th root is $\varphi(q)$. The totient bound follows by multiplying the prime power factors for $\varphi(q)^2/q$, which are at least one except possibly for the prime two. For the $r$ distinct prime divisors $p_1<\cdots<p_r$ of $q$, use $p_i\ge i+1$ to obtain
$$
        q/\varphi(q)=\prod_i p_i/(p_i-1)
              \le r+1\le 1+\log q\le2+2\log A .
$$
This proves (14). For degree at most two the bound $q\le8$ suffices.

Otherwise some extension of a prime valuation satisfies $|\nu_p(\lambda)|\ge1/A$ in the normalization $\nu_p(p)=1$. Indeed if all such valuations were zero, $\lambda$ would be an algebraic integer. This follows also by taking the elementary symmetric functions of its conjugates. All positive powers of $\lambda$ would then be algebraic integers of bounded degree with all conjugates on the unit circle. Their monic minimal polynomials have bounded integer coefficients, forcing a repetition and making $\lambda$ a root of unity. For a nonzero valuation, its denominator is at most the degree of $\lambda$, by taking two terms of equal least valuation in its minimal polynomial. In degree at most two we may take $|\nu_p(\lambda)|\ge1$. In fact $\lambda$ must then be nonreal quadratic and $\lambda+\lambda^{-1}$ is rational. At a place with $\nu_p(\lambda)\ne0$ the valuation of this trace is $-|\nu_p(\lambda)|$.

Extend this valuation to a splitting field of $U_0 V_0$. Each linear factor yields a term $\nu_p(e_i-\xi)$ in the evaluation, with a fixed scalar absorbed into a constant. Nonintegral $\xi$ contribute a constant. For each integral $\xi$ discard one node $e_*$ where $\nu_p(e_*-\xi)$ is largest. On the other nodes
$$
                        0\le \nu_p(e_i-\xi)\le\nu_p(e_i-e_*) .
$$
The sum of the right side over them is at most
$$
          \sum_{j\ge1}\min(l,\lfloor n/p^j\rfloor)
                 \le l\big(\log(n/l)+2\big)\le l(\log N+2).       \tag{15}
$$
For the first bound, count the other integers congruent to the selected node in $[0,n]$ modulo $p^j$. For the second, split the sum at $\lfloor\log_p(n/l)\rfloor$ and use a geometric series.

After at most $b$ discards there are at least $m=l+1-b$ distinct integer nodes left. Summing the triangle inequality in the valuation identity gives a real $c$ with
$$
     |\nu_p(\lambda)|\sum_{\rm left}|e_i-c|
                        \le b l(\log N+2).
$$
Here $c$ is the fixed valuation contribution divided by $\nu_p(\lambda)$. For $m$ distinct integers the sum of distances to any center is at least $\lfloor m^2/4\rfloor$, by pairing the extremes, hence at least $(l-b)^2/4$. It follows that
$$
       (l-b)^2\le4A b l(\log N+2),\qquad l/b\le A L_N .
$$
For degree at most two we can use one in place of $A$ in these last two inequalities. This proves both assertions of the lemma. $\square$

## 4. A bound from the dimension of a level set

Fix an integer $2\le d\le 2\log N+4$ and set
$$
       D_d=2(2^{d-1}-1),\qquad
        K_d(N)=(1+2D_d L_N)^{d-1}.
$$
For every $x>0$, if $\mathcal A_x$ has affine dimension less than $d$, then
$$
                            |\mathcal A_x|\le K_d(N).              \tag{16}
$$

To prove this, take a set of dimension $1\le j<d$. The Galois group of a common finite normal extension acts by permutation on the linear factors of the normalized interpolants. It preserves $\mathcal A_x$ since multiplicities are invariant. Let $\Lambda$ be the additive group generated by all differences of vectors of $\mathcal A_x$. This lattice has rank $j$ since its generators are integer vectors of real rank $j$.

Choose a nonzero vector $v\in\Lambda$ of least $\ell^1$ norm $b$, and among those one of least Euclidean norm. The Galois orbit of $v$ has at most $2(2^j-1)$ elements. In fact no orbit vector is zero modulo $2\Lambda$ by minimality. If two distinct orbit vectors in the same class are not opposites, their midpoint is a nonzero lattice vector of $\ell^1$ norm at most $b$ and strictly smaller Euclidean norm. This contradicts our choice.

Write $L_i$ for the linear factors in the common list. Form the rational function $U_0/V_0=\prod_i L_i^{v_i}$, using the positive coordinates for the numerator and the negative coordinates for the denominator. It has total degree $b$ in the sense of Lemma 3. Since $v$ is an integral sum of differences of factor vectors, this function is a product of ratios of normalized interpolants. Consequently its values at $e_i$ are $\lambda^{e_i}$ for some nonzero algebraic number $\lambda$, obtained as the product of the matching ratios of roots. No factor in the common list vanishes at a node. The gcd assumption determines $\lambda$ uniquely from these values. As $b$ is at most the diameter of $\mathcal A_x$, it is less than $l$. Thus $\lambda\ne1$, since otherwise $U_0-V_0$ would vanish on all the nodes despite being nonzero of degree less than $l$. A Galois automorphism fixing $v$ fixes the rational function and hence $\lambda$. Its degree is therefore at most $D_d$.

We have $2+2\log D_d\le2+2d\le L_N$. By (14), $b\ge l/(D_d L_N)$. Every two distinct vectors of the level set are separated by at least this distance in the $\ell^1$ norm. Their diameter is at most $l$ since the degrees are less than $l/2$. In their affine span place open balls of half the separation around them. These disjoint balls lie in one ball of radius $l$ plus half the separation. The volume comparison in dimension $j$ gives (16), including the immediate singleton case.

At levels of dimension at least $d$ use (13), and at the others use (16). Thus uniformly
$$
 |\mathcal A_x+\mathcal A_x|\ \ge\
  (d+1)|\mathcal A_x|-\binom{d+1}2-(d+1)K_d(N).
$$
Since $u_*\le l/2$, (11) gives
$$
               (2d+1)n\le (d+1)lN
                    +l\left(\binom{d+1}2+(d+1)K_d(N)\right).     \tag{17}
$$

Write $B_0=\log N\ge64$ and choose $d=1+\lfloor\sqrt{B_0}/2\rfloor$. Then $K_d(N)\le N^{9/10}$. In fact $\log(5L_N)\le(13/10)\sqrt{B_0}$, by checking the left endpoint and the derivatives. At the endpoint use $5L_N=1330<2^{10}(13/10)<2^{10+2/5}$. Since $D_d\le2^d$ this gives
$$
 \log K_d(N)\le(d-1)^2+(d-1)\log(5L_N)
             \le B_0/4+13B_0/20=9B_0/10 .
$$
Dividing (17) by $(2d+1)lN$ yields
$$
      \frac{n}{Nl}\le\frac12+\frac1{4d+2}
                    +\frac{d+1}{2d+1}\left(N^{-1/10}+\frac{d}{2N}\right)
          \le\frac12+\left(\frac12+\frac1{10}\right)B_0^{-1/2}.
$$
For the last step use $d>\sqrt{B_0}/2$, $(d+1)/(2d+1)\le3/5$ and $\sqrt{B_0}\,2^{-B_0/10}\le1/8$ for $B_0\ge64$. Also $d\sqrt{B_0}/(2N)\le B_0/(2N)\le1/32$. This proves (2).


## 5. An estimate uniform in the small dimensions

We sharpen the use of (13) for $d=2$. If some $\mathcal A_x$ with $r\ge3$ members is collinear, the action of the Galois group on it has order at most two. Indeed the affine action on the line must preserve its two extreme points as a set. All the ratios of roots in this level have degree at most two, so any two different vectors are at distance at least $l/L_N$ by Lemma 3.

In this collinear set the sum of the distances between consecutive vectors in their order on the line is the diameter. It is strictly below $l$ since each vector has $\ell^1$ norm less than $l/2$. Some pair thus has distance $b<l/2$. Write $U_0/V_0$ for the reduced quotient of the two normalized interpolants. The Rolle argument of Lemma 3 gives $|\lambda|=1$ for this pair. The two polynomials $U_0\overline U_0,V_0\overline V_0$ agree on $l+1$ nodes and have degrees less than $l$, so their degrees coincide. Thus the sum of the factor coordinates is the same at two distinct points, hence on the whole line.

In particular all $r$ roots have the same $u_z$, necessarily $u_*$. Every collinear level of size at least three must be exactly this set of roots of maximum multiplicity. Write $\alpha=u_*/l$. The diameter bound is now $l(1-2\alpha)$, and the separation gives
$$
                         r\le 1+L_N(1-2\alpha).
$$
At such a level $|\mathcal A_x+\mathcal A_x|\ge2r-1=3r-(r+1)$. At the other levels the bound $3|\mathcal A_x|-3$ follows from (13) or the cases of size at most two. In (11) the total loss from $6U$ is at most
$$
        2u_*(r+1)
          \le l \max_{0\le y\le1} y\big(2+L_N(1-y)\big)
          =l\big(L_N/4+1+1/L_N\big).
$$
In the absence of a collinear level of size at least three the loss is at most $6u_*\le3l$. Consequently in all cases
$$
     n\ge6U-l(\log N+18/5),\qquad
     5n\le 3lN+l(\log N+18/5)-6V_* .                              \tag{18}
$$

Suppose now $k\ge7$, $l\le k$, and impose the simple root conditions of part 3. If $n\le2N$, the bound $n\le13kN/20$ is immediate. Assume $n>2N$, so $l\ge3$ and there is a root of multiplicity at least three. If $N\le2$, we must have $N=2$ and $l<k$, so $n\le l+1\le k$. For $3\le N\le20$ we claim $3n\le2kN-k$. In (12) the correction $l-4V_*$ is at most $4-l$ if $l<k$, and at most $8-3l\le-k$ when $l=k$. If $l<k$, then
$$
         2(k-l)N+l-4\ge 6(k-l)+l-4\ge k
$$
as $k-l\ge1$. Thus $3n\le2kN-k$, giving $n/(kN)\le2/3-1/(3N)\le13/20$.


For $N\ge20$ we have $\log N+3/5\le N/4$. This holds at twenty since $20^5<2^{22}$, and the right side has greater derivative thereafter. For $l<k$, (18) gives
$$
             5n\le 3lN+l(\log N+3/5)+6
                         \le 13lN/4+6\le13kN/4 .
$$
For $l=k$ we have $V_*\ge l-2$, so (18) gives the same bound without the extra six, since $3l\ge12$. This proves the $13/20$ assertion of (4).

## 6. Combining the estimates

For $k\ge2^{44}$ and $l\le k$, put $B_1=\log k$. We show
$$
                          \frac n{Nk}\le\frac12+B_1^{-1/2}.       \tag{19}
$$
Only the single simple root assumption is needed for this assertion.

For $44\le B_1<160$, first suppose $N< k^{1/3}$. Since $n\le Nk$, (1) gives
$$
                \frac n{Nk}\le\frac12+2n^{2/3}/k
                          \le\frac12+2k^{-1/9}
                          \le\frac12+B_1^{-1/2}.
$$
In the complementary case $B_0=\log N\ge B_1/3$, use the following two bounds.

* For $44\le B_1<90$ we have $B_0\ge14$. By (18),
  $$
       \frac n{Nk}\le\frac35+\frac{B_0+18/5}{5N}
          \le\frac35+\frac1{1000}<\frac12+\frac1{\sqrt{90}} .
  $$
* For $90\le B_1<160$ we have $B_0\ge30$. In (17) take $d=3$, giving $D_3=6$ and
  $$
      \frac n{Nk}\le\frac47+\frac{4(1+12L_N)^2+6}{7N}
                 \le\frac47+\frac1{500}<\frac12+\frac1{\sqrt{160}} .
  $$
  Both error terms decrease in $B_0$ on the indicated ranges, so the bounds follow at their left endpoints.

For $B_1\ge160$ and $N<k^{2/5}$ use (1) to obtain the error $2k^{-1/15}\le B_1^{-1/2}$. In both uses of (1) the last scalar inequality holds at the left endpoint and the exponential term decreases faster thereafter. For $N\ge k^{2/5}$ we have $B_0\ge64$, and (2) gives the error $(3/5)\sqrt{5/2}\,B_1^{-1/2}\le B_1^{-1/2}$.

This proves (19), and (3) follows by taking $k=l$. For $7\le k<2^{44}$ use $3/20<44^{-1/2}$. Together with Section 5 this proves (4) and completes the proof of Theorem 1. $\square$

## 7. Application to runs and the scope of the result

For a first visit with $k$ odd runs, the polynomial in any nonnegative integral direction of the zero lengths has rational coefficients, a nonzero constant, degree equal to the sum of the increments and at most $k+1$ terms. A simple root is ensured by [the simple-root lemma for increasing zero lengths](run-prime-support.md#3-a-simple-root-in-every-direction-of-increasing-zero-lengths). When all $k+1$ terms occur, the polynomial has positive constant and leading coefficients and all interior coefficients are negative. If some root has multiplicity at least three, [the sector argument in RP, §3](run-root-products.md#3-counting-double-roots-in-the-four-term-case) shows that it has two simple positive roots. These facts supply exactly the hypotheses of (4) after removing the common divisor of the exponents.

Consequently in [RP, (1)](run-root-products.md) for $k\ge7$ one may use
$$
                      c_k=k\left(\frac12+
                              \min\left\{\frac3{20},(\log k)^{-1/2}\right\}\right).
$$
This improvement to the radical inequality is conditional on the same unverified arithmetic input V as in RP. The descent there only uses a bound on the degree divided by the number of distinct roots, with an arbitrarily small tolerance. One may take an upper rational approximation to $c_k$ within half the prescribed tolerance before the rational linear programs. Neither the constants of the descent nor the resulting height thresholds are claimed to be uniform in $k$. The purely polynomial estimates (1)–(4) use no height conjecture.

## References and status

* [Products of multiple roots and prime divisors of starts with few odd runs](run-root-products.md), for the motivating product argument and the conditional arithmetic application.
* [Simple prime divisors of Collatz starts with a bounded number of runs](run-prime-support.md), Lemma 2, for the existence of a simple root in the application.
* The dimension inequality (13) is the classical dimension lemma of G. A. Freiman, [*Foundations of a Structural Theory of Set Addition*](https://doi.org/10.1090/mmono/037), Translations of Mathematical Monographs **37**, American Mathematical Society. A triangulation proof is included above.

This is a research manuscript pending independent review. No computation or enumeration is required in the proof.

The [inertia argument](sparse-root-inertia.md) improves the separation
estimate over $\mathbb Q$. The [valuation tree](sparse-root-tree.md)
works over $\mathbb C$. With the [local zero bound](sparse-root-local.md),
[uniform interpolation, Theorem 2](sparse-root-uniform.md) gives an error
of at most $N^{-1/9}/2$ over $\mathbb C$ even without a simple root.
When $S\ge1$ and $l\le k$, combination with (1) here gives
$n/(Nk)\le1/2+(64/k)^{1/21}/2$.

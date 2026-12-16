# Isolated coefficients and mean root multiplicity of sparse polynomials

Let
$$
        P(Z)=\sum_{i=0}^l c_i Z^{e_i}=\sum_{j=0}^n p_jZ^j,
        \qquad c_i\in\mathbb C^\times,\qquad
        0=e_0<\cdots<e_l=n,\qquad \gcd(e_1,\ldots,e_l)=1 .
$$
Write $N$ for the number of distinct complex roots of $P$. This note sharpens the window estimate in [SM, §1](sparse-root-mean.md) in two ways. A converse to the residue test removes the restriction on the distance between two windows. A denominator count uses only the nonzero rational functions in a recurrence. We give the full argument.

**Theorem 1.** If $N\ge2$, then for every integer $T\ge1$,
$$
             \frac{2n}N\le l+\frac lT+\frac{T^2+6T-1}{6}.        \tag{1}
$$
In particular, for $l\le k$,
$$
            \frac{n}{Nk}\le\frac12+
                 \frac1{2T}+\frac{T^2+6T-1}{12k}
                 =\frac12+\frac{3^{2/3}}4 k^{-1/3}
                                  +O(k^{-2/3})                    \tag{2}
$$
when the equality on the right uses $T=\lceil(3k)^{1/3}\rceil$. If $P$ has a simple root the conclusion holds also for $N=1$, as then $n=l=1$. An initial common divisor of the exponents can be removed without changing the mean multiplicity $n/N$ or the presence of a simple root. In the absence of a simple root the hypothesis on $N$ concerns the polynomial after this division.

The result is unconditional and independent of the degrees or heights of the coefficients. For general polynomials with a simple root the limiting coefficient $1/2$ is attained as a limit by $(1+Z)(1-2Z^h)^m$, where $h,m$ both tend to infinity and $l=k$. The order of the error in (2) is not claimed to be sharp.

## 1. The differential recurrence

Put $D=Z\,d/dZ$ and let
$$
                  Q=\prod_{P(z)=0}(1-Z/z),\qquad R=Q\,DP/P .
$$
Both are polynomials of degree $N$. At a root $z$ of multiplicity $m_z$, one has $R(z)=m_z DQ(z)$. Write subscripts for coefficients, and use $Q_{\le a},R_{\le a}$ for truncations through degree $a$. We have $Q_0=1$, $R_0=0$, $R_N=nQ_N$.

Every gap between consecutive nonzero coefficients of $P$ is at most $N$. Otherwise at the index $s$ below that gap the coefficient of $Z^{s+N}$ in $Q DP-RP$ would be $(s-n)Q_N p_s\ne0$. Extend $p_j$ by zero outside $[0,n]$. Each of the $n+N$ windows of $N$ consecutive indices starting at $1-N,\ldots,n$ contains a nonzero coefficient. Each nonzero coefficient occurs in exactly $N$ windows.

For $0\le a<N$ set $b=N-1-a$. Let $\Sigma_a$ consist of the indices $s$ of nonzero coefficients that are the only nonzero coefficient on $[s-b,s+a]$. Put $r_a=\max(0,|\Sigma_a|-1)$. Counting windows with one nonzero coefficient and using at least two entries in each of the others gives
$$
          2(n+N)-N(l+1)\le\sum_{a=0}^{N-1}|\Sigma_a|
                              \le N+\sum_{a=0}^{N-1}r_a .          \tag{3}
$$

Fix a phase $a$. At each $s\in\Sigma_a$ put $P_s=\sum_{j\ge s}p_jZ^j$. Then
$$
            (Q D-R)P_s=p_s Z^s U_s,\qquad
                         U_X=X Q_{\le a}-R_{\le a}.                \tag{4}
$$
Indeed $P-P_s$ has degree at most $s-b-1$, so $(Q D-R)P_s$ has degree at most $s+a$ by the equation for $P$. Through that degree only $p_s Z^s$ contributes to the left side of (4).

## 2. A residue test in both directions

Define
$$
       V=Q_{\le a}(DQ+R)-Q(DQ_{\le a}+R_{\le a}),\qquad
                               F=\frac{V}{Q^2 P}.
$$
One has $Z^{a+1}\mid V$ and $\deg V\le N+a$ by truncation. Moreover
$$
                  V(z)=(1+m_z)DQ(z)Q_{\le a}(z)
$$
at the roots of $P$. Since $Q_{\le a}$ is nonzero of degree less than $N$, this proves $V\ne0$. In particular for $v_z=\operatorname{ord}_z V$ we have
$$
                                  \sum_z v_z\le N-1 .              \tag{5}
$$

For each root $z$ define a polynomial $W_z$ by
$$
                 \operatorname{Res}_{Z=z} Z^{s-1}F(Z)=z^s W_z(s)
                                              \quad(s\in\mathbb Z).
$$
A term $c_j/(Z-z)^j$ of the principal part contributes $c_j z^{-j}\binom{s-1}{j-1}$ to $W_z(s)$. This holds also for negative $s$. Call $z$ active if $W_z\ne0$. Equivalently $v_z<m_z+2$, and for an active root $\deg W_z=m_z+1-v_z$. There is at least one active root by (5).

**Lemma 2.** For every integer $s$ in the interval
$$
                             -a\le s<n+N-a
$$
the following conditions are equivalent.
1. $s\in\Sigma_a$.
2. $W_z(s)=0$ for all roots $z$.

*Proof.* Use the identity
$$
   \frac{Z^{s-1} U_s}{QP}=
       \frac{d}{dZ}\left(\frac{Z^s Q_{\le a}}{QP}\right)+Z^{s-1} F .
                                                                    \tag{6}
$$
For $s\in\Sigma_a$ the left side equals $(P_s/P)'/p_s$ by (4), hence has zero residues.

Conversely suppose all the indicated values of $W_z$ vanish. By (6), the left side of (6) has zero residues at the roots of $P$. At the origin it differs from $(Z^s/P)'$ by $O(Z^{s+a})$, regular since $s\ge-a$. Thus it has zero residue at zero as well. These are all the possible finite poles. Integrating the partial fractions therefore gives a rational primitive $B_s$, and we can choose its constant so that
$$
             B_s=\frac{Z^s}{P}+O(Z^{s+a+1})\quad(Z\to0).
$$
At every root $z$ the pole order of the integrand is at most $m_z+1$, hence that of $B_s$ is at most $m_z$. Thus $H_s=P B_s$ is a Laurent polynomial. At infinity the integrand is $O(Z^{s+a-N-n-1})=O(Z^{-2})$, so for a constant $C_s$,
$$
   \begin{aligned}
       H_s&=Z^s+O(Z^{s+a+1}) &&(Z\to0),\\
       H_s&=C_s P+O(Z^{s+a-N})=C_s P+O(Z^{s-b-1}) &&(Z\to\infty).
   \end{aligned}
$$
Comparing Laurent coefficients for $s-b\le j\le s+a$ gives $C_s p_j=1$ at $j=s$ and zero elsewhere. In particular $0\le s\le n$ and $s\in\Sigma_a$. This proves the lemma. $\square$

### 2.1. Proportional residue polynomials

**Lemma 3.** If all the nonzero $W_z$ are proportional, then $N=1$.

*Proof.* Let $h$ be the number of active roots, and write $W_z=c_z^* W$ for those roots, with $\deg W=M$. Then
$$
      n=h(M-1)+E,\qquad
      E=\sum_{z\ {\rm active}}v_z+\sum_{z\ {\rm inactive}}m_z\ge0. \tag{7}
$$
For every integer $s$ in $I=[-a,n+N-a)$ the rational function $Z^{s-1} F$ is regular at zero and is $O(Z^{-2})$ at infinity by the degree properties of $V$. Its finite residues sum to zero. Thus
$$
                     W(s)G_s=0,\qquad
              G_s=\sum_{z\ {\rm active}}c_z^*z^s .
$$
The sequence $G_s$ cannot have $h$ consecutive zeros by the Vandermonde determinant of its distinct nonzero bases. By Lemma 2 every nonzero term of $G_s$ in $I$ has index in $\Sigma_a$.

Let $\mathcal S=\{s\in I\cap\mathbb Z:G_s\ne0\}$. Its first member is at most $-a+h-1\le b$, so it must be zero. Any positive such index has $p_0\ne0$ in its isolation window. Its last member is at least $n+N-a-h\ge n-a$, so it must be $n$ by the same argument with $p_n$. Two consecutive members have gap at most $h\le N$. If a nonzero coefficient lay strictly between them, the gap would be at least $(a+1)+(b+1)=N+1$. It follows that $\mathcal S$ is the full support of $P$.

In particular $l+1=|\mathcal S|\le M$ since $W$ vanishes there, and $n\le hl$ by the gaps. Equation (7) forces equality, $E=0$ and every gap equal to $h$. Since the exponents have gcd one we have $h=1$, and $E=0$ implies there are no inactive roots. Thus $N=1$. $\square$


## 3. Counting only the nonzero rational functions in the recurrence

Use an indeterminate $X$ and let $f_0=1$, $f_j=0$ for $j<0$ and $1\le j\le a$. For $j>a$ define
$$
            f_j(X)=-\frac1{X+j}
              \sum_{i=1}^N\big((X+j-i)Q_i-R_i\big) f_{j-i}(X).     \tag{8}
$$
For each $s\in\Sigma_a$,
$$
                         f_j(s)=p_{s+j}/p_s\qquad(j\ge0).
$$
Indeed the original recurrence gives this for $j>a$, since the smallest index $j-i$ used there is at least $-b$, and the intervening negative indices have zero coefficients. The only possible poles of $f_j$ are at negative integers.

In the list $1\le j\le n$ keep only indices where $f_j$ is not identically zero, writing these indices in increasing order as $j_1,j_2,\ldots$. For
$$
                                B_v(X)=\prod_{i=1}^v(X+j_i),
$$
the product $B_v f_j$ is a polynomial of degree at most $v$ for every $0\le j\le j_v$. This follows by induction. A zero rational function needs no denominator, and at $j_v$ the denominator $B_{v-1}$ clears every earlier rational function in (8). Multiplication by the linear coefficients in (8) raises the numerator degree by at most one. Thus in particular $f_{j_v}$ vanishes at no more than $v$ distinct nonnegative integers.

**Lemma 4.** Suppose $N\ge2$ and $L=j_v$. At most $v+1$ integers $s$ have $s,s+L\in\Sigma_a$.

*Proof.* Set $\Psi_X=\sum_{j=0}^{L-1} f_j(X)Z^j$. For every such pair, subtract (4) at $s+L$ from (4) at $s$ and divide by $p_s Z^s$. This yields, at $X=s$,
$$
                  (Q(D+X)-R)\Psi_X
                     =U_X-Z^L f_L(X) U_{X+L}.                    \tag{9}
$$
After multiplication by $B_v$ each coefficient has degree at most $v+1$ in $X$. If there were $v+2$ distinct pairs, (9) would be an identity.

For each nonnegative integer $u$ evaluate this identity at $X=u$ and multiply by $Z^{u-1}/(QP)$. The left side is $(Z^u\Psi_u/P)'$. Taking residues by (6) yields, first for all such $u$ and hence identically,
$$
                        W_z(X)=z^L f_L(X) W_z(X+L).
$$
For any two active roots $z,w$, comparison of leading coefficients after eliminating $f_L$ gives $z^L=w^L$. Thus the rational function $W_z/W_w$ is periodic of period $L>0$, so it is constant. A pole would give infinitely many poles and a nonconstant polynomial cannot have a nonzero period. All the active polynomials are proportional, contradicting Lemma 3. $\square$

## 4. Charging the successive gaps

Fix $a$ with at least two members of $\Sigma_a$ and write them in increasing order as $s_0<\cdots<s_r$ with $r=r_a$. For each $0\le i<r$, put $L_i=s_{i+1}-s_i$. Since $f_{L_i}(s_i)\ne0$ every $L_i$ occurs in the list of retained indices. Write $L_i=j_{v_i}$.

For each positive integer $u$, at least
$$
                          r-\sum_{v=1}^{u-1}(v+1)
$$
of the intervals $(s_i,s_{i+1}]$ have $v_i\ge u$, by Lemma 4. If the retained index $j_u$ exists, each such interval contains $s_i+j_u$, and at most $u$ of those positions have zero coefficient, by the numerator degree bound for $f_{j_u}$. If the index does not exist, the displayed lower bound is nonpositive. Thus for every $u$ we may charge at least
$$
                          r-\sum_{v=1}^{u-1}(v+1)-u
$$
nonzero coefficients to this rank, allowing a negative lower bound.

Different ranks give different positions in any given interval, and the intervals are disjoint. None of these positions is zero. There are only $l$ nonzero coefficients at positive positions. Consequently for every $T\ge1$,
$$
 \begin{aligned}
     l &\ge\sum_{u=1}^T\left(r-\sum_{v=1}^{u-1}(v+1)-u\right)\\
       &=Tr-\frac{T(T^2+6T-1)}6 .
 \end{aligned}
$$
The resulting bound $r_a\le l/T+(T^2+6T-1)/6$ also holds when $r_a=0$. Substitution in (3) gives (1). Use $l\le k$ and divide by $2k$ to obtain (2), with the asymptotic expression following from $T=(3k)^{1/3}+O(1)$. This proves Theorem 1. $\square$

## 5. Application and scope

Consider the shortcut Collatz map $T(2u)=u$, $T(2u+1)=3u+2$. If an odd $x>1$ first visits one with word $1^{a_1}0^{b_1}\cdots1^{a_k}0^{b_k}$, take $q=(x+1)/2^{a_1}$. In [SP, (2)](run-prime-support.md) replace each $2^{b_i}$ by $2^{b_i}Z^{r_i}$ for nonnegative integers $r_i$ of positive sum. Each resulting polynomial has nonzero constant, degree $\sum r_i$, at most $k+1$ terms and a simple root by SP, Lemma 2. Thus Theorem 1 applies after the gcd reduction.

For any positive integer $J$, this gives the additional coefficient
$$
              c_k=\frac{k}{2}+\frac{k}{2J}+\frac{J^2+6J-1}{12}
$$
in the radical inequality of [RP, (1)](run-root-products.md). Specifically, if $H_{\rm run}$ denotes the logarithmic projective height of the signed terms in the first line of SP, (2), then
$$
              H_{\rm run}\le(c_k+\epsilon)\ln\operatorname{rad}(6q)
                                       +O_{k,\epsilon}(1).
$$
This last assertion is **conditional on the unverified input V** of RP. It follows by using (2) with $T=J$ in the width comparison RP, §4, (17). The constants are effective under V for each fixed $k,J$ and rational $\epsilon>0$. No arithmetic uniformity in $k$ is asserted. One may choose $J=\lceil(3k)^{1/3}\rceil$ or minimize the displayed rational expression over positive integers, and take the minimum with other applicable coefficients.

## References and status

* [SM, Mean root multiplicity of a sparse polynomial with a simple root](sparse-root-mean.md), §1, for the original differential recurrence and window argument. This note supplies the converse to the residue test and counts nonzero recurrence entries.
* [SP, Simple prime divisors of Collatz starts with a bounded number of runs](run-prime-support.md), and [RP, Products of multiple roots and prime divisors of starts with few odd runs](run-root-products.md), for the motivating family and conditional transfer.

This is a research manuscript pending independent review. The polynomial argument requires no computation or arithmetic conjecture.

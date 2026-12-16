# Products of multiple roots and prime divisors of starts with few odd runs

This note concerns the shortcut map $T(2u)=u$, $T(2u+1)=3u+2$. Let an odd integer $x>1$ have a first visit to $1$ with input word
$$
      1^{a_1}0^{b_1}\cdots1^{a_k}0^{b_k},
                 \qquad a_i,b_i\ge1 .
$$
Put $d=\sum_i a_i$, $B=\sum_i b_i$, $t=d+B$, $q=(x+1)/2^{a_1}$, and use natural logarithms. Define
$$
 \begin{split}
     R(q)&=\log\operatorname{rad}(6q),\\
     R_1(q)&=\sum_{\substack{p>3\\\nu_p(q)=1}}\log p,\qquad
     E_2(q)=\sum_{p>3}(\nu_p(q)-2)_+\log p .
 \end{split}
$$
We use [Simple prime divisors of Collatz starts with a bounded number of runs](run-prime-support.md), abbreviated SP. The algebraic results and explicit family in this note are unconditional. The upper height estimates and resulting lower bounds for prime divisors use **V**, the effective truncated Vojta inequality specified in [the moving-frame estimate](vojta-moving-forms.md). Its source is a December 2026 manuscript whose proof and formal developments have not been checked here.

**Theorem 1, conditional on V.** For each fixed $k\ge3$ and every rational $\epsilon>0$ one has
$$
          H\le(c_k+\epsilon) R(q)+O_{k,\epsilon}(1),\qquad
          c_k=\frac{k}{2}\quad(3\le k\le6),\qquad
          c_k=\frac{2k}{3}\quad(k\ge7),                           \tag{1}
$$
where $H$ is the logarithmic projective height of the $2k$ terms of the first line of SP (2). At three runs one also has
$$
 \begin{split}
     d\log3+\nu_3(q)\log3+E_2(q)
                      &\le\epsilon\log q+O_{\epsilon}(1),\\
     R_1(q)&\ge(1/3-\epsilon)t\log2-O_{\epsilon}(1).
 \end{split}                                                       \tag{2}
$$
All the constants are effective under V. The coefficient $3/2$ in (1), the cap two and the coefficient $1/3$ in (2) are sharp, by the unconditional family in Section 5. We make no sharpness assertion for $k\ge4$.

**Further improvement for $k\ge7$.** Combining the descent below with [Mean root multiplicity of a sparse polynomial with a simple root, Theorem 1](sparse-root-mean.md) permits the smaller coefficient
$$
      c_k=k\left(\frac12+
               \min\left\{\frac3{20},(\log_2 k)^{-1/2}\right\}\right)
                                                        \qquad(k\ge7).
$$
The polynomial estimate in that companion note is unconditional. Its hypotheses follow from Section 2 below and the sector argument of Section 3.3. In (17) one may use a rational approximation from above within $\epsilon/2$ of this coefficient, leaving half the tolerance for the descent. The proof of (1) with the displayed $2k/3$ is independent of that companion argument.

For the earlier results SP gives the coefficient $k-1-\delta_k$ for some effective $\delta_k>0$ when $k\ge3$. The general [moving-coefficient estimate](moving-unit-powers.md) has cap $k$ and also allows arbitrary odd endpoints. Here we use the endpoint one.

## 1. An inequality for the roots of a sparse polynomial

Let
$$
     P(Z)=\sum_{i=0}^{l} c_i Z^{e_i},\qquad
       0=e_0<e_1<\cdots<e_l=n,\qquad c_i\in\mathbb C^\times,
             \qquad \gcd(e_1,\ldots,e_l)=1 .
$$
For each distinct root $z$ write $m_z$ for its multiplicity and $N$ for the number of distinct roots. All roots are nonzero.

**Lemma 2.** For $l\ge2$ one has
$$
             4\sum_z(m_z-l/2)_+\le n+l .                        \tag{3}
$$
If there are $s_1$ simple roots, then
$$
                 3n\le (2N+1)l-(2l-4)s_1 .                      \tag{4}
$$

*Proof.* Put $D_i=\prod_{j\ne i}(e_i-e_j)$. For each $z$ let $A_z(X)$ have degree at most $l$ and interpolate
$$
                      A_z(e_i)=D_i c_i z^{e_i}.
$$
The degree is exactly $l-m_z$. Indeed the partial fraction identity
$$
       \frac{A_z(X)}{\prod_i(X-e_i)}
                      =\sum_i\frac{c_i z^{e_i}}{X-e_i}
$$
has expansion at infinity with coefficients $\sum_i e_i^j c_i z^{e_i}$ at $X^{-1-j}$. These are the evaluations of $(Z\,d/dZ)^jP$ at $z$, so the first nonzero one has $j=m_z$. In particular $m_z\le l$. All $A_z$ have the same nonzero constant $D_0c_0$ and they are distinct by the gcd hypothesis.

Form the polynomial
$$
                      R(Z)=\sum_i D_i c_i^2 Z^{e_i}.             \tag{5}
$$
When $m_z+m_w>l$ the product $A_z A_w$ has degree $2l-m_z-m_w<l$ and interpolates $D_i^2 c_i^2(zw)^{e_i}$. By the same partial fraction argument $zw$ is a root of (5) of multiplicity $m_z+m_w-l$. Moreover, on these pairs equality of products $zw$ implies equality of polynomials $A_z A_w$, by interpolation.

Order the roots with $m_z>l/2$ as $z_1,\ldots,z_r$ by the lexicographic order on the vectors of multiplicities of the linear factors of $A_z$ in a common finite list. The constant terms are fixed, so these vectors distinguish the polynomials, including a possible constant polynomial. The order is preserved by addition. Hence the $2r-1$ products
$$
            z_1^2,\ z_1z_2,\ z_2^2,\ z_2z_3,\ \ldots,\ z_r^2
$$
are distinct, since their polynomial factor vectors strictly increase. Write $u_i=m_{z_i}-l/2$. Counting multiplicities in (5) gives
$$
                 n\ge 4\sum_i u_i-u_1-u_r\ge4\sum_i u_i-l .
$$
This is valid also for $r=1$ and (3) is immediate for $r=0$. Finally
$$
     \sum_z(m_z-l/2)_+\ge n-Nl/2+s_1(l/2-1),
$$
giving (4). $\square$

In particular a polynomial with at least one simple root and $l\ge4$ satisfies
$$
              3n\le(2N-1)l+4\le 2Nl .                           \tag{6}
$$
A common divisor of the positive exponents may be removed before this argument. Substitution of $Z^g$ for $Z$ multiplies $n,N$ by the same factor and preserves multiplicities at all nonzero roots.

## 2. The polynomials arising from runs

Set
$$
  W_i=2^{b_i},\quad U_i=(2/3)^{a_i}\ (i\ge2),\quad
   P_i=\prod_{j\le i} W_j,\qquad Q_i=\prod_{j=2}^i U_j,\quad Q_1=1.
$$
Then
$$
   G=3^{a_1}q=1-\sum_{i=1}^{k-1}Q_i(1-U_{i+1})P_i+Q_kP_k .     \tag{7}
$$
This follows by the odd-source recurrence from SP, §1. Keep the $U_i$ fixed and replace each $W_i$ by $W_i Z^{r_i}$ for nonnegative integers $r_i$ with positive sum. Let $P(Z)$ be the resulting polynomial. It has at most $k+1$ nonzero terms. Its degree is $\sum r_i$, and its constant and leading coefficients are nonzero. In fact it has form
$$
                    A-\sum_{0<j<n} B_j Z^j+C Z^n,
                            \qquad B_j\ge0,\quad C>0.           \tag{8}
$$
We use [SP, Lemma 2](run-prime-support.md#3-a-simple-root-in-every-direction-of-increasing-zero-lengths) for the existence of a simple root. All statements concerning (8) are at a genuine path. Divide the exponents by their gcd before applying the following arguments, using $n$ for the degree after this division.

For $k\ge7$, (6) gives $n/N\le2k/3$ when $l\ge4$. For $l=3$, (4) with $s_1\ge1$ gives $3n\le6N+1$ and hence $n\le2N$. For $l\le2$ use the multiplicity bound $m_z\le l$. This proves the required algebraic estimate for $k\ge7$ and for $4\le k\le6$ when $l\le3$. Sections 3.3–3.4 below treat $4\le k\le6$ with $l\ge4$.

We now take $k=3$. A binomial has only simple nonzero roots. For a trinomial, $l=2$ and the interpolating polynomial $A_z$ of a double root must be constant. Thus there is at most one double root. If $n=2$ the existence of a simple root precludes it. Otherwise $n\ge3$ gives $n/N\le3/2$. This leaves the case of four terms, in which all three $r_i$ are positive and
$$
  P(Z)=1-B_1 Z^a-B_2 Z^b+C Z^n,\qquad 0<a<b<n,\qquad
 \begin{cases}
   B_1=2^{b_1}(1-U_2),\\
   B_2=2^{b_1+b_2}U_2(1-U_3),\\
   C=2^{b_1+b_2+b_3}U_2 U_3 .
 \end{cases}                                                       \tag{9}
$$
The lower-case $a,b$ here are exponents in a polynomial, distinct from the run lengths $a_i,b_i$.

### 2.1. No triple root

Suppose $z$ is a triple root of (9). The interpolation in Section 1 shows that $A_z$ is constant, hence $z^a,z^b,z^n$ are rational. By the gcd condition $z\in\mathbb Q$. The sequence of evaluations $c_i z^{e_i}=D_0/D_i$ has alternating signs, so $z<0$ and the gaps
$$
                          a,\quad d'=b-a,\quad s=n-b
$$
have respective parities even, odd, even. Write $w_i=|c_i z^{e_i}|$. We have
$$
       w_1=\frac{bn}{d'(d'+s)},\quad
       w_2=\frac{an}{d's},\quad
       w_3=\frac{ab}{(d'+s)s}.
$$
The leading coefficient $C$ is supported on two and three. For every $p>3$,
$$
       |n\nu_p(z)|=|\nu_p(w_3)|\le\nu_p((n-1)!)<n.
$$
Indeed the numerator and denominator in the last formula for $w_3$ each divide $(n-1)!$ because the two factors are distinct positive integers below $n$. Therefore $|z|=2^{-m}3^j$ for integers $m,j$.

The numerator and denominator of $w_1$ are odd. As $\nu_2(1-U_2)=0$ this forces $b_1=am$. Hence
$$
      3^{aj}\big(1-(2/3)^{a_2}\big)
          =\left(1+\frac a{d'}\right)
             \left(1+\frac a{d'+s}\right)>1.                    \tag{10}
$$
Thus $j\ge1$. The left side is at least $3^{a-1}$ and the right side at most $(1+a)(1+a/3)$. This is impossible for $a\ge4$, as seen at four and by comparing successive ratios. Thus $a=2$ and (10) gives $j=1$ since its right side is at most five. If $d'\ge3$ the right side is at most $(5/3)(7/5)<3$, so $d'=1$. Now the right side is strictly greater than three and at most five. This forces $a_2=2$ and $s=2$. But then $w_2/w_3=5$, whereas $\nu_3(B_2)=\nu_3(C)$ implies $\nu_3(w_2/w_3)=-sj=-2$. This contradiction excludes a triple root.


## 3. Counting double roots in the four-term case

Let $r$ denote the number of double roots of (9). We prove
$$
                            3r\le n,                             \tag{11}
$$
which implies $N=n-r\ge2n/3$. By Section 2.1 all multiple roots are double.

If $r\ge2$, the polynomial must be negative somewhere on the positive real axis. Indeed, if $P(x)\ge0$ for all $x>0$, the homotopy in SP, Lemma 2, gives $n-2$ simple roots in disjoint sectors. To recall the argument, vary the interior coefficients by a common factor in $[0,1]$. On each ray of argument $2\pi j/n$, $1\le j<n$, the modulus of their sum is at most $B_1 x^a+B_2 x^b\le 1+C x^n$ at radius $x$. A zero would require both interior powers to be positive real, which is excluded by $\gcd(a,b,n)=1$. At the start of the homotopy there is one root between each two consecutive rays in this list. The nonzero leading and constant coefficients keep the roots uniformly bounded away from zero and infinity. Thus each of these $n-2$ sectors still contains just one root counted with multiplicity. This precludes $r\ge2$. If $P$ is negative somewhere on the positive axis, its two sign changes imply that it has exactly two positive roots, both simple. In particular
$$
                      n\ge2r+2\qquad(r\ge2).                     \tag{12}
$$

### 3.1. Possible moduli

At a double root $z$ put
$$
           X_z=B_1 z^a,\quad Y_z=B_2 z^b,\quad Z_z=C z^n .
$$
The first two Euler equations imply
$$
   (n-a)X_z=n-(n-b)Y_z,\qquad (n-a)Z_z=a+(b-a)Y_z.               \tag{13}
$$
At a given modulus of $z$, the magnitudes of $X_z,Y_z$ are fixed. The first relation fixes $\operatorname{Re}Y_z$ and leaves at most two possibilities for $Y_z$. Each determines the other two coordinates and thus $z$ by the gcd hypothesis.

Take the negative of the polynomial (5) for these coefficients, namely
$$
   J(T)=nab-a(b-a)(n-a)B_1^2 T^a
      +b(n-b)(b-a)B_2^2 T^b-n(n-b)(n-a)C^2 T^n.
$$
Every product of double roots is a root of $J$. At $t=|z|^2$ the two relations (13) give
$$
          tJ'(t)=-|an+(b-a)(n-b)Y_z|^2<0.                       \tag{14}
$$
Indeed substitute $|X_z|^2,|Z_z|^2$ from (13) into the derivative. The expression inside the modulus is $(Z\,d/dZ)^2P$ evaluated at $z$, so it is nonzero. By Descartes' rule $J$ has at most three positive roots with multiplicity. Each radius of double roots gives a downward crossing, so there are at most two radii. In particular $r\le4$.

The $r(r+1)/2$ unordered products of double roots with repetitions are all distinct. In Section 1 the polynomials $A_z$ now have degree one and the same nonzero constant. Equality of two products forces equality of the corresponding polynomial products, which determines the two factors up to order.

For $r\ge3$ there are two radii, so $J$ has another positive root strictly between their squares. This additional root cannot be a product of double roots. To see this, if $zw>0$ for double roots $z,w$ with different moduli, then $w=c\bar z$ for some real $c>0$, $c\ne1$. Apply the first relation of (13) at $w$ and at $\bar z$. Substitution of $X_w=c^a X_{\bar z}$ and $Y_w=c^b Y_{\bar z}$ determines $Y_{\bar z}$ as a real number since $c^a\ne c^b$. Then $X_{\bar z},Z_{\bar z}$ are real and $z,w$ are real by the gcd hypothesis. Two double roots of the same sign would contradict Descartes' rule applied to $P(T)$ or $P(-T)$. We conclude
$$
                  n\ge r(r+1)/2+1\quad(r\ge3).                   \tag{15}
$$

For $r\le2$, (11) holds by $n\ge3$ and (12). If $r=3$, the only remaining degree with $n<3r$ is eight by (12). If $r=4$, only eleven remains by (15).

### 3.2. The two remaining degrees

**Degree eight.** Here $r=3$. Each of $ZP'(Z)/Z^a$ and $8P(Z)-ZP'(Z)$ has an additional positive root by the signs of its extreme terms. None of the three double roots is positive by (12) and its proof. The degrees of these polynomials therefore give $a\le4$ and $b\ge4$.

By conjugation there is a real double root, which must be negative. The exponents $a,b$ cannot both be odd since then $P(-x)>0$ for $x>0$. Nor can both be even, by the gcd condition. After reversing the polynomial and dividing by its new constant if necessary, we have $a\in\{1,3\}$ and $b\in\{4,6\}$. If $b=4$, eliminating $Z^a$ between $P=0$ and $ZP'=0$ gives a quadratic in $Z^4$. Each value determines $Z^a$ and hence $Z$ since $a$ is odd. This permits at most two double roots. For $(a,b)=(3,6)$ eliminate $Z^8$ to obtain a quadratic in $Z^3$, with $Z$ determined by $Z^3,Z^8$.

For $(a,b)=(1,6)$ take a negative double root $z$ and write
$$
            P(zT)=1+AT-BT^6+CT^8,\qquad A,B,C>0 .
$$
The double root at one gives $B=4+7A/2$ and $C=3+5A/2$. Every other double root $T$ is nonreal, since $P$ has at most one negative double root by Descartes' rule. It satisfies
$$
       2CT^8=6+5AT,\qquad 7AT=2BT^6-8,\qquad
                 7CT^8=1+5BT^6 .
$$
As $2C=6+5A$, the first identity implies $|T|<1$, with equality in the triangle inequality impossible for nonreal $T$. Put $y=T^2$ and $\xi=1/(7C)$. In the last identity use $5B=7C-1$ and cancel $y-1$, obtaining
$$
                        y^3=-\xi(y^2+y+1).
$$
The middle identity now gives $7A>8-6B\xi$ by absolute values. Taking imaginary parts gives $7A\le12B\xi$ since
$$
        |\operatorname{Im}(y^2+y)|\le3|\operatorname{Im} y|
                   \le6|\operatorname{Im} T| .
$$
These inequalities contradict $B\xi<1/5$.

**Degree eleven.** Here $r=4$. At every prime $p>3$ the coefficients in (9) are integral at $p$ and the leading and constant coefficients are units. The gcd of the reductions of $P$ and its derivative must have degree at least four. Indeed over $\mathbb Q$ we have $P/C=H^2 Q$ with $H,Q$ monic and $\deg H=4$, where $H$ collects the double roots. The two monic factors have coefficients integral at $p$ by Gauss's lemma. Thus the reduction of $H$ divides both reductions.

If both $B_1,B_2$ vanish modulo eleven, both $a_2,a_3$ are even since $(2/3)^5\equiv-1\bmod11$. Then both coefficients also vanish modulo five. This gives a squarefree binomial $1+CZ^{11}$ modulo five, a contradiction. If just one coefficient vanishes modulo eleven, the derivative there is a monomial, again impossible.

In the remaining case work over $\overline{\mathbb F}_{11}$. The nonzero roots of the derivative are simple and satisfy
$$
                  Z^d=\sigma,\qquad
         d=b-a\le9,\qquad \sigma=-aB_1/(bB_2)\ne0 .
$$
On these roots $P$ equals $1-\tau Z^a+C Z^{11}$ with $\tau=dB_1/b\ne0$. We show that at most three of them can be common roots. We need only consider $d\ge4$. Exponents can be reduced modulo $d$ and shifted together modulo $d$, adjusting coefficients using $Z^d=\sigma$. This cannot give the zero polynomial since $0,11$ are distinct modulo $d$ and the third term can cancel at most one of them.

For $d=4,5$ the three residues lie in a cyclic interval of length at most three, as some gap has length at least $\lceil d/3\rceil$. For $d=6$ the residues are $-1,0,a$ with $1\le a\le4$, lying in an interval of length $\min(a+1,6-a)\le3$. For $d=8,9$ the nonnegative residues are all at most three since $a\le10-d$. These cases reduce to a polynomial of degree at most three.

For $d=7$ choose $\alpha\in\mathbb F_{11}^\times$ with $\alpha^7=\sigma$, possible since $7$ is coprime to $10$. Write $Z=\alpha T$. Four common roots would require a monic trinomial with exponents $0,a,4$, $1\le a\le3$, over $\mathbb F_{11}$ dividing $T^7-1$. The primitive seventh roots form two Frobenius orbits of size three, interchanged by inversion, since $11$ has order three modulo seven. The four roots must be one and one orbit. If the two orbit sums are $v,w$, then $v+w=-1$, and the required polynomial is
$$
   (T-1)(T^3-vT^2+wT-1)
         =T^4-(1+v)T^3-T^2-(1+w)T+1 .
$$
Here each orbit product is one since $1+11+11^2\equiv0\bmod7$. The coefficient of $T^2$ forces $a=2$, but $v=w=-1$ is impossible. This excludes the last case and proves (11) without computation.

Combining Sections 2–3.2 gives $n/N\le3/2$ and maximum multiplicity at most two in every nonnegative direction of a three-run path. These conclusions are unchanged upon restoring the common divisor of the exponents.

#### Optional independent computation

We include a finite exact algebraic check. It uses rational polynomial arithmetic and no search for Collatz paths or approximation of complex roots. For a double root $z$, multiply $P(zT)$ by $n-a$ and use (13). The result is
$$
 \begin{split}
    F_Y(T)&=(n-a)-nT^a+aT^n\\
          &\qquad+Y\big((n-b)T^a-(n-a)T^b+(b-a)T^n\big),
                                 \qquad Y=Y_z .
 \end{split}
$$
It is divisible by $(T-1)^2$ identically in $Y$. Put $H_Y=F_Y/(T-1)^2$ and $D(Y)=\operatorname{Res}_T(H_Y,\partial H_Y/\partial T)$. At the parameter under consideration the following four factors are nonzero.
$$
        Y,\quad (b-a)Y+a,\quad (n-b)Y-n,\quad
                          (b-a)(n-b)Y+an .
$$
The first three correspond to nonzero coefficients. The last one uses (14).

If $P$ had two further distinct double roots, $H_Y$ and its derivative would have at least two distinct common roots at this parameter. The Sylvester matrix would have corank at least two, since the two evaluation vectors at those roots are independent kernel vectors in the appropriate transpose convention. Its determinant and all its first derivatives with respect to the entries would vanish. In particular $D(Y)=D'(Y)=0$. Removing all powers of the four displayed factors would leave a polynomial with a multiple root.

For $n=8,11$ the resulting polynomial is squarefree over $\mathbb Q$ in all 18 and 45 primitive exponent pairs, respectively. The following reproducible certificate uses Python with SymPy 1.14. The output is `8 18` and `11 45`.

```python
from math import gcd
from sympy import Poly, QQ, diff, div, resultant, symbols

T, Y = symbols('T Y')
for n in (8, 11):
    count = 0
    for a in range(1, n):
        for b in range(a+1, n):
            if gcd(a, b, n) != 1:
                continue
            F = (n-a) - n*T**a + a*T**n
            F += Y*((n-b)*T**a - (n-a)*T**b + (b-a)*T**n)
            H, rem = div(F, (T-1)**2, T)
            assert rem == 0
            D = Poly(resultant(H, diff(H, T), T), Y, domain=QQ)
            assert not D.is_zero
            for f in [Y, (b-a)*Y+a, (n-b)*Y-n, (b-a)*(n-b)*Y+a*n]:
                P = Poly(f, Y, domain=QQ)
                while D.rem(P).is_zero:
                    D = D.exquo(P)
            assert D.gcd(D.diff()).degree() == 0
            count += 1
    print(n, count)
```

One can also recover the Sylvester determinant of size $2n-5$ from its exact integer values at $Y=0,\ldots,2n-5$ by rational interpolation, since each entry is affine in $Y$. The two computations gave identical coefficients in all cases. No squarefreeness statement at arbitrary degrees is required.


### 3.3. Four and five runs

We prove $2n\le kN$ for $k=4,5$. In this subsection normalize each $A_z$ from Section 1 by dividing by $D_0 c_0$, so that its constant is one. Equality of products of two interpolants is unaffected. For $l=k$ one has $A=1$ in (8), since all $r_i>0$. If any multiplicity is at least three then there are at least two simple roots. Indeed the sector argument in Section 3 works for any number of interior terms, giving at least $n-2$ simple roots if the polynomial is nonnegative on the positive axis. This would preclude a triple or higher root. Otherwise there are two simple positive roots by the two sign changes.

We need a restriction on common factors. For two distinct roots $z,w$, cancel the common factors to write $A_z/A_w=U/V$ with constant terms one. Then
$$
              |U(e_i)|^2=|z/w|^{2e_i}|V(e_i)|^2 .
$$
If $2(\deg U+\deg V)<l$, one must have $|z/w|=1$ and
$$
                         U\overline U=V\overline V ,
$$
where the bar conjugates coefficients. Indeed if $\alpha=2\log|z/w|\ne0$, differentiate $U\overline U-\exp(\alpha X)V\overline V$ exactly $2\deg U+1$ times. The result is an exponential times a nonzero polynomial of degree $2\deg V$, whereas Rolle's theorem gives at least $l-2\deg U$ distinct real zeros. For $\alpha=0$ polynomial interpolation gives the identity. In particular one interpolant cannot properly divide another when their degree difference is less than $l/2$.

**Five terms, $l=4$.** Write $S$ for the number of simple roots. If there is a quadruple root, its interpolant is constant. There is at most one and the divisibility restriction excludes triple roots. Thus $n-2N=2-S$. For $k=4$ this is nonpositive. For $k=5$ use $S\ge1$ from SP and $N\ge2$ to get $n\le5N/2$.

In the remaining case write $r,d'$ for the numbers of triple and double roots. The pairs of triple roots give $r(r+1)/2$ distinct products each of multiplicity two in (5). The mixed pairs with one triple and one double root give $rd'$ distinct simple roots of (5). Indeed no linear interpolant divides a quadratic interpolant here, so equality of polynomial products determines the linear factor from the triple root, and then the other factor. Consequently
$$
          3r+2d'+S=n\ge r(r+1)+rd',
           \qquad S\ge (r-2)(r+d').
$$
If $r\ge3$ this implies $S\ge r$. When $1\le r\le2$ use $S\ge2$ for $k=4$ and $S\ge1$ for $k=5$. Hence $n-2N=r-S$ is nonpositive for $k=4$, and is at most $N/2$ for $k=5$. The case $r=0$ is immediate.

**Six terms, $l=k=5$.** If there is a quintuple root, it is unique and its constant interpolant excludes all other roots of multiplicity at least three. The two simple roots then give $2n\le5N$. Otherwise denote the numbers of quadruple, triple, double and simple roots by $r,s,d',S$ respectively. We have to prove
$$
                        3r+s\le d'+3S .                          \tag{15a}
$$
When $r+s>0$ we have $S\ge2$. The linear interpolants of the quadruple roots cannot divide any quadratic or cubic interpolant. As a result all unordered pairs involving a quadruple root and a root of multiplicity at least two give distinct products. They are also distinct from the products of two triple roots. Their total multiplicity in (5) is
$$
                  3r(r+1)/2+2rs+rd'.
$$

Let $b_s$ count the distinct products of two triple roots, including squares. Besides $b_s\ge2s-1$ for $s\ge1$ from Section 1, we have
$$
                  b_s\ge s(s+1)/2-\lfloor s/3\rfloor .           \tag{15b}
$$
To prove this, factor each quadratic interpolant into two linear factors with constant one. If two distinct interpolants share a factor, the remaining factors are linear and the restriction just proved applies with $2(1+1)<5$. The remaining factors must be complex conjugates, since they are distinct and have identical squared modulus on the real line. In the graph on the quadratics joining pairs which share a factor, each connected component therefore has a fixed pair of conjugacy classes of linear factors, with repetitions allowed.

With two different conjugacy classes the component lies in an array of at most two rows and two columns. A product of two entries determines the unordered pair of row indices and the unordered pair of column indices. Only the two diagonals of a full two-by-two array can have the same product. With one repeated class the component lies in the list $L^2,L\bar L,\bar L^2$, and only the product of the two ends and the square of the middle can agree. Thus a component loses at most one product and any loss requires at least three entries. Different components have disjoint linear factors, so no further collisions occur. This proves (15b).

Counting in (5) now gives
$$
   4r+3s+2d'+S=n\ge 3r(r+1)/2+2rs+rd'+b_s.                      \tag{15c}
$$
We give the details of the small cases in this inequality.

* For $r\ge3$, using $b_s\ge2s-1$ even at $s=0$ gives
  $S\ge(3r^2-5r)/2+(2r-1)s+(r-2)d'-1\ge r+s$.
* For $r=2$ it gives $S\ge3s$, enough if $s\ge1$. For $s=0$ use $S\ge2$.
* For $r=1$, the inequality $S\ge2$ suffices if $s\le d'+3$. Otherwise $s\ge4$, and (15b) gives $b_s\ge2s$. Thus $S\ge s-d'-1$ by (15c), proving (15a).
* For $r=0$ a failure would give $s\ge d'+3S+1\ge7$ and hence $n=3s+2d'+S\le5s-12$. But (15b) gives $b_s>5s-12$ for $s\ge7$, contradicting (15c).

This completes the proof of the estimates for four and five runs. None of the arguments of this subsection require the finite computation in Section 3.2.

### 3.4. Six runs

For $k=6$ we claim $n\le3N$. The case $l=4$ follows from (6). When $l=5$, the presence of a quintuple root gives the result since all other multiplicities are at most two and there is at least one simple root. Otherwise, with the notation of (15c), we need $r\le d'+2S$. This follows from $S\ge1$ if $r\le2$ and from the $r\ge3$ argument following (15c) in all other cases. The latter uses only the product counts.

Let $l=6$. A sextuple root is unique if present and by the degree restriction in Section 3.3 it excludes any other multiplicity above three. Two simple roots then suffice. In the rest of this subsection let
$$
                   r,\ s,\ t',\ u,\ S
$$
be the numbers of roots of multiplicities five, four, three, two and one, respectively. The corresponding normalized interpolants have degrees one through five. The quadratic interpolants still satisfy the component description and (15b), since $2(1+1)<6$. We first give a bound for the number $b_{s,t'}$ of distinct products of a quadruple root with a triple root.

**Claim.** We have $b_{s,t'}\ge (5/8)st'$.

Consider the products of a quadratic and a cubic interpolant. Different products of polynomials imply different products of roots by Section 1. No quadratic interpolant can divide any cubic interpolant by Section 3.3. Thus products coming from different components of the quadratics cannot coincide, since the two quadratic factors would be coprime and each would have to divide the opposite cubic.

All coefficients of $P$ are real, so the collection of interpolants is closed under complex conjugation. Each component of size at least two contains a pair $LM,L\bar M$ with $M$ nonreal. Here the linear factors have constant one. Adding their conjugates shows that the possibilities are exactly
$$
 \begin{array}{cl}
 2 & LM,L\bar M \quad(L\text{ real}),\\
 3 & M^2,M\bar M,\bar M^2,\\
 4 & LM,L\bar M,\bar L M,\bar L\bar M
          \quad(L,M\text{ in distinct nonreal conjugacy classes}).
 \end{array}
$$
Indeed an adjacent entry only changes one factor to its conjugate. Singletons give $t'$ products each.

For a component of size two, group the cubic interpolants by the factors outside $M,\bar M$ and their total degree in $M,\bar M$. If a group has $v$ entries then $v\le4$. Multiplication by $M,\bar M$ gives at least $v+1$ entries by adding $\{0,1\}$ to the set of exponents of $M$. Groups stay disjoint under this operation, and the common factor $L$ does not affect the count. This gives at least $5t'/4$ products.

For size three, each cubic contains at most one factor from $M,\bar M$, counted with multiplicity, since otherwise one of the three quadratics divides it. The same grouping has $v\le2$ and now yields at least $v+2\ge2v$ products. For size four, group by the factors outside both conjugacy classes and the total degree in each class. No cubic can use both classes. Within each group one class is absent, so its choice in the quadratic doubles the previous size-two count from the other class. Thus each group supplies at least $2(v+1)\ge5v/2$ products. The resulting bounds are at least $5/8$ times the component size times $t'$ in all cases, proving the claim.

Pairs involving a quintuple root and a root of multiplicity at least three give distinct products, since its linear interpolant cannot divide any quadratic or cubic interpolant. These products are also distinct from those already counted among the quadratics and cubics. With multiplicities from Section 1, we get
$$
 5r+4s+3t'+2u+S=n
   \ge 2r(r+1)+3rs+2rt'+2b_s+b_{s,t'} .                        \tag{15d}
$$
Suppose $n>3N$. Then $2r+s\ge u+2S+1$ and $S\ge2$, giving $n\le9r+6s+3t'-8$. Inserting this in (15d) gives
$$
  2r^2-7r+8+(3r-6)s+(2r-3)t'+2b_s+b_{s,t'}\le0 .
$$
For $r\ge2$ this is impossible since the first quadratic is positive. For $r=1$ one has $s\ge3$, so $b_{s,t'}\ge t'$ and $3-3s+2b_s>0$ by (15b). For $r=0$ one has $s\ge5$, so $b_{s,t'}\ge3t'$ and $8-6s+2b_s>0$ by the same bound. These contradictions complete the proof.

## 4. Transfer to prime divisors, conditional on V

We detail the transfer to include the exceptional sets and the cap in (2). We use three conditional inputs from SP and its cited [effective torus estimate](effective-runs.md).

* On each torus with variables supported on $2,3$, a fixed squarefree Laurent polynomial satisfies the first estimate of SP (4) with coefficient one, outside an effectively determined proper closed subset.
* The exceptional points in the group are covered by a computable finite collection of proper character translates, as used in SP, §4.1.
* For every rational $\tau>0$, $d\le\tau B+O_{k,\tau}(1)$ effectively.

For a finite exponent set $I$ write $H_I(z)$ for the logarithmic projective height of the monomials $(z^\mu)_{\mu\in I}$, and use $h(z)$ for the affine height with a coordinate one. At a node of the descent in SP, §4.1, write
$$
           b=b^0+L f,\qquad
           (a_2,\ldots,a_k)^{\mathsf t}=a^0+K g,\qquad
                      z=(2^f,(2/3)^g).
$$
Both integer matrices have full column rank. The notation for taking powers of a vector is componentwise. Substitute in (7) to obtain a fixed Laurent polynomial $F$ with $F(z)=G$. Its scalar coefficients are rational. The initial node has identity matrices and zero offsets. If a node has a genuine path, none of the groups of identical characters can cancel in the original $2k$ terms, by their distinct orders at two. The elementary bounds from SP are
$$
 \begin{split}
     h(z)&\ll_{\rm node}1+B,\qquad
     B\log2\le H\le B\log2+O_k(1+d),\\
     d\log3+\log q&\le H+\log(2k).
 \end{split}                                                       \tag{16}
$$
For the last inequality use that the primitive tuple of SP, §1 sums to $3^d q$.

Factor $F$ in the rational Laurent ring as a unit times $\prod_{\ell} f_\ell^{m_\ell}$. Put
$$
           G_1=\prod_\ell f_\ell,\qquad
           G_2=\prod_{m_\ell\ge2}f_\ell,\qquad I_j=\operatorname{supp}G_j .
$$
Use one for an empty product. For a vector $v$ in the $f$-space let $w_j(v)$ be the width of $I_j$ in direction $(v,0)$, namely the maximum minus the minimum of the scalar products with this vector. Consider the rational polyhedron $b^0+Lf\ge\mathbf1$ and its recession cone $Lv\ge0$. A bounded polyhedron gives a bound on $B$ and needs no further argument. At any node with a path, for each recession direction we have
$$
   w_1(v)\ge\frac{\mathbf1^{\mathsf t}Lv}{c_k},\qquad
   w_1(v)+w_2(v)\ge\mathbf1^{\mathsf t}Lv\quad(k=3).              \tag{17}
$$

To see this first take a nonzero integral direction. At a genuine path replace $z$ by $(2^f Z^v,(2/3)^g)$. This gives the polynomial of Section 2 with nonnegative gaps $Lv$ and degree $\mathbf1^{\mathsf t}Lv$. Every factor has a nonzero specialization because the value at $Z=1$ is nonzero. The specialization of $G_1$ contains all the distinct nonzero roots of this polynomial. Its width in the variable $Z$ is at most $w_1(v)$, allowing cancellations under specialization. Sections 1–3 give the first inequality. When $k=3$, the original specialization has multiplicities at most two. Every factor with $m_\ell>2$ therefore specializes to a Laurent monomial. The specialization of $G_1G_2$ has the same nonzero roots with their full multiplicities. Its width is at most $w_1(v)+w_2(v)$, giving the other inequality. Homogeneity and continuity on the rational cone give (17) in general.

These conditions are effectively testable without knowing a path. Each width is a maximum of a finite list of linear forms. On the cone section $\mathbf1^{\mathsf t}Lv=1$ minimize the appropriate sum of widths using epigraph variables. If (17) fails, discard the node. Otherwise linear programming on the affine polyhedron yields
$$
          w_1(f)\ge B/c_k-O_{\rm node}(1),\qquad
          w_1(f)+w_2(f)\ge B-O_{\rm node}(1)\quad(k=3),
$$
since the corresponding objectives with the linear terms subtracted are nondecreasing in every recession direction. For each $j$ project to two monomials realizing the width. Their order difference at two gives
$$
                 H_{I_j}(z)\ge w_j(f)\log2-O_{\rm node}(1+d)
$$
because $g=O_{\rm node}(1+d)$ by the rational left inverse of $K$.

Now apply the cited squarefree estimate to $G_1$ and, for $k=3$, to $G_2$. Exclude a finite set of primes including two and three and all nonunit scalar and denominator primes of the factorizations. At every remaining prime $p$ the factors have nonnegative orders, the unit prefactor has order zero, and $\nu_p(F(z))=\nu_p(q)$. Every prime counted by $G_1$ divides $q$, and the number of counts across the two layers is at most $\min(\nu_p(q),2)$. Thus, for any rational $\theta>0$, off the union of the exceptional sets,
$$
 \begin{split}
   H_{I_1}(z)&\le R(q)+\theta h(z)+O_{\rm node,\theta}(1),\\
   H_{I_1}(z)+H_{I_2}(z)
     &\le\log q-\nu_3(q)\log3-E_2(q)+2\theta h(z)
                                  +O_{\rm node,\theta}(1)\quad(k=3).
 \end{split}                                                       \tag{18}
$$
The coefficient of $B$ lost here can be made arbitrarily small. First use (16) and the width comparisons and choose $\theta$ sufficiently small. Then take $\tau$ sufficiently small in the third conditional input. This gives, for any rational $\eta>0$,
$$
 \begin{split}
          (1/c_k-\eta)H &\le R(q)+O_{\rm node,\eta}(1),\\
          (1-\eta)H &\le\log q-\nu_3(q)\log3-E_2(q)
                              +O_{\rm node,\eta}(1)\quad(k=3).
 \end{split}
$$
The first inequality gives (1). The second implies $H\le(1-\eta)^{-1}\log q+O(1)$ for $\eta<1$. Apply the last line of (16) and choose $\eta$ small enough to obtain the first line of (2). Finally
$$
       R_1(q)\ge2R(q)-2\log6-\log q,\qquad \log q\le H+\log(2k).
$$
At $k=3$ these bounds give $R_1(q)\ge(1/3-2\eta)H-O(1)$. Use $H\ge B\log2$ and $d\le\tau B+O(1)$ with smaller tolerances if necessary to deduce the second line of (2).

For completeness, every character translate covering an exception gives an equation $z_W^u z_U^v=\kappa$ for fixed nonzero rational $\kappa$. Taking orders at three and the sum of the orders at two and three gives
$$
               v\cdot g=-\nu_3\kappa,\qquad
               u\cdot f=\nu_2\kappa+\nu_3\kappa .
$$
At least one is a nontrivial linear restriction. Solve over the integers and substitute in the current two parametrizations. This gives new nodes of strictly smaller total parameter dimension. The induction on the dimension and the finitely many choices of constants work as in SP, §4.1. This includes every exceptional path and proves the conditional assertions. $\square$

## 5. A family giving equality in the limiting constants at three runs

For every integer
$$
      m=10+18l,\qquad l\ge0,\qquad W=2^m,
      \qquad G=\frac{(W-3)^2(W+2)}{18},
$$
take any $1\le a_1\le\nu_3(G)$. Set $q=G/3^{a_1}$ and $x=2^{a_1}q-1$. Then the exact word of the first visit is
$$
       1^{a_1}0^{m-1}1^1 0^{m+1}1^1 0^{m-3},
       \qquad d=a_1+2,\quad t=a_1+3m-1,\quad t+d=2a_1+3m+1 .
                                                                    \tag{19}
$$
Indeed $2^9\equiv-1\bmod27$ gives $W\equiv-2\bmod27$. Thus $G$ is an odd positive integer divisible by three. The odd sources computed backwards from $1$ are
$$
     x_3=(W/4-1)/3,\qquad
     x_2=2(1+2W x_3)/3-1,\qquad
     x=2^{a_1}(1+(W/2)x_2)/3^{a_1}-1 .
$$
They are odd integers. For $x_3$ use $W/4\equiv4\bmod9$ and hence $x_3\equiv1\bmod3$, which also gives $3\mid1+2W x_3$. The identity
$$
             1+(W/2)x_2=1-W/6-2W^2/9+W^3/18=G
$$
proves the last step. Each relation $3^{a_i}(x_i+1)/2^{a_i}=1+2^{b_i}x_{i+1}$ with odd $x_{i+1}$ gives exactly the specified pair of runs. All three sources exceed one by the formulas and $m\ge10$. During an odd run the states grow and during a halving run they decrease to the next source or to the final one. This proves (19).

Take $a_1=1$. Then
$$
          H\ge(3m-3)\log2,\qquad
          R(q)\le\log\big(6(W-3)(W+2)\big),\qquad
          R_1(q)\le\log(W+2).
$$
Also $\gcd(W-3,6)=1$, so $E_1(q)=\sum_{p>3}(\nu_p(q)-1)_+\log p\ge\log(W-3)$. Since $\log q=3\log W+O(1)$, this proves all sharpness assertions. In (19) the arithmetic membership test with $a_1=\nu_2(x+1)$ amounts to recognizing the positive root $W>3$ of the displayed cubic identity for $3^{a_1}q$. This root, if present, is unique by strict increase on $(3,\infty)$. Checking that it is an integer power of two of the required exponent suffices, without following the path.

## Sources and status

* [SP, Simple prime divisors of Collatz starts with a bounded number of runs](run-prime-support.md), in particular Lemmas 1–2 and the descent in §4.
* [Mean root multiplicity of a sparse polynomial with a simple root](sparse-root-mean.md), for the further bound at $k\ge7$.
* [Effective estimates on repeated words](effective-runs.md), for the conditional torus estimates. [Truncating prime orders in sparse sums with moving coefficients](moving-unit-powers.md), for the general cap at first visits.
* [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), December 11, 2026, the unverified input V.
* [SymPy polynomial reference](https://docs.sympy.org/latest/modules/polys/reference.html), for the finite rational computation in Section 3.2.

This is a research manuscript pending independent review. The finite calculation in Section 3.2 is optional. The factorization in Section 5, the root bounds and the code checking the two remaining degrees use no conjectural input. No general convergence or unbounded-run time estimate is claimed.

For every integer $J\ge1$, [isolated coefficient windows](sparse-root-windows.md)
give the choice $c_k=k/2+k/(2J)+(J^2+6J-1)/12$. One may take
$J=\lceil(3k)^{1/3}\rceil$ for an error of order $k^{2/3}$.
The [uniform interpolation argument, Theorem 2](sparse-root-uniform.md)
also gives the choice
$$
                 c_k=\frac{k}{2}\bigl(1+(64/k)^{1/21}\bigr).
$$
Take the minimum of the applicable bounds. The polynomial inequality
is unconditional over $\mathbb C$. Its application to (1) still uses
V, with a threshold depending on the fixed number of runs.

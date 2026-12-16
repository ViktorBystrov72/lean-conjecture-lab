# A local zero bound for rational interpolation of exponentials

16 December 2026 · [Sparse polynomial interpolation](sparse-root-tree.md) ·
[Mean root multiplicity](sparse-root-mean.md)

Consider a finite extension of $\mathbb Q_p$ with $|p|=1/p$, for
any prime $p$. The same proof works over a complete extension with
this normalization. We bound the number of zeros of
$U-CV\exp(\beta Z)$ in a disk by counting the zeros of two
polynomials on a slightly larger disk. These polynomials are
independent of $C$. This is useful when a different $C$ occurs on
each of many residue classes. The enlarged disk is allowed to
contain poles of $U/V$.

## 1. A bound on two nested disks

For a nonzero power series $F=\sum_{i\ge0}a_iZ^i$ converging on
the closed disk of radius $R_0$ about zero, put
$$
 \|F\|_R=\max_i |a_i|R^i,\qquad
 d_R(F)=\max\{i:|a_i|R^i=\|F\|_R\},\qquad 0<R\le R_0.
$$
We require $|a_i|R_0^i\to0$. The radii are arbitrary positive real
numbers. For a polynomial $d_R$ counts its zeros in $|Z|\le R$
with multiplicities over an algebraic closure. For series we only
need that $d_R$ is an upper bound on that count.

**Lemma 1.** Suppose $0<r<R_0$, and $g,V,\psi$ are power series on
the larger closed disk, with $r\|\psi\|_r\le1$ (allow $\psi=0$).
Suppose $g,V$ and
$$
                      W=g'V-g(V'+\psi V)                          \tag{1}
$$
are nonzero. Write $N=d_r(g)$, $M=d_{R_0}(V)$, $P=d_{R_0}(W)$,
$A=P+1$. If $N>\max(M,A)$, then
$$
 \begin{aligned}
 \log_2(R_0/r)
   &<\frac{\log_2 N}{N-A}+\frac1A\log_2\frac{N}{N-A}\\
   &<\frac{\log_2 N+\log_2\mathrm e}{N-A}.
 \end{aligned}                                                    \tag{2}
$$
In particular,
$$
 \begin{array}{c|c}
 R_0/r\ge2 & N\le\max\{M,2P+4\}\\
 R_0/r\ge4 & N\le\max\{M,2P+2\}.
 \end{array}                                                       \tag{3}
$$
Here $\mathrm e$ is the base of natural logarithms.

### 1.1. The index and a Laurent coefficient

We recall the elementary facts needed below. Gauss norms multiply
and last maximizing indices add. In the coefficient with index
$d_R(F)+d_R(G)$ of $FG$ only the product of the last maximizing
terms can attain the product norm. Every other pair at that index
has at least one index beyond its last maximum. The same argument
rules out a larger maximizing index for $FG$. Factoring a
polynomial into linear factors therefore proves the root count.
For a root $z$ in the disk, division of a series by $Z-z$ is
permitted, with coefficient $\sum_{i\ge0}a_{k+1+i}z^i$ at $Z^k$.
These coefficients multiplied by $R^k$ tend to zero in absolute
value. Repeated division proves the upper bound for series.

On $[r,R_0]$ only finitely many terms can maximize, by uniform
decay of the tail and the lower bound from any one nonzero term.
The logarithm of the norm is piecewise linear as a function of
the logarithm of the radius, with right slope $d_R(F)$ in the
interior. These indices are nondecreasing. Except at finitely
many radii there is just one dominant monomial.

At such a radius $R$, for $F=g,V$, write
$F=aZ^m(1+u)$ with $m=d_R(F)$ and $\|u\|_R<1$. Laurent series
with $|a_i|R^i\to0$ at both ends form a complete normed algebra
at that radius, using the same maximum norm. This follows by
completion of the Laurent polynomials, with multiplication
bounded by the product of the norms. In particular the inverse
of $1+u$ is its geometric series and has norm one. The
coefficient of $Z^{-1}$ in
$$
                    F'/F=m/Z+u'/(1+u)
$$
is $m$. Indeed each term $u'u^j=(u^{j+1})'/(j+1)$ has zero
coefficient there. The series of these terms with alternating
signs converges since $\|u'\|_R\le\|u\|_R/R$.

Apply this to $W/(gV)=g'/g-V'/V-\psi$. The coefficient of
$Z^{-1}$ is $d_R(g)-d_R(V)$. When $N>M$ this is an integer
between $1$ and $d_R(g)$. Its $p$-adic absolute value is at
least $1/d_R(g)$, since $p^{\nu_p(m)}\le m$ for a positive
integer $m$. Hence
$$
             \|W\|_R\ \ge\
             \frac{\|g\|_R\,\|V\|_R}{R\,d_R(g)} .                \tag{4}
$$
The logarithmic derivative is used only at radii with unique
dominant terms. No common zero or pole inside the circle needs to
be removed.

### 1.2. Growth between the radii

At the smaller radius the derivative bound and the hypothesis
on $\psi$ give
$$
                  \|W\|_r\le\|g\|_r\|V\|_r/r .
$$
Moreover $\|W\|_R/\|W\|_r\le(R/r)^P$ by the slope bound and
$\|V\|_R\ge\|V\|_r$. Put $R=2^x r$, $B=\log_2(R_0/r)$ and
$$
              h(x)=\log_2(\|g\|_R/\|g\|_r),\qquad
              q(x)=h(x)-Ax .
$$
At all but finitely many $x\in[0,B]$, (4) gives
$h(x)\le Ax+\log_2 d_R(g)$. Since $h'(x)=d_R(g)\ge N$ there,
$$
                 q'(x)\ge\max\{N,2^{q(x)}\}-A .
$$
For $N>A$ this is positive. The continuous piecewise linear
function $q$ starts at zero and ends at a finite value. Thus
$$
 B\le\int_0^{q(B)}\frac{du}{\max\{N,2^u\}-A}
    <\int_0^\infty\frac{du}{\max\{N,2^u\}-A}
    =\frac{\log_2 N}{N-A}+\frac1A\log_2\frac N{N-A}.
$$
Use $\ln(1+t)<t$ for $t>0$ for the second inequality in (2).
For $B\ge1$ and $N\ge2P+5$ we have
$B(N-A)\ge(N+3)/2>\log_2 N+\log_2\mathrm e$ for $N\ge5$.
For $B\ge2$ and $N\ge2P+3$ the corresponding lower bound is
$N+1>\log_2 N+\log_2\mathrm e$ for $N\ge3$.
Both contradict (2), proving (3). $\square$

## 2. Many residue classes with different constants

Let $U,V$ be nonzero polynomials, $U/V$ nonconstant, and put
$b=\deg U+\deg V$. On disks centered at integers $a$ use functions
$$
         g_a(Z)=U(a+Z)-C_a V(a+Z)\exp(\beta Z).
$$
The $C_a$ are arbitrary constants. For $|\beta|R_0<p^{-1/(p-1)}$
the exponential converges on the larger disk, by
$\nu_p(j!)\le j/(p-1)$. With $\psi=\beta$ and $V(a+Z)$ in
place of $V$, (1) is the translate of
$$
                  W_0=U'V-UV'-\beta UV .                        \tag{5}
$$
This is nonzero and of degree at most $b$. For $\beta\ne0$
the last term has strictly largest degree, and for $\beta=0$
use that a nonconstant rational function in characteristic
zero has nonzero derivative. In particular no $g_a$ vanishes
identically.

**Corollary 2.** Take $r=p^{-t}$, $t\ge0$ integral. Use $s$
distinct classes modulo $p^t$ represented by integers $a$.
If $R_0=2r$ satisfies the convergence condition above, the total
number of zeros on the small disks, counted with multiplicities,
is at most
$$
           4s+p^{\lfloor\log_p 2\rfloor}
                   (\deg V+2\deg W_0)\le4s+6b .                  \tag{6}
$$
For $R_0=4r$ one can use $2s+p^{\lfloor\log_p4\rfloor}
(\deg V+2\deg W_0)$ instead.

Indeed a point contained in two enlarged disks forces their
centers to be congruent modulo $p^{\max(0,t-\lfloor\log_p(R_0/r)\rfloor)}$.
Every algebraic zero in (5) or of $V$ therefore occurs at most
$p^{\lfloor\log_p(R_0/r)\rfloor}$ times in the sum of (3).
This accounts also for zeros outside $\mathbb Q_p$.

For instance take $p=2$ and a unit $\mu$ with
$\nu_2(\mu^{2^t}-1)>2$. Set
$\beta=2^{-t}\log_{\rm an}(\mu^{2^t})$ and $C_a=\mu^a$.
The logarithm here is the power series at one. It preserves the
valuation of the difference from one in this range, and the
exponential is its inverse there. Thus $|\beta|\,2r<1/2$,
and for integer $e\equiv a\bmod 2^t$ one has
$C_a\exp(\beta(e-a))=\mu^e$. This includes the case $\mu^{2^t}=1$
with $\beta=0$. Consequently (6) bounds the number of integer
solutions of $U(e)=\mu^e V(e)$ on the chosen classes. The cost
for the polynomials in (6) is paid only once up to the overlap
factor. To obtain a bound independent of $t$ one still needs to
control the number of occupied classes.

The proof is a paper argument. The local bounds use neither a
Diophantine conjecture nor a Collatz assumption.


## 3. The prime two and an open outer disk

The next refinement will let us charge a zero on a boundary
only once for a pair of neighboring residue classes. Work at $p=2$.
Assume $g$ converges on $|Z|<2r$, $V$ is a nonzero polynomial,
$\psi=\beta$ is constant, $|\beta|r\le1/4$, and $W$ in (1) is a
nonzero polynomial. Write $M,P$ for the numbers of zeros of $V,W$
respectively in the **open** disk $|Z|<2r$, counted with multiplicity.
Let $N=d_r(g)$.

**Lemma 2.** In these conventions,
$$
       \begin{cases}
       N\le M+2P & (P\ge1),\\
       N\le\max\{M,2\} & (P=0).
       \end{cases}                                                \tag{7}
$$

As in §1 let $R=2^x r$, $0\le x<1$. Write
$D=d_R(g)$ and $D'=d_R(V)$. With $h_F=\log_2(\|F\|_R/\|F\|_r)$
one has, at all generic radii when $N>M$,
$$
   h_g+h_V-(P+1)x\le \nu_2(D-D'),\qquad
               h_g'=D,\quad h_V'=D'.                              \tag{8}
$$
This is the Laurent coefficient argument in §1.1, retaining the
valuation itself. On every compact subinterval of $[0,1)$ only
finitely many exceptional radii are omitted. In particular all
the increasing piecewise linear functions used below may be
integrated first on compact subintervals and then up to $1$.
For such a function $q$ starting at zero with
$q\le\nu_2(D-D')$ at generic radii, on the part
$j-1<q\le j$, $j=1,2,\ldots$, we have
$$
                       2^j\mid D-D',\qquad D-D'\ge2^j .           \tag{9}
$$
If $q'$ there is at least $a_j>0$, the length of this part
is at most $1/a_j$. It suffices to get a sum strictly below one.

**The case $P=0$.** Suppose $N>M$ and $N\ge3$. For
$q=h_g+h_V-x$ we have $q'=D+D'-1>0$.
If $d_r(V)\ge1$, then $q'\ge D\ge2^j+1$. The sum of the length
bounds is at most
$$
                     1/3+1/5+\sum_{j\ge3}2^{-j}<1 .
$$
If $d_r(V)=0$, then $D'=0$ at all sufficiently small positive
$x$. There $D$ is even by (9), so $D\ge4$ initially and hence
throughout by monotonicity. Using $q'\ge\max(4,2^j)-1$ gives
$$
               2/3+\sum_{j\ge3}\frac1{2^j-1}
                   \le 2/3+2/7<1 .                              \tag{10}
$$
Both contradictions prove the second line of (7).

**The case $P\ge1$.** Suppose $N\ge M+2P+1$. First use
$q=h_g-(P+1)x$. It is strictly increasing and satisfies (9)
by (8) and $h_V\ge0$. In particular $D-D'\ge2P+1$ is even
at generic positive $x$, so $D\ge2P+2$. For $P\ge3$,
$$
                 q'\ge\max(2P+2,2^j)-P-1 .
$$
The first two lengths sum to at most $2/(P+1)\le1/2$.
For $j\ge3$ the average of the two entries of the maximum
gives $q'\ge 2^{j-1}$, strictly for all sufficiently large $j$.
The remaining length bounds sum to less than $1/2$.

For $P=2$, on the second part $D-D'\ge5$ is a multiple of four,
so $D\ge8$. The first four bounds and a tail bound give
$$
                 1/3+1/5+1/5+1/13+\sum_{j\ge5}2^{1-j}<1 .
$$
Finally for $P=1$, write $g_i,V_i$ for the coefficients of
$g,V$. The coefficient of $Z$ in $W$ is
$$
             2(g_2V_0-g_0V_2)-\beta(g_1V_0+g_0V_1).
$$
Its absolute value is at most $\|g\|_r\|V\|_r/(2r^2)$. Only
indices zero and one can maximize at $R<2r$, so
$\|W\|_R\le\|g\|_r\|V\|_r/r$. Thus (8) holds with $P$ replaced
by zero in its left side. Use $q=h_g-x$. As before $D-D'\ge3$
is even, so $D\ge4$ and (10) applies. This proves (7). $\square$

## 4. Counting two neighboring classes together

**Theorem 3.** Take the polynomials $U,V,W_0$ from §2 at $p=2$
and assume $|\beta|r\le1/4$. Choose two centers $a_0,a_1$ with
$|a_0-a_1|=2r$, or just one center. Let $m,p_0$ be the counts
of zeros of $V,W_0$ on the **closed** disk of radius $2r$ around
either center. With arbitrary constants $C_i$ set
$$
      g_i(Z)=U(a_i+Z)-C_i V(a_i+Z)\exp(\beta Z).
$$
Then
$$
                    \sum_i d_r(g_i)\le2+m+2p_0 .                 \tag{11}
$$
The sum likewise bounds the total number of zeros on the small
closed disks. We require no convergence of the exponential on the
outer boundary.

The open disks of radius $2r$ are disjoint. Let $M_i,P_i$ be the
counts there as in §3. Thus $\sum_i M_i\le m$ and
$\sum_i P_i\le p_0$. If some $P_i>0$, use the first line of (7)
there and $d_r(g_j)\le M_j+2P_j+2$ on the other disk, if present.
If all $P_i=0$ but $p_0\ge1$, the sum is at most $m+4$, enough.

It remains to consider $p_0=0$. When $M_i\ge1$, (7) gives
$d_r(g_i)\le M_i+1$. We claim $d_r(g_i)\le1$ also for $M_i=0$.
The issue here is that $V$ may have zeros at distance **exactly**
$2r$ from $a_i$.

Write $V_i(Z)=V(a_i+Z)$ and $W_i(Z)=W_0(a_i+Z)$ in this paragraph.
The derivative of $(g_i/V_i)\exp(-\beta Z)$ is
$$
                      (W_i/V_i^2)\exp(-\beta Z).                  \tag{12}
$$
Its constant coefficient is nonzero. Divide each factor by its
constant term. The coefficient of order $j\ge1$ in $V_i/V_i(0)$,
multiplied in absolute value by $r^j$, is at most $2^{-j}$,
by factoring over the zeros at distances at least $2r$.
This bound holds also for its inverse square by series inversion.
At $j=1$ it is strict for that inverse square because of the
factor $-2$ in its linear coefficient. For $W_i/W_i(0)$ the
bound is strict at every positive order since all zeros are
strictly outside the closed disk. For the exponential use
$|\beta|r\le1/4$ and $\nu_2(j!)\le j-1$.
Thus the normalized coefficient of order $j$ of (12) has
the bound $2^{-j}$ after scaling by $r^j$, strict at $j=1$.

After integration the term of order $j+1$ is strictly smaller in
the radius-$r$ norm than the linear term for every $j\ge1$.
At $j=1$ use the strict bound just proved, and at $j\ge2$ use
$\nu_2(j+1)<j$. The last maximizing index of the primitive is
at most one. The factors $V_i$ and $\exp(\beta Z)$ both have
index zero at $r$, so $d_r(g_i)\le1$. Summing gives (11).
$\square$

**Application.** In the notation of §2 one can choose pairs
of classes modulo $2^{T+1}$ inside classes modulo $2^T$, and
$r=2^{-T-1}$. For a principal unit $\mu$ with
$\nu_2(\mu^{2^{T+1}}-1)\ge2$, use the same logarithm as in §2
at $t=T+1$. Each occupied parent class costs two in (11), and
the additional costs sum to at most $\deg V+2\deg W_0$ across
all parents since their closed disks are disjoint. To count the
parents one can sometimes use a rational function of smaller
degree. For example, if $\mu=\tau(\gamma)/\gamma$ for an
automorphism preserving the chosen valuation, then
$\nu_2(\gamma^{x-y}-1)\ge1$ implies $\nu_2(\mu^{x-y}-1)\ge1$
for a unit $\gamma$. Thus separation at valuation below one
for powers of $\mu$ forces it for the corresponding powers of
$\gamma$. See [Uniform interpolation](sparse-root-uniform.md)
for the use of a tree of distances in this step.

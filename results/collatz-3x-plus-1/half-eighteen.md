# A jump larger than eighteen percent of the odd period at six mismatches

Assume a positive integer Collatz cycle at or above $H=2^{71}$ has
$q=137528045312$ odd operations and $p=217976794617$ halvings.
These counts follow at ordinary length $355504839929$ by the
[count reduction](../../ConjectureLab/CollatzHeightPeriods.lean).
Write $2^{e_i}X_{i+1}=3X_i+1$ for its odd inputs, cyclically modulo
$q$, and $n=q/2=68764022656$.

**Theorem.** If exactly six indices have $e_i\ne e_{i+n}$ then
$$
                   \boxed{\Delta=\max_i |e_i-e_{i+n}|>0.18q.}
$$
In particular, if $\max_i e_i\le 1+0.18q$ then there are at least
eight mismatches, by [the half-turn bound](half-turn.md) and evenness.
These are restrictions on possible cycles. Existence at this period
remains open.

The proof begins with the location of all small inputs under
the weaker cap $\Delta\le q/5$. A comparison of pairs 2 and 3
bounds the difference of two integers and also gives a congruence
for this difference. A second comparison involves the path from
the larger start of pair 3 to the smaller start of pair 2. When
pair 3 is shorter than pair 2, we use one additional congruence
after dividing out a power of 2.

## 1. Set-up

Suppose for a contradiction that exactly six mismatches occur and
$\Delta/n\le t=0.36$. Use [the one-fifth result](half-fifth.md),
including §6, and its notation. Cutting just after the mismatches
gives three pairs of blocks with one reversal. Their starts in
cyclic order are $x_1,x_2,x_3,y_1,y_2,y_3$ with $x_i<y_i$.
Write
$$
 \begin{gathered}
 (a_1,a_2,a_3)=(a,b,c),\quad a+b+c=1,\quad
 A_i=a_i+E_i,\quad (A_1,A_2,A_3)=(A,B,D),\\
 \alpha=\log_2 3=1+\beta,\quad 0.5849<\beta<0.585,\quad
 L(x)=(\log_2 x)/n,\quad (l,u,v)=(L(x_1),L(x_2),L(x_3)),\\
 Y_i=L(y_i),\quad h_i=(y_i-x_i)/2^{nA_i},\quad Z_i=L(h_i).
 \end{gathered}
$$
The lengths are $na_i$, the minimum exponent sums in the pairs
are $nA_i$, all $E_i\ge0$, and all $h_i$ are positive odd integers.
For $d_i$ subtract the sum of the next $n$ exponents from $p/2$
starting at $x_i$, and divide by $n$. Write
$$
 (d_1,d_2,d_3)=(d,m,e),\qquad r=m-d,\quad j=m-e,\quad Q=d+e.
$$
By the cited result
$$
   0.20<r\le t,\qquad 0<j\le t,\qquad 0<Q\le t,\qquad
   m+e=r+Q\le 2t .
$$
The exponent sums divided by $n$ on the smaller path are $A+r,B,D$,
and on the larger path $A,B+j,D+Q$. Multiplication by $n$ gives
integers in all exponents below.
Affine subtraction gives
$$
 \begin{aligned}
 3^{na}h_1&=y_2-2^{nr}x_2=2^{nB}h_2-(2^{nr}-1)x_2,\\
 3^{nb}h_2&=2^{nj}y_3-x_3=2^{n(D+j)}h_3+(2^{nj}-1)x_3,\\
 3^{nc}h_3&=2^{nQ}x_1-y_1.
 \end{aligned}                                                \tag{1}
$$

Let $W$ be the weight of pair 2 from [the one-fifth proof](half-fifth.md).
It is the only pair with inputs at most $2^{1000000}$. Put
$$
 C=\beta-W<0.5014,\qquad F=C-W<0.4178,\qquad W>0.0836 .
$$
In the inequalities below one may use
$\epsilon=10^{-7}$ for the final rounding of each displayed comparison.
We keep $1/n$ or its multiples in the estimates leading to the
numerical comparisons.

The total positive correction in normalized logarithms over a lap
is $\tau/n$ with $0<\tau=p-q\alpha<10^{-10}$.
As $nd_i$ are positive half-integers, the bounds
$|Y_i-L(x_i)-d_i|\le\tau/(2n)$ give $y_i/x_i>4/3$.
Consequently $0<Y_i-A_i-Z_i<2/n$. Use these facts with (1) or
with the homogeneous increases along the smaller path. They give
$$
 \begin{aligned}
 &|Z_1-(u+m-\alpha a)|,\quad |Z_2-(v+m-\alpha b)|<4/n,\\
 &h=l-E_1,\qquad u+r-\beta a-1/n<h\le u+r-\beta a .
 \end{aligned}                                                \tag{2}
$$
In fact $u=l+\beta a-E_1-r+\xi_1$ and
$v=u+\beta b-E_2+\xi_2$ with $0<\xi_i<1/n$.

We record the following bounds from $E_2\ge u+W+2/n$ and
$m=\beta+\tau/(2n)-E_1-E_2-E_3$.
$$
 \begin{aligned}
 &m+u+E_1+E_3<C,\qquad
 b+W+Z_2\le m,\qquad E_1+u+Z_2\le F-b,\\
 &v\le\beta b-W-1/n,\qquad
 c+Z_3\le Y_3\le\beta b-W+e,\qquad
 a+Z_1\le Y_1\le C-\beta a,\qquad l+d\le C-\beta a+1/n .
 \end{aligned}                                                \tag{3}
$$
The bound on $Y_1$ follows along $x_2\to x_3\to y_1$.
In particular
$$
 \begin{gathered}
 a\le C/\alpha<0.317,\quad b\le F<0.4178,\quad c>0.265,\\
 e\ge1+W-a-\alpha b>0.104,\quad
 a+\beta b\ge1+2W-2t>0.4472,\quad h>0.014 .
 \end{gathered}                                                \tag{4}
$$
For $a+\beta b$ use $m+e\le2t$ and $m\ge b+W$.

## 2. Two sums and two differences

The positive integer
$$
 \begin{aligned}
 3^{na}h_1x_3+3^{nb}h_2x_2
   &=2^{nB}h_2x_3-2^{nr}x_2x_3+2^{nj}x_2y_3
 \end{aligned}
$$
is divisible by $3^{n\min(a,b)}2^{n\min(B,r,j)}$.
Its log is at most $u+v+m+2/n$ by (1).
Similarly, using $y_1$ in the first summand,
$$
 \begin{aligned}
 3^{na}h_1 y_1+3^{nc}h_3x_2
 &=2^{nB}h_2 y_1-2^{nr}x_2 y_1+2^{nQ}x_1x_2
 \end{aligned}
$$
has log at most $Y_1+u+m+2/n$ since $Q-d=e<m$.
Thus (2) gives
$$
 \begin{aligned}
 \min(B,r,j)&\le\max(v+Z_1,u+Z_2)+6/n,\\
 \min(B,r,Q)&\le Y_1+Z_1+\alpha(a-c)_++6/n ,
 \end{aligned}                                                \tag{5}
$$
where $x_+=\max(x,0)$.

For the differences put
$$
 R_2=\frac{3^{nb}h_2}{2^{n(D+j)}h_3},\qquad
 R_3=\frac{3^{nc}h_3}{2^{nQ}x_1},\qquad
 R_{31}=\frac{3^{n(c+a)}h_3}{2^{n(Q+A+r)}x_2},\qquad
 \delta=\min(e,h).
$$
By (1), $0<R_2-1<2^{2-ne}$ and $0<1-R_3<2^{1-ne}$.
On the path $y_3\to x_1\to x_2$ all normalized logs are at least
$\delta-2/n$. Indeed on the first block the ratio of corresponding
inputs on the two sides starts above $2^{ne-1}$ and can decrease
by a factor at most $2^\tau$ up to the last input. On the second
block every proper prefix has excess at most $nE_1$.
Multiplication along this path gives
$$
 R_{31}=(1-x_3/y_3)\exp(-E),\qquad
 0<E\le(q/3)2^{2-n\delta}.
$$
In particular $R_3/R_2$ and $R_{31}/R_2^2$ are less than 1.
They and their reciprocals differ from 1 by less than
$2^{5-ne}$ and $2^{45-n\delta}$ respectively, since
$q<2^{38}$ and $\delta>0.014$.

Set
$$
 P=D+j-Q,\qquad S=2(D+j)-Q-A-r,\qquad x_-=\max(-x,0).
$$
The ratios above are those of the subtracted term to the first
term in the following positive integers.
$$
 \begin{aligned}
 I&=2^{nP_-}3^{n(b-c)_+}x_1 h_2
       -2^{nP_+}3^{n(c-b)_+}h_3^2,\\
 J&=2^{nS_-}3^{n(3b-1)_+}x_2 h_2^2
       -2^{nS_+}3^{n(1-3b)_+}h_3^3 .
 \end{aligned}                                                \tag{6}
$$
Define
$$
        V=\alpha(3b-1)_++u+2Z_2,\qquad
        U=\alpha(1-3b)_++3Z_3 .
$$
Estimating $J$ relative to the term free of a power of 2 gives
$$
 \max(U,V)\ge\delta-45/n,\qquad 0<V-U-S<1/n.                  \tag{7}
$$
The second bound is the negative normalized log of $R_{31}/R_2^2$.

## 3. A congruence for the first difference

When $P>0$, (6) gives
$$
       0\le L(I)<\alpha(b-c)_++l+Z_2-e+5/n .                 \tag{8}
$$
Put $G=\alpha(c-b)_++Z_3+v$.
If also $Q-j>10/n$, we have
$$
                  G\ge\min(Q,j,A,P).                        \tag{9}
$$
Indeed $|l+Q-\alpha c-Z_3|<1/n$ by $R_3$.
Using (2) and (8) gives $G-L(I)>Q-j-10/n>0$.
By (1) and elimination of $x_1$,
$$
 \begin{aligned}
 (2^{nQ}-1)I={}&(2^{nj}-1)3^{n(c-b)_+}h_3x_3\\
   &+2^{nP}3^{n(c-b)_+}h_3^2+2^{nA}3^{n(b-c)_+}h_1h_2 .
 \end{aligned}                                                \tag{10}
$$
For example, first substitute $2^{nQ}x_1=3^{nc}h_3+y_1$
into $2^{nQ} I$ and use $3^{nb}h_2-2^{n(D+j)}h_3=(2^{nj}-1)x_3$.
Then use $y_1=x_1+2^{nA}h_1$.
The positive difference $3^{n(c-b)_+}h_3x_3-I$ is divisible
by $2^{n\min(Q,j,A,P)}$, proving (9).

## 4. Pair 3 at least as long as pair 2

Assume $c\ge b$. Thus $c\ge(1-a)/2>0.3415>a$ and by (3),
$e\ge(1-\beta)c+W>0.225$. We have $Q-j=2e-r>0.09$.
If $P\le0$, comparison of $I$ with its second term gives
$$
 L(I)<\alpha(c-b)+2Z_3-e+5/n
 \le(\alpha-2)(1-a)-2W+e+5/n<0 .
$$
Hence $P>0$ and both (8) and (9) apply.

By (8), $e\le l+Z_2+5/n$. Using (3), (4), $m-d\le t$
and $Z_2\le m-b-W$ gives
$$
 e\le F-\beta a-b+t+6/n,\qquad
 (1-\beta)a+\beta b\ge1+W-F-t-6/n>0.30579 .                  \tag{11}
$$
Thus $b>0.298$ and $B\ge b+W>t$.
Also $b<0.391$ by $a+\beta b>0.4472$ and $a+2b\le1$.
We have
$$
                    a+\beta b<0.517                         \tag{12}
$$
since $b\le(1-a)/2$ and $a<0.317$.

There are two alternatives in (7).

**If $U\ge\delta-45/n$**, then
$e\le U+F-b+50/n$, since $h=l-E_1\ge e-Z_2-E_1-5/n$.
Using $Z_3\le\beta b-W+e-c$ gives
$$
   2e\ge 3+3W-F-3a-(2+3\beta)b-\alpha(1-3b)_+-50/n.           \tag{13}
$$
As $e\le2t-b-W$, it follows that
$$
           3(a+\beta b)\ge3+5W-F-4t-\alpha(1-3b)_+-50/n.
$$
The right side without the positive-part term exceeds $1.5601$,
so $b<1/3$ by (12). Since $r,Q\ge m+e-t$, (5) gives
$$
 e\le 2C+t-b-W-(1+2\beta)a+6/n .
$$
Combine with (13) to obtain
$$
 (4\beta-1)a+3b\le4C+2t+F+\alpha-3-5W+62/n<1.311 .
$$
However (11) gives the contradiction
$$
 1.339a+3b>1.339a+3(0.30579-0.4151a)/0.585>1.317
$$
by $a<0.317$.

**If $V\ge\delta-45/n$**, use
$e\le V+E_1+Z_2+50/n$ and $E_1+u+Z_2\le F-b$ to get
$$
 e\le F-b+2Z_2+\alpha(3b-1)_++50/n .                         \tag{14}
$$
Now $Z_2\le2t-e-b-W$ and $e\ge1+W-a-\alpha b$ imply
$$
         3(a+\beta b)\ge3+5W-F-4t-\alpha(3b-1)_+-50/n.
$$
By (12), $b>1/3$. Substituting $a=1-b-c$ yields
$$
                         c-b<0.17b-0.048 .
$$
By (3) and $e\le2t-b-W$,
$$
 G\le 2t-3W-(2-2\beta)b+\beta(c-b)<0.4412-0.7305b .
$$
As $A\ge a>1.048-2.17b$ and
$Q\ge m+e-t\ge c+(1-\beta)b+2W-t$, both $A,Q$ exceed $G$.
Thus (9) gives $j\le G+(Q-D)_+<0.461-0.73b$.
Using $j\ge2b+2W-2t$ gives $b<0.372$.
But $2m\le2t+j$ and $Z_2\le m-b-W$ in (14) give
$$
 0.415b+0.0836<e\le F-2W+2t+j-\alpha+3\beta b+50/n
                 <-0.153+1.025b .
$$
This is impossible for $b<0.372$, completing this case.

## 5. Pair 3 shorter than pair 2

Now $c<b$, so $b>0.3415$, $m>0.425$, $B>0.425$ and
$j\ge2m-2t>0.13$. As $u+Z_2\le F-b<0.077$, the first inequality
of (5) gives
$$
             \min(r,j)\le v+Z_1+6/n\le F+\beta b-\alpha a+6/n .
$$
If $e\le d$, then $r\le j$ and $r\ge m+e-t\ge1-a-\beta b+2W-t$.
It follows that $\beta a\le F+2\beta b-1-2W+t+6/n<0.100$.
This would give $a<0.171$ and $e\ge1+W-a-\alpha b>0.24$,
inconsistent with $2e\le Q\le t$. Thus $e>d$ and $r>j$.

Since $j\ge2b+2W-2t$, we obtain
$$
 \alpha a<0.97061-1.415b,\qquad
 c>0.3875-0.1073b>0.3426,\qquad b>0.349 .                    \tag{15}
$$
This gives $e\ge c-\beta b+W>0.181$, so $Q-j=2e-r>0.002$.
Also $P\ge c+j-Q>0.112$. Thus (9) applies with $G=Z_3+v$.
By (3),
$$
       G\le2t-3W+(2\beta-1)b-c<0.4692+0.17b-c<0.20 .
$$
Both $A\ge1-b-c$ and $Q\ge c+(1-\beta)b+2W-t$ exceed $G$.
Hence $G\ge\min(j,P)$. Using $j\ge2b+2W-2t$ we have
$$
      1.83b+c<1.022\qquad\text{or}\qquad 1.83b+2c<1.382 .
$$
Either alternative combined with (15) gives $b<0.376$.
Consequently
$$
 \begin{gathered}
 c>0.347,\quad a>0.248,\quad a<b,\qquad
 j\le G+(Q-D)_+<0.4822+0.17b-c<0.20,\\
 e=m-j>0.23,\qquad r-j=e-d>0.10.
 \end{gathered}                                                \tag{16}
$$

We next use (7). Since $b>1/3$ we have $U=3Z_3$ and
$V=\alpha(3b-1)+u+2Z_2$.
By (2)–(3), $e\le2t-b-W$ and $u+m\ge\alpha a-4/n$,
$$
 \begin{aligned}
 U-e&\le4t-5W+(3\beta-2)b-3c<-0.10,\\
 U-h&\le5t-1-5W+(3\beta-1)b-2c+5/n<-0.02 .
 \end{aligned}
$$
Thus $V\ge\delta-45/n$ and $S>0$ by (7). We also have
$$
 \begin{aligned}
 V-e&\le(3\alpha-2)b+F-W-\alpha+j
         <2.925b-0.7685-c<-0.01,\\
 V-h&\le(3\alpha-2)b-\alpha-2W+t+\beta a+j+1/n
         <2.34b-0.32499-1.5849c<0.006 .
 \end{aligned}                                                \tag{17}
$$
For the first use $u+Z_2\le F-b$, $Z_2\le m-b-W$.
For the second use (2), $2m-r=m+d\le j+t$ and then (16).
In particular $\delta=h$ and $b>0.37$, since otherwise the second
line would give $V-h<-0.009$. Now
$$
 \begin{aligned}
 U-j&\le8t-8W+(3\beta-5)b-3c<-0.03,\\
 V-j&\le(3\alpha-2)b+F-W-\alpha+e<1.755b-0.6143<0.046 .
 \end{aligned}                                                \tag{18}
$$
Here $U-j\le3\beta b-3W+4e-3c-m$ before bounding $e$ and $m$.
The estimates (17)–(18) show that $V-\min(\delta,j)<0.046$
and $U<\min(\delta,j)-0.02$.

## 6. Using the quotient in a second congruence

In the range (16) set
$$
 T=\frac{h_1x_3+3^{n(b-a)}h_2x_2}{2^{nj}} .
$$
This is a positive integer by the first divisibility in §2
because $a<b$ and $j<\min(r,B)$. Its log is at most
$\alpha(b-a)+u+Z_2-j+10/n$, using (2).
The same identity, divided by $2^{nj}$, gives
$$
 3^{na}T=2^{n(B-j)}h_2x_3-2^{n(r-j)}x_2x_3+x_2 y_3 .
$$
As $y_3=x_3+2^{nD}h_3$ and $3^{nb}h_2=2^{nj}y_3-x_3$,
we obtain
$$
              T\equiv-3^{n(b-a)}x_2h_2\pmod {2^{n\lambda}},
 \qquad       \lambda=\min(B-j,r-j,D,j)>0.10 .
$$
The power of 3 may be cancelled since the modulus is a power of 2.

Because $S>0$ and $b>1/3$, the second integer in (6) is
$$
             J=3^{n(3b-1)}x_2h_2^2-2^{nS}h_3^3 .
$$
The identity $(b-c)+(b-a)=3b-1$ now gives
$$
          J+3^{n(b-c)}h_2 T\equiv0\pmod {2^{n\min(S,\lambda)}} .
$$
This integer is positive. The bound on the relative difference in
§2 and the estimate for $T$ give
$$
       \min(S,\lambda)\le V-\min(\delta,j)+46/n .
$$
The right side is below $0.047$, whereas $\lambda>0.10$.
Also $S>V-U-1/n>V-\min(\delta,j)+0.02-1/n$ by (7) and (18).
This is the final contradiction.

## Sources

The reductions used above are in [the half-turn proof](half-turn.md),
[the six-mismatch argument](half-six.md), [the reversing-block
estimate](reversing-block.md) and [the one-fifth proof](half-fifth.md).
The weights there use the [reciprocal estimate](score.md).
A related use of rational approximations at a half-turn appears in
[the Armstrong research notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-s-unit-approximation-law/README.md),
an AI-assisted source. Published background includes
[C. Hercher, *There are no Collatz m-cycles with m ≤ 91*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf),
Journal of Integer Sequences 26 (2023), Corollary 29,
the [corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)
and [D. Bařina, *Improved verification limit for the convergence of the Collatz conjecture*](https://doi.org/10.1007/s11227-025-07337-0),
Journal of Supercomputing 81 (2025).

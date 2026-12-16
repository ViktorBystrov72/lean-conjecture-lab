# Total size of the three jumps at six half-turn mismatches

Let $q=137528045312$, $p=217976794617$, and $n=q/2$.
Consider a positive Collatz cycle at or above $2^{71}$ with
$q$ odd operations and $p$ halvings, as at [ordinary period
$355504839929$](../../ConjectureLab/CollatzHeightPeriods.lean).
Write $2^{e_i}X_{i+1}=3X_i+1$ on the odd inputs and suppose exactly
six indices modulo $q$ have $e_i\ne e_{i+n}$.

**Theorem.** Counting each unequal pair once,
$$
                  \boxed{\displaystyle
          \sum_{i=0}^{n-1}|e_i-e_{i+n}|>0.31q .}
$$
The sum controls the total excess available to the minimum
exponents in finer projections. This is a different quantity
from the [single reversing jump](half-reversal-over-fifth.md).
The proof below uses no bound on that jump.

## 1. The three pairs

By the [reversing-block theorem](reversing-block.md), cutting
after the mismatches gives starts in the order
$x_1,x_2,x_3,y_1,y_2,y_3$, where $x_i<y_i$. Write $na,nb,nc$
for the lengths in each half, with $a+b+c=1$, and use
$$
 \begin{gathered}
 L(X)=\log_2(X)/n,\quad \alpha=\log_2 3=1+\beta,\quad
  0.5849<\beta<0.585,\quad\gamma=1-\beta,\\
 (l,u,v)=(L(x_1),L(x_2),L(x_3)),\qquad Y_i=L(y_i),\\
 (A_1,A_2,A_3)=(A,B,D)=(a+E_1,b+E_2,c+E_3),\qquad
 h_i=(y_i-x_i)/2^{nA_i},\qquad Z_i=L(h_i).
 \end{gathered}
$$
Here $nA_i$ is the lesser exponent sum in pair $i$, $E_i\ge0$,
and each $h_i$ is a positive odd integer. Write $nd,nm,ne$ for
$p/2$ minus the exponent sums over the half-laps starting at
$x_1,x_2,x_3$, respectively. These are positive half-integers.
Put
$$
 p_\pm=(\pm(d-m))_+,\quad j_\pm=(\pm(m-e))_+,\quad
 Q=d+e,\qquad M=m+p_++j_-,\quad
             \nu=\min(d,m),\quad\lambda=\min(d,m,e),
$$
where $t_+=\max(t,0)$. By the [half-turn identities](half-six.md)
the three jumps have absolute sizes $n|d-m|,n|m-e|,nQ$, with
sum $2nM=qM$. Also
$$
 \begin{aligned}
 &d,m,e\le M=\beta+(p-q\alpha)/(2n)-E_1-E_2-E_3,\\
 &A_i+Z_i\le Y_i,\qquad
  |Y_1-l-d|,\ |Y_2-u-m|,\ |Y_3-v-e|<1/(2n).
 \end{aligned}                                                    \tag{1}
$$

Take the original nonnegative weights of
[the reversing-block proof, §1](reversing-block.md). Thus $w_3=0$
by that theorem, $E_i\ge w_i$ and
$$
                    W=w_1+w_2>0.0836,\qquad C=\beta-W<0.5014 .
$$
Call $i$ active when $w_i>0$. At each active block, (1) and
the prefix bound $E_i\ge L(x_i)+w_i+2/n$ give
$$
 a_i+w_i\le d_i,\qquad Z_i\le d_i-a_i-w_i,\qquad
                   M+L(x_i)<C ,                              \tag{2}
$$
where $(a_i)=(a,b,c)$ and $(d_i)=(d,m,e)$.
The total positive correction to $L$ over any segment of a lap
is less than $1/n$.

Assume for contradiction that $M\le0.31$ and put $U=M-W<0.2264$.
When block 2 is active, the path $x_2\to x_3\to y_1$ gives
$$
           Z_3+c\le\beta b-w_2+e,\qquad
                     a+w_1\le\beta(1-a)-w_2 .
$$
In fact $v\le\beta b-w_2-j_--1/n$ from the exponent sum
$n(B+j_-)$, and the next sum is $nD$.
If only block 2 is active, then
$a\le C/\alpha<0.317$, $b\le U$, $c\le\alpha U$. This contradicts
$a+b+c=1$. Thus block 1 is active.

## 2. Comparing the first two pairs

Subtracting the two recurrences over each pair gives
$$
\begin{aligned}
 3^{na}h_1&=2^{n(B+p_+)}h_2+(2^{np_+}-2^{np_-})x_2,\\
 3^{nb}h_2&=2^{n(D+j_+)}h_3+(2^{nj_+}-2^{nj_-})x_3,\\
 3^{nc}h_3&=2^{nQ}x_1-y_1 .
\end{aligned}                                                     \tag{3}
$$
All inputs are units modulo $3$ by their incoming steps. In the
last line write $y_1=x_1+2^{nA}h_1$. From this line and the
second we obtain
$$
 \nu_3(h_1)=\nu_3(2^{nQ}-1)<30,\qquad
 \nu_3(h_3)=\nu_3(2^{n|m-e|}-1)<30 .                         \tag{4}
$$
Indeed for $0<k<2n$ the valuation of $2^k-1$ is zero for odd
$k$ and $1+\nu_3(k/2)$ for even $k$ by lifting the exponent.
Both $nb,nc$ exceed $30$ by the reversing-block theorem, and
$m\ne e$ at the second mismatch.

Define
$$
 R_1=\frac{3^{na}h_1}{2^{n(B+p_+)}h_2},\qquad
 R_2=\frac{3^{nb}h_2}{2^{n(D+j_+)}h_3},\qquad
 R_3=\frac{3^{nc}h_3}{2^{nQ}x_1}.
$$
Whenever $\lambda>0.1$, (1), (3) give
$$
 |1-R_1|<2^{2-n\nu},\qquad |1-R_2|<2^{2-n\min(m,e)},\qquad
                         0<1-R_3<2^{1-ne}.                    \tag{5}
$$
For example, the error for $R_1$ is at most
$2^{np_-}x_2/(y_2-x_2)$, and $m-p_-=\nu$.
For $m>e$ we also have
$R_2-1\ge 2^{-ne-2}$ from $2^{n(m-e)}-1\ge2^{n(m-e)-1}$.

Use $\lesssim$ for inequalities allowing $10^{-7}$ added on the
right. The ratio comparisons below use at most $20/n$ each before
rounding, with less than $2000/n$ total error in any substitution.
When $b-a>0.02$ and $\lambda>0.1$ we have
$$
               \lambda\lesssim
         \max\big(\alpha(b-a)+2Z_2,\ Z_1+Z_3\big).             \tag{6}
$$
In fact $R_2/R_1$ differs from one by less than $2^{5-n\lambda}$.
Apart from powers of 2 its terms are $3^{n(b-a)}h_2^2$ and
$h_1h_3$. They cannot agree up to a power of 2 by (4). After
clearing powers of 2 the integer difference has size at least one.
As the inverse ratio differs from one by less than $2^{6-n\lambda}$,
either term has log at least $\lambda-6/n$. Use the term with
no remaining power of 2. The same comparison will be used with
other quotients below.

Suppose block 2 is active as well. Then $a+b\le 2M-W<0.5364$,
$c\le\alpha(M-w_2)$ and $c\le M+\beta b-w_2$. Consequently
$$
 \begin{aligned}
 &w_2\le((2+\alpha)M-W-1)/\alpha<0.0176,\qquad
  0.198<a<0.244,\qquad b\ge(1-2M+W)/\alpha>0.292,\\
 &d,e\ge1+W-(1+\alpha)M>0.282,\qquad m\ge b .
 \end{aligned}
$$
For $a$ use $a\ge1-(1+\alpha)M$ and $a\le U+w_2$.
For $d$ use $d\ge1-b-c+w_1$ and for $e$ use
$e\ge1-a-\alpha b+w_2$. Now (2) and the active bound on
$Z_3$ give
$$
 \begin{aligned}
 \alpha(b-a)+2Z_2&\le 2M-\gamma b-\alpha a-2w_2<0.19,\\
 Z_1+Z_3&\le 2M-W-1+\alpha b<0.028 .
 \end{aligned}
$$
This contradicts (6), leaving only block 1 active.

## 3. Only the first block is active

Now $w_1=W$. Put $s=a+b=1-c$. Follow the smaller inputs from
$x_1$ through the first two blocks. Their exponent sums divided
by $n$ are $A+p_-$ and $B+j_-$. Since $E_1\ge l+W+2/n$,
$$
 \begin{aligned}
 a+Z_1&\le d-W\le U,\\
 b+Z_2&\le\beta a-W+\nu,\qquad
 c+Z_3\le\beta s-W+\lambda .
 \end{aligned}                                                    \tag{7}
$$
Indeed $m-p_-=\nu$ and $e-p_--j_-\le\lambda$.
The slack $2/n$ absorbs the log corrections in the transitions
and (1). In particular
$$
 \begin{aligned}
 &s\ge(1+W-\lambda)/\alpha\ge(1-U)/\alpha>0.488,\\
 &0.165<a\le U,\quad b>0.2616,\qquad
 c\ge1-(1+\alpha)U>0.4147,\qquad \lambda\ge\alpha c-C>0.155.
 \end{aligned}                                                    \tag{8}
$$
For the bounds on $a,c$ use $s\le U+\alpha a$.

The second entry of the maximum in (6) satisfies
$$
      Z_1+Z_3-\lambda\le U-a+C-\alpha c<-0.09 .
$$
By (8), $b-a>0.02$, so (6) gives
$$
 \lambda\lesssim\alpha(b-a)+2Z_2
        \le 2(\nu-W)-\gamma s,\qquad \nu-\lambda>0.059 .       \tag{9}
$$
The last bound follows from
$\nu-\lambda\gtrsim 2W+\gamma s-\nu$ using (8) and $\nu\le0.31$.
So $\lambda=e<m$. Combining (8) and (9),
$$
      2\beta e\lesssim2\alpha U-\gamma(1+W),\qquad
                         e<0.2292,\quad s>0.539 .              \tag{10}
$$
Indeed $\alpha-\gamma=2\beta$. For $s$ use
$1.585\cdot0.539<1.0836-0.2292$.

### 3.1. A square against a cube

Since $R_2-1\ge2^{-ne-2}$ while $|1-R_1|<2^{2-n\nu}$,
(9) gives $R_2^2>R_1^3$. Their quotient differs from one by less
than $2^{8-ne}$. Its terms up to powers of 2 are
$3^{n(2b-3a)}h_2^5$ and $h_1^3h_3^2$. As in (6), this gives
$$
 e\lesssim\max\big(\alpha(2b-3a)_++5Z_2,\quad
                        \alpha(3a-2b)_++3Z_1+2Z_3\big).       \tag{11}
$$
The second term minus $e$ is at most
$$
 \begin{aligned}
 &3U+2C+e-3a-2\alpha c+\alpha(3a-2b)_+\\
 &\qquad\le3U+2C+e-2\alpha
       +\max\big(2\alpha U+(2\alpha^2-3)a,\ (5\alpha-3)a\big)
        <-0.08 .
 \end{aligned}
$$
For the first entry of the last maximum use
$c\ge1-U-\alpha a$. For the other entry use $b+c=1-a$.
If $2b\ge3a$, then the first term of (11) is at most
$5U-(3-2\beta)s<0.146$ by (7), (10), contrary to $e>0.155$.
Hence $2b<3a$ and
$$
            e/5\lesssim Z_2\le U+\alpha a-s .
$$
Using $s\ge(1+W-e)/\alpha$ and $a\le U$ gives
$$
           (1-\alpha/5)e\gtrsim1+W-\alpha(1+\alpha)U ,
                 \qquad e>0.228 .
$$
In turn $s\le(1+\alpha)U-e/5+10^{-7}<0.540$ and
$\alpha a\ge s+e/5-U-10^{-7}>0.3581$. In particular
$a>0.225$ and $c>0.46>2a$.

### 3.2. Comparing with the reversal

By (9), $1-R_3>2^{-ne-1}$ is greater than $|1-R_1^2|$.
The lower bound on $1-R_3$ follows from (1), (3).
Apply the same comparison to $R_3/R_1^2$, whose terms up to
powers of 2 are $3^{n(c-2a)}h_3h_2^2$ and $x_1h_1^2$.
We obtain
$$
             e\lesssim\max\big(\alpha(c-2a)+Z_3+2Z_2,\quad
                                    l+2Z_1\big).
$$
But (7) and (10) imply
$$
 \alpha(c-2a)+Z_3+2Z_2-e\le C+2U-2s<-0.12 .
$$
Also $l+2Z_1\le C+M-2W-2a<0.195$ by (2), (7), less than
$e>0.228$. This contradiction proves $M>0.31$.

## Scope

The proof depends on [the half-turn identities](half-six.md),
[the reversing-block result](reversing-block.md) and the
[reciprocal estimates](score.md). It gives a necessary condition
for six half-turn mismatches. The existence of a cycle at the
specified counts remains open. This argument awaits independent
review.

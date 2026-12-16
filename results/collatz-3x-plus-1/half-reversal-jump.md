# The reversing jump exceeds one sixth of the odd period

Let a positive integer Collatz cycle at or above $2^{71}$ have
$q=137528045312$ odd operations and $p=217976794617$ halvings,
as at [ordinary period $355504839929$](../../ConjectureLab/CollatzHeightPeriods.lean).
Set $n=q/2=68764022656$ and write $2^{e_i}X_{i+1}=3X_i+1$ at
the odd inputs, cyclically modulo $q$. Assume that exactly six
indices satisfy $e_i\ne e_{i+n}$.

At a mismatch compare the two odd inputs before the step and
again after the step. By [the six-mismatch argument](half-six.md)
exactly one of the three opposite pairs of mismatches reverses
their order.

**Theorem.** At the reversing pair,
$$
                        |e_i-e_{i+n}|>\frac{q}{6}.
$$

The [one-fifth jump theorem](half-over-fifth.md) concerns the
maximum over the three pairs. The present result locates a large
jump at a prescribed pair, including the case when another jump
is larger. We use a quotient that accounts for the order of two
exponents in the first block comparison. Its last application gives
two tiny integers that would have to be equal. Their ratio is
close to a power of two with strictly half-integral exponent.

## 1. Reduction to one arrangement of the blocks

As in [the reversing-block proof](reversing-block.md), cut just
after each mismatch and number the three pairs so that only
$3\to1$ reverses the order. In cyclic order the starts are
$x_1,x_2,x_3,y_1,y_2,y_3$ with $x_i<y_i$.
Write $na,nb,nc$ for the lengths and $nA,nB,nD$ for the smaller
exponent sums of the three pairs. Put
$$
 \begin{gathered}
 L(z)=\frac{\log_2 z}{n},\quad \alpha=\log_2 3=1+\beta,\quad
 \gamma=1-\beta,\quad 0.5849<\beta<0.585,\\
 a+b+c=1,\quad
 (A_1,A_2,A_3)=(A,B,D)=(a+E_1,b+E_2,c+E_3),\quad E_i\ge0,\\
 (l,u,v)=(L(x_1),L(x_2),L(x_3)),\qquad h=l-E_1,\qquad
 h_i=(y_i-x_i)/2^{nA_i},\qquad Z_i=L(h_i).
 \end{gathered}
$$
The $h_i$ are positive odd integers. The exponent sums over $n$
steps starting at $x_i$ are $p/2-nd_i$, with $(d_1,d_2,d_3)=(d,m,e)$
and each $nd_i$ a positive half-integer. The normalized absolute
jumps are $|m-d|,|m-e|,Q=d+e$. We assume for contradiction that
$$
                                Q\le1/3 .
$$

By the [one-fifth jump theorem](half-over-fifth.md),
one of $|m-d|,|m-e|$ exceeds $0.4$. Thus $m>\max(d,e)$,
since otherwise both differences would be bounded by $Q$.
We use the exclusion of small inputs from pair 1 in
[the one-fifth reduction, §§1–4](half-fifth.md). Those sections
apply under $Q\le0.4$ alone. In detail, §2 uses the general
signed block identities and $d>0.3$ when establishing
nonvanishing. In §3 the jump bound is used for $d\le0.4$,
$e\le0.4-d$ and $Q\le0.4$ in (4). In §4 the estimates use
$d+e\le0.4$ and $d\le0.4$. The two cases there both give the
required $d>0.3$. Pair 3 is excluded by the reversing-block
proof without a jump bound. Hence all inputs at most $2^{1000000}$
are in the smaller copy of pair 2.

Write $W>0.0836$ for its weight, $C=\beta-W<0.5014$ and
$F=C-W<0.4178$. Set
$$
                 r=m-d,\qquad j=m-e,\qquad s=r-j=e-d .
$$
The exponent sums divided by $n$ are $A+r,B,D,A,B+j,D+Q$
in cycle order. Thus
$$
 \begin{aligned}
  3^{na}h_1&=2^{nB}h_2-(2^{nr}-1)x_2=y_2-2^{nr}x_2,\\
  3^{nb}h_2&=2^{n(D+j)}h_3+(2^{nj}-1)x_3=2^{nj}y_3-x_3,\\
  3^{nc}h_3&=2^{nQ}x_1-y_1.
 \end{aligned}                                                   \tag{1}
$$

For brevity set $y=Z_2$. The basic estimates are
$$
 \begin{aligned}
 &m+u+E_1+E_3<C,\quad B\ge b+u+W,\qquad m\ge b+W+y,\\
 &u+E_1+E_3+y<F-b,\quad a\le C/\alpha<0.317,\qquad
                         v\le\beta b-W,\quad e\ge1+W-a-\alpha b,\\
 &u+r-\beta a-1/n<h\le u+r-\beta a,\qquad
                                |Z_1-u-m+\alpha a|<4/n,\\
 &|B+y-u-m|<3/n,\quad |D+Z_3-v-e|<3/n,\quad
                              |m+v-\alpha b-y|<4/n .
 \end{aligned}                                                   \tag{2}
$$
Here is a verification to specify their use for $r>0.4$.
The weight gives $E_2\ge u+W+2/n$, and
$m+\sum E_i=\beta+\tau/(2n)$, where
$0<\tau=p-q\alpha<10^{-10}$ by [the logarithm bounds](score.md).
The normalized log correction on any path of at most $q$ steps
is between $0$ and $\tau/n$, and the ratios $y_i/(2^{nd_i}x_i)$
are between $2^{-\tau/2}$ and $2^{\tau/2}$.
In particular $L(y_i)-A_i-Z_i$ lies between $0$ and $2/n$,
even if $nd_i=1/2$. Use $B+y\le L(y_2)$ and the excess bound
for $E_2$ to get $m\ge b+W+y$. Following $x_2\to x_3\to y_1$
gives $v\le\beta b-W-1/n$, $c\le L(y_3)\le\beta b-W+e$ and
$a\le L(y_1)\le C-\beta a$. The path $x_1\to x_2$ gives the
bound for $h$. The first identity in (1) gives the estimate for
$Z_1$ since $1-2^{nr}x_2/y_2>1/4$. The last three estimates
follow from the half-laps and the transition $x_2\to x_3$.

We have $b<0.4178$, $v<0.161$ and
$e>1.0836-0.317-1.585\cdot0.4178>0.104$.
Thus $j<0.4$, and it follows that
$$
 \begin{gathered}
 r>0.4,\quad 0<d<0.1014,\quad s>0,\quad h>0.2145,\qquad
 b>(1.0836-0.317-1/3)/1.585>0.273,\\
 y<0.145,\qquad c>0.265,\qquad j>0.066 .
 \end{gathered}                                                  \tag{3}
$$

Below, $\lesssim$ allows an additive $10^{-7}$ on the right,
and $\gtrsim$ is its reverse. Each linear comparison uses the
original errors before rounding, with less than $2000/n$ of
total error.

## 2. A comparison with the path from $y_3$ to $x_2$

Let $\kappa=\min(e,h)$ and put
$$
 \begin{gathered}
  R_2=\frac{3^{nb}h_2}{2^{n(D+j)}h_3},\qquad
  R_{31}=\frac{3^{n(c+a)}h_3}{2^{n(Q+A+r)}x_2},\\
  P_0=A+2e-D,\qquad
      J=2^{nP_0}x_2h_2-3^{n(1-2b)}h_3^2 .
 \end{gathered}
$$
The integer $nP_0$ is positive. In fact
$P_0\ge a+e-v-3/n$ by (2). When $c\ge b$,
$c\ge(1-a)/2>0.3415$ and $e\ge c-\beta b+W>0.225$.
When $c<b$ we have $a>1-2b>0.1644$.

By (1), $0<R_2-1<2^{2-ne}$. Multiplying the recurrences on
$y_3\to x_1\to x_2$ gives
$R_{31}=(1-x_3/y_3)\exp(-G_0)$ with
$0<G_0\le(q/3)2^{2-n\kappa}$. Indeed the inputs on the $y_3$
side start at more than $2^{ne-1}$ times the corresponding
smaller input, and the ratio drops by a factor less than 2
through the common prefix. In the block starting at $x_1$,
the excess of each proper prefix over its length is at most
$nE_1$. Therefore
$$
 1-2^{45-n\kappa}<
 \frac{R_{31}}{R_2}=
   \frac{3^{n(1-2b)}h_3^2}{2^{nP_0}x_2h_2}<1 .
$$
It follows that $J$ is a positive integer with
$$
 L(J)<P_0+u+y-\kappa+45/n,\quad
           0<P_0+u+y-\alpha(1-2b)-2Z_3<1/n .               \tag{4}
$$

Put $M_c=\alpha(c-b)_++2Z_3$ where $x_+=\max(x,0)$.
Since $1-2b=a+c-b$, the positive integer
$$
        3^{n(b-c)_+}h_1 J+3^{n(c-b)_+}x_2h_3^2
$$
is divisible by $2^{n\min(P_0,B,r)}$, by (1).
Combining (2) with (4) and $m>\kappa$ gives
$$
          \min(P_0,B,r)+\kappa\le u+m+M_c+51/n .             \tag{5}
$$

## 3. A quotient with a positive coefficient

Define
$$
 \begin{gathered}
  k=\max(d,m-B),\qquad r_0=m-k=\min(r,B),\qquad s_0=r_0-j=e-k,\\
  D_1=2^{n(B-r_0)}h_2-2^{n(r-r_0)}x_2
                       =\frac{3^{na}h_1-x_2}{2^{nr_0}} .
 \end{gathered}
$$
Here $s_0>0$. If $c\ge b$ use $e>0.225$ and $y<0.145$,
and if $c<b$ use $b>(1-a)/2>0.3415$, $y<0.0763$ and
$e>0.104$. In either case (2)–(3) give $k<e$.
The integer $D_1$ is positive since $2^{nB}h_2=y_2-x_2>
2^{nr}x_2$, using $nd\ge1/2$. Also $L(D_1)\le u+k+1/n$.

Write $a_0=\min(a,b)$ and put
$$
   T=\frac{3^{n(a-a_0)}h_1x_3+3^{n(b-a_0)}h_2x_2}{2^{nj}},
          \qquad V=\alpha(a-a_0)+Z_1+v .
$$
From (1) we have
$$
 \begin{aligned}
   3^{na_0}T&=x_2x_3+2^{ns_0}D_1x_3+2^{nD}x_2h_3,\\
   3^{na_0}\big(3^{n(a-a_0)}h_1x_3-T\big)
             &=(2^{nr_0}-2^{ns_0})D_1x_3-2^{nD}x_2h_3 .
 \end{aligned}                                                   \tag{6}
$$
Hence $T$ is a positive integer. Its numerator divided by
$3^{n(a-a_0)}h_1x_3$ equals
$$
                1+\frac{2^{nj}y_3/x_3-1}{y_2/x_2-2^{nr}} .
$$
This is below $6$ even for $nd=1/2$, and above $1.99$ since
$nm$ is large. Thus $L(T)\le V-j+3/n$, and the second
identity of (6) gives
$$
  j\le V+3/n,\quad \min(s_0,D)\le V,\quad
                   |V-u-y-\alpha(b-a)_+|<8/n .              \tag{7}
$$
Whenever $D>s_0$, we therefore have
$\min(B,r)=j+s_0\le2V+3/n$.

## 4. Excluding $c\ge b$

In this case $D\ge c>0.3415>e>s_0$ and
$$
      M_c\le 2e-X,\qquad X=\gamma(1-a)+2W>0.450 ,
$$
since $D+Z_3\le\beta b-W+e$. We first show that $P_0$
cannot realize the minimum in (5). Otherwise (4)–(5) give
$\kappa\lesssim u+y+Z_1$.

* If $\kappa=h$, this implies $a\lesssim d+u+y$ by (2).
  Thus $Q\gtrsim1+W-F-\beta b>0.42$.
* If $\kappa=e$, then $e\lesssim C+F-b-\alpha a$.
  Consequently $\beta(b-a)\gtrsim1+W-C-F>0.1644$.
  Also $L(J)\ge0$ in (4) gives
  $e\lesssim\alpha a+M_c\le2a+2e-0.5822$.
  Hence $a>0.124$, and the upper bound on $e$ yields
  $b\lesssim0.337+0.4151a$. This is incompatible with
  $b-a>0.281$ for $a>0.124$.

Suppose $\kappa=e$ and the minimum in (5) is $r$.
Then $Q\gtrsim X-u>0.348$, since $u<0.1014$ by (2)–(3).
If the minimum is $B$, then $e+y\gtrsim X$.
This implies $Q\gtrsim0.1644+b-0.4151a$. If $b\ge a$,
then $a+\alpha b\ge1+W-Q$ gives $b>0.2902$, whence
$Q\gtrsim0.1644+0.5849b>1/3$. Thus in this case $b<a$.

If $\kappa=h$ and the minimum is $r$, inserting
$h\ge u+r-\beta a-1/n$ into (5) gives
$m\lesssim2Q+a-0.5822$, hence $b\lesssim2Q+a-0.6658$.
If the minimum is $B$, then $h\lesssim y+2e-X$.
Use $r=m-d$ and $m\ge b+W+y$ to obtain the same bound
$b\lesssim2Q+a-0.6658$.

All remaining possibilities give $b-a<0.0009$.
By (7), $V<0.145+1.585\cdot0.0009+8/n<0.147$, whereas
$\min(B,r)>0.356$. This contradicts (7).

## 5. A second divisibility when $c<b$

Here $a>1-2b>0.1644$, $b>0.3415>a$, $a_0=a$,
$V=Z_1+v$. Write $\delta=0.4178-b\in(0,0.0763)$.
The following bounds will be used repeatedly.
$$
 \begin{aligned}
 &u+E_1+E_3+y<\delta,\qquad m>0.5014-\delta+y,\quad
                 v<0.160813-0.585\delta,\qquad a+c=0.5822+\delta,\\
 &e\ge\alpha a-u-v-7/n,\qquad e>0.196,\qquad
                   D>u+V+0.015 .
 \end{aligned}                                                   \tag{8}
$$
The lower bound involving $\alpha a$ follows from $j\le V+3/n$.
Take the weighted mean of $1+W-a-\alpha b$ and
$\alpha a+\gamma b+W-F-7/n$ with weights $\alpha,1$ to
obtain $e>0.196$. For the last estimate use
$$
      D-u-V\gtrsim1-b-u-C+\beta a-v
                         \ge1-F-C+\beta a-v>0.015 .
$$
Thus $D>s_0$ by (7), and $V>0.1999$ since $\min(B,r)>0.4$.

The integer $T_0=(h_1x_3-T)/2^{ns_0}$ is positive.
By (6),
$$
              3^{na}T_0=(2^{nj}-1)D_1x_3-2^{n(D-s_0)}x_2h_3 .
$$
In particular the positive integer $x_2T_0+D_1T$ is divisible
by $2^{n\min(j,s_0,D-s_0)}$, since the terms in $D_1x_2x_3$
cancel after multiplication by $3^{na}$. Compare the sizes using
$L(T_0)\le V-s_0$ and $L(D_1)\le u+k+1/n$. With
$\nu=\min(j,e)$ this yields
$$
       \min(j,s_0,D-s_0)+\nu\le u+k+V+5/n .                  \tag{9}
$$

## 6. Excluding $e\le j$

Since $2e\le m$, (8) gives
$$
          \alpha a\lesssim m/2+u+v
                     \le0.411513-0.085\delta,\qquad
          c>0.3225+\delta,\quad D>2v+0.0007 .
$$
In (9) the minimum cannot be $D-s_0$ by $D>u+V$.
The other two possibilities both imply
$$
                           2e\le u+2k+V+5/n .                \tag{10}
$$

Use
$$
 \begin{gathered}
 w=Q-j=2e-r,\quad P=D-w,\quad G=v+Z_3,\quad z=v+e-c,\\
             I=3^{n(b-c)}x_1h_2-2^{nP}h_3^2 .
 \end{gathered}
$$
Here $w\le d<0.1014$, so $P>0$. From (1), as in
[(4)–(5) of the one-fifth jump argument](half-over-fifth.md),
$I$ is a positive integer with
$$
 \begin{gathered}
 I\equiv h_3x_3\pmod{2^{n\mu}},\qquad \mu=\min(A,Q,j,P),\\
 \frac{2^{nw} I}{h_3x_3}
     =\frac{1-2^{-nj}}{1-y_1/(2^{nQ}x_1)}+K,\qquad
                         K=\frac{2^{nD}y_1}{3^{nc}x_3}.
 \end{gathered}                                                  \tag{11}
$$
For the congruence multiply both sides by $3^{nc}$ and reduce
using (1). The ratio lies strictly between $2$ and $2.01$
because $K$ is the correction product along $x_3\to y_1$,
and $n(j-e)\ge1/2$ gives $y_1/(2^{nQ}x_1)>2^{-nj}$.
In particular $I\ne h_3x_3$.

### 6.1. Nonnegative $w$

By (11), $\mu\le G+2/n$. Since $G\le2v+e-D+3/n<e-0.0007$,
both $Q,j$ exceed $G+2/n$. And $A-G\gtrsim1-b-2v-e>0.009$
since $e\le0.2507$. Thus $P\le G+2/n$, which gives
$3e\gtrsim2D+r-2v$. It follows that $e>0.241$ and $c<0.337$.
So $a>0.2452+\delta$, $u+V\lesssim u+C+v-\alpha a<0.274$
and $k<0.0924$ by $d\le1/3-e$ and $m-B\le y-u+3/n$.
This contradicts (10).

### 6.2. Negative $w$

Let
$$
 P'=D+B-m-e,\qquad R=2^{nP'}h_2h_3-x_2x_3,\qquad
 I_0=2^{nw-1}I-h_3x_3 .
$$
Now $P'>0.071$ by (2), (8) and $c>0.3225+\delta$.
Thus $R$ is integral, while $I_0$ is rational. We have
$$
             0<\frac{I_0}{h_3x_3}<\frac57\frac R{x_2x_3},
                 \qquad L(R)<u+E_3+40/n .                   \tag{12}
$$
Here are the details of the common correction estimate.
Let $G_+,G_-$ be the sums of $\ln(1+1/(3X))$ over the half-laps
$x_3\to y_3$ and $y_2\to x_2$. Then
$$
       1+R/(x_2x_3)=(1-x_2/y_2)(1-x_3/y_3)\exp(G_+-G_-).
$$
The input logs in normalized units on the three successive
blocks of the first path are at least $v-E_3,a,b$.
On the second path they are at least $b,c,h$. This uses the
proper prefix bound $nE_i$ for the excess over length and
$L(y_i)\ge A_i$. Thus
$$
  1/(3x_3)\le K-1\le (2q/3)2^{-n(v-E_3)},\quad
            0<G_+-\ln K,\ G_-\le(q/3)2^{-0.164n}.
$$
By the product identity and (11), the two ratios $R/(x_2x_3)$,
$I_0/(h_3x_3)$ differ from $K-1,(K-1)/2$ by less than
$2^{45-0.164n}$ and $2^{3-n\min(j,e)}$ respectively.
Both errors are less than $(K-1)/8$ by $v<0.161$ and
$j\ge e>0.196$. This proves (12).

Set $k_0=2^{1-nw}\ge4$. The integer
$$
 \begin{aligned}
 J_0&=x_2(I-k_0h_3x_3)+(1-k_0)h_3R\\
    &=x_2(I-h_3x_3)+(1-k_0)2^{nP'}h_2h_3^2
 \end{aligned}
$$
is negative. Indeed $I-k_0h_3x_3=k_0 I_0$ and
$(5/7)k_0<k_0-1$. It is divisible by $2^{n\min(P',\mu)}$
by (11), and its absolute value is below $k_0h_3R$. Hence
$$
            \min(P',A,Q,j,P)\le u+z-w+44/n .
$$
Since $u+z-w=u+v+m-Q-c$, the four entries $A,Q,j,P$ all
exceed this upper bound. Their differences from $u+z-w$ are
at least $1-b-C-v+Q$, $2Q+c-C-v$, $c+d-u-v$ and
$2c-u-v-e$, respectively. Each is above $0.05$ by (8),
$Q>0.196$ and $c>0.3225+\delta$.
Thus $P'\le u+z-w+44/n$, which gives
$$
              2c\lesssim r+v+y,\qquad a>0.2509,\qquad
                         k\le0.0175+y-u .
$$
For $a$ use $r\le C$, $v<0.161$ and $y<\delta$.
For $k$ use $d=m-r\lesssim C-u+v+y-2c$.
Now (8), (10) imply
$$
      3\alpha a\lesssim 4u+m+3v+2k
                         \le1.0194+u+2y<1.173 ,
$$
contrary to $3\alpha a>1.19$. This completes the case $e\le j$.

## 7. Excluding $e>j$

### 7.1. Upper and lower bounds for the first length

By (9), either
$$
      \alpha a\lesssim1.3351-2.415b,\qquad\text{or}\qquad
      D\lesssim2u+2e-\alpha a+v .                            \tag{13}
$$
To see this, if the minimum is $j$, then
$\alpha a\lesssim2u+2e-m+k+v$. For $k=d$ use
$2e+k\le2/3$, and for $k=m-B$ use $2u+k\le2\delta+3/n$.
If the minimum is $s_0$, then $\alpha a\lesssim2u+2k+v$.
For $k=d$ use $2k\le2/3-m$ since $2e>m$.
For $k=m-B$ we have $2u+2k\le2\delta+6/n$, inconsistent
with $\alpha a\ge1.5849(1-2b)$.
The remaining minimum $D-s_0$ gives the second alternative
since $D-s_0+j\le u+k+V+5/n$ reduces to
$D\le u+V+e-j+5/n$.

In the latter case use $s_0\le V$. For $k=d$ this gives
$2e\le1/3+V$, so
$$
       (2\alpha-1)a\lesssim 1/3+0.1698+0.17b,\qquad a<0.2647 .
$$
For $k=m-B$ use $e\le m+y+v-\alpha a+7/n$ instead to get
$$
       (3\alpha-1)a\lesssim0.5876+0.755b,\qquad a<0.241 .
$$
For the first estimate substitute $2e\le1/3+V$ into (13)
to get $c\lesssim1/3+3u+m-2\alpha a+2v$.
For the second use $c\lesssim 2u+2m+2y+3v-3\alpha a$.
Both estimates use $m+u<C$, $u+y\le\delta$.
Thus (13) implies
$$
           a<0.206+1.524\delta\qquad\text{or}\qquad a<0.2647 .
                                                                  \tag{14}
$$
We also have $a<0.292-0.369\delta$ from $V>0.1999$.

We next apply (5) with $M_c=2Z_3$. If $P_0$ realizes its
minimum, (4) gives
$$
      \kappa\lesssim C+F-b-\alpha(1-2b)
                             <0.241-2.1698\delta .
$$
But $e>m/2>0.2507-\delta/2$.
For $\delta\ge0.013$ we have $h>0.2145$, and for
$\delta<0.013$ both bounds in (14) give $a<0.2647$, so
$h>0.4-0.585\cdot0.2647-1/n>0.245$.
This excludes the minimum $P_0$.

If $r$ realizes the minimum, using $Z_3\le v+e-D+3/n$ in
(5) gives $2c\lesssim 2v+Q+u+(e-h)_+$.
For $B$ we similarly have $2c\lesssim2v+e+y+(e-h)_+$.
Since $e-h\lesssim\beta a+Q-m-u$, both imply
$$
            2a\gtrsim0.5094+2.17\delta
                                  -(0.585a+\delta-0.168)_+ .
$$
Consequently
$$
           a>0.2546+1.084\delta\qquad\text{or}\qquad
           a>0.262+0.452\delta .                             \tag{15}
$$
The first upper bound in (14) cannot accommodate either lower
bound in (15). For the left one this follows throughout
$0<\delta<0.0763$. For the right one use
$0.206+1.524\delta$ up to $\delta=0.04$ and
$0.292-0.369\delta$ thereafter.

It follows that the second alternative of (13) holds with
$k=d$ and $a<0.2647$. In particular $r_0=r$, $s_0=s$.
Now (15) gives $\delta<0.010$. Thus
$0.585a+\delta-0.168<0$ and the first lower bound of (15)
holds.

### 7.2. Two small quotients

The bounds just obtained give
$$
 \begin{aligned}
 &V\le C+v-\alpha a+4/n<0.2588-2.30\delta,\quad
                     D>0.3175+\delta,\\
 &0.2851<e<0.2961,\qquad d<0.0483,\qquad
               0.195<j<0.2163,\qquad s>0.2368 .
 \end{aligned}                                                   \tag{16}
$$
For $e$ use $2e\gtrsim1-b+\beta a-2u-v$ from (13)
and $2e\le1/3+V$. In particular $s>j$. We have
$D-s>0.0587$ and $B-r\le u+d-y+3/n<0.0584$.

In this range $D_1=2^{n(B-r)}h_2-x_2$.
The two expressions in §§3 and 5 for $T,T_0$ give
$$
  3^{na}(T-T_0)
      =2^{n(B-r)}h_2x_3+(2^{ns}-2^{nj})D_1x_3
                      +(2^{nD}+2^{n(D-s)})x_2h_3 .            \tag{17}
$$
So $T>T_0$ and $2^{n(B-r)}$ divides $T-T_0$.
In particular $B-r\le V-j+3/n$. Substituting
$B-r\ge u+d-y-3/n$ gives
$$
             \alpha a-v-y-10/n\le s\le V\le C+v-\alpha a+4/n .
$$
Thus $2\alpha a\lesssim0.823026-0.17\delta$, and we obtain
$$
 \begin{gathered}
     D>0.3225+1.05\delta,\qquad s>0.2426+1.30\delta,\\
     B-r>0.026,\qquad D+j-B>0.026 .
 \end{gathered}                                                  \tag{18}
$$
For $s$ use the first bound in (15). For the last line use
$B-r\ge e-s+u-y-3/n$ with (16) and
$D+j-B\ge D-e-u+y-3/n$.

Define the positive integer $U=(T-T_0)/2^{n(B-r)}$.
By (17),
$$
       3^{na}U\equiv h_2x_3
                           \pmod {2^{n\min(j,D-s)-n(B-r)}} .
$$
Meanwhile $3^{na}T_0\equiv x_2x_3\bmod 2^{n(B-r)}$
by the expression for $T_0$ in §5. By (16)–(18) both moduli
exceed $2^{0.026n}$, since $D-s-(B-r)=D+j-B$. Hence
$x_2 U-h_2T_0$ is divisible by a power of two above $2^{0.026n}$.
However
$$
 \begin{aligned}
  L(x_2 U)&\le V+s-m+y+6/n<0.017,\\
  L(h_2T_0)&\le y+V-s<0.017 .
 \end{aligned}
$$
The first inequality uses $s\le V$ and $m>0.5014-\delta+y$.
The second uses (16) and the lower bound on $s$ in (18).
Thus $x_2 U=h_2T_0$.

### 7.3. Half-integral exponent

The equality would imply
$$
               \frac{T}{T_0}=1+\frac{2^{n(B-r)}h_2}{x_2}
                            =1+2^{-nr}(y_2/x_2-1).
$$
The right side divided by $2^{nd}$ is between $0.99$ and
$1.01$ since $d=e-s>0.026$ by (16) and $s\le V$.
On the other hand $2^{nj}T/(h_1x_3)$ lies between $1.99$
and $2.01$ by §3 and this lower bound on $d$.
As $T_0=(h_1x_3-T)/2^{ns}$ and $j>0.195$,
the left side divided by $2^{1+n(s-j)}$ is also between
$0.99$ and $1.01$. Thus
$$
                    0.9<2^{1+n(2s-m)}<1.1 .
$$
But $ns$ is integral and $nm$ is a half-integer with fractional
part $1/2$. This is impossible, proving the theorem.

## Scope and sources

The hypotheses and the labelling of the three pairs are those of
[the six-mismatch proof](half-six.md). The exclusion uses the
[reversing-block estimate](reversing-block.md), the first four
sections of the [one-fifth reduction](half-fifth.md), and the
[one-fifth jump theorem](half-over-fifth.md). The common
correction in §6 is the one in the
[three-sixteenths proof](half-three-sixteenths.md).
The theorem does not require a bound on the other two jumps.
This research manuscript awaits independent review. It leaves
open the existence of a cycle at the given counts.

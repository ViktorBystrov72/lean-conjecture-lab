# A long block without small inputs at six half-turn mismatches

Suppose a positive Collatz cycle at or above $H=2^{71}$ has
$q=137528045312$ odd operations and $p=217976794617$ halvings.
These are the [counts at ordinary period $355504839929$](../../ConjectureLab/CollatzHeightPeriods.lean).
Write $n=q/2$ and
$$
                2^{e_i}X_{i+1}=3X_i+1
$$
on the odd inputs. Suppose exactly six indices have $e_i\ne e_{i+n}$.
Cut immediately after these indices. This gives three pairs of
opposite blocks. The order of the two inputs in each pair persists
up to and including its last input. By [the six-mismatch argument,
§§1–2](half-six.md), exactly one of the three pairs reverses the
order at its last step.

**Theorem.** Number the pairs $1,2,3$ with only $3\to1$ reversing.
Their lengths $na,nb,nc$ satisfy
$$
               a>0.005,\qquad b>0.031,\qquad c>0.031 .
$$
Every odd input in both copies of pair 3 exceeds $2^{1000000}$.
In fact **all odd inputs at most $2^{1000000}$ lie in one arc of
length strictly less than $q/4$**, in the smaller copies of pairs 1 and 2.
The theorem leaves the existence of the cycle and the six-mismatch
case open.

The proof of the length bound combines two adjacent blocks on the
larger side. To exclude even one small input, we first construct
a positive integer $D$ from two of the three pairs. Its small size
forces two exponents of 3 to be close. Two further comparisons,
one using a large common power of 3 and one using a large common
power of 2, resolve the resulting cases.

## 1. Notation and basic estimates

Use the order of pairs $1,2,3$ with only $3\to1$ reversing.
Write the inputs as $x_i<y_i$, so the path of starting inputs is
$$
            x_1,\ x_2,\ x_3,\ y_1,\ y_2,\ y_3,\ x_1.
$$
The lengths are $na,nb,nc$, with $a+b+c=1$. Put
$$
   L(x)=\frac{\log_2 x}{n},\qquad
   \alpha=\log_2 3=1+\beta,\qquad \tau=p-q\alpha.
$$
We use $0.5849<\beta<0.585$, $0<\tau<1$ and $n=68764022656$.
A segment of at most $q$ steps contributes a total positive correction
at most $\tau/n$ to its homogeneous log increase.

Write $Y_i=L(y_i)$ and $(l,u,v)=(L(x_1),L(x_2),L(x_3))$.
In this note the minimum exponent sums in each pair are **$nA_i$**,
so $A_1=a+E_1,A_2=b+E_2,A_3=c+E_3$, with $E_i\ge0$.
For each $x_i$ subtract the sum of the next $n$ exponents from
$p/2$ and divide by $n$, giving $d,m,e$, respectively. These
three numbers are positive. By [the half-turn identities](half-six.md),
$$
 \begin{aligned}
 & |Y_1-l-d|,\ |Y_2-u-m|,\ |Y_3-v-e|\le1/(2n),\\
 & d,m,e\le M=\beta+\tau/(2n)-E_1-E_2-E_3,\\
 & h_i=(y_i-x_i)/2^{nA_i}\text{ is a positive odd integer},\qquad
   Z_i=L(h_i),\qquad A_i+Z_i\le Y_i .
 \end{aligned}                                                \tag{1}
$$
Set $p_+=(d-m)_+$, $p_-=(m-d)_+$, $j_+=(m-e)_+$,
$j_-=(e-m)_+$ and $Q=d+e$, where $t_+=\max(t,0)$.
In pair 1 the sums on the smaller and larger sides are
$n(A_1+p_-)$ and $n(A_1+p_+)$, respectively. Pair 2 has the
same description with $j_\pm$ and pair 3 has sums $nA_3,n(A_3+Q)$.
Multiplication by $n$ gives integers in every exponent below.
Affine subtraction yields
$$
\begin{aligned}
 3^{na}h_1
 &= 2^{n(A_2+p_+)}h_2+(2^{np_+}-2^{np_-})x_2,\\
 3^{nb}h_2
 &= 2^{n(A_3+j_+)}h_3+(2^{nj_+}-2^{nj_-})x_3,\\
 3^{nc}h_3&=2^{nQ}x_1-y_1.
\end{aligned}                                                 \tag{2}
$$

Use the weights $w_i$ from [the six-mismatch argument, §1](half-six.md).
On a pair longer than 1002 steps with an input at most $2^{1000}$,
let $k_i$ be the last such offset on the smaller side and take
$w_i=\max(0,\beta k_i-1002)/n$. Use zero otherwise and call $i$
active if $w_i>0$. The [projection estimate](shift-orders.md) gives
$$
           W=\sum w_i>0.0836,\qquad 0\le w_i\le E_i .         \tag{3}
$$
At an active pair, $E_i\ge L(x_i)+w_i+2/n$ and
$a_i+w_i\le d_i$ with $(a_i)=(a,b,c)$ and $(d_i)=(d,m,e)$.
These follow by considering the prefix through $k_i$ steps and
then using (1).

## 2. Length of the reversing block

Suppose $c\le0.031$. If pair 3 is active, starting at $x_3$ gives
$a\le Y_1\le\beta c-w_3$ and $b\le Y_2\le\beta(c+a)-w_3$,
which imply $1\le\alpha^2c$. If pair 2 is active and pair 3 is
inactive, the path $x_2\to x_3\to y_1$ gives
$a\le\beta(1-a)-w_2$ and $b\le m\le M<0.502$, so
$a<0.370$ and $a+b<0.872$. Thus only pair 1 can be active, with
$w_1=W$.

In this case $a\le d-W\le\beta-2W<0.418$, $b>0.551$.
On the path from $x_1$ to $x_2$, (3) gives
$u\le\beta a-W-p_--1/n$. With $\nu=\min(d,m)$, we obtain
$$
  b+Z_2\le Y_2\le\beta a-W+\nu,\qquad
                      \nu>0.38.                              \tag{4}
$$
Use the two ratios
$$
 R_1=\frac{3^{na}h_1}{2^{n(A_2+p_+)}h_2},\qquad
 R_{23}=\frac{3^{n(b+c)}h_2}{2^{n(A_3+j_++Q)}x_1}.
$$
The first equation in (2) gives
$|R_1-1|\le 2^{np_-}x_2/(y_2-x_2)<2^{2-n\nu}$.
For the second, following $y_2\to y_3\to x_1$ gives
$R_{23}=(1-x_2/y_2)\exp(-E)$ for the total natural log correction $E$
on this path.

Each input on the $y_2$ side has log at least $m-2/n$.
Indeed its ratio to the corresponding smaller input begins at
$y_2/x_2$ and changes through the common prefix by a factor at
least $2^{-\tau}$. On the $y_3$ side the excess of any proper prefix
over its length is at most $nE_3$. Hence each log there is at least
$$
     Y_3-E_3\ge l+Q-\beta c-1/n\ge\nu-\beta c-1/n
$$
by the transition to $x_1$. Since $\ln(1+t)\le t$ for $t\ge0$,
$E\le(q/3)2^{2-n(\nu-\beta c)}$.

Now $b+c>a$ and $D_0=A_3+j_++Q-A_2-p_+>0$. In fact
$e+j_+\ge m$, so $D_0\ge c+m+\nu-A_2\ge c+m-\beta a+W>0$.
Consequently
$$
           I=3^{n(1-2a)}h_2^2-2^{nD_0}x_1 h_1
$$
is an odd integer. Divide by its first term to obtain
$1-R_1/R_{23}$. The preceding error bounds give
$|1-R_1/R_{23}|<2^{42-n(\nu-\beta c)}$. By (4),
$$
 \begin{aligned}
 L(|I|)&\le \alpha(1-2a)+2Z_2-\nu+\beta c+42/n\\
 &\le 2\beta-1-3W+(2+\beta)c+42/n<0,
 \end{aligned}
$$
where we used $\nu\le\beta-W$ from activity of pair 1.
This contradiction proves the length bound.

## 3. Consequences of a small input in the reversing block

Suppose one input in either copy of pair 3 is at most $2^{1000000}$.
The order persists through the common prefix, so the smaller copy
has such an input. If pair 3 was inactive, replace $w_3=0$ by
$w_3=-1000002/n$. Otherwise retain its original weight.
The prefix ending at the specified input (or the original last small
offset if active) gives in both cases
$$
 E_3\ge v+w_3+2/n,\qquad c+w_3\le e .
$$
This works even at offset zero. The weights of pairs 1 and 2 keep
their original meaning. For the modified sum $W=w_1+w_2+w_3$ set
$C=\beta-W$. Then
$$
 w_3>-0.00002,\qquad W>0.08358,\qquad C<0.50142,\qquad
 e+v+(E_1-w_1)+(E_2-w_2)<C-1/n .                             \tag{5}
$$
Follow $x_3\to y_1\to y_2$. The slack $2/n$ absorbs both log
corrections and gives
$$
\begin{aligned}
 a+w_1&\le Y_1\le\beta c-w_3-1/n,\\
 b+w_2&\le Y_2\le\beta(c+a)-w_3-w_1-p_+-1/n.
\end{aligned}                                                 \tag{6}
$$
By (1), (5), (6),
$$
 \begin{gathered}
 0.397<c<0.50144,\quad 0.204<b<0.317,\quad
 0.181<a<0.294,\quad l+d<0.294,\\
 Y_3<C,\qquad f=e-m>0.028 .
 \end{gathered}                                               \tag{7}
$$
For details, (6) gives $1\le\alpha^2c-(1+\alpha)w_3$,
$\alpha b\le C$ and $b\ge1-\alpha c+w_3+w_1$.
Also $m\le\alpha\beta c-\alpha w_3$, so
$f\ge(1-\alpha\beta)c+(1+\alpha)w_3$.
In particular $j_+=0,\ j_-=f$.

## 4. Pair 2 must be active

Suppose it is inactive. Then $w_2=0$ and pair 1 is active, since
otherwise $w_3=W$ would give $c\le C-W<0.418$ and
$1\le\alpha^2c-(1+\alpha)W$, an impossibility. We have
$$
 \begin{aligned}
  a&\le\beta c-W<0.210,\qquad b\ge1-\alpha c+W>0.288,\\
  d&\ge a+w_1\ge1-b-C+W>0.264,\\
  m&\ge b-u-1/n\ge1-(\alpha+\beta^2)c+(1+\alpha)W-w_3-1/n>0.248 .
 \end{aligned}                                               \tag{8}
$$
For the last line use $u\le\beta a-w_1$, then $c\le C-w_3$.
Write $C_1=A_2+p_+$. By (6),
$C_1\le\beta(1-b)-W<0.334<A_3$.
The nonzero integer
$$
        I=3^{n(b-a)}h_2^2-2^{n(A_3-C_1)}h_1h_3
$$
is odd. After division by the first term it equals $1-R_1/R_2$,
where $R_1$ is as in §2 and $R_2=3^{nb}h_2/(2^{nA_3}h_3)$.
By (2) and (8),
$$
 |R_1-1|\le2^{np_-}x_2/(y_2-x_2)<2^{2-0.248n},\qquad
 |R_2-1|\le2^{nf}x_3/(y_3-x_3)<2^{2-0.248n}.
$$
The transition $y_2\to y_3$ has exponent sum $nA_2$, so
$Z_2\le Y_2-A_2\le Y_3-\alpha b<C-\alpha b$.
It follows that
$$
 L(|I|)<\alpha(b-a)+2Z_2-0.248+5/n
 \le 2C-\alpha(1-c)-0.248+5/n<0.
$$
This proves the claim.

## 5. A small positive integer

Pair 2 is now active. In particular $E_2\ge u+w_2+2/n$.
Let $P=Q-A_3$, $P_\pm=\max(\pm P,0)$ and define the integer
$$
        D=2^{nP_-}3^{n(c-b)}h_3^2-2^{nP_+}x_1h_2 .
$$
Here $c>b$ by (7). Multiplying by $3^{nb}$ and using (2) gives
$$
 3^{nb}D=2^{nP_+}(2^{nf}-1)x_1x_3-2^{nP_-}y_1h_3.              \tag{9}
$$
The ratio of the second term on the right to the first is
$$
 \frac{(y_1/x_1)(y_3/x_3-1)}{2^{nQ}(2^{nf}-1)}
       < \frac{2^\tau}{2^{nf}-1}<1 .
$$
Thus $D>0$, including the case $P=0$. We have
$$
 0\le L(D)<P_++l+e-m+v-\alpha b\le P_++l-b-w_2.               \tag{10}
$$
For the last step use
$e+v-\alpha b\le u+m-A_2+2/n\le m-b-w_2$ by (1), the transition
$y_2\to y_3$ and activity of pair 2. As $e-c-w_3\ge0$, (6) implies
$$
 P_++l\le l+d+e-c-w_3\le e-(1-\beta)c-2w_3 .
$$
Also $b+w_2\ge1-\alpha c+W+Z_1$ by (6) and $A_1+Z_1\le Y_1$.
Hence
$$
          L(D)+Z_1<e+2\beta c-1-W-2w_3<0.005 .                \tag{11}
$$
The small margin in (11) will be used twice. It implies
$$
 \begin{array}{lll}
 e>0.499,& c>0.497,& w_3<0.0025,\\
 u,v<0.003,& E_1-w_1,\ E_2-w_2<0.003,& Z_3<0.005,\\
 0.288<b+w_2<0.296,& 0.288<A_2<0.299,& 0.283<A_1<0.294 .
 \end{array}                                                  \tag{12}
$$
Indeed $(1+2\beta)e>1+W+(2+2\beta)w_3$ and
$2\beta c>1+W+2w_3-C$. Now use (5),
$Z_3\le Y_3-c-w_3$, and
$$
 1-\alpha c+W\le b+w_2<P_++l\le e-(1-\beta)c-2w_3,\qquad
 A_1\ge1-c-(b+w_2)+W-w_3 .
$$
In particular $a>0.202$. As $Y_2\ge\alpha a-p_+$ by the transition
from $y_1$, we have
$\max(d,m)=m+p_+\ge\alpha a-u-1/n>0.316>d$.
Thus $r=m-d>0$ and $p_+=0$. The first equation in (2) is now
$$
               3^{na}h_1=2^{nA_2}h_2-(2^{nr}-1)x_2.          \tag{13}
$$
The near coincidence of the lengths $a$ and $c-b$ follows from
$$
                       \alpha|2c-1|<0.010.                  \tag{14}
$$
This uses (7), (12) and $c-b-a=2c-1$.

## 6. Two incompatible divisibilities

**Case $d\ge0.17$.** Eliminate $h_2$ from $D$ by (13). The result
is the positive integer
$$
\begin{aligned}
 J&=2^{nA_2}D+2^{nP_+}(2^{nr}-1)x_1x_2\\
  &=2^{n(A_2+P_-)}3^{n(c-b)}h_3^2-2^{nP_+}3^{na}x_1h_1.
\end{aligned}
$$
It is divisible by $2^{n\min(A_2,P_+)}3^{n\min(a,c-b)}$.
After removing the indicated power of 2 its log is at most
$$
  \max\big(A_2+L(D),\ r+l+u+(P_+-A_2)_+\big)+1/n .
$$
The first entry is below $0.304$. For the second, (7), (12) give
$P_+<d+0.005<0.299$ and
$m+u\le\alpha a+Y_1-A_1+2/n<\alpha a+0.012$.
Therefore the second entry is below
$\alpha a+0.012+0.294-2d+0.011\le\alpha a-0.023$.
Both entries with the correction are smaller than
$\alpha\min(a,c-b)>\alpha a-0.010>0.310$ by (14).
This is impossible.

**Case $d<0.17$.** Pair 1 is inactive, since otherwise
$d\ge a+w_1>a>0.202$. Thus $w_1=0$, $E_1<0.003$ and $a>0.280$.
Consequently
$$
 m\ge\alpha a-u-1/n>0.440,\quad r>0.270,\quad f<0.062,\quad
 P_+<0.175 .
$$
Define
$$
       K_0=2^{nP_+}(2^{nf}-1)x_3-2^{nP_-}h_3 .
$$
This is positive, since
$2^{-nP}h_3/x_3=2^{-nQ}(y_3/x_3-1)<2^{1/2-nd}\le1$
and $f>0.028$. Here $nd$ is a positive half-integer.
From the definition of $D$ and (2),
$$
 (2^{nQ}-1)D+2^{n(P_++A_1)}h_1h_2=3^{n(c-b)}h_3K_0 .          \tag{15}
$$
Indeed $(2^{nQ}-1)x_1=3^{nc}h_3+2^{nA_1}h_1$.
By (13) and (15) the positive integer
$$
                    3^{n(c-b)}h_3 K_0 x_2+3^{na} h_1D
$$
is divisible by
$2^{n\min(A_1,A_2,r,Q)}3^{n\min(a,c-b)}$.
After removal of the common power of 3 its log is at most
$$
 \alpha|2c-1|+\max\big(Z_3+P_++f+v+u,\ Z_1+L(D)\big)+1/n
 <0.260.
$$
But $\min(A_1,A_2,r,Q)>0.270$.
This contradiction proves that every input in pair 3 exceeds
$2^{1000000}$.

## 7. Lengths of the other two pairs

Revert to the original weights (3), so $w_3=0$ and
$C=\beta-W<0.5014$. We have $d,m,e\le M<C$ since at least one
pair is active. Also $w_1\le\beta a$ and $w_2\le\beta b$.
For the rest of the proof put
$$
 B_1=A_2+p_+,\quad B_2=A_3+j_+,\quad
 R_2=\frac{3^{nb}h_2}{2^{nB_2}h_3},\qquad
 R_3=\frac{3^{nc}h_3}{2^{nQ}x_1}.
$$
When $\min(m,e)\ge0.25$, (1)–(2) give
$$
 |1-R_2|\le2^{nj_-}x_3/(y_3-x_3)<2^{2-n\min(m,e)},\qquad
 |1-R_3|<2^{1-ne}.                                             \tag{16}
$$

**A short second pair.** Assume $b\le0.031$. Pair 1 is active
with $w_1\ge W-\beta b>0.0654$. Thus $a\le d-w_1<0.436$ and $c>0.533$.
The smaller path through pairs 1 and 2 gives
$$
 v\le\beta(a+b)-W-p_--j_--1/n,\qquad
 c+Z_3\le Y_3\le\beta(a+b)-W+\nu,\quad \nu=\min(d,m,e),
$$
because $e-p_--j_-\le\nu$.
Consequently $\nu>0.34$ and $a+b\ge(1+W-C)/\alpha>0.367$.
In particular $a>0.336$. As $E_1\ge l+w_1+2/n$,
$$
                   l+Z_1\le C-a-w_1<0.101.                   \tag{17}
$$

Let $R_{12}=R_1R_2$, with $R_1$ as in §2. By (2), (16) all three
ratios differ from 1 by less than $2^{2-n\nu}$. Write
$T=Q-B_1-B_2$, $T_\pm=\max(\pm T,0)$. The ratio
$$
 \frac{R_3}{R_{12}}
      =\frac{2^{nT_-}3^{n(2c-1)} h_3^2}{2^{nT_+}x_1 h_1}
$$
is a quotient of positive integers. If $T\ne0$ they have different
parities. If $T=0$ the numerator has log at least
$\alpha(2c-1)>0.104$ while the denominator has log below $0.101$.
Thus the difference is nonzero. Dividing the difference by either
term gives absolute value below $2^{6-n\nu}$. For $T\le0$
apply (17) to the denominator. For $T>0$ use the numerator and
$$
 \alpha(2c-1)+2Z_3-\nu
 \le \alpha-2-2W+\nu
 \le 2\beta-1-3W<-0.080 .
$$
In both cases the difference has absolute value below 1.

**A short first pair.** Assume $a\le0.005$. Pair 2 is active with
$w_2>0.08067$. Since $b\le m-w_2$, we have $b<0.421$, $c>0.574$.
Now put $\nu=\min(m,e)$. On the smaller path from $x_2$ we obtain
$$
              c+Z_3\le Y_3\le\beta b-w_2+\nu .
$$
Thus $\nu>0.407$ and $b\ge(1+w_2-a-\nu)/\alpha>0.362$.
Since $Z_2\le m-b-w_2$ and $m+E_1\le\beta-w_2$, we have
$$
                       Z_2+E_1<0.062.                       \tag{18}
$$

Set $T=Q-B_2$ and again $T_\pm=\max(\pm T,0)$. Then
$$
 \frac{R_3}{R_2}
       =\frac{2^{nT_-}3^{n(c-b)}h_3^2}{2^{nT_+}x_1 h_2}.
$$
The integers in this ratio are distinct by parity if $T\ne0$.
For $T=0$, equality would require $3^{n(c-b)}\mid h_2$ since
$x_1$ is a unit modulo 3. But $\alpha(c-b)>0.24>Z_2$ by (18).
The difference relative to either term is below $2^{5-n\nu}$
by (16). For $T\ge0$ the numerator gives an impossibility, since
$$
 \begin{aligned}
 \alpha(c-b)+2Z_3-\nu
 &\le (\alpha-2)(1-a)-2w_2+\nu\\
 &\le 2\beta-1-3W+\alpha a<-0.072 .
 \end{aligned}
$$
For $T<0$ the denominator forces $l+Z_2\ge\nu-5/n$. By (18),
every input on the $x_1$ side has log at least
$l-E_1>\nu-0.062-5/n$. This uses the prefix excess bound $nE_1$.

We can now follow the two blocks from $y_3$ through $x_1$ to $x_2$.
On the $y_3$ side all logs are at least $e-2/n$ as in §2. Thus
$$
 R_{31}=\frac{3^{n(c+a)}h_3}{2^{n(Q+A_1+p_-)}x_2}
       =(1-x_3/y_3)\exp(-E),\qquad
 0<E\le(q/3)2^{5-n(\nu-0.062)} .
$$
Let $T'=Q+A_1+p_--B_2$. Since $d+p_-\ge m$ and
$m+e-j_+\ge2\nu$, we have
$T'\ge2\nu-A_3\ge\nu-\beta b+w_2>0$. The odd integer
$$
           I=3^{n(1-2b)}h_3^2-2^{nT'}x_2h_2
$$
has relative size $|1-R_2/R_{31}|<2^{48-n(\nu-0.062)}$
when divided by its first term. But
$$
 \alpha(1-2b)+2Z_3-\nu
 \le\alpha-2+2a-2w_2+\nu
 \le 2\beta-1-3W+2\alpha a<-0.064 .
$$
Again $|I|<1$, proving the last length bound.

## 8. The arc containing all small inputs

At offset $k$ of any pair of length $na_i$, the difference of
the corresponding inputs is divisible by $3^k$ from the common
prefix and by $2^{na_i-k}$ from the remaining string, which agrees
except at its terminal. Its magnitude is at least $2^{na_i}$.
The three larger copies therefore have every input above
$2^{0.005n}>2^{1000000}$. By §6 the smaller copy of pair 3 also
has every input above $2^{1000000}$. These four copies are
consecutive. Thus it remains to consider only the paths from $x_1$
and $x_2$.

Call an input small if it is at most $2^{1000000}$. If just one
pair has any small inputs, its original weight is $W$ and its
length is at most $(M-W)n<0.418n$. Suppose instead that both
smaller copies 1 and 2 have small inputs, and denote the respective
last offsets by $k_1^*,k_2^*$. We will show that
$$
                           na+k_2^*+1<n/2 .                  \tag{19}
$$
For $i=1,2$ use the trial weight
$(\beta k_i^*-1000002)/n$. If $i$ was active, take the larger
of this and the original weight. Otherwise take just the trial
weight, which may be negative. With this notation (1) and the
prefix argument give
$$
 \begin{aligned}
  &w_i>-0.00002,\qquad E_i\ge L(x_i)+w_i+2/n,\qquad
  a+w_1\le d,\quad b+w_2\le m,\\
  &W=w_1+w_2>0.08356,\quad C=\beta-W,\quad M+l+u<C-2/n .
 \end{aligned}
$$
If (19) fails, then $w_2>\beta(1/2-a)-0.00002$, including the
one-position correction for the last input. From $x_2$ to $y_1$
we have $a+w_1\le Y_1\le\beta(1-a)-w_2$, hence $\alpha a\le C$.
Consequently
$$
 \begin{aligned}
 &a<\beta/2+0.00004<0.293,\qquad w_2>0.121,\qquad C<0.465,\\
 &0.207<b<0.344,\qquad a>0.156,\qquad c>0.363 .
 \end{aligned}
$$
Here $b\ge1/2-a$ by the assumed failure of (19), since
$k_2^*+1\le nb$. We also have $v\le\beta b-w_2-j_--1/n<0.081$,
$d>0.155$ and $\nu=\min(m,e)>0.281$. As in the short first-pair
case,
$$
 c+Z_3\le\beta b-w_2+\nu,\qquad l+Z_2\le C-b-w_2<0.137 .       \tag{20}
$$

Use the ratios in (16), with $T=Q-B_2$,
$$
             \frac{R_3}{R_2}
              =\frac{2^{nT_-}3^{n(c-b)}h_3^2}{2^{nT_+}x_1h_2}.
$$
These integers are distinct by parity unless $T=0$. If $j_+=0$,
then $T=d+e-A_3\ge d-v-1/n>0$. If $j_+>0$, then $R_2>1>R_3$
by (2). Thus the difference is always nonzero. By (16) its
absolute value relative to either term is below $2^{5-n\nu}$.
For $T<0$ this contradicts the second inequality of (20).
For $T\ge0$ the first gives
$$
 \alpha(c-b)+2Z_3-\nu
 \le(\alpha-2)(1-a)-2w_2+\nu
 <-0.415\cdot0.707-2\cdot0.121+0.465<-0.070 .
$$
Once again the difference would have absolute value below 1.
This proves (19). The arc from $x_1$ through the last small input
in pair 2 has fewer than $n/2=q/4$ positions.

## Sources

The basic identities and weights come from
[the half-turn proof](half-turn.md), [the six-mismatch argument](half-six.md),
[the projection estimate](shift-orders.md) and
[the reciprocal bounds](score.md). A related use of common
prefixes to obtain approximations between powers of 2 and 3
appears in the
[Armstrong half-period research notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-s-unit-approximation-law/README.md),
an AI-assisted source. For published context see
[C. Hercher, *There are no Collatz m-cycles with m ≤ 91*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf),
Journal of Integer Sequences 26 (2023), Corollary 29,
the [corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)
and [D. Bařina, *Improved verification limit for the convergence of the Collatz conjecture*](https://doi.org/10.1007/s11227-025-07337-0),
Journal of Supercomputing 81 (2025).

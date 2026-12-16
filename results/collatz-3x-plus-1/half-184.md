# A jump exceeding 18.4 percent of the odd period at six half-turn mismatches

Suppose a positive integer Collatz cycle at or above $2^{71}$ has
$q=137528045312$ odd steps and $p=217976794617$ divisions by two.
These are the [counts at ordinary period $355504839929$](../../ConjectureLab/CollatzHeightPeriods.lean).
Put $n=q/2=68764022656$ and write $2^{e_i}X_{i+1}=3X_i+1$ for
the odd inputs, cyclically modulo $q$.

**Theorem.** If exactly six indices have $e_i\ne e_{i+n}$ then
$$
                  \Delta=\max_i|e_i-e_{i+n}|>0.184q .
$$

The argument starts from the [comparison of the three lengths](half-lengths.md)
and the [bound for the middle pair](half-rational.md). Two new
integer comparisons use the same quotient $T$. The first raises
the power of two in a congruence by multiplying $T$ by a geometric
sum. The second uses the corrections on two half-laps that avoid
all the small inputs. No computation of continued fractions is
needed.

## 1. Bounds used below

Suppose $\Delta/n\le t=0.368$. Use the notation and the estimates
of [the rational approximation argument, §1](half-rational.md).
We recall them for clarity. After cutting immediately after the six
mismatches, the block starts in cyclic order are
$x_1,x_2,x_3,y_1,y_2,y_3$, with $x_i<y_i$. The lengths of the
three pairs are $na,nb,nc$ and the smaller exponent sums are
$nA,nB,nD$. Put
$$
 \begin{gathered}
  \alpha=\log_2 3=1+\beta,\qquad \gamma=1-\beta,\qquad
  0.5849<\beta<0.585,\qquad L(z)=\frac{\log_2 z}{n},\\
  a+b+c=1,\qquad A=a+E_1,\quad B=b+E_2,\quad D=c+E_3,\quad E_i\ge0,\\
  (l,u,v)=(L(x_1),L(x_2),L(x_3)),\qquad h=l-E_1,\\
  (A_1,A_2,A_3)=(A,B,D),\qquad h_i=(y_i-x_i)/2^{nA_i},
                 \qquad Z_i=L(h_i).
 \end{gathered}
$$
The $h_i$ are positive odd integers. The half-laps starting at
$x_i$ have exponent sums $p/2-nd_i$ with $(d_1,d_2,d_3)=(d,m,e)$.
The $nd_i$ are positive half-integers. Define
$$
           r=m-d,\qquad j=m-e,\qquad Q=d+e,\qquad
                s=e-d=r-j,\qquad \omega=2e-m=e-j .
$$
We have $0<r,j,Q\le t$ and $m+e=r+Q\le2t$.
In the displayed cycle order the six exponent sums divided by $n$
are $A+r,B,D,A,B+j,D+Q$. Thus
$$
 \begin{aligned}
  3^{na}h_1&=2^{nB}h_2-(2^{nr}-1)x_2=y_2-2^{nr}x_2,\\
  3^{nb}h_2&=2^{n(D+j)}h_3+(2^{nj}-1)x_3=2^{nj}y_3-x_3,\\
  3^{nc}h_3&=2^{nQ}x_1-y_1.
 \end{aligned}                                                   \tag{1}
$$

The weight of the second pair is $W>0.0836$ and we write
$C=\beta-W<0.5014$, $F=C-W<0.4178$. We use
$$
 \begin{aligned}
 &0.3578<b\le F,\qquad a<b,\quad c<b,\quad a<0.317,\\
 &m+u+E_1+E_3<C,\quad B\ge b+u+W,\quad m\ge b+W+Z_2,
                          \quad u+E_1+Z_2\le F-b,\\
 &v\le\beta b-W,\qquad D+Z_3\le\beta b-W+e,\qquad
                                      e\ge1+W-a-\alpha b,\\
 &u+r-\beta a-1/n<h\le u+r-\beta a,\qquad
         |Z_1-u-m+\alpha a|<4/n,\\
 &|B+Z_2-u-m|<3/n,\qquad |D+Z_3-v-e|<3/n,\\
 &\min(r,j)\le v+Z_1+6/n,\qquad
          \max(d,e)\ge\alpha a-\beta b+W-u-10/n .
 \end{aligned}                                                   \tag{2}
$$
The first line uses the two length results cited above. The last
line is (6) of the rational approximation argument. Throughout,
$y_i/(2^{nd_i}x_i)$ is between $2^{-\tau/2}$ and $2^{\tau/2}$
where $0<\tau=p-q\alpha<10^{-10}$ by [the logarithm bounds](score.md).
The total natural log correction along any part of a lap is at most
$\tau\ln 2$.

In linear comparisons below, $\lesssim$ allows $10^{-7}$ on the
right and $\gtrsim$ reverses the comparison. These symbols record
the result of substitution with the original errors in (2) and the
explicit errors below. The displayed decimal constants are rounded
outwards. The estimates use fewer than $1000/n<10^{-7}$ in total
in any such comparison.

If $d\ge e$, use the two lower bounds for $d,e$ in (2),
$d+e\le t$ and $u\le F-b$ to get
$\beta a\lesssim 2\beta b-0.3814$. Thus $a<0.184$ and
$e>0.237$, contrary to $2e\le t$. Hence $e>d$.

In particular
$$
       e\gtrsim\max\{1+W-a-\alpha b,\ \alpha a+\gamma b+W-F\}.
$$
Taking the weighted mean with weights $\alpha,1$ gives $e>0.196$
since $b<0.4178$. For $h$ use $r\ge m+e-t$ and the two lower
bounds for $e$ in (2) before eliminating $u$. As in
[the rational approximation argument, (14)–(16)](half-rational.md),
we get
$$
       h\gtrsim Z_2+\frac{1-b+u}{1+\alpha}+\gamma b+2W-t>0.196 .
$$
Here the expression without $Z_2,u$ exceeds $0.1961$ already at
$b=0.3578$ and increases with $b$.

Collecting consequences of (2), we obtain
$$
 \begin{aligned}
 &d\ge m-t>0.0734,\quad v<0.161,\quad
       0.024<s=2e-Q\le3t-2m<0.222,\quad Q-j=2e-r>0.024,\\
 &j\ge2m-2t\ge 2b-0.5688+2Z_2>0.1468,\qquad j-v>0.021,\\
 &j\le v+Z_1+6/n\le F+\beta b-\alpha a+10/n,\qquad B-j>s,\\
 &\alpha a\lesssim0.9866-1.415b,\qquad a<0.304,\qquad c>0.332 .
 \end{aligned}                                                   \tag{3}
$$
For $B-j>s$ use $B-j-s=B-r\ge d+u-Z_2-3/n$ with
$Z_2<0.060$. For $c$ substitute the upper bound for $a$ into
$1-b-a$ and use $b<0.4178$.

## 2. Two positive integers and a restriction on $b$

Define
$$
 P=D+j-Q,\qquad G=v+Z_3,\qquad
 I=3^{n(b-c)}x_1h_2-2^{nP}h_3^2,\qquad
 T=\frac{h_1x_3+3^{n(b-a)}h_2x_2}{2^{nj}} .
$$
Here $P>0.110$ by (3). From (1),
$$
 \begin{aligned}
 3^{nc}I&=(2^{nj}-1)x_1x_3+2^{nP}h_3 y_1,\\
 3^{na}T&=2^{n(B-j)}h_2x_3-2^{ns}x_2x_3+x_2 y_3 .
 \end{aligned}                                                   \tag{4}
$$
Thus $I,T$ are positive integers, using $B>j$, $s>0$ and
coprimality of 2 and 3 for $T$. We will use the estimates
$$
 1.99<\frac{I}{2^{n(j-Q)}h_3x_3}<2.01,\qquad
 1.99<\frac{T}{2^{-nj}h_1x_3}<2.01 .                          \tag{5}
$$
Indeed the first ratio is
$$
   (1-2^{-nj})\frac{2^{nQ}x_1}{3^{nc}h_3}
                        +\frac{2^{nD}y_1}{3^{nc}x_3}.
$$
The first fraction is $1/(1-y_1/(2^{nQ}x_1))$ with
$y_1/(2^{nQ}x_1)<2^{1-ne}$. The second is the exponential
of the correction on $x_3\to y_1$. The second ratio in (5) is
$$
            1+\frac{2^{nj}y_3/x_3-1}{y_2/x_2-2^{nr}}.
$$
Both numerator and denominator in this fraction divided by
$2^{nm}$ are within $10^{-8}$ of 1 by (3) and the bound on
$\tau$.

As in [the eighteen percent proof, §3](half-eighteen.md),
$$
                   I\equiv h_3x_3\pmod{2^{n\min(A,Q,j,P)}}.   \tag{6}
$$
Indeed $3^{nc}I\equiv-x_1x_3$ and
$3^{nc}h_3\equiv-x_1$ modulo this power of two, by (4) and
$y_1=x_1+2^{nA}h_1$. By (5) and $Q-j>0.024$, $0<I<h_3x_3$.
Therefore $G\ge\min(A,Q,j,P)$. But
$$
          G\le 2\beta b-2W+e-D+3/n
                   \lesssim0.4852+0.17b-c<\min(A,Q).
$$
For $A$ use $a=1-b-c$ and $1.17b<0.5148$. For $Q$ use
$2v<0.322<D$ and $G<2v+e-D+3/n$.
It follows that
$$
 \begin{aligned}
 j&\le G+(Q-D)_+,\qquad
 1.83b+c+2Z_2\lesssim1.054+(0.368-c)_+,\\
 2e&\ge m+D-2v-(Q-D)_+-3/n .
 \end{aligned}                                                   \tag{7}
$$
In the first line $z_+=\max(z,0)$. In particular,
$$
 \begin{array}{ll}
 c\ge0.368: & a\gtrsim0.83b-0.054>0.2429,\qquad b<0.375,\\
 c<0.368: & a\gtrsim0.289-0.085b>0.2534,\qquad b<0.413 .
 \end{array}                                                     \tag{8}
$$
For the last bound combine the lower bound for $a$ with
$\alpha a\lesssim0.9866-1.415b$.

## 3. Raising the modulus

From (1), (4) and $y_3=x_3+2^{nD}h_3$ we have
$$
             T\equiv(1-2^{ns})h_1 x_3
                           \pmod {2^{n\min(B-j,D,r)}} .        \tag{9}
$$
In fact $3^{na}h_1\equiv x_2$ modulo that power of 2.
Multiplication by $1+2^{ns}$ and use of (6) show that
$$
 (1+2^{ns})Th_3-h_1 I\equiv0\pmod {2^{n\Lambda}},
 \qquad \Lambda=\min(2s,B-j,D,r,A,Q,j,P).
$$
This integer cannot vanish. By (5) the ratio of its positive
terms is between $0.98\cdot2^{2n\omega}$ and $1.02\cdot2^{2n\omega}$,
using $Q-2j+s=2\omega$ and $s>0.024$. The exponent
$2n\omega=4ne-2nm$ is an odd integer. Comparing the modulus
with the larger term in (5) now gives
$$
             \Lambda\le X+2\max(\omega,0)+4/n,\qquad
                         X=Z_1+G+j-Q .                        \tag{10}
$$

We claim that
$$
                         \omega>0.010,\qquad b<0.4071.        \tag{11}
$$
Here are the detailed comparisons with (10). By (2)–(3),
$2v\le 2\beta b-2W$ and $u\le F-b$ give
$$
 \begin{aligned}
 X-P&=Z_1+G-D\lesssim -1.0134+0.4151a+2.17b,\\
 X-j&=Z_1+G-Q\lesssim -0.3814-0.5849a+1.17b,\\
 X-A&\lesssim 0.3778+0.585b-2.5849a,\\
 X-(B-j)&\lesssim 0.3706+1.34b-3.7547a .
 \end{aligned}                                                 \tag{12}
$$
For the first use $m+e\le2t$, and for the second $m-d\le t$.
The second gives $X-j<-0.040$ by (8). For the third line use
this bound and (3), and for the fourth add the second line to
$2j-B\lesssim0.752+0.17b-3.1698a$. The last two lines are
below $-0.025$ in both ranges of (8), by using $a\gtrsim
0.83b-0.054$ in the first and $a>0.2534$ in the second.
Also $r>j$, $Q>j$ and $D>j$ by (3), (8).

For the remaining term use the last line of (7). It gives
$$
 \begin{aligned}
 X-2s&\le u+2m-\alpha a+2v-D+Q-4e+7/n\\
     &\le u-\alpha a+6v-3D+Q+2(Q-D)_++13/n\\
     &\lesssim
 \begin{cases}
     1.4151a+5.51b-2.7158 & (c\ge0.368),\\
     3.4151a+7.51b-3.9798 & (c<0.368).
 \end{cases}
 \end{aligned}                                                 \tag{13}
$$
The first case gives a bound below $-0.20$. In the second case,
and for $X-P$ in (12), use $a\lesssim(0.9866-1.415b)/1.5849$.
The resulting expressions are increasing in $b$. At $b=0.413$
they are both below $-0.010$. Thus (10) requires $\omega>0$.
Now $3m+\omega=2(m+e)\le4t$ gives $b<4t/3-W<0.4071$.
Using $0.4071$ in the same two expressions puts both below
$-0.021$. All eight differences in (10) are now below $-0.021$,
so $\omega>0.010$ as claimed.

## 4. A comparison of two half-laps

Define
$$
              P'=D+B-m-e,\qquad
                 R=2^{nP'}h_2h_3-x_2x_3 .
$$
Here $P'\ge 1-a+W-2t>0.043$, and $nP'$ is integral.
We prove
$$
                         R>0,\qquad L(R)\le u+E_3+40/n .      \tag{14}
$$

Let $G_+$ and $G_-$ be the sums of $\ln(1+1/(3X))$ over the
$n$ inputs on the paths $x_3\to y_3$ and $y_2\to x_2$ respectively.
As their exponent sums are $p/2-ne$ and $p/2+nm$, we have
$$
  1+\frac{R}{x_2x_3}
    = (1-x_2/y_2)(1-x_3/y_3)\exp(G_+-G_-).                   \tag{15}
$$
Every input on $y_2\to y_3\to x_1\to x_2$ has normalized log
at least $\min(b,c,h)>0.196$. Indeed $L(y_2)\ge B$ and
$L(y_3)\ge D$. In the three blocks the excess in any proper
prefix is at most $nE_2,nE_3,nE_1$ respectively, giving
$b,c,l-E_1=h$.
In particular
$$
          G_-\le(q/3)2^{-0.196n},\qquad
                      G_+\ge\ln(1+1/(3x_3))\ge1/(4x_3).
$$
Since $v<0.161$, $m,e>0.196$, $x_i/y_i<2^{1-nd_i}$ and
$q<2^{38}$, taking natural logs in (15) proves $R>0$.
Here one can use $-\ln(1-z)\le 2z$ for $0\le z\le1/2$.

For the upper bound the inputs on $x_3\to y_1\to y_2\to y_3$
have normalized logs at least $v-E_3,a,b$ in the three blocks
respectively, by the same prefix argument. Hence
$G_+\le(q/3)2^{-n(v-E_3)}$. Since $G_+\le\tau\ln 2$,
(15) gives $R\le2x_2x_3G_+$, proving (14).

Now (9) and the definition of $R$ give the positive integer
$$
                    h_1R+x_2T\equiv0\pmod{2^{n\min(P',s)}} ,
$$
since $B-j,D,r>s$. By (5), (14) and $v<j$ this implies
$$
       \min(P',s)\le Z_1+u+E_3+42/n
                            \le0.9192-b-\alpha a+46/n.       \tag{16}
$$
There are two possible consequences.
* If $P'$ realizes the minimum, substitute $P'=D+B-m-e$,
  $D=c+E_3$, $B\ge b+u+W$ and $Z_1\le u+m-\alpha a+4/n$.
  Then $1+\beta a+W\le(m+e)+(u+m)+46/n$, so
  $\beta a\lesssim0.1538$ and $a<0.263$.
* If $s$ realizes it, then $2e=Q+s\le t+Z_1+u+E_3+42/n$.

## 5. The final comparison

Put
$$
 \begin{gathered}
 U=3Z_3,\qquad V=\alpha(3b-1)+u+2Z_2,\qquad
 \delta=\min(e,h),\\
                    S=2(D+j)-Q-A-r .
 \end{gathered}
$$
We first show
$$
                            U<\min(e,h,j)-10^{-5}.           \tag{17}
$$
For $P'$ minimal in (16), we have $a<0.263$, $b<0.4071$.
Using $e\le2t-m$, $m\ge b+W$ and $r\ge m+e-t$ gives
$$
 \begin{aligned}
 U-j&\lesssim3a-0.245b-0.7248<-0.02,\\
 U-h&\lesssim3.585a+1.755b-1.6616<-0.003 .
 \end{aligned}
$$
These follow directly from $U\le3(\beta b-W+e-c)$.
For $s$ minimal in (16), use $2e\le t+Z_1+u+E_3+42/n$ to obtain
$$
 \begin{aligned}
 U-h&\lesssim3v+2t+u-a-3c-2E_3\\
    &\le-0.097+1.755b-2c<-0.04 .
 \end{aligned}
$$
If $U\ge j-10^{-5}$, the preceding bound for $U-j$ in terms
of $a,b$ gives $a>0.2707$. Then (16) gives
$2e\lesssim1.2872-b-\alpha a$, so $e<0.251$. Yet
$$
          4e\ge m+3D-3v-10^{-5}-9/n
               \ge 0.3344+3c-0.755b-10^{-5}-9/n>1.01 .
$$
This contradiction bounds $U-j$. Since $e>j$ by (11), it proves
(17) in both cases.

We recall the second integer comparison of
[the eighteen percent proof, §§2 and 6](half-eighteen.md),
giving details to specify its range of validity. Put
$$
 R_2=\frac{3^{nb}h_2}{2^{n(D+j)}h_3},\qquad
 R_{31}=\frac{3^{n(c+a)}h_3}{2^{n(Q+A+r)}x_2}.
$$
By (1), $0<R_2-1<2^{2-ne}$. On the path $y_3\to x_1\to x_2$
the input logs are at least $\delta-2/n$ in normalized units.
For $y_3\to x_1$ the ratio to the corresponding smaller input
starts above $2^{ne-1}$ and can decrease by at most a factor of
$2^\tau$ before the final step. This follows from the common
exponents and the total correction. For $x_1\to x_2$ use the
prefix excess. Thus
$R_{31}=(1-x_3/y_3)\exp(-G_0)$ where
$0<G_0\le(q/3)2^{2-n\delta}$. Consequently
$$
    1-2^{45-n\delta}<
    \frac{R_{31}}{R_2^2}
          =\frac{2^{nS}h_3^3}{3^{n(3b-1)}x_2 h_2^2}<1,
    \qquad 0<V-U-S<1/n .                                     \tag{18}
$$
If $S\le0$, the positive integer
$2^{-nS}3^{n(3b-1)}x_2h_2^2-h_3^3$ has normalized log below
$U-\delta+46/n<0$ by the reciprocal of (18) and (17), impossible.
Hence $S>0$ and
$$
 J=3^{n(3b-1)}x_2h_2^2-2^{nS}h_3^3>0,\qquad
                      L(J)<V-\delta+45/n .
$$
Equation (4) gives
$3^{na}T\equiv x_2x_3\equiv-3^{nb}x_2h_2$
modulo $2^{n\min(B-j,s,D,j)}$. Since $(b-a)+(b-c)=3b-1$,
$$
   J+3^{n(b-c)}h_2T\equiv0
                         \pmod{2^{n\min(S,B-j,s,D,j)}}.
$$
This integer is positive. By the formula for $T$ and (5),
$L(T)\le\alpha(b-a)+u+Z_2-j+2/n$. We have proved
$$
                 \min(S,s,j)\le V-\min(\delta,j)+46/n,
$$
using $B-j,D>s$. The minimum cannot be $S$ by (17)–(18).
Since $e>j$, the remaining possibility is
$$
                         V\ge\min(h,j)+\min(s,j)-46/n.        \tag{19}
$$

In fact each of the four possible sums exceeds $V$. By
$u+Z_2\le F-b$, $m\ge b+W+Z_2$ and $j\ge2m-2t$,
$$
 \begin{aligned}
 V-2j&\lesssim-0.245b-0.0295,\\
 V-h-j&\lesssim2.755b+0.585a-1.3841 .
 \end{aligned}
$$
For the second line use $r+j=2m-Q$. For the remaining terms
use $r=(3m+\omega)/2-Q$ and $s=m+\omega-Q$ to get
$$
 \begin{aligned}
 V-j-s&\lesssim 2.255b-0.9245-\omega/2,\\
 V-h-s&\lesssim 2.255b+0.585a-1.0579-1.5\omega .
 \end{aligned}
$$
All four bounds are below $-0.003$ by (3) and (11). For the
last one, substitute $a\lesssim(0.9866-1.415b)/1.5849$
and then $b<0.4071$, $\omega>0.010$. This contradicts (19)
and proves the theorem.

## Scope and sources

The argument strengthens [the eighteen percent result](half-eighteen.md)
under the same floor and period hypotheses. It uses the
[one-fifth result](half-fifth.md), the
[length comparison](half-lengths.md) and only the first two
sections of [the rational approximation result](half-rational.md).
The rational exclusion test in that paper is not assumed.
The [reciprocal estimates](score.md) enter through the preceding
bounds. Background includes C. Hercher,
[*There are no Collatz m-cycles with m ≤ 91*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf),
J. Integer Sequences **26** (2023), and the
[corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf).
A related half-turn approximation occurs in the AI-assisted
[Armstrong research notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-s-unit-approximation-law/README.md).
This is a research manuscript pending independent review.
The existence of a cycle at this period remains open.

# A rational approximation forced by six half-turn mismatches

Suppose a positive integer Collatz cycle at or above $2^{71}$ has
$q=137528045312$ odd operations and $p=217976794617$ halvings.
These are the [counts at ordinary period $355504839929$](../../ConjectureLab/CollatzHeightPeriods.lean).
Let $n=q/2$, let $2^{e_i}X_{i+1}=3X_i+1$ on the odd inputs, and set
$$
          \xi=\frac{3^n}{2^{(p-1)/2}} .
$$
The [logarithm bounds](score.md) give $1<\xi<\sqrt{2}$.

**Theorem.** If exactly six indices modulo $q$ have $e_i\ne e_{i+n}$
and $\Delta=\max_i|e_i-e_{i+n}|\le q/5$, then there are coprime
positive integers $N,D_0$ with
$$
      D_0<2^{0.060n},\qquad 0<N-D_0\xi<2^{-0.145n}.           \tag{1}
$$
There is at most one such reduced fraction. It is an upper
convergent of the simple continued fraction of $\xi$. In the
notation of [the length comparison](half-lengths.md) the middle
pair has normalized length $b>0.3578$.

**A sufficient test for exclusion.** It suffices to find two positive
integers $U,V$ satisfying
$$
             V\le2^{0.144n},\qquad
                     0<V\xi-U<2^{-0.061n}.                   \tag{2}
$$
Indeed then $0<NV-D_0U<2\cdot2^{-0.001n}<1$.
No coprimality test is needed for (2). Alternatively, keeping
$V\le2^{0.144n}$, the absolute error $|V\xi-U|<2^{-0.061n}$
suffices if the reduced denominator of $U/V$ exceeds $2^{0.060n}$.
Two distinct solutions to (1) are
impossible by the same integer determinant argument. The implication
(1) is unconditional under the stated cycle and mismatch hypotheses.
The additional arithmetic test (2) has not been carried out here.

## 1. The middle pair

Use [the length comparison](half-lengths.md), §§1–2. In particular
the starts are $x_1,x_2,x_3,y_1,y_2,y_3$ in that order, with
$x_i<y_i$. The lengths of the three pairs are $na,nb,nc$ and
$a+b+c=1$. The smaller exponent sums are $nA,nB,nD$, where
$A=a+E_1$, $B=b+E_2$, $D=c+E_3$, with all $E_i\ge0$. Write
$$
 \begin{gathered}
 L(z)=\frac{\log_2 z}{n},\quad \alpha=\log_2 3,\quad
 \beta=\alpha-1,\quad \gamma=1-\beta,\quad 0.5849<\beta<0.585,\\
 (l,u,v)=(L(x_1),L(x_2),L(x_3)),\qquad h=l-E_1,\qquad
 h_i=\frac{y_i-x_i}{2^{nA_i}},\qquad Z_i=L(h_i),\quad
 (A_1,A_2,A_3)=(A,B,D).
 \end{gathered}
$$
The half-lap exponent sums from $x_i$ are $p/2-nd_i$ with
$(d_1,d_2,d_3)=(d,m,e)$. The quantities $nd_i$ are positive
half-integers. Put $r=m-d$, $j=m-e$, $Q=d+e$.
We have $0<r,j,Q\le0.4$ and $m+e=r+Q\le0.8$.
By [the one-fifth proof](half-fifth.md) all inputs at most
$2^{1000000}$ lie in the smaller copy of pair 2. For its weight
$W>0.0836$ write $C=\beta-W<0.5014$ and $F=C-W<0.4178$.

We record the estimates (1)–(3) of the length comparison needed
below, including the three identities
$$
 \begin{aligned}
  3^{na}h_1&=2^{nB}h_2-(2^{nr}-1)x_2=y_2-2^{nr}x_2,\\
  3^{nb}h_2&=2^{nj}y_3-x_3=2^{n(D+j)}h_3+(2^{nj}-1)x_3,\\
  3^{nc}h_3&=2^{nQ}x_1-y_1 .
 \end{aligned}                                                   \tag{3}
$$
In particular the $h_i$ are positive odd integers. The bounds are
$$
 \begin{aligned}
 &a\le C/\alpha<0.317,\quad b\le F,\quad
             |L(y_i)-L(x_i)-d_i|<1/n,\\
 &|Z_1-u-m+\alpha a|<4/n,\quad
                      u+r-\beta a-1/n<h\le u+r-\beta a,\\
 &m+u+E_1<C,\quad B\ge b+u+W,\quad m\ge b+W+Z_2,\quad
                         u+E_1+Z_2\le F-b,\\
 &v\le\beta b-W,\quad c+Z_3\le\beta b-W+e,\quad
                                      e\ge1+W-a-\alpha b .
 \end{aligned}                                                   \tag{4}
$$
Since $c<b$ by the length comparison,
$$
     a>1-2b,\quad b>0.3415>a,\quad c>0.265,\quad
                           B,m>0.425,\quad e>0.104 .           \tag{5}
$$

We use $\lesssim$ for $\le$ with at most $10^{-7}$
added on the right, and $\gtrsim$ for the reverse comparison.
The errors are estimated directly from (3)–(4) and the explicit
bounds below, before rounding.

Adding the first two identities of (3) with multipliers $x_3,x_2$
gives
$$
 3^{na}h_1x_3+3^{nb}h_2x_2
       =2^{nB}h_2x_3-2^{nr}x_2x_3+2^{nj}x_2 y_3 .
$$
The sum is positive, divisible by $3^{na}2^{n\min(r,j)}$, and has
normalized log at most $u+v+m+2/n$. Hence
$$
 \begin{aligned}
  \min(r,j)&\le v+Z_1+6/n,\\
  \max(d,e)&\ge\alpha a-\beta b+W-u-10/n .                   \tag{6}
 \end{aligned}
$$
In particular if $d\ge e$ then $d+e\le0.4$ and (4), (6) imply
$$
             \beta a\le 2\beta b-0.3494+10/n .
$$
Together with $a>1-2b$ and $b<0.4178$ this gives
$$
                    b>0.399,\qquad a<0.23834 .               \tag{7}
$$

## 2. Proof that $b>0.3578$

Assume $b\le0.3578$. Then $a>0.2844$, $c>0.325$, $a<c$,
and $e>d$ by (7). Combining (4) and (6) gives
$$
 \begin{aligned}
 e&\gtrsim \alpha a+\gamma b+W-F+Z_2+E_1,\\
 2Z_2&\lesssim 1.0506-\alpha a-(1+\gamma)b
 \end{aligned}                                                   \tag{8}
$$
by $m+e\le0.8$. By $r\ge m+e-0.4$, (4) and (6),
$h\ge a+\gamma b+2W-0.4-11/n>0.1$.

Since $B,m>0.4\ge Q,r$ and $a<c$, using the positive sums
$3^{na}h_1x_1+3^{nc}h_3x_2$ and
$3^{na}h_1y_1+3^{nc}h_3x_2$ as in (11) of the length comparison gives
$$
 \begin{aligned}
 \min(A,r,Q)&\le l+Z_1+6/n
          \le 2C-(1+2\beta)a-E_1-d+12/n,\\
 m+e&\le 0.4+\min(r,Q)
                  \le 1.4028-(1+2\beta)a-E_1+12/n .
 \end{aligned}                                                   \tag{9}
$$
Use (8) and $m\ge b+W+Z_2$ to deduce
$$
           (2+3\beta)a+(1+\gamma)b\lesssim 1.6534 .
$$
In particular $a<0.313$ since $b>0.3415$.

Two more comparisons use the ratios
$$
   R_2=\frac{3^{nb}h_2}{2^{n(D+j)}h_3},\quad
   R_3=\frac{3^{nc}h_3}{2^{nQ}x_1},\quad
   R_{31}=\frac{3^{n(c+a)}h_3}{2^{n(Q+A+r)}x_2}.
$$
As in [the eighteen percent proof](half-eighteen.md), §2,
$1-2^{5-ne}<R_3/R_2<1$ and
$1-2^{45-n\delta}<R_{31}/R_2^2<1$ for $\delta=\min(e,h)$.
These estimates use (3)–(4) and the lower bounds $e,h>0.1$,
which suffice to absorb all corrections. Specifically the path
from $y_3$ to $x_2$ has normalized logs at least $\delta-2/n$
at its inputs, so the natural log correction is at most
$(q/3)2^{2-n\delta}$.

Put $P=D+j-Q$. The ratio $R_3/R_2$ is that of the subtracted
term to the first term in
$$
       2^{n(-P)_+}3^{n(b-c)}x_1h_2-2^{nP_+}h_3^2>0 .
$$
If $P\le0$ this integer has normalized log below
$2Z_3-e+6/n\le2\beta b-2W+e-2c+6/n<0$, by
$b\le0.3578$, $e\le0.8-m<0.375$ and $c>0.325$.
Thus $P>0$. As in (7) of the length comparison, $R_{31}/R_2^2$
gives a second positive integer. Estimating each difference relative
to the term free of a power of 2 gives
$$
 \begin{aligned}
 e&\le \alpha(b-c)+l+Z_2+5/n,\\
 \delta&\le\max\{3Z_3,\alpha(3b-1)+u+2Z_2\}+46/n .           \tag{10}
 \end{aligned}
$$

If $\delta\le3Z_3+46/n$, the first line of (10) yields
$e\lesssim3Z_3+\alpha(b-c)+E_1+Z_2$, both for $\delta=e$
and for $\delta=h$. Use (4) and $c=1-a-b$ to get
$$
       2e\gtrsim3+3W+\alpha-(3+\alpha)a-5\alpha b-E_1-Z_2 .
$$
Now $m\ge b+W+Z_2$ and the second line of (9) imply
$$
       5.925b+0.2453a\gtrsim 2.1973+E_1+Z_2 .
$$
This is impossible for $b\le0.3578$, $a<0.313$.

Otherwise $\delta\lesssim\alpha(3b-1)+u+2Z_2$.
If $\delta=e$, use (8) and $u+Z_2\le F-b$ to get
$\alpha a\lesssim3.34b-0.8329$, impossible for $a>0.2844$.
Hence $\delta=h$, so
$$
       r\le \beta a+\alpha(3b-1)+2Z_2+47/n,\qquad
       d\gtrsim b+W-\beta a-\alpha(3b-1)-Z_2 .               \tag{11}
$$
Consider the first minimum in (9).

* For $r$ it gives $m\lesssim2C-(1+2\beta)a$, whereas
  $m>0.425$ and $2C-(1+2\beta)a<0.39$.
* For $Q$ it gives $e+2d\lesssim2C-(1+2\beta)a$.
  Substituting (8), (11) yields
  $Z_2\gtrsim 2+2.5849a-7.095b$. This exceeds $0.18$,
  whereas $Z_2<0.0763$ by (4)–(5).
* For $A$ we have $d\lesssim2Z_1$ since
  $l+d\le A+Z_1+3/n$. Thus
  $m-2Z_1\lesssim\beta a+\alpha(3b-1)+2Z_2$.
  Inserting the bounds on $m,Z_1$ gives
  $Z_2\gtrsim0.6657+2.5849a-3.755b$.
  Combining with the second line of (8) yields
  $6.095b\gtrsim0.2808+6.7547a$. This is impossible for
  $b\le0.3578$ and $a>0.2844$.

This proves the length bound, and in particular
$$
                   u+Z_2\le F-b<0.060 .                       \tag{12}
$$

## 3. A lower bound for the complementary arc

Return to the whole range $0.3578<b<0.4178$ and put
$$
             f=\max(u,Z_2),\qquad \lambda=\min(m,c,h).
$$
We show that
$$
                      \lambda-f>0.145+43/n .                 \tag{13}
$$
The bounds for $m,c$ follow from (5), (12). Since
$r\ge m+e-0.4$, (4) gives
$$
             h>u+Z_2+0.7672-\alpha a-\beta b-1/n .          \tag{14}
$$
When $d\ge e$, use (7) to bound the last three main terms below
by $0.7672-1.585\cdot0.23834-0.585\cdot0.4178>0.14501$.
This proves (13) in that case.

Now $e>d$. By (6) and $m\ge b+W+Z_2$,
$$
                h\ge Z_2+a+\gamma b-0.2328-11/n .           \tag{15}
$$
Take the weighted mean of the lower bounds (14) and (15) with
respective weights $1/(1+\alpha)$ and $\alpha/(1+\alpha)$.
The terms in $a$ cancel and we obtain
$$
    h\ge Z_2+\frac{1-b+u}{1+\alpha}+\gamma b-0.2328-11/n .    \tag{16}
$$
This gives $h-Z_2>0.16$, since
$1/2.585+(0.415-1/2.585)b-0.2328>0.16$ for $b>0.3578$.
For $b\ge0.391$ it gives $h-u>0.148$, using
$u\le0.4178-b$ and $\alpha/(1+\alpha)<0.614$.

For the remaining range note that
$P=D+j-Q\ge c+2m-1.2\ge b-a+2W-0.2>b-0.3498>0$
by (4)–(5) and $e\le0.8-m$. The same comparison using
$R_3/R_2$ as in (10) therefore gives
$h\ge e-\alpha(b-c)-E_1-Z_2-5/n$. It only needs $e>0.104$.
By (6), $e\ge\alpha a-\beta b+W-u-10/n$. Combining these gives
$$
 \begin{aligned}
   h-u &\ge \alpha(1-2b)-\beta b+W-2u-E_1-Z_2-15/n\\
       &>0.8329-1.755b-15/n>0.146
 \end{aligned}
$$
for $b<0.391$, using $2u+E_1+Z_2\le2(F-b)$. This proves (13).

## 4. The rational number

The $n$ steps from $y_2$ to $x_2$ have exponent sum $p/2+nm$.
All inputs on this half-lap have normalized logs at least
$\lambda-2/n$. In the first block the ratio to the corresponding
smaller input starts above $2^{nm-1}$ and decreases by a factor
less than 2 up to the last input, by the common exponents and the
total correction. In the second block the starting log is at least
$c+E_3$ and every proper prefix has excess at most $nE_3$. In
the third block the same argument gives $l-E_1=h$.

Multiplying the recurrences and using natural logarithms for the
correction $G$ gives
$$
   2^{p/2+nm}x_2=3^n y_2\exp(G),\qquad
                  0<G\le(q/3)2^{2-n\lambda}.
$$
Set $k=1/2+n(m-B)\in\mathbb Z$. Then
$$
 \frac{\xi h_2}{2^k x_2}
                  =(1-x_2/y_2)\exp(-G).
$$
Since $x_2/y_2\le2^{1-nm}$ and $q<2^{38}$, the quotient is
strictly between $1-2^{41-n\lambda}$ and $1$. Thus the rational
number $R=2^k x_2/h_2$ satisfies
$$
                   1<\xi<R<2,\qquad
                  0<R-\xi<2^{42-n\lambda}.
$$
Reduce it to $N/D_0$. For $k\ge0$, $D_0\le h_2$.
For $k<0$, $D_0\le2^{-k}h_2<x_2$ since $R>1$.
In both cases $D_0\le2^{nf}<2^{0.060n}$ by (12).
Now (13) gives $D_0(R-\xi)<2^{-0.145n}$, as claimed.
Since $2^{-0.145n}<1/(2D_0)$, Legendre's continued fraction
criterion proves the assertion about convergents.

## Sources and scope

* [The length comparison](half-lengths.md) removes the case
  $c\ge b$. The [one-fifth result](half-fifth.md) and
  [the paired identities](half-eighteen.md) give the geometry.
  The [reciprocal and logarithm estimates](score.md) underlie
  these reductions.
* For the elementary convergent criterion see G. H. Hardy and
  E. M. Wright, *An Introduction to the Theory of Numbers*,
  6th ed., Theorem 184. Neither this criterion nor a continued
  fraction computation is needed to deduce (1) or to use (2).
* A related half-lap approximation with smooth factors appears
  in the [Armstrong research notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-s-unit-approximation-law/README.md),
  an AI-assisted source. The period and the floor are explicit
  hypotheses here. The existence of a cycle at this period remains open.

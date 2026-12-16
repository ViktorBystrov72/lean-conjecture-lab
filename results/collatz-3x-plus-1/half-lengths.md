# The middle pair is the longest at six half-turn mismatches

Consider a positive integer Collatz cycle above or at $2^{71}$ with
$q=137528045312$ odd operations and $p=217976794617$ halvings.
These are the [counts at ordinary length $355504839929$](../../ConjectureLab/CollatzHeightPeriods.lean).
Write $n=q/2$, and $2^{e_i}X_{i+1}=3X_i+1$ on the odd inputs,
cyclically modulo $q$. Suppose
$$
 \#\{i:e_i\ne e_{i+n}\}=6,\qquad
          \Delta=\max_i |e_i-e_{i+n}|\le q/5 .
$$

**Theorem.** Cut immediately after the mismatches, and label the
three pairs of opposite blocks so that only the transition from 3
to 1 reverses the order of their inputs. Write $na,nb,nc$ for the
three lengths. Then
$$
                        a<b,\qquad c<b .
$$
Thus the unique pair containing all the inputs at most $2^{1000000}$
is also the unique longest pair.

The [one-fifth theorem](half-fifth.md) gives the labelling and
the location of the small inputs. We use two further congruences.
One involves a difference obtained by following the two blocks
from the larger start of pair 3 to the smaller start of pair 2.
The other involves the difference already used in
[the eighteen percent bound](half-eighteen.md), §3. All estimates
below use $\Delta/n\le0.4$.

## 1. Notation and basic estimates

Let $L(x)=(\log_2 x)/n$, $\alpha=\log_2 3$, $\beta=\alpha-1$ and
$\gamma=1-\beta$. We have $0.5849<\beta<0.585$, and the positive
additive corrections to $L$ over a lap sum to
$(p-q\alpha)/n<10^{-10}/n$ by [the logarithm bounds](score.md).
In cycle order the block starts are $x_1,x_2,x_3,y_1,y_2,y_3$,
with $x_i<y_i$. Put
$$
 \begin{gathered}
  (l,u,v)=(L(x_1),L(x_2),L(x_3)),\qquad Y_i=L(y_i),\\
  (A_1,A_2,A_3)=(A,B,D)=(a+E_1,b+E_2,c+E_3),\qquad E_i\ge0,\\
  h_i=(y_i-x_i)/2^{nA_i},\qquad Z_i=L(h_i).
 \end{gathered}
$$
Here $nA_i$ is the smaller exponent sum in pair $i$ and each $h_i$
is a positive odd integer. The half-lap starting at $x_i$ has
exponent sum $p/2-nd_i$, with $(d_1,d_2,d_3)=(d,m,e)$. As in
[the one-fifth proof](half-fifth.md), §§1, 5, 6,
$$
 \begin{gathered}
  a+b+c=1,\quad d,m,e>0,\qquad
  0.20<r=m-d\le0.4,\quad 0<j=m-e\le0.4,\quad Q=d+e\le0.4,\\
  m+e=r+Q\le0.8,\qquad
  |Y_i-L(x_i)-d_i|<1/n,\qquad y_i/x_i>4/3 .
 \end{gathered}                                                    \tag{1}
$$
The exponent sums divided by $n$ are $A+r,B,D$ on the smaller
path and $A,B+j,D+Q$ on the larger. In particular
$$
 \begin{aligned}
 3^{na}h_1&=2^{nB}h_2-(2^{nr}-1)x_2=y_2-2^{nr}x_2,\\
 3^{nb}h_2&=2^{nj}y_3-x_3=2^{n(D+j)}h_3+(2^{nj}-1)x_3,\\
 3^{nc}h_3&=2^{nQ}x_1-y_1 .
 \end{aligned}                                                    \tag{2}
$$

Let $W>0.0836$ be the weight of pair 2 from the one-fifth proof,
$C=\beta-W<0.5014$ and $F=C-W<0.4178$. We collect the estimates
from [the eighteen percent proof](half-eighteen.md), (1)–(3),
which precede the use of its smaller bound on the jumps. Put
$h=l-E_1$. Then
$$
 \begin{aligned}
 &u+r-\beta a-1/n<h\le u+r-\beta a,\qquad
          |Z_1-(u+m-\alpha a)|<4/n,\\
 &m+u+E_1+E_3<C,\qquad m\ge b+W+Z_2,\qquad
                u+E_1+Z_2\le F-b,\\
 &B\ge b+u+W,\quad |B+Z_2-u-m|<3/n,\qquad
       D+Z_3\le Y_3\le \beta b-W+e,\quad v\le\beta b-W,\\
 &a\le C/\alpha<0.317,\qquad
        e\ge1+W-a-\alpha b,\qquad b\le F .
 \end{aligned}                                                    \tag{3}
$$
Indeed $E_2\ge u+W+2/n$ and
$m+\sum E_i=\beta+(p-q\alpha)/(2n)$. Also
$0<Y_i-A_i-Z_i<2/n$. The first line follows along the smaller
path from $x_1$ and from the first identity of (2). Following
$x_2$ to $y_1$ gives $a\le Y_1\le C-\beta a$.

Assume henceforth that $c\ge b$. Then
$$
  c\ge(1-a)/2>0.3415>a,\quad b>0.231,\quad
     e\ge\gamma c+W>0.225,\qquad Q-j=2e-r>0.05.               \tag{4}
$$
For $b$ use $1+W-a-\alpha b\le0.4$.

## 2. Two positive differences

Define
$$
 R_2=\frac{3^{nb}h_2}{2^{n(D+j)}h_3},\qquad
 R_3=\frac{3^{nc}h_3}{2^{nQ}x_1},\qquad
 R_{31}=\frac{3^{n(c+a)}h_3}{2^{n(Q+A+r)}x_2}.
$$
Equations (1)–(2) give $0<R_2-1<2^{2-ne}$ and
$0<1-R_3<2^{1-ne}$. Put
$$
    P=D+j-Q,\qquad T=Q+A+r-D-j=A+2e-D,\qquad
    X=\gamma(1-a)+2W,\qquad M=\alpha(c-b)+2Z_3 .
$$
In particular $M\le2e-X$ by (3) and $X>0.45$. Also
$T\ge A+e-\beta b+W>0$ by (3)–(4).

The positive integer
$$
  2^{n(-P)_+}x_1h_2-2^{nP_+}3^{n(c-b)}h_3^2
$$
has ratio of second term to first equal to $R_3/R_2$.
Here $z_+=\max(z,0)$. For $P\le0$, its normalized log is
less than $M-e+5/n\le e-X+5/n<0$, impossible. Therefore $P>0$ and
$$
 I=x_1h_2-2^{nP}3^{n(c-b)}h_3^2>0,\qquad
          0\le L(I)<\chi+5/n,\qquad \chi=l+Z_2-e .           \tag{5}
$$
In particular $h\ge e-E_1-Z_2-5/n>0.038$ by (3)–(4).

Put $\delta=\min(e,h)$. Every input along $y_3\to x_1\to x_2$
has normalized log at least $\delta-2/n$. In the first block
the ratio to the corresponding smaller input starts above
$2^{ne-1}$ and decreases by a factor less than 2 through all
proper prefixes, by the common exponents and the bound on the
total correction. In the second block every proper prefix has
excess over its length at most $nE_1$. Thus
$$
 R_{31}=(1-x_3/y_3)\exp(-G),\qquad
              0<G\le(q/3)2^{2-n\delta}
$$
by multiplying the recurrences. Since $q<2^{38}$,
$1-2^{45-n\delta}<R_{31}/R_2^k<1$ for $k=1,2$.
In particular
$$
 J=2^{nT}x_2h_2-3^{n(1-2b)}h_3^2>0,\quad
 0\le L(J)<T+u+Z_2-\delta+45/n,\qquad
 0<T+u+Z_2-\alpha a-M<1/n .                                  \tag{6}
$$
Here $b<1/2$ and the ratio of the second term to the first is
$R_{31}/R_2$. For $k=2$, clearing powers gives the positive integer
$$
  2^{n(-S)_+}3^{n(3b-1)_+}x_2h_2^2-
    2^{nS_+}3^{n(1-3b)_+}h_3^3,\qquad S=D+j-T .
$$
Estimating relative to the term free of a power of 2, also using
$(R_{31}/R_2^2)^{-1}-1<2^{46-n\delta}$, gives
$$
 \delta\le\max\{\alpha(1-3b)_++3Z_3,\
                       \alpha(3b-1)_++u+2Z_2\}+46/n .         \tag{7}
$$

## 3. Congruences for the differences

The first identity in (2) gives
$3^{na}h_1\equiv x_2\bmod 2^{n\min(B,r)}$. Since $1-2b=a+c-b$,
the positive integer
$$
            h_1J+3^{n(c-b)}x_2h_3^2
$$
is divisible by $2^{n\min(T,B,r)}$. Its terms have normalized
logs at most $T+u+Z_2+Z_1-\delta+45/n$ and $M+u$ respectively.
The latter is at most $T+u+Z_2+Z_1-\delta+4/n$ by (3), (6) and
$m>e\ge\delta$. Thus
$$
 \begin{aligned}
 \min(T,B,r)+\delta
      &\le T+u+Z_2+Z_1+46/n\\
      &\le u+m+M+51/n .                                      \tag{8}
 \end{aligned}
$$

For the second congruence, (2) gives the exact identity
$$
 K=(2^{nQ}-1)I-2^{nA}h_1h_2
   =3^{n(c-b)}h_3\big((2^{nj}-1)x_3+2^{nP}h_3\big)>0 .       \tag{9}
$$
Indeed use $(2^{nQ}-1)x_1=3^{nc}h_3+2^{nA}h_1$ and
$Q+P=D+j$ in the expansion of the left side. Now
$3^{na}h_1 I+x_2 K$ is positive, divisible by
$3^{n\min(a,c-b)}$ and by $2^{n\min(A,B,r,Q)}$. The latter
follows from $3^{na}h_1\equiv x_2$ and $K\equiv-I$ modulo this
power of 2. Since $0<K<2^{nQ}I$, use (2) and (5) to get
$$
 \min(A,B,r,Q)+\alpha\min(a,c-b)
                \le \chi+u+\max(m,Q)+7/n .                  \tag{10}
$$
This also holds for $c=b$.

For comparison, replacing $I,K$ by $x_1,3^{nc}h_3$ gives the
positive sum $3^{na}h_1x_1+3^{nc}h_3x_2$ with the same power of 2
and common factor $3^{na}$. Replacing $x_1$ in its first term by
$y_1$ removes $A$ from the minimum, since
$3^{nc}h_3=2^{nQ}x_1-y_1$. Thus
$$
 \begin{aligned}
 \min(A,B,r,Q)&\le l+u+\max(m,Q)-\alpha a+2/n,\\
 \min(B,r,Q)&\le Y_1+Z_1+6/n
              \le 2C-(1+2\beta)a-E_1+12/n .                 \tag{11}
 \end{aligned}
$$
For the second estimate note that $Q+l<Y_1+m+1/n$ and
$Y_1\le A+Z_1+2/n$.

## 4. Which terms can be smallest?

The rest is a set of linear inequalities. To track rounding, in
§§4–6 write $x\lesssim y$ for $x\le y+10^{-7}$ and reverse the
symbol for the opposite inequality. In deriving these comparisons
we use the original errors in (1)–(11). In particular
$-5/n<\chi$, $|h-u-r+\beta a|<1/n$ and
$|Z_1-u-m+\alpha a|<4/n$. The intermediate roundings in
$\lesssim$ need not be charged at each step. We give strict,
outward-rounded decimal bounds when a positive margin is used.

First, $T$ cannot realize the minimum in (8). Otherwise
$\delta\le u+Z_2+Z_1+46/n$.

* For $\delta=h$ this gives $a\lesssim d+u+Z_2$ by (3).
  Hence $Q\gtrsim 1+W-F-\beta b>0.42$.
* For $\delta=e$ it gives
  $\beta(b-a)\gtrsim 1+W-F-C>0.1644$.
  Also (6) gives $e\lesssim\alpha a+M\le 2a+2e-\gamma-2W$.
  Since $e\le0.8-b-W$, we get $2a\gtrsim b-0.1342$ and thus
  $\beta(b-a)<0.162$, a contradiction.

Suppose next $\delta=e$. Then
$Q\le u+m-\beta a\le C-\beta a$ by (3), so
$\gamma a+\alpha b\ge1+W-C>0.5822$.
If $B$ realizes the minimum in (8), then
$X\lesssim e+Z_2\le0.8-b-W$ by (3) and $M\le2e-X$.
This gives $b\lesssim0.1342+\gamma a$.
If $r$ realizes the minimum, (8) gives
$X\lesssim u+Q$, so $u\gtrsim0.0808+0.1698a$, and
$b\lesssim0.337-0.1698a$. Both alternatives give
$\gamma a+\alpha b<0.581$ for $a<0.317$. We conclude that
$$
                 \delta=h<e,\qquad \min(T,B,r)=\min(B,r).
$$
When $b\ge1/3$, we have $B\ge b+W>0.4\ge r$. In this range (8)
gives $h\le u+d+2e-X+51/n$. Using first
$h\ge e-E_1-Z_2-5/n$ and then $h>u+r-\beta a-1/n$ gives
$$
 \begin{aligned}
 Q&\gtrsim X-u-E_1-Z_2\ge0.1644-\gamma a+b,\\
 b&\lesssim0.2356+\gamma a,\qquad
 m\lesssim 2Q+\beta a-X\le0.2178+a .                          \tag{12}
 \end{aligned}
$$
For all $b$ we also have
$$
 \min(r,Q)\ge m+e-0.4\ge0.7672-a-\beta b+Z_2 .                \tag{13}
$$

## 5. The second term of the maximum in (7)

Suppose $h\le\alpha(3b-1)_++u+2Z_2+46/n$. By (3), (13),
$$
 r\lesssim\beta a+2Z_2+\alpha(3b-1)_+,\qquad
 Z_2\gtrsim0.7672-\alpha a-\beta b-\alpha(3b-1)_+ .           \tag{14}
$$

If $b\le1/3$, (3) and $m+e\le0.8$ give
$Z_2\le a+\beta b-0.3672$, so
$(1+\alpha)a+2\beta b\gtrsim1.1344$. If $B$ realizes the second
minimum in (11), then $b\lesssim0.9192-(1+2\beta)a$.
Consequently
$$
 (1+\alpha)a+2\beta b
 \lesssim 2.585a+1.17(0.9192-2.1698a)<1.10 .
$$
Otherwise use (13)–(14) in (11) to get
$\gamma a+2\beta b\gtrsim0.5316$, impossible since
$0.4151\cdot0.317+1.17/3<0.522$.

For $b\ge1/3$ we have
$$
               Z_2\gtrsim 2.3521-1.585a-5.34b .              \tag{15}
$$
Also $m>Q$ and $B>r$, so the first inequality in (11) gives
$$
           \min(A,r,Q)\le l+Z_1+6/n
                  \le 2C-(1+2\beta)a-d+12/n .               \tag{16}
$$

* If the minimum is $r$, then $m\lesssim2C-(1+2\beta)a$
  and $Z_2\lesssim0.9192-b-2.1698a$. By (15)
  $4.34b\gtrsim1.4329+0.5848a$, whereas
  $4.34(0.2356+0.4151a)-0.5848a<1.41$ by $a<0.317$.
* If the minimum is $Q$, use (14) and $m\ge b+W+Z_2$ to get
  $d\gtrsim b+W-\beta a-Z_2-\alpha(3b-1)$. With (12) and
  $Z_2\le F-b$ this gives $Q+d\gtrsim1.4151-a-1.755b$.
  Thus $1.755b\gtrsim0.4123+1.1698a$ by (16). But (12) implies
  $1.755b\lesssim1.755(0.2356+0.4151a)$, impossible since
  (12) also gives $a>0.23$ for $b\ge1/3$.
* If the minimum is $A$, then $d\lesssim2Z_1$ by (16) and
  $Y_1\le A+Z_1+2/n$. Hence
  $m-2Z_1\lesssim\beta a+2Z_2+\alpha(3b-1)$.
  Using $Z_1\le C-\alpha a+4/n$ yields
  $Z_2\gtrsim0.6657+2.5849a-3.755b$.
  By (12), $Z_2\lesssim0.1342+a-b$, giving
  $2.755b\gtrsim0.5315+1.5849a$.
  Together with $b\lesssim0.2356+0.4151a$ this implies
  $a<0.267$, $b<0.347$. Yet (15) and the same upper bound
  for $Z_2$ give $2.585a+4.34b\gtrsim2.2179$, a contradiction.

This exhausts (16).

## 6. The first term of the maximum in (7)

It remains to treat $h\le\alpha(1-3b)_++3Z_3+46/n$.
If $b\ge1/3$, using $h=e+\chi-E_1-Z_2$ gives
$$
  2e\gtrsim3(1+W-a-\alpha b)-E_1-Z_2 .
$$
Since $B>r$, the second line of (11) implies
$b+W+Z_2+e-0.4\lesssim 2C-(1+2\beta)a-E_1$ by (13).
Combining these two inequalities gives
$$
   1.3775b\gtrsim0.3062+0.6698a+(E_1+Z_2)/2 .
$$
By (12) this gives $a<0.20$, hence $b<0.32$, impossible.

Now assume $b\le1/3$. By (3) the term $-3\alpha b$ cancels,
leaving
$$
 h\lesssim3e+3a-1.6658,\qquad
           \chi\lesssim 2e+3a-1.6658+E_1+Z_2 .              \tag{17}
$$
Here $1.6658<3+3W-\alpha$. Since $h>m+e-0.4-\beta a-1/n$
and $e<m$, we have $e\gtrsim1.2658-3.585a$, so $a>0.241$.

Write $H=\chi+u+\max(m,Q)$. We shall contradict (10) in each
case of the second minimum in (11). When $\max(m,Q)=Q$, we
always have
$$
          H=l+d+Z_2+u\le C+F-\beta a-b
$$
by (3). Thus in this case
$$
 \begin{aligned}
 H-\alpha a&\le0.9192-b-2.1698a<0.17,\\
 H-\alpha(c-b)&\le-0.6657+a+2.17b.                         \tag{18}
 \end{aligned}
$$

**First suppose $B=\min(B,r,Q)$.** From (11),
$$
       E_1+u+b\lesssim0.9192-2.1698a .
$$
Using this in (17) with $Z_2\le m-b-W$ and $m+e\le0.8$
gives
$$
       \chi+u\lesssim e-0.0302+0.8302a-2b.
$$
Since $\chi>-5/n$ and $e\le0.4$, we have
$$
 b\lesssim\min(0.1849+0.4151a,\ 0.9192-2.1698a),
 \qquad b<0.304 .
$$
For the last comparison split at $a=0.284$. If the maximum
in $H$ is $Q$, both expressions in (18) are below
$\min(a,B)-0.002$, since $a<0.317$, $a>0.241$ and $B>0.314$.
If it is $m$ then $H\lesssim0.7698+0.8302a-2b$ and
$$
 \begin{aligned}
 H-\alpha a&\lesssim0.7698-0.7547a-2b<0.13,\\
 H-\alpha(c-b)-a&\lesssim-0.8151+1.4152a+1.17b\\
 &\lesssim-0.8151+1.4152a+1.17(0.9192-2.1698a)<-0.009 .
 \end{aligned}
$$
These bounds also contradict (10), as $A\ge a$.

**Otherwise $\min(r,Q)$ realizes the minimum.** By (11), (13),
$$
            m+e\lesssim1.4028-2.1698a-E_1 .
$$
Consequently $e\lesssim0.7014-1.0849a$. Insert $Z_2\le m-b-W$
and the last two bounds in (17) to get
$$
 \chi\lesssim e-0.3466+0.8302a-b
               \lesssim 0.3548-0.2547a-b .                   \tag{19}
$$
In particular $b<0.294$, $e>0.300$ and $\min(r,Q)>0.277$
by (3), (13) and $\chi>-5/n$.

When the maximum in $H$ is $Q$, the second line of (18) is
below $a-0.027$ and, by (19), below $0.105+0.448a<0.248$.
Thus (18) contradicts (10). For the maximum $m$, use (19) and
$u+m<C$ to get
$$
 \begin{aligned}
 H-\alpha a&\lesssim0.8562-b-1.8396a<0.183,\\
 H-\alpha(c-b)&\lesssim-0.7287+1.3303a+2.17b
                          <0.042+0.778a .
 \end{aligned}
$$
The last inequality again uses (19). The final bound is less
than $a-0.01$ and less than $0.289$, hence below both $B$ and
$Q$. To compare it with $r$ directly use
$H-r=\chi+u+d=l+d+Z_2+u-e\le C+F-\beta a-b-e$. This gives
$$
 H-r-\alpha(c-b)\le-0.6657+a+2.17b-e<-0.01 .
$$
Thus (10) fails in this last case as well. This proves $c<b$.
Now $b>(1-a)/2>0.3415>a$, completing the proof.

## Scope and sources

The theorem is a necessary condition at a specified period. It
leaves the case $c<b$ open and makes no existence assertion.

* The [one-fifth argument](half-fifth.md) supplies the geometry
  using the [reciprocal estimate](score.md). The path ratios
  and (9) are from [the eighteen percent argument](half-eighteen.md).
  Only its algebraic identities and the estimates valid at the
  larger jump bound are used here.
* Related half-period comparisons appear in the
  [Armstrong research notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-s-unit-approximation-law/README.md),
  an AI-assisted source. Published background on Collatz cycles
  includes C. Hercher, [*There are no Collatz m-cycles with m ≤ 91*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf),
  J. Integer Sequences **26** (2023), and the
  [corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf).
  The lower floor in the hypotheses is stated explicitly. For
  the computational verification bound see D. Bařina,
  [*Improved verification limit for the convergence of the Collatz conjecture*](https://doi.org/10.1007/s11227-025-07337-0),
  J. Supercomputing **81** (2025).

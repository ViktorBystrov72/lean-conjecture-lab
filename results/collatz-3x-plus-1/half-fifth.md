# A low arc under a one-fifth bound on the half-turn jumps

Let $q=137528045312$, $p=217976794617$ and $n=q/2$.
Suppose a positive Collatz cycle at or above $H=2^{71}$ has $q$
odd operations and $p$ halvings. These are the [counts at ordinary
period $355504839929$](../../ConjectureLab/CollatzHeightPeriods.lean).
Write $2^{e_i}X_{i+1}=3X_i+1$ on its odd inputs, indexed modulo $q$.
Suppose
$$
 \#\{i:e_i\ne e_{i+n}\}=6,\qquad
              \Delta=\max_i|e_i-e_{i+n}|\le q/5 .
$$

**Theorem.** Cut immediately after the six mismatches, giving three
pairs of opposite blocks. Number the pairs $1,2,3$ so that only the
transition from 3 to 1 reverses the order of the two inputs.
All odd inputs at most $2^{1000000}$ occur within the first
$0.231n$ positions of the smaller copy of pair 2. In particular the
arc containing them has length less than $0.116q$. The imbalance
between the two copies is greatest in this same pair. In the
notation of §1 we have $m>\max(d,e)$, with $m-d>0.20$.

This is conditional on both assumptions about the mismatches.
The [six-mismatch argument](half-six.md) gives $\Delta>0.17q$ and
the unique reversal. The [reversing-block result](reversing-block.md)
places the small inputs in the smaller copies of pairs 1 and 2
even without the bound on $\Delta$. Here we rule out pair 1 by
forming an integer in which the coefficient of the second summand
cancels a term of the first.

## 1. Notation and weights

Use the notation of [the reversing-block proof, §1](reversing-block.md).
The successive starts are $x_1,x_2,x_3,y_1,y_2,y_3$, with $x_i<y_i$.
The normalized lengths are $a,b,c$ with $a+b+c=1$, and the smaller
of the two exponent sums in each pair is $nA_i$, where
$A_i=a_i+E_i$ and $(a_1,a_2,a_3)=(a,b,c)$. Put
$$
 \begin{gathered}
 \alpha=\log_2 3=1+\beta,\quad L(x)=(\log_2 x)/n,\quad
 (l,u,v)=(L(x_1),L(x_2),L(x_3)),\quad Y_i=L(y_i),\\
 h_i=(y_i-x_i)/2^{nA_i},\qquad Z_i=L(h_i).
 \end{gathered}
$$
These $h_i$ are positive odd integers and $A_i+Z_i\le Y_i$.
For $d_i$ subtract the sum of $n$ consecutive exponents beginning at
$x_i$ from $p/2$ and divide by $n$. Write $(d_1,d_2,d_3)=(d,m,e)$.
The three $nd_i$ are positive half-integers. Write
$$
 p_+=(d-m)_+,\quad p_-=(m-d)_+,\quad
 j_+=(m-e)_+,\quad j_-=(e-m)_+,\quad Q=d+e ,
$$
where $z_+=\max(z,0)$. Then
$$
 \begin{aligned}
 &Q,\ |m-d|,\ |m-e|\le0.4,\qquad |Y_i-L(x_i)-d_i|\le\tau/(2n),\\
 &d,m,e\le M=m+p_++j_-=\beta+\tau/(2n)-\sum_i E_i,\qquad
 \tau=p-q\alpha .
 \end{aligned}                                                \tag{1}
$$
We use $0.5849<\beta<0.585$ and $0<\tau<10^{-10}$ from
[the logarithm bounds](score.md), since $H\tau\ln2<2121888821$.
Every segment of at most $q$ steps contributes at most $\tau/n$
to the normalized log beyond the homogeneous multiplier.

Call inputs at most $2^{1000000}$ small. Start with the weights
of [the reversing-block proof, equation (3)](reversing-block.md),
so their sum exceeds $0.0836$ and pair 3 has zero weight.
On each smaller copy containing a small input, take the last such
offset $k_i$, starting at zero. Use $(\beta k_i-1000002)/n$ for
$w_i$ unless the original weight was positive and larger, in which
case retain that original weight. Put $w_i=0$ elsewhere.
For $W=w_1+w_2$ and $C=\beta-W$, we have
$$
 w_i>-0.00002,\qquad W>0.08356,\qquad C<0.50144.
$$
For each copy containing a small input, the prefix ending at the
offset defining its weight has excess at most $nE_i$, giving
$$
 E_i\ge L(x_i)+w_i+2/n,\qquad a_i+w_i\le d_i .                 \tag{2}
$$
For the second inequality use $A_i\le Y_i$ and (1).
In particular $M$ plus the sum of the starting logs of the smaller
copies containing small inputs is less than $C$.

## 2. A cancellation at pairs 1 and 3

Suppose pair 1 contains a small input. We will use the integer
$$
 J=3^{na}h_1x_1+K x_2 3^{nc}h_3,\qquad
 K=2^{np_+}-2^{np_-}.
$$
The affine differences are
$$
 3^{na}h_1=2^{n(A_2+p_+)}h_2+Kx_2=2^{np_+}y_2-2^{np_-}x_2,
 \qquad 3^{nc}h_3=2^{nQ}x_1-y_1.
$$
Since $y_1=x_1+2^{nA_1}h_1$,
$$
 J=2^{n(A_2+p_+)}h_2x_1+Kx_2(2^{nQ}x_1-2^{nA_1}h_1).
$$
Thus $J$ is divisible by $3^{n\min(a,c)}2^{n\Lambda}$ for
$$
                      \Lambda=\min(A_2+p_+,A_1,Q).
$$

We will have $d>0.3$ in both cases below. Under this condition
$J\ne0$. Indeed $J>0$ for $d>m$. Otherwise $r=n(m-d)$ is a
positive integer since the exponents at the cut differ.
The equation $J=0$ would imply
$$
 \frac{y_2}{2^{nm}x_2}-2^{-nd}
   =(1-2^{-r})\left(2^{ne}-\frac{y_1}{2^{nd}x_1}\right).
$$
The two quotients differ from 1 by less than $10^{-8}$ by (1).
Yet $(1-2^{-r})(2^{ne}-1)$ is separated from 1 by more than $0.08$.
For $ne=1/2$ it is below $0.415$. For $ne=3/2$ it is below
$0.915$ at $r=1$ and above $1.36$ for $r\ge2$. For $ne\ge5/2$
it exceeds $2.3$. This proves nonvanishing.

The two positive quantities $3^{na}h_1$ and $3^{nc}h_3$ are less
than $2^{np_+}y_2$ and $2^{nQ}x_1$ respectively.
As $p_++m\le Q+|m-d|$, comparison with the divisibility gives
$$
      \Lambda\le l+u+Q+|m-d|-\alpha\min(a,c)+2/n.              \tag{3}
$$

## 3. Only pair 1 contains small inputs

In this case $w_1=W$, $a+W\le d\le0.4$ and $a<0.317$.
The smaller path from $x_1$ gives
$$
 u\le\beta a-W-p_--1/n,\qquad
 b\le Y_2\le\beta a-W+V,\qquad V=\min(d,m).
$$
Similarly $c\le Y_3\le\beta(a+b)-W+e$, whence
$c\le(C+0.4-d)/\alpha$.
Substitution in $a+b+c=1$ gives
$$
 \alpha^2 a\ge\alpha(1+W)-\beta d-C-0.4,\qquad
 b\ge1-(C+0.4-W)/\alpha-(1-1/\alpha)a .
$$
Thus $a>0.23$, $d\ge a+W>0.313$, $b>0.365$ and $\Lambda>0.313$.

By (3), using $l+\max(d,m)<C$ and the bound on $u$,
$$
 \begin{aligned}
 \Lambda
 &\le C-a-W+0.4-V+\alpha(a-c)_++2/n\\
 &\le C+0.4-1-2W+\beta a+c+\alpha(a-c)_++2/n .
 \end{aligned}                                                \tag{4}
$$
If $a\le c$, then $\beta a+c\le(C+0.4-W)/\alpha$
because $\beta<1/\alpha$. This makes the right side less than $0.26$.
If $a>c$, the bound $c\ge1-\alpha a+W-0.4$ gives $c>0.181$
and $a>(1+W-0.4)/(1+\alpha)>0.264$. Now $\Lambda>0.347$,
while (4) gives
$$
 \Lambda\le C+0.4-1-2W+(1+2\beta)a-\beta c+2/n<0.32 .
$$
This excludes the case.

## 4. Both pairs contain small inputs

Here $a+w_1\le d$, $b+w_2\le m$ and
$c\le Y_3\le\beta b-w_2+e$ by the transition from $x_2$.
Also $a+w_1\le Y_1\le\beta(1-a)-w_2$, so $\alpha a\le C$.
Summing the three length bounds gives
$$
 b\ge (1+W-Q)/\alpha>0.431,\qquad m>0.430>d .
$$
The last identity in §2 gives $\alpha c<l+Q<C-m+Q$.
Since $b\le C-w_2$,
$$
 a>1-b-(C-b-w_2+Q)/\alpha\ge1-C+w_2-Q/\alpha>0.246+w_2.
$$
Thus $d\ge a+w_1>0.329$ and $\Lambda>0.329$.
Moreover $a<0.317$, $b<0.502$ and $c>0.181$. Using
$l+u+m<C$, (3) gives the contradiction
$$
 \Lambda\le C+Q-d-\alpha\min(a,c)+2/n
 <0.502+0.4-0.329-1.5849\cdot0.181+2/n<0.29 .
$$

## 5. Extent of the arc in pair 2

Only the smaller copy of pair 2 can contain small inputs.
We have $w_2=W>0.0836$ and $C<0.5014$. By (1), (2)
and the smaller path through pairs 2 and 3,
$$
 a\le C/\alpha,\qquad b\le m-W,\qquad c\le\beta b-W+e.
$$
As $m+e=(m-d)+Q\le0.8$, this implies
$$
 1\le C/\alpha+\beta C+0.8-(1+\alpha)W .
$$
If $W\ge0.135$, the right side is less than
$0.45/1.5849+0.585\cdot0.45+0.8-2.5849\cdot0.135<1$.
Consequently
$$
            (k_2+1)/n\le(W+1000002/n)/\beta+1/n<0.231 .
$$
This proves the assertion on the arc.

## 6. The largest imbalance

Write $F=C-W<0.4178$ and $\nu=\min(m,e)$. By (2), the transition
from $x_2$ gives $v\le\beta b-W-j_--1/n$. Thus
$$
 \begin{aligned}
 &c+Z_3\le\beta b-W+\nu,\qquad
 a+\alpha b\ge1+W-e,\qquad a<0.317,\qquad b\le F,\\
 &m-d\ge b+W+e-0.4\ge0.6+2W-a-\beta b>0.20.
 \end{aligned}                                                \tag{5}
$$
Here and below, $d,m,e$ have the meaning of §1.
Assume $m\le e$ and write $f=e-m>0$ since the terminal exponents
differ. Then $m\le e\le0.4$, $b\le m-W<0.317$, $c>0.366$.
From $1-a\le(1+\alpha)(m-W)$ we also have $m>0.347$.

Compare the ratios
$$
 R_2=\frac{3^{nb}h_2}{2^{nA_3}h_3},\qquad
 R_3=\frac{3^{nc}h_3}{2^{nQ}x_1}.
$$
They differ from 1 by less than $2^{2-nm}$, by the two identities
$$
 3^{nb}h_2=2^{nA_3}h_3-(2^{nf}-1)x_3,\qquad
 3^{nc}h_3=2^{nQ}x_1-y_1
$$
and (1). With $P=Q-A_3$ and $P_\pm=(\pm P)_+$, put
$$
 D=2^{nP_-}3^{n(c-b)}h_3^2-2^{nP_+}x_1h_2.
$$
If $P\ne0$ this is odd. If $P=0$, equality of its terms would
force $3^{n(c-b)}\mid h_2$, since $x_1$ is a unit modulo 3 by
its incoming step. But $Z_2\le m-b-W$ by (1), (2) and
$$
 \alpha(c-b)-Z_2\ge\alpha(1-a)-(2\alpha-1)b-m+W>0.07 .
$$
Thus $D\ne0$. The ratio of its terms is $R_3/R_2$, so its absolute
value relative to either term is less than $2^{5-nm}$.
If $P\ge0$, use the first term and (5) to obtain
$$
 L(|D|)<\alpha(c-b)+2Z_3-m+5/n
 \le(\alpha-2)(1-a)-2W+m+5/n<0.
$$
Hence $P<0$. Using the second term and $l+d\le C-\beta a+1/n$
from the smaller path through pairs 2 and 3 gives
$$
 0\le L(|D|)<l+Z_2-m+5/n\le F-\beta a-b-d+6/n.
$$
Combining with $a+\alpha b\ge1+W-m$ now yields
$$
 \alpha L(|D|)+1+W-m+\alpha d
 <\alpha F+(1-\alpha\beta)a+6\alpha/n.                       \tag{6}
$$
As $1-\alpha\beta<0.073$ and $a<0.317$, this gives
$$
 a>0.29,\qquad m>0.398,\qquad f,d,L(|D|)<0.002 .
$$
Also $b>0.231$ by (5) and $b<F-\beta a+6/n<0.249$.
It follows that
$$
 \begin{gathered}
 0.450<c<0.463,\qquad v<0.063,\qquad u<0.104,\qquad
 Z_1<0.043,\qquad Z_3<0.002.
 \end{gathered}                                              \tag{7}
$$
For the lower bound on $c$ use $c>1-F-(1-\beta)a-6/n$.
For the other bounds use (5), $u+m<C$,
$Z_1\le Y_1-a\le C-\alpha a$ and
$Z_3\le m-1-W+a+\alpha b\le m-1-W+(1-\alpha\beta)a+\alpha F+6\alpha/n$.

The sign of $D$ was not assumed. Define
$$
 K_0=(2^{nf}-1)x_3-2^{nP_-}h_3 .
$$
It is positive because
$2^{nP_-}h_3/x_3=2^{-nQ}(y_3/x_3-1)<2^{-nd+1/2}\le1$.
The identities above give
$$
 \begin{aligned}
 (2^{nQ}-1)D+2^{nA_1}h_1h_2&=3^{n(c-b)}h_3K_0,\\
 3^{na}h_1&=2^{nA_2}h_2-(2^{n(m-d)}-1)x_2.
 \end{aligned}
$$
For the first, expand $(2^{nQ}-1)x_1=3^{nc}h_3+2^{nA_1}h_1$
and substitute for $3^{nb}h_2$. Thus the integer
$$
 I=3^{n(c-b)}h_3K_0x_2+3^{na}h_1 D
$$
is divisible by $2^{n\min(A_1,A_2,m-d,Q)}$.
After division by $3^{n(c-b)}$ it remains an integer with this
divisibility. It cannot vanish. Otherwise $3^{n(1-2c)}$ would
divide $h_3K_0$ since $x_2$ is a unit modulo 3, whereas
$L(h_3K_0)<Z_3+f+v<0.067<\alpha(1-2c)$.
The log of the absolute value of this quotient is at most
$$
 \max\{Z_3+f+v+u,\ \alpha(1-2c)+Z_1+L(|D|)\}+1/n<0.21
$$
by (7). This contradicts $\min(A_1,A_2,m-d,Q)>0.29$.
Consequently $m>e$ as claimed.

## Sources

The [half-turn argument](half-turn.md), [six-mismatch proof](half-six.md),
[reversing-block estimate](reversing-block.md) and
[reciprocal estimate](score.md) supply the preceding results.
For related work on divisibility at a half-turn see
[the Armstrong research notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-s-unit-approximation-law/README.md),
an AI-assisted source. Published background includes
[C. Hercher, *There are no Collatz m-cycles with m ≤ 91*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf),
Journal of Integer Sequences 26 (2023), Corollary 29,
the [corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)
and [D. Bařina, *Improved verification limit for the convergence of the Collatz conjecture*](https://doi.org/10.1007/s11227-025-07337-0),
Journal of Supercomputing 81 (2025).

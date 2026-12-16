# A sparse quarter-turn forces the small inputs into the first block

Consider a positive Collatz cycle at or above $H=2^{71}$ with
$q=137528045312$ odd operations and $p=217976794617$ halvings.
These are the [counts at ordinary period $355504839929$](../../ConjectureLab/CollatzHeightPeriods.lean).
Write $n=q/2$, $g=n/2$ and
$$
  2^{e_i}X_{i+1}=3X_i+1,\qquad s(h)=\#\{i\bmod q:e_i\ne e_{i+h}\}.
$$
Assume $s(n)=6$. Cut immediately after the six mismatches and label
the blocks $x_1,x_2,x_3,y_1,y_2,y_3$ by their starting inputs, with
$x_i<y_i$ and the unique reversal from pair 3 to pair 1. By the
[reversing-block theorem](reversing-block.md) only the blocks
starting at $x_1,x_2$ can contain an input at most $2^{1000000}$.

**Theorem.** If $s(g)\le4\,000\,000$, all inputs at most
$2^{1000000}$ lie in the block starting at $x_1$. That block has
length less than $0.3339n$. In particular, even one such input in
the second block forces both shifts of order four to have more
than four million mismatches.

The point of the quarter-turn is that some of the extra divisions
before the small inputs must recur a quarter of a lap later. The
projected prefixes used for this recurrence are disjoint from the
original ones even modulo the half-turn.

## 1. Two lower bounds on the excess

Write $\alpha=\log_2 3=1+\beta$ and $\gamma=1-\beta$. We use
$0.5849<\beta<0.585$ and $0<p-q\alpha<1$. Call an input small
if it is at most $2^{1000000}$. In each block containing a small
input let $k_i$ be the last small offset, numbering from zero,
and put $w_i=(\beta k_i-1000002)/n$. In a block with no small
input put $w_i=0$. Write $W=w_1+w_2$.

The prefix in block $i$ consists of the $k_i$ steps preceding its
last small input, starting at offset zero. Omit the prefix if
there is no such input. For a position $j$ let
$m_j=\min_{0\le l<4}e_{j+lg}$. Put
$$
    n\Omega=\sum_{j\text{ in the prefixes}} (m_j-1).
$$
By the [one-fifth arc proof, §1 and (1)](half-arc-fifth.md),
the prefixes with their last small inputs are contained in a
single arc of fewer than $q/5$ positions. In the two-block case
this uses the specific arc starting at $x_1$. Thus projection
modulo $g$ is injective there. In particular, modulo $n$, their
translates by $g$ are disjoint from the originals.

We claim
$$
                  W>0.0837,\qquad \Omega>0.0837 .             \tag{1}
$$
Let $D_0$ count the nonconstant columns of four exponents at
one residue modulo $g$. At most three columns have an unequal
opposite pair. Each nonconstant column has at least two changes,
and at least four if its opposite pairs agree. Hence
$D_0\le s(g)/4+3/2$. For $0\le t\le T_0=1000000-71$ let
$K_t=\#\{j:X_j\le H2^t\}$. Then
$$
     K_t\le n\Omega/\beta+(1+t/\beta)(D_0+2).                 \tag{2}
$$
Indeed, within each prefix including its final input cut just
after the steps belonging to nonconstant columns. This gives
at most $D_0+2$ pieces in total. In each piece with any input
counted by $K_t$ let $j$ be the last such offset in that piece.
The preceding $j$ exponents are column minima. The starting
input is at least $H$, so the sum of the excesses over one
in those $j$ steps is at least $\beta j-t$. At most $j+1$
inputs are counted. Summation proves (2).

Use [the integration argument, §3](half-linked-density.md) with
$d_0=2121888820$, $N=10^{10}$,
$$
 \eta=\frac1{215(693/1000)}<0.00672,\qquad
 C_0=\frac{27773}{43000}-\eta<0.6392.
$$
Inserting (2) into (5) there, the coefficient of $D_0+2$ is
the same $A<7.34$ as in (6) there. There are no extra inputs
per column. Alternatively, use the constant upper bound
$K_t\le K_{T_0}$ throughout. These two applications give
$$
 \begin{aligned}
 C_0 n\Omega/\beta &>3d_0-\eta N-1-7.34(D_0+2),\\
 C_0 K_{T_0}&>3d_0-\eta N-1 .
 \end{aligned}
$$
Since $D_0+2<1000004$ and
$nW\ge\beta(K_{T_0}-2)-2000004$, these imply (1). For example,
$$
 \begin{aligned}
 0.6392(0.0837)n
  &<0.5849(3d_0-0.00672N-1-7.34\cdot1000004),\\
 0.6392(0.0837n+2000006)&<0.5849(3d_0-0.00672N-1).
 \end{aligned}
$$

## 2. Moving the excess to a different block

Use the notation of [the total jump theorem, §§1–2](half-total-jump.md).
Thus $na,nb,nc$ are the three lengths with $a+b+c=1$ and
$nA,nB,nD$ are the smaller sums of exponents, where
$A=a+E_1$, $B=b+E_2$, $D=c+E_3$. Put
$$
 \begin{gathered}
 L(X)=\log_2(X)/n,\quad (l,u,v)=(L(x_1),L(x_2),L(x_3)),\\
 Y_i=L(y_i),\quad h_i=(y_i-x_i)/2^{nA_i},\quad
 (A_1,A_2,A_3)=(A,B,D),\quad Z_i=L(h_i).
 \end{gathered}
$$
The half-laps from $x_1,x_2,x_3$ have exponent sums $p/2$ minus
$nd,nm,ne$, respectively. Write
$$
  M=\beta+(p-q\alpha)/(2n)-E_1-E_2-E_3,\qquad
  \lambda=\min(m,e),\qquad T=\beta-W-\Omega<0.4176 .
$$
The total jump theorem gives $0.31<M$ and $d,m,e\le M$.
We have $A_i+Z_i\le Y_i$ and the three $Y_i$ differ from
$l+d,u+m,v+e$, respectively, by less than $1/(2n)$.

In any block with small inputs the excess on the prefix alone
is at least $nL(x_i)+nw_i+2$, by the log change from $x_i$.
Every step of the translated prefixes contributes at least
$m_j-1$ to the excess on its opposite pair of blocks, even
if it lands at a terminal. Indeed $nE_i$ is the sum of the
smaller excesses at corresponding positions, since only the
terminals can differ. By the disjointness in §1,
$$
       M+\sum_{i:\,\text{small input in block }i}L(x_i)<T,
       \qquad a_i+w_i\le d_i
                       \quad\text{in each such block},       \tag{3}
$$
with $(a_i)=(a,b,c)$ and $(d_i)=(d,m,e)$.
If only block 1 contains small inputs, (3) gives
$a\le M-W<0.3339$, as claimed.

Suppose block 2 contains a small input. We show that **both**
translated prefixes, whenever present, lie in blocks 2 and 3
in the projection modulo $n$. With both blocks occupied the
original arc starts at $x_1$ and ends before offset $0.4n$,
so its translate lies between offsets $0.5n$ and $0.9n$.
In particular the translate starts after block 1.
When only block 2 is occupied, we first know $b\le M-W<0.3339$.
Its translate therefore misses block 2, so $E_1+E_3\ge\Omega$.
On the path $x_2\to x_3\to y_1$ this implies
$$
 a+E_1\le Y_1\le\beta(1-a)-W-E_3,\qquad \alpha a\le T .
$$
Also $c\le\beta b-W+\lambda$ by the first transition, whose
exponent sum divided by $n$ is $B+(e-m)_+$. Consequently
$$
      1\le T/\alpha+(1+\alpha)(T-W).
$$
If $W\ge0.12$, then $T<0.3813$ and this fails. Thus
$k_2/n<0.206$ and $a\le T/\alpha<0.2635$.
The translated prefix starts at $a+1/2$ in units of $n$
and ends before $1$, so is entirely in block 3.


The transition from $x_2$ gives
$v\le\beta b-w_2-(e-m)_+-1/n$, with a further subtraction
for any translated excess in block 2. Including the translated
excess in block 3 and then following the path to $y_1$ gives
$$
 \begin{aligned}
 &c+Z_3\le\beta b-w_2-\Omega+\lambda,\qquad
        Y_1\le\beta(1-a)-w_2-\Omega,\\
 &Z_1\le T-\alpha a,\qquad Z_2\le m-b-w_2,\qquad
   l\le\beta(1-a)-w_2-\Omega-d,\qquad
       w_i>-0.00002 .
 \end{aligned}                                                 \tag{4}
$$
For the bound on $l$ retain $1/n$ of slack in the upper bound
for $Y_1$, using the total log correction $<1/n$ on the path.
For $Z_1$ use $E_1\ge w_1$.

It follows that
$$
 \begin{aligned}
 a&\le T/\alpha<0.2635,\quad b\le T-w_2<0.4177,\qquad
 c>0.3188,\\
 b&\ge (1-a+w_2+\Omega-\lambda)/\alpha>0.25,\qquad
 \lambda\ge c-\beta b+w_2+\Omega>0.15 .
 \end{aligned}                                                 \tag{5}
$$

## 3. A comparison using the reversal

Write $p_+=(d-m)_+$, $j_+=(m-e)_+$, $Q=d+e$. Use the ratios
$$
 R_1=\frac{3^{na}h_1}{2^{n(B+p_+)}h_2},\quad
 R_2=\frac{3^{nb}h_2}{2^{n(D+j_+)}h_3},\quad
 R_3=\frac{3^{nc}h_3}{2^{nQ}x_1}.
$$
By the affine identities in [the total jump proof, §2](half-total-jump.md),
$|1-R_2|, |1-R_3|<2^{2-n\lambda}$. These two ratios are distinct.

* If only block 2 has small inputs, then $b<0.3339$ and
  $c>0.4026$. Equality would require $3^{n(c-b)}$ to divide
  $x_1 h_2$. But $3\nmid x_1$ and
  $\nu_3(h_2)=\nu_3(2^{n|d-m|}-1)<30$ by the first affine identity
  and lifting the exponent, since $na>30$ and $d\ne m$.
* With both blocks occupied, $m-d\le\beta a-w_1$ by the path
  $x_1\to x_2$. Thus $d\ge b+W-\beta a$ and
  $d-v\ge\gamma b+W+w_2-\beta a>0.03$. If $m>e$ then
  $R_2>1>R_3$. Otherwise $j_+=0$ and $Q-D\ge d-v-1/n>0$,
  so the two terms of $R_3/R_2$ after clearing powers of 2
  and 3 have different parities.

Write $\lesssim$ for an inequality with $10^{-7}$ allowed on
the right. The comparisons themselves cost at most $10/n$ each.
The numerator and denominator of $R_3/R_2$ after clearing powers
of 2 and 3 differ by a nonzero integer. Relative to either term
the difference has magnitude below $2^{6-n\lambda}$. Use the
term without a remaining power of 2, to obtain
$$
 \lambda\lesssim\max\big(\alpha(b-c)_++l+Z_2,\quad
                          \alpha(c-b)_++2Z_3\big).              \tag{6}
$$

When only block 2 has small inputs, $c>b$, $w_2=W$, and (4)
gives
$$
 l+Z_2-\lambda\le
             -\gamma(1-a)+T+\beta b-3W-2\Omega< -0.10 .
$$
If both have small inputs, $l+M<T$ by (3). For $c\ge b$ this gives
$$
       l+Z_2-\lambda\le T-1+a+\beta b-2w_2-\Omega<-0.15 .
$$
For $c<b$ it gives instead
$$
 \alpha(b-c)+l+Z_2-\lambda
   \le 2\beta b-(1+\alpha)c+T-2w_2-\Omega< -0.001 .
$$
The last upper bound uses
$1.17(0.4177)-2.5849(0.3188)+0.4176+0.00004-0.0837<-0.001$.

Thus (6) requires its second entry. For $c\ge b$ this is impossible
since
$$
       \alpha(c-b)+2Z_3-\lambda
       \le-\gamma(1-a)-2w_2-2\Omega+\lambda<-0.05 .
$$
We are left with both blocks occupied and
$$
            c<b,\qquad b>0.368,\qquad
             \lambda\gtrsim 2(c-\beta b+w_2+\Omega).          \tag{7}
$$

## 4. Comparing the first two blocks

We have $b-a>0.1$ and $d\ge b+W-\beta a>0.29$. As in
[the total jump proof, (6)](half-total-jump.md), the small
3-adic valuations of $h_1,h_3$ rule out $R_2=R_1$. Hence
$$
 \min(d,\lambda)\lesssim\max(H_+,H_-),\qquad
 H_+=\alpha(b-a)+2Z_2,\qquad H_-=Z_1+Z_3 .
$$
The two entries are each too small for either possible minimum.
In detail, (3)–(5) give
$$
 \begin{aligned}
 H_+-d&\le T-a-\gamma b-W-w_2
                < T-1+\alpha b-W-w_2<-0.003,\\
 H_--d&\le T-1+\alpha b-W-\Omega<-0.08,\\
 H_--\lambda&\le T-1-\beta a+\alpha b-w_2-\Omega<-0.09 .
 \end{aligned}
$$
For the first line use $m-d\le\beta a-w_1$ and $a>1-2b$.
For the second use $Z_1\le d-a-w_1$, from the prefix bound
on $E_1$. For the third use (4) and $a>1-2b>0.1646$.
Finally, by (7),
$$
 \begin{aligned}
 H_+-\lambda
 &\lesssim 2T-2-2\Omega+\gamma a+(1+3\beta)b-4w_2<-0.06 .
 \end{aligned}
$$
This proves the theorem.

## Scope

The estimate is conditional on six half-turn mismatches. It leaves
open the case with all small inputs in the first block.
It uses the [one-fifth arc](half-arc-fifth.md), the
[total jump bound](half-total-jump.md) and the
[reciprocal estimate for projected prefixes](half-linked-density.md).
This research argument awaits independent review.

# Separating a half-lap imbalance from a starting height

Assume the setting and notation of
[the three-sixteenths bound](half-reversal-3-16.md).
A positive integer Collatz cycle at or above $2^{71}$ has
$q=137528045312$ odd steps and $p=217976794617$ halvings.
The exponent word has exactly six mismatches with its translate by
$n=q/2$. The jump at the unique reversing pair has size $nQ$.

**Proposition.** If $Q\le0.4$, then
$$
                           j>v+0.0001 .
$$
Here $nj$ is the jump on leaving pair 2, $v=(\log_2 x_3)/n$,
and $x_3$ is the smaller start of pair 3. In particular the
correction $I_0$ used in the three-sixteenths proof is positive
throughout this range.

The proof uses a positive quotient and two successive congruences.
In the range under consideration $I_0$ could initially have either
sign. We bound its absolute value and prove positivity for a
different sum before using its divisibility.

## 1. Estimates for the full range

We recall the notation. The three pairs have lengths $na,nb,nc$
and smaller exponent sums $nA,nB,nD$ in that order. The reversing
transition is $3\to1$. The starts, in cycle order, are
$x_1,x_2,x_3,y_1,y_2,y_3$ with $x_i<y_i$. The half-laps from the
$x_i$ have exponent sums $p/2$ minus $nd,nm,ne$, respectively.
Put
$$
 \begin{gathered}
   L(X)=\log_2(X)/n,\qquad
   \alpha=1+\beta=\log_2 3,\qquad 0.5849<\beta<0.585,\\
   (A_1,A_2,A_3)=(A,B,D)=(a+E_1,b+E_2,c+E_3),\qquad
     h_i=(y_i-x_i)/2^{nA_i},\quad Z_i=L(h_i),\\
   l=L(x_1),\quad u=L(x_2),\quad v=L(x_3),\quad
   h=l-E_1,\quad y=Z_2,\quad V=Z_1+v,\quad \delta=0.4178-b,\\
   r=m-d,\quad j=m-e,\quad s=e-d,\quad Q=d+e,\quad
          k=\max(d,m-B),\quad s_0=e-k .
 \end{gathered}
$$
By the [three-sixteenths bound](half-reversal-3-16.md),
$0.375<Q\le0.4$. Use the notation $\epsilon=0.4-Q$.
The signs $\lesssim,\gtrsim$ allow an additive $10^{-7}$
on the appropriate side, using the original errors before rounding.
As in the preceding proofs, the small constants arise from errors
bounded by fixed multiples of $1/n$, with less than $2000/n$
needed per linear comparison.

By [(1)–(2) and (7) of the length bounds](half-reversal-lengths.md),
$$
 \begin{aligned}
 &a+c=0.5822+\delta,\qquad a<c<b,\quad 0<\delta<0.047,\quad
                  a<0.2607-0.05\delta,\quad c>0.3215+1.05\delta,\\
 &u+y+E_1+E_3<\delta,\quad
 m+u+E_1+E_3<0.5014,\quad m>0.5014-\delta+y,\quad
 v<0.160813-0.585\delta,\\
 &|m+v-\alpha b-y|<4/n,\quad |Z_1-u-m+\alpha a|<4/n,\quad
              |h-u-r+\beta a|<1/n,\quad |B+y-u-m|<3/n,\\
 &r>0.4,\qquad e>j,\qquad j\le V+3/n,\qquad s_0\le V,\\
 &2a+Q+k-d+(e-h)_+\gtrsim
           0.8427+4.1698\delta-2u-y-E_1+E_3 .
 \end{aligned}                                                     \tag{1}
$$
We will also use
$$
            |2m-\beta-b+u-y+E_1+E_3|<4/n .                      \tag{2}
$$
This follows by combining $B=b+E_2$ with
$m+\sum E_i=\beta+(p-q\alpha)/(2n)$.

We have $h<e$. Otherwise the last inequality of (1) gives
$2a\gtrsim0.8427-Q+2.1698\delta$, since
$k-d\le(y-u)_++3/n$. Thus
$Q+\beta a\gtrsim Q+0.5849(0.8427-Q)/2>0.51$,
contrary to $Q+\beta a\le u+m+1/n$.
Now (1) gives $(2+\beta)a\gtrsim1.3441-2Q+2.1698\delta$,
as in §4 of the length bounds. In particular
$$
 \begin{aligned}
   a&>0.2104+0.7736\epsilon+0.839\delta,\\
   V&<0.3288-1.914\delta,\qquad
   V<0.662213-0.585\delta-1.5849a+4/n .
 \end{aligned}                                                     \tag{3}
$$
If $k=m-B$, then $Q\le V+2k\lesssim V+2\delta<0.333$.
Thus $k=d$, $s_0=s$. Set
$$
  t=B-r,\quad \theta=m+d-B,\quad
  P_2=D-s,\quad P'=D+B-m-e=P_2-\theta .
$$
Both $t$ and $\theta$ are positive, since
$$
 \begin{gathered}
  d>0.0231+0.957\delta,\quad e<0.3644-0.957\delta,\quad
  j>0.137-0.043\delta>0.1349,\\
   |t-u-d+y|<3/n,\qquad |\theta-d+u-y|<3/n .
 \end{gathered}                                                     \tag{4}
$$
Use $2d=Q-s$, $2e=Q+s$ and $s\le V$.
Also $P_2>0$ by $D>u+V+0.015$ in
[the reduction](half-reversal-reduction.md).

## 2. A positive quotient

Whenever $s\ge j$, let
$$
 \begin{gathered}
 D_1=2^{nt}h_2-x_2,\qquad C_1=D_1 h_2,\qquad
 C_2=2^{n\theta}x_2^2,\\
 T=\frac{h_1x_3+3^{n(b-a)}h_2x_2}{2^{nj}},\qquad
 T_0=\frac{h_1x_3-T}{2^{ns}},\\
 S=C_1 T-2^{n(s-j)}(C_1+C_2)T_0 .
 \end{gathered}
$$
These are integers. By (3) of
[the positive divisibility argument](half-reversal-361.md),
$S$ is positive and
$$
  L(S)\le B_N+55/n,\qquad
          B_N=Q+2u+y-\alpha a+\max(E_3,v-j) .                  \tag{5}
$$
Indeed $\theta>0$ and $d+y>u$, so we may divide that identity
by $2^{nj}$ and apply the size estimates there with
$F_*=u+d+y$, $Z_1=u+m-\alpha a+O(4/n)$.
We have
$$
      S+x_2h_2 T_0
         =h_2(x_2T_0+D_1T)-2^{n(s-j)}(C_1+C_2)T_0 .
$$
By §5 of [the one-sixth proof](half-reversal-jump.md),
$x_2T_0+D_1T$ is divisible by $2^{n\min(j,s,P_2)}$.
Consequently
$$
       \min(P_2,j,s-j)\lesssim\max(B_N,B_T),\qquad
                     B_T=u+y+V-s .                            \tag{6}
$$

## 3. Consequences of $j\le v+0.0001$

Suppose $j\le v+0.0001$. Then
$e>0.340487-0.415\delta+y$ by (1), so
$s-j=2e-Q-j>0.108$ and $B_T<0.049$.
Also $B_N<0.099$. To check the latter bound, use (3) and
$v-j<0.023813-0.542\delta$ from (4). When $E_3$ realizes
the maximum, use $2u+y+E_3\le2\delta$ instead.
Since $P_2-B_T=D-u-y-V>0.04$ by (1), (3),
we must have $P_2\lesssim B_N$.

Put
$$
                 w=Q-j,\quad P=D-w,\quad
      b_*=\alpha(b-c)=\alpha a-\alpha(1-2b) .
$$
Here $P=P_2+r-Q>0$. If $v-j\le E_3$, then
$P_2\lesssim B_N$ gives $2e\gtrsim1-b+\beta a-2u-y$.
Using $2e\le Q+V$ gives
$$
           (1+2\beta)a\lesssim0.480013+0.415\delta,\qquad
                          a<0.2213+0.192\delta .               \tag{7}
$$
If $v-j>E_3$ then
$$
                3e\gtrsim D+\alpha a+m-v-2u-y .                \tag{8}
$$
Use $3e\le1.5(Q+V)$ and (1) to obtain
$$
   (2.5\alpha-1)a\lesssim
       0.6705325-1.5\epsilon+0.5375\delta,\qquad
              a<0.2264-0.506\epsilon+0.182\delta .             \tag{9}
$$
For the second bound use $2.5\alpha-1>2.96225$.
In either case $a<0.2264+0.192\delta$ and
$$
 \begin{aligned}
  c-e&\gtrsim0.0510935-0.20755a+1.2925\delta
                                      >0.004+1.25\delta,\\
  P'&\ge c-e+u-y-3/n>0.004,\qquad
           w-j=Q-2j>0.05 .
 \end{aligned}                                                     \tag{10}
$$
Here use $2e\le0.4+V$ and (3).

## 4. An integer of either sign

Use the following notation from the preceding proof.
$$
 \begin{gathered}
  G=v+Z_3,\qquad z=v+e-c,\qquad |Z_3+E_3-z|<3/n,\\
  I=3^{n(b-c)}x_1 h_2-2^{nP}h_3^2,\qquad
                         I_0=2^{nw-1}I-h_3x_3,\\
  U=2^{nA}x_2h_1-D_1x_1,\quad
  \mathcal L=2^{n(A-P)}3^{n(b-c)}x_2h_1h_2-D_1h_3^2 .
 \end{gathered}
$$
The proof of (6)–(7) in [the length bounds](half-reversal-lengths.md)
gave $P<A$ when $k=d$, and
$$
 \begin{aligned}
  2^{nP}\mathcal L&=3^{n(b-c)}h_2 U+D_1 I>0,\\
  L(\mathcal L)&\le \chi-P+15/n,\qquad
                      \chi=u+d+y+E_1+b_* .
 \end{aligned}                                                     \tag{11}
$$
This uses $h<e$. We have
$$
             j-\chi=m-Q-u-y-E_1-b_*
               \gtrsim0.3619+1.1698\delta-\alpha a>0.003        \tag{12}
$$
by (1), (7), (9).

The exact ratio in §2 of
[the three-sixteenths proof](half-reversal-3-16.md) gives
$$
        |L(I)-G+w|<2/n,\qquad
       |I_0|\le 2^{n\max(z,G-j)+44}.
$$
Indeed $2^{nw}I/(h_3x_3)$ differs from $2$ by at most
$2^{3-nj}+(2q/3)2^{-n(v-E_3)}$, independently of its sign
relative to $2$.
The cancellation in §4 of that proof is algebraic, so the integer
$$
 \begin{aligned}
 J&=2^{nP}\mathcal L+x_2(I+I_0)\\
  &=(2^{nw-1}+2^{nQ})x_2 I
                -2^{nj}x_2 h_3x_3-2^{n(P+t)}h_2h_3^2
 \end{aligned}                                                     \tag{13}
$$
still satisfies the two displayed formulas.
Now $P+t=j+P'$ and $P'>0.004$. By (10), the middle term in the
second line has strictly smallest valuation at 2, since all
$x_i,h_i$ are odd. Thus $J_1=2^{-nj}J$ is an odd integer.
By the first line of (13) or by the original sum
$3^{n(b-c)}h_2 U+2^{nt}h_2 I+x_2 I_0$,
$$
            L(|J_1|)\lesssim\max(\chi-j,\ u+z-j,\ u+G-2j).
                                                                  \tag{14}
$$
The original sum gives the stated bound directly since
$L(I)\le b_*+l+y-e+5/n$ and $l=E_1+h< E_1+e$.

If $v-j\le E_3$, the last two entries of (14) are at most
$u+E_3+e-c+3/n< -0.004$ by (10), and the first is negative by
(12). This is impossible. Hence $v-j>E_3$, so (8)–(9) apply.
Combining (3) and (9) gives
$$
    1.2796\epsilon+0.657\delta<0.016,\qquad
       Q>0.387,\quad \delta<0.025,\quad d>0.029+0.957\delta .    \tag{15}
$$
For the last inequality use $2d\ge Q-V$.
In (14) the third entry now bounds the maximum up to $3/n$,
since the first entry is below $-0.003$ and $J_1$ is nonzero.
As $2j-w=3j-Q>0.004$
by (4), the integer
$$
                  Z=J_1+x_2 I
$$
is positive and $L(Z)\le u+G-w+100/n$.
More explicitly, the three bounds in (14) have errors below
$60/n$. The second entry is at most the third plus $3/n$ and
the first is below $-0.003$. Thus $|J_1|<x_2I/2$.

## 5. Two successive congruences

Put
$$
           \xi=w-j,\qquad \Lambda=\min(\xi,P,A+t-j) .
$$
We have $0<\xi<j$ by (4), (10). From (13),
$$
 Z=(2^{n\xi-1}+2^{nw})x_2 I+x_2(I-h_3x_3)-2^{nP'}h_2h_3^2 .
$$
Since $I-h_3x_3$ is divisible by $2^{n\min(A,Q,j,P)}$,
$$
 \begin{aligned}
    Z&\equiv0\pmod{2^{n\min(\Lambda,P')-1}},\\
   D_1Z&\equiv 2^{nP'}h_2\mathcal L \pmod{2^{n\Lambda-1}} .
 \end{aligned}                                                     \tag{16}
$$
In the second congruence the terms with $h_3^2$ agree and
$P'+A-P=A+t-j$.

Use $D_1=2^{nt}h_2-x_2$ once and then twice. For $i=1,2$
the positive integers
$$
     Z_i^*=x_2^i Z+
              2^{nP'} h_2\mathcal L
               \sum_{\ell=0}^{i-1}x_2^{i-1-\ell}(2^{nt}h_2)^\ell
$$
are congruent to $(2^{nt}h_2)^i Z$ modulo $2^{n\Lambda-1}$.
By (16), (11) and $|t+y-u-d|<3/n$, we obtain
$$
   \min(\Lambda,P'+it)\lesssim\max(\iota_i,H_i),\qquad i=1,2,
                                                                  \tag{17}
$$
where
$$
 \iota_i=(i+1)u+G-w,\qquad
 H_i=P'+y+\chi-P+(i-1)(u+d) .
$$
We will exclude these alternatives with linear estimates.
The use of both values of $i$ permits a short final case split.

## 6. The linear comparisons

We give details of the estimates for (17).
For repeated use, (8) and (2) imply
$$
                   3e\gtrsim\alpha(1-b)+\beta a-3u-y-E_1 .
                                                                  \tag{18}
$$
Also $G-w=2v+m-D-Q+O(3/n)$ and
$H_2=\chi+2(u+d)-j+O(3/n)$.
In the comparisons below $u+y+E_1+E_3<\delta$.
All bounds concern normalized logarithms.

### 6.1. The term $\iota_i$

First,
$$
 \begin{aligned}
 \xi-\iota_2
   &\gtrsim 2Q+2e+D-3m-3u-2v,\\
 P-\iota_2
   &\gtrsim 2D-2v-e-3u,\\
 A+t-j-\iota_2
   &\gtrsim 1-b+2Q-2\alpha b-2u-3y,\\
 P'+2t-\iota_2
   &\gtrsim 2D-2v-m+3d-3y .
 \end{aligned}                                                     \tag{19}
$$
These four lower bounds are positive with room to spare.

* For the first use (18), $m+u\le0.5014-E_1-E_3$ and
  $Q>0.387$. This gives a lower bound
  $0.1454-0.6101a+1.226\delta>0.007$ by (9).
* For the second use $2e\le0.4+V$. It gives
  $0.31166-1.20755a+0.4625\delta>0.037$ by (9).
* The third exceeds $0.031$ by $Q>0.387$ and $b=0.4178-\delta$.
* For the fourth use $2d\ge Q-V$ to get
  $-0.07145+0.37735a+1.0475\delta>0.007$.

Thus $\Lambda$ exceeds both $\iota_i$ and $P'+2t$ exceeds
$\iota_2$, all by more than $0.006$.

### 6.2. The term $H_i$

The corresponding four estimates are
$$
 \begin{aligned}
 \xi-H_2
   &\gtrsim 4e-2Q-m-3u-y-E_1-b_*,\\
 P-H_2
   &\gtrsim 2\alpha(1-b)-(1+\alpha)a+e-4Q-4u-2E_1,\\
 A+t-j-H_2
   &\gtrsim \alpha(1-2b)-\beta a-2u-2d-2y,\\
 P'+2t-H_2
   &\gtrsim P-b_*-4y-E_1 .
 \end{aligned}                                                     \tag{20}
$$
Use (2) in the second line. In the first three lines use (18)
with $d=Q-e$. In the fourth use $P=D+m-e-Q$ and $2e\le Q+V$.
We spell out the resulting margins.
$$
 \begin{aligned}
 \xi-H_2&\gtrsim 0.18936-0.80514a+2\epsilon-0.717\delta+3y\\
         &>0.007+2\epsilon-0.865\delta+3y,\\
 P-H_2&\gtrsim0.55296-2.3901a+4\epsilon-1.303\delta+4y\\
          &>0.011+4\epsilon-1.738\delta+4y,\\
 A+t-j-H_2&\gtrsim0.07563-0.1951a+0.226\delta>0.031,\\
 P'+2t-H_2&\gtrsim0.41299-1.7925a+0.4623\delta>0.007 .
 \end{aligned}                                                     \tag{21}
$$
For the first estimate use $m+u\le0.5014-E_1-E_3$.
The first two lines of (20) then have respective costs at most
$6\delta-3y$ and $5\delta-4y$ from $u,y,E_1$ after using (18).
In the last line use $m>0.5014-\delta+y$. All final inequalities
in (21) use (9).

Since $H_1=H_2-u-d$ and $d>0.029+0.957\delta$, (15), (21)
give $\Lambda>H_1+0.01$. Also $P'+t-H_1$ differs from
$P'+2t-H_2+y$ by less than $3/n$. In (17) with $i=1$,
the only possibility left is $P'+t\lesssim\iota_1$.
But
$$
 \begin{aligned}
 P'+t-\iota_1
    &\gtrsim2D-2v-m+2d-2y\\
    &\gtrsim0.07916-0.4151a+3.755\delta-2y-\epsilon .
 \end{aligned}
$$
Here use $2d\ge Q-V$. Substituting (9) now gives
$$
                 \delta<0.0041+0.216\epsilon+0.545y .
$$
With this bound both of the first two margins in (21) exceed
$0.003$. Hence $\min(\Lambda,P'+2t)>\max(\iota_2,H_2)+0.002$
by (19) and (21), contradicting (17) with $i=2$.
This proves the proposition.

## Scope

This argument treats the range in which the sign of the correction
$I_0$ might otherwise be unclear. It uses no upper bound on the
other two jumps. The research manuscript awaits independent review.

# The reversing jump exceeds one fifth of the odd period

Suppose that a positive integer Collatz cycle at or above $2^{71}$
has $q=137528045312$ odd operations and $p=217976794617$ halvings.
These are the [counts at ordinary period $355504839929$](../../ConjectureLab/CollatzHeightPeriods.lean).
Set $n=q/2$ and use the odd inputs $X_i$ with
$2^{e_i}X_{i+1}=3X_i+1$, cyclically modulo $q$.
Suppose exactly six indices satisfy $e_i\ne e_{i+n}$.

**Theorem.** There is a unique opposite pair of mismatches at which
the order of the two inputs reverses. At this pair
$$
                       |e_i-e_{i+n}|>\frac{q}{5}.
$$

The uniqueness is from [the six-mismatch argument](half-six.md).
The [one-fifth jump theorem](half-over-fifth.md) concerns the maximum
over all three pairs. Here the bound holds at a specified pair, even
when the other two jumps are unrestricted.

We first bound a ratio using the separation in
[the preceding proof](half-reversal-small-j.md).
Two independent congruences leave one exponent difference in a
short interval. A finite geometric sum then raises the power of 2
in a third congruence without making the positive integer on the
left as large as that power.

## 1. Notation and input bounds

Cut the word after the mismatches and number the pairs so that only
$3\to1$ reverses the order. Use the notation of
[the separation proof, §§1–2](half-reversal-small-j.md).
In cycle order the starts are $x_1,x_2,x_3,y_1,y_2,y_3$ with
$x_i<y_i$. The lengths are $na,nb,nc$ in each half, and $nA,nB,nD$
are the three smaller exponent sums. The exponent sums on half-laps
from $x_1,x_2,x_3$ are $p/2$ minus $nd,nm,ne$ respectively.
Write
$$
 \begin{gathered}
   L(X)=\log_2(X)/n,\qquad \alpha=1+\beta=\log_2 3,\qquad
                    0.5849<\beta<0.585,\\
   (A_1,A_2,A_3)=(A,B,D)=(a+E_1,b+E_2,c+E_3),\qquad
     h_i=(y_i-x_i)/2^{nA_i},\qquad Z_i=L(h_i),\\
   u=L(x_2),\qquad v=L(x_3),\qquad y=Z_2,\qquad
        V=Z_1+v,\qquad\delta=0.4178-b,\\
   r=m-d,\qquad j=m-e,\qquad s=e-d,\qquad Q=d+e,\\
   t=B-r,\qquad \theta=m+d-B,\qquad P_2=D-s .
 \end{gathered}
$$

Assume for contradiction that the reversing jump $nQ$ is at most
$q/5$. By [the three-sixteenths bound](half-reversal-3-16.md)
and [the separation proof](half-reversal-small-j.md) we have
$$
                         0.375<Q\le0.4,\qquad j>v+0.0001 .
$$
We list the estimates from (1)–(4) of the latter proof that we use.
$$
 \begin{aligned}
 &a+c=0.5822+\delta,\qquad 0<\delta<0.047,\quad a<c<b,\\
 &0.2104+0.839\delta<a<0.2607-0.05\delta,\qquad
                                    c>0.3215+1.05\delta,\\
 &u+y+E_1+E_3<\delta,\qquad
      m+u+E_1+E_3<0.5014,\qquad m>0.5014-\delta+y,\\
 &v<0.160813-0.585\delta,\quad
   |m+v-\alpha b-y|<4/n,\quad
   |m-v-\beta(1-b)+u+E_1+E_3|<8/n,\\
 &r>0.4,\quad d\in(0.0231,0.1014),\quad e>j>0.1349,\quad
           |t-u-d+y|<3/n,\qquad |\theta-d+u-y|<3/n,\\
 &s+j=r,\quad j\le V+3/n,\quad s\le V,\quad
                 |V-u-m-v+\alpha a|<4/n,\\
 &V<\min(0.3288-1.914\delta,\ 0.662213-0.585\delta-1.5849a+4/n).
 \end{aligned}                                                    \tag{1}
$$
In particular $t,\theta,P_2$ are positive. The bound on $m-v$
combines (1) and (2) of the separation proof.
The symbols $\lesssim$ and $\gtrsim$ allow $10^{-7}$ in the
appropriate direction. The linear comparisons below use the original
errors before rounding, with less than $2000/n$ per comparison.

## 2. A lower bound on $e$

Define
$$
 w=Q-j=2e-r,\qquad P=D-w=P_2+r-Q>0,\qquad
 G=v+Z_3,\qquad z=v+e-c .
$$
Then $|Z_3+E_3-z|<3/n$ and $w>0$. We use the estimate
$$
              \min(w,A,Q,j,P)\lesssim\max(G-w,z) .             \tag{2}
$$
For clarity, the derivation in
[the three-sixteenths proof, §2](half-reversal-3-16.md)
uses $j>v+0.004$ there. Here $j>v+0.0001$ suffices. Indeed
$$
 I=3^{n(b-c)}x_1h_2-2^{nP}h_3^2,\qquad I_0=2^{nw-1}I-h_3x_3
$$
are positive integers. In the formula
$$
      \frac{2^{nw}I}{h_3x_3}
              =\frac{1-2^{-nj}}{1-y_1/(2^{nQ}x_1)}+K,\qquad
                  K=\frac{2^{nD}y_1}{3^{nc}x_3},
$$
the fraction differs from $1$ by at most $2^{3-nj}$,
whereas $1/(3x_3)\le K-1\le(2q/3)2^{-n(v-E_3)}$.
Thus $I_0>0$, $L(I_0)\le z+43/n$ and $L(I)\le G-w+2/n$.
The congruence $I\equiv h_3x_3\bmod 2^{n\min(A,Q,j,P)}$
in that proof gives (2) by estimating $I+I_0$.

Suppose $w<v-E_3$. The right side of (2) is at most $G-w+3/n$,
and $A,Q,j>w$. If $P$ realizes the minimum then $D\lesssim G$,
so $e\gtrsim2D-2v>0.321$. But $w=Q+e-m<v$ gives
$e<m+v-Q<0.288$. If $w$ realizes it then $2w\lesssim G$,
so $e+c\lesssim2(m+v)-2Q<0.575$. Yet $e=Q-d>0.2736$ and
$c>0.3215$. This proves $w\ge v-E_3$.

Now the right side of (2) is at most $z+3/n$.
The entries $w,A,Q$ are all larger, since
$$
   w-z=Q+c-m-v>0.034,\quad A-z\ge1-b-v-e>0.056,\quad
                                      Q-z=d+c-v>0.18 .
$$
If $j\lesssim z$ then $e>c$ by the separation of $j$ and $v$.
In that case
$$
          P-z=2(c-e)+m-Q-v+E_3
                \lesssim\beta(1-b)-Q< -0.006 .
$$
In either case $P\lesssim z$, which gives
$$
     2e\gtrsim2c+m-Q-v+E_3,\qquad
     s=2e-Q>0.1835 .                                           \tag{3}
$$
For the last inequality use (1), with $Q\le0.4$.

## 3. Ordering $s$ and $j$

Consider the positive integers
$$
 D_1=2^{nt}h_2-x_2,\qquad
 T=\frac{h_1x_3+3^{n(b-a)}h_2x_2}{2^{nj}},\qquad
 T_0=\frac{h_1x_3-T}{2^{ns}} .
$$
As in [(4) of the length proof](half-reversal-lengths.md),
$$
 \begin{aligned}
    &L(T)\le V-j+2/n,\qquad L(T_0)\le V-s,\\
    &\min(t,j,s,P_2)\le V-\min(j,s)+2/n .                      \tag{4}
 \end{aligned}
$$
The last line follows from the divisibility of $T-T_0$.
If $s\ge j$, then $T>T_0$ since $2^{nj}T/(h_1x_3)>1.99$.
For $s<j$ the same nonvanishing proof as there applies.
Equality would require $nj=ns+1$ and
$(2^{ns}-1)T=3^{n(b-a)}h_2x_2$.
But $3^{\nu_3(2^{ns}-1)}\le3n$, $L(T)<0.146$ by (1), (3),
and $\alpha(b-a)>1.5849(0.3708-0.2607)>0.174$.

Suppose $s\le j$. Then $2s>V$ by (1), (3), and
$P_2>V-s+0.04$ by $D-V>0.04$. Hence $t\le V-s+2/n$.
Inserting (1) gives
$$
               e\lesssim m+v+y-\alpha a\lesssim\alpha(b-a)+2y .
$$
By (3),
$$
      2\beta a\lesssim 2(1+\alpha)b-2-m+Q+v+4y<0.22 ,
$$
contrary to $2\beta a>0.246$. Indeed the upper bound on the
right is $0.219439-1.7548\delta$ by (1).
We conclude that $s>j$. Write $\sigma=s-j>0$ from now on.

## 4. Two inequalities for the remaining difference

Set
$$
 \begin{gathered}
   C_1=D_1h_2,\qquad C_2=2^{n\theta}x_2^2,\qquad
             S=C_1T-2^{n\sigma}(C_1+C_2)T_0,\\
   B_N=Q+2u+y+E_3-\alpha a,\qquad
             B_T=u+y+V-s .
 \end{gathered}
$$
The [positive quotient argument](half-reversal-small-j.md), §2,
gives $S>0$, $L(S)\le B_N+55/n$ and
$$
                 \min(P_2,j,\sigma)\lesssim\max(B_N,B_T) .      \tag{5}
$$
We used $v-j<0$. We first remove $P_2,j$ from this alternative.
We have
$$
 \begin{aligned}
   &P_2-B_T=D-V-u-y>0.043,\qquad j-B_T=r-V-u-y>0.071,\\
   &B_N<0.099,\qquad j>0.1349 .
 \end{aligned}
$$
For $P_2-B_N$ use
$$
             P_2-B_N=1-b+\beta a-2e-2u-y .
$$
If $\delta\le0.02$, the bound $e<m-v$ and (1) give
$$
            P_2-B_N\gtrsim (1-2\beta)(1-b)+\beta a-y>0.010 .
$$
If $\delta\ge0.02$, use $2e\le Q+V$ to get
$$
          P_2-B_N\gtrsim 2.1698a-0.480013-0.415\delta>0.004 .
$$
Thus $\sigma\lesssim\max(B_N,B_T)$.

### 4.1. The first term of the maximum

In fact
$$
                            \sigma>B_N+10^{-5}.                \tag{6}
$$
Suppose otherwise. From (3),
$$
 \begin{aligned}
 \sigma-B_N
    &=3e-2Q-m-2u-y+\alpha a-E_3\\
    &\gtrsim 3c+0.5m-3.5Q-1.5v+\alpha a-2u-y+0.5E_3\\
    &\ge 0.35608-1.4151a+1.3775\delta .
 \end{aligned}
$$
Hence $a>0.2515+0.97\delta$. By (1),
$\delta<0.0091$, $B_N<0.006$ and $V<0.264$.
Now $P_2-(V-j)=D-V-\sigma>0.036$ and $2j>V+0.005$.
Thus $t\le V-j+2/n$ by (4), giving
$s\gtrsim\alpha a-v-y$. Use $\sigma=1.5s+Q/2-m$ to obtain
$$
 \begin{aligned}
 \sigma-B_N
    &\gtrsim2.5\alpha a-1.5v-2.5y-2u-Q/2-m-E_3\\
    &\ge 2.5\alpha a-0.9426195-1.6225\delta>0.05 .
 \end{aligned}
$$
This proves (6).

### 4.2. The second term of the maximum

By (5)–(6), $\sigma\lesssim B_T$. Using (3) once more gives
$$
 \begin{aligned}
 \sigma-B_T
   &=5e-2Q-m-u-y-V\\
   &\gtrsim5c+0.5m-4.5Q-3.5v+2.5E_3-2u-y+\alpha a\\
   &\ge0.79885-3.4151a+4.5475\delta .
 \end{aligned}
$$
It follows that
$$
                  a>0.2338+1.33\delta,\qquad B_N<0.030 .
$$
In particular
$$
 \begin{aligned}
  e-V &\gtrsim c+0.5m-0.5Q-0.5v-V\\
       &\ge -0.10972+0.5849a+1.3775\delta>0.026+2\delta .
 \end{aligned}
$$
Consequently
$$
                 \min(t,\theta)>B_T+0.025 .                     \tag{7}
$$
Indeed $t-B_T\ge e-V-2y-3/n$ and
$\theta-B_T\ge e-V-2u-3/n$.

## 5. Raising the divisibility

Put $Y=x_2h_2 T_0$ and $M_0=\min(t,\theta)$.
We have
$$
 S+(1-2^{n\sigma})Y
    =h_2(x_2T_0+D_1T)
       -2^{n\sigma}(2^{nt}h_2^2+2^{n\theta}x_2^2)T_0 .
$$
By the divisibility of $x_2T_0+D_1T$ from
[the one-sixth proof, §5](half-reversal-jump.md),
the right side is divisible by $2^{n\min(P_2,j,\sigma+M_0)}$.
Multiplying by a finite geometric sum, for any integer $N\ge1$
we see that the positive integer
$$
                J_N=Y+S\sum_{i=0}^{N-1}2^{in\sigma}
$$
is divisible by $2^{n\min(P_2,j,\sigma+M_0,N\sigma)}$.

Choose
$$
            N=1+\left\lfloor\frac{B_T+10^{-6}}{\sigma}
                                                     \right\rfloor .
$$
We have $B_T\ge0$ because $s\le V$. Also
$\sigma>10^{-5}-55/n$ by (6) and $L(S)\ge0$.
In particular $N<10^5$ by (1). Since $L(Y)\le B_T$,
$$
      L(J_N)\le\max(B_T,(N-1)\sigma+B_N)+100/n .
$$
Each exponent in the minimum exceeds the maximum on the right by
more than $10^{-6}$.

* We have $N\sigma>B_T+10^{-6}$ by definition and
  $\sigma-B_N>10^{-5}$ by (6).
* We have $(N-1)\sigma\le B_T+10^{-6}$ and $B_N<0.030$,
  whereas $P_2,j>B_T+0.043$.
* By (7), $\sigma+M_0>\sigma+B_T+0.025$.
  This also exceeds $(N-1)\sigma+B_N+10^{-6}$ by (6).

As $100/n<10^{-6}$, this is impossible for a positive integer.
The contradiction proves the theorem.

## Consequences and scope

The exponents are positive integers. Thus in this pair the larger
exponent is greater than $1+q/5$. In particular a cycle with all
exponents at most $1+q/5$ must have at least eight half-turn
mismatches by [the lower bound of six](half-turn.md) and the pairing
of the mismatch indices. The theorem also applies when another
pair has a still larger jump.

This research argument awaits independent review. It does not
exclude six mismatches without a bound on the reversing jump, and
it leaves the existence of a cycle at the given counts open.

# A length reduction for a reversing jump at most one fifth of the odd period

Suppose a positive Collatz cycle at or above $2^{71}$ has
$q=137528045312$ odd operations, $p=217976794617$ halvings and
exactly six mismatches between the exponent word and its translate
by $n=q/2$. Write $2^{e_i}X_{i+1}=3X_i+1$ at the odd inputs.

Cut just after the mismatches. Use the notation of
[the reversing jump bound](half-reversal-jump.md), §§1–3.
The three pairs have lengths $na,nb,nc$. At their starts the smaller
inputs are $x_1,x_2,x_3$ and the larger inputs are $y_1,y_2,y_3$.
Only the transition $3\to1$ reverses their order. Let $nd,nm,ne$
be $p/2$ minus the exponent sums on the half-laps from $x_1,x_2,x_3$.
The reversing jump has size $nQ=n(d+e)$.

**Proposition.** If $Q\le 0.4$, the second pair is the unique
longest pair. More precisely,
$$
      a,c<b,\qquad 0.3638<b<0.4178,\qquad m/2<e<m .
$$
All inputs at most $2^{1000000}$ occur in the smaller copy of pair 2.
Also $m-d>0.4$, so the jump on leaving pair 1 exceeds $q/5$.

The [one-fifth jump theorem](half-over-fifth.md) supplies the
strict lower bound on the largest jump. We allow that jump to be
arbitrarily large here. The proof revisits the two comparisons in
[the earlier length argument](half-lengths.md) using a quotient
that handles either order of $B$ and $m-d$.

## 1. Working bounds

We recall the notation and state which parts of the preceding proof
apply with $Q\le0.4$. Put
$$
 \begin{gathered}
  L(X)=\log_2(X)/n,\qquad \alpha=\log_2 3=1+\beta,\qquad
       0.5849<\beta<0.585,\qquad \gamma=1-\beta,\\
  (A_1,A_2,A_3)=(A,B,D)=(a+E_1,b+E_2,c+E_3),\qquad
          h_i=(y_i-x_i)/2^{nA_i},\quad Z_i=L(h_i),\\
  (l,u,v)=(L(x_1),L(x_2),L(x_3)),\qquad h=l-E_1,\qquad y=Z_2.
 \end{gathered}
$$
Here $nA_i$ is the smaller exponent sum in pair $i$ and
$a+b+c=1$. All $E_i$ are nonnegative and all $h_i$ are positive
odd integers. Write
$$
 r=m-d,\qquad j=m-e,\qquad s=e-d,\qquad
 W>0.0836,\qquad C=\beta-W<0.5014,\qquad F=C-W<0.4178,
$$
where $W$ denotes the weight of pair 2.

The argument in §1 of [the reversing jump bound](half-reversal-jump.md)
through (2) uses only $Q\le0.4$. Indeed, one of $|m-d|,|m-e|$ exceeds
$0.4$, so $m>\max(d,e)$. The exclusion of small inputs in pair 1
uses just $Q\le0.4$ in [the low-arc proof](half-fifth.md), §§1–4,
and the exclusion in pair 3 is unconditional. Thus the same weight
and the same identities apply. In particular
$$
 \begin{aligned}
  3^{na}h_1&=2^{nB}h_2-(2^{nr}-1)x_2,\qquad
  3^{nb}h_2=2^{nj}y_3-x_3,\qquad 3^{nc}h_3=2^{nQ}x_1-y_1,\\
 &m+u+E_1+E_3<C,\qquad B\ge b+u+W,\qquad m\ge b+W+y,\\
 &u+y+E_1+E_3<F-b,\qquad a<0.317,\qquad
             v\le\beta b-W,\qquad e\ge 1+W-a-\alpha b,\\
 &|h-u-r+\beta a|<1/n,\qquad |Z_1-u-m+\alpha a|<4/n,\\
 &|B+y-u-m|<3/n,\qquad |D+Z_3-v-e|<3/n,\qquad
                                    |m+v-\alpha b-y|<4/n .
 \end{aligned}                                                     \tag{1}
$$
In particular $e>0.104$, so $j<0.4$ and $r>0.4$.
In place of (3) of the preceding proof we have
$$
  d<0.1014,\quad j>2d>0,\quad s>0,\quad h>0.2145,\quad
  b>0.231,\quad v<0.161,\quad y<0.187,\quad c>0.265 .           \tag{2}
$$
Use $j-2d=r-Q>0$ and $a+\alpha b\ge1+W-Q$.

The symbols $\lesssim$ and $\gtrsim$ allow an additive $10^{-7}$
on the appropriate side. Linear comparisons use the original
errors, with total allowance below $2000/n$ each. Decimal
inequalities with strict margins are rounded outwards.

### The two comparisons

Put
$$
 \begin{gathered}
 \kappa=\min(e,h),\qquad P_0=A+2e-D,\qquad
 M_c=\alpha(c-b)_++2Z_3,\qquad x_+=\max(x,0),\\
 k=\max(d,m-B),\quad r_0=m-k=\min(r,B),\quad s_0=e-k=r_0-j,\\
 a_0=\min(a,b),\qquad V=\alpha(a-a_0)+Z_1+v .
 \end{gathered}
$$
We use
$$
 \begin{aligned}
 &0<P_0+u+y-\alpha(1-2b)-2Z_3<1/n,\\
 &\kappa\lesssim P_0+u+y,\qquad
             \kappa+\min(P_0,B,r)\lesssim u+m+M_c,\\
 &|V-u-y-\alpha(b-a)_+|<8/n,\qquad j\le V+3/n,\qquad
                                              \min(s_0,D)\le V .
 \end{aligned}                                                     \tag{3}
$$
The first two lines are (4)–(5) of
[the reversing jump bound](half-reversal-jump.md). Their proof
goes through because $P_0\ge a+e-v-3/n>0$. If $c\ge b$ we have
$e\ge\gamma c+W>0.225$ since $c>0.3415$. If $c<b$ we have
$a>1-2b>0.1644$. These bounds and (1) also ensure $k<e$, using
$y<0.0763$ when $c<b$.

For the last line set $H_1=3^{n(a-a_0)}h_1x_3$ and
$$
   T=\frac{H_1+3^{n(b-a_0)}h_2x_2}{2^{nj}},\qquad
   D_1=2^{n(B-r_0)}h_2-2^{n(r-r_0)}x_2 .
$$
By (1), $3^{na}h_1=x_2+2^{nr_0}D_1$ and
$$
 3^{na_0}T=x_2x_3+2^{ns_0}D_1x_3+2^{nD}x_2h_3 .
$$
Thus $T$ is an integer and $2^{n\min(s_0,D)}$ divides $H_1-T$.
For nonvanishing, the exact ratio is
$$
 \frac{2^{nj}T}{H_1}
        =1+\frac{2^{nj}y_3/x_3-1}{y_2/x_2-2^{nr}} .
$$
It lies between $1.99$ and $6$ by the half-lap bounds
$2^{-\tau/2}<y_i/(x_i2^{nd_i})<2^{\tau/2}$ with
$(d_i)=(d,m,e)$ and $0<\tau=p-q\alpha<10^{-10}$. Here $nd\ge1/2$
and $m>0.4$. Since $nj>2nd$, the only case with $nj<3$ is
$nj=2,\ nd=1/2$. Then the displayed ratio exceeds $4.3$,
using $1-2^{-1/2}<0.293$ in the denominator after normalization
by $2^{nm}$. Hence always $0<|H_1-T|<H_1$. This proves the last
line of (3), including when the quotient exceeds $H_1$.

## 2. A third comparison for $c\ge b$

Suppose $c\ge b$. Then
$$
   X=\gamma(1-a)+2W>0.450,\qquad M_c\le2e-X,\qquad e>0.225 .
$$
The estimates (5) and (7) of [the length argument](half-lengths.md)
give
$$
 \begin{aligned}
 h&\gtrsim e-E_1-y,\qquad \kappa\lesssim\max(U,V_3),\\
 U&=\alpha(1-3b)_++3Z_3,\qquad
 V_3=\alpha(3b-1)_++u+2y .
 \end{aligned}                                                     \tag{4}
$$
To see that these apply, use $R_2=3^{nb}h_2/(2^{n(D+j)}h_3)$
and $R_3=3^{nc}h_3/(2^{nQ}x_1)$ from that proof.
Then $0<1-R_3/R_2<2^{4-ne}$. If $D+j-Q\le0$, the positive
integer obtained by clearing powers in $1-R_3/R_2$ has log at
most $M_c-e+5/n<0$, impossible. Otherwise its log is at most
$l+y-e+5/n$. The second comparison follows from
$R_{31}/R_2^2$ with $R_{31}=3^{n(c+a)}h_3/(2^{n(Q+A+r)}x_2)$
as in the proof of (3). This ratio lies strictly between
$1-2^{45-n\kappa}$ and $1$. Clearing powers on both sides gives
the bound in (4) regardless of the sign of $D+j-P_0$.

### 2.1. The minimum cannot be $P_0$

If $P_0$ attains the minimum in (3), we have
$\kappa\lesssim u+y+Z_1$. For $\kappa=h$ this gives
$a\lesssim d+u+y$, hence $Q\gtrsim1+W-F-\beta b>0.42$.
For $\kappa=e$ it gives
$$
 e\lesssim C+F-b-\alpha a,\qquad
 \beta(b-a)\gtrsim1+W-C-F>0.1644 .
$$
Also (3) gives $e\lesssim\alpha a+M_c\le2a+2e-0.5822$.
Thus $b\lesssim0.337+0.4151a$ and $b-a>0.281$, forcing
$a<0.096$, $b<0.377$, $c>0.527$ and $e>0.390$.
Now $a+\alpha b\ge0.6836$ gives $b>0.37$ and $v<0.137$.
Therefore $U<3(0.137+0.4-0.527)=0.03$ and
$V_3\le2.755b-0.7493<0.29$, contradicting (4).

### 2.2. The case $\kappa=e$

If $r$ realizes the minimum in (3), then $Q+u\gtrsim X$.
If $B$ realizes it, then $e+y\gtrsim X$. In either event
$$
   b\lesssim0.2356+0.4151a,\qquad b<0.3556                      \tag{5}
$$
by $a\le1-2b$. Also $e\le h$ implies $Q\le C-\beta a$.

For $b\le1/3$, the alternative $e\lesssim U$ in (4) implies
$2e\gtrsim1.6658-3a$, since $Z_3\le\beta b-W+e-c$.
Thus $(3-2\beta)a\gtrsim0.663$, impossible.
The alternative $e\lesssim V_3$ gives
$a\gtrsim0.248+0.415b>0.343$.

For $b\ge1/3$, the first alternative gives
$2e\gtrsim3(1+W-a-\alpha b)$, so
$(3-2\beta)a+3\alpha b\gtrsim2.248$.
The left side is at most $1.8302+1.0946b<2.22$ by (5).
The second would require $2.755b-0.7493\gtrsim0.415b+0.0836$,
again excluded by (5).

### 2.3. The remaining case $\kappa=h<e$

If $r$ attains the minimum, (3) gives
$m\lesssim2Q+\beta a-X$ and hence $b\lesssim a+0.1342$.
If $B$ attains it, $h\lesssim y+2e-X$. Inserting
$m\ge b+W+y$ gives the same bound on $b$. In the former case
we have (5) as well, since (4) gives $Q+u+E_1+y\gtrsim X$.

For $b>a$ we have $D-V\gtrsim1-2F-\beta(b-a)>0.085$.
For $b\le a$ use $D>0.3415$ and $V<0.187$. Thus
$$
                         s_0\le V,\qquad r_0\le2V+3/n .         \tag{6}
$$
We must have $b>a$. Otherwise if $r\le B$ then $r\le2V+3/n<0.374$.
If $B\le r$ then $s_0\le V$ implies $e\lesssim2y$, so
$1.0836-0.317-1.585b\lesssim0.8356-2b$, impossible for $b>0.231$.
Thus $b>a$ and $b>0.264$ by $a+\alpha b\ge0.6836$.

First consider $h\lesssim V_3$ in (4).
If $b\le1/3$, then $2y\gtrsim r-\beta a$. Since
$r\ge m+e-0.4\ge0.7672-a-\beta b+y$, we have
$y\gtrsim0.7672-\alpha a-\beta b$ and
$\alpha a\gtrsim0.3494+0.415b$. Therefore
$V\lesssim0.0684+0.17b<0.126$, contrary to $r_0>0.347$ and (6).

If $b\ge1/3$, the same alternative yields
$$
                   2.755b+0.585a\gtrsim1.1493 .                \tag{7}
$$
For $r\le B$ this contradicts (5) and $a\le1-2b$.
For $B\le r$ use $d\le m-B\le y-u+3/n$ and (6) to obtain
$$
  2u+b+W-\beta a\lesssim h<e\lesssim\alpha(b-a)+2y,\qquad
             a\lesssim0.752-1.415b-2u,\qquad b<0.3671 .         \tag{8}
$$
For the last inequality use $b\lesssim a+0.1342$.
This contradicts (7).

Finally, $h\lesssim U$ requires
$$
 2e+E_1+y\gtrsim
 \begin{cases}
      3(1+W-a-\alpha b),&b\ge1/3,\\
      1.6658-3a,&b\le1/3 .
 \end{cases}                                                      \tag{9}
$$
For $B\le r$ inequality (8) still holds by (6).
Use $e\lesssim\alpha(b-a)+2y$ and $5y+E_1\le5(F-b)$.
The two lines of (9) give respectively
$$
    5\beta b-(2\alpha-3)a\gtrsim1.1618,\qquad
                    1.83b+0.1698a\lesssim0.4232 .
$$
The first fails for $b<0.3671$, the second for $b>0.264$.
For $r\le B$ we have $2e=Q+s_0\le0.4+V$.
Using $V+E_1+y\lesssim2(F-b)+\alpha(b-a)$, we get respectively
$$
     1.4151a+4.34b\gtrsim2.0152,\qquad
                  1.4151a-0.415b\gtrsim0.4302 .
$$
Both fail for $a<0.317$ and $0.264<b<0.3556$.
This completes the exclusion of $c\ge b$.

## 3. The order of the last two imbalances

Since $c<b$, we have $b>(1-a)/2>0.3415>a$, $a>1-2b>0.1644$.
Put $\delta=0.4178-b$. We now have all the estimates (8)–(9)
of [the reversing jump bound](half-reversal-jump.md), §5.
Those estimates use (1)–(3) above, $c<b$ and $r>0.4$.
In particular $j=m-e>0.025$, $D>u+V+0.015$, $s_0\le V$
and $V>0.1999$ since $r_0>0.4$. By $a>1-2b$ we have
$$
        0.1999<V\lesssim\delta+\alpha(3b-1)
                                  <0.4017-3.7547\delta .
$$
Hence $\delta<0.054$ and $b>0.3638$.

For clarity, the only use of $Q\le1/3$ in the exclusion of
$e\le j$ in §6 of that proof occurs at the end of §6.1.
Here is the replacement. If $e\le j$, the divisibility of
$x_2T_0+D_1T$ in §5 there gives
$$
   2e\le u+2k+V+5/n,\qquad T_0=(h_1x_3-T)/2^{ns_0}.
$$
If $w=2e-r\ge0$, the congruence (11) there gives
$3e\gtrsim2D+r-2v$, hence $e>0.241$ and $c<0.337$.
Thus $a>0.2452+\delta$, $v<0.160813-0.585\delta$ and
$u+V\lesssim u+C+v-\alpha a<0.274$.
Now $d<0.1014$ and $m-B\le y-u+3/n<0.0541$ give $k<0.1014$.
This would give $2e<0.477$, contrary to $e>0.241$.

If $w<0$, §6.2 there applies without change. Its common correction
uses $j\ge e>0.196$, $a>0.1644$ and $h>0.2145$. Its final bounds
use $r\le C$, $Q\ge e$, $c>0.3225+\delta$ and the preceding
inequality for $2e$. It gives $3\alpha a<1.173$ and
$3\alpha a>1.19$. We conclude $e>j$, as required.

## Scope

The proposition gives necessary conditions in the interval
$1/3<Q\le0.4$ left by [the reversing jump bound](half-reversal-jump.md).
It does not assume any upper bound on the two other jumps.
The research argument awaits independent review.

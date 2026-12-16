# A lower bound of 361/2000 of the odd period for the reversing jump

Let a positive Collatz cycle at or above $2^{71}$ have $q=137528045312$
odd operations and $p=217976794617$ halvings. Put $n=q/2$ and
write $2^{e_i}X_{i+1}=3X_i+1$ at the odd inputs.
Assume that exactly six indices satisfy $e_i\ne e_{i+n}$.

**Theorem.** At the unique pair of mismatches reversing the order
of the two odd inputs,
$$
                         |e_i-e_{i+n}|>\frac{361q}{2000}.
$$

The argument combines the two quotients from the
[one-sixth bound](half-reversal-jump.md) with a correction measured
over two half-laps. This gives a positive integer whose divisibility
is independent of the order of two of the exponents.

## 1. An additional divisibility

Use the notation and the hypotheses of the
[length bounds](half-reversal-lengths.md) for now, including
$Q\le0.4$. Thus $nQ$ is the reversing jump, $na,nb,nc$ are the
three lengths in each half with $a<c<b$, and $nA,nB,nD$ are the
smaller exponent sums in the respective pairs. Recall that
$$
 \begin{gathered}
  L(X)=\log_2(X)/n,\qquad \alpha=1+\beta=\log_2 3,\quad
    0.5849<\beta<0.585,\\
   u=L(x_2),\qquad v=L(x_3),\qquad Z_i=L(h_i),\quad
        y=Z_2,\qquad V=Z_1+v,\quad E_3=D-c,\\
   r=m-d>0.4,\qquad j=m-e,\qquad Q=d+e,\qquad e>j,\qquad
   k=\max(d,m-B),\quad r_0=m-k,\quad s_0=e-k.
 \end{gathered}
$$
The positive integers used below are
$$
 \begin{gathered}
  D_1=2^{n(B-r_0)}h_2-2^{n(r-r_0)}x_2,\qquad
  T=(h_1x_3+3^{n(b-a)}h_2x_2)/2^{nj},\qquad
  T_0=(h_1x_3-T)/2^{ns_0},\\
   L(D_1)\le u+k+1/n,\qquad
             L(T)\le V-j+3/n,\qquad L(T_0)\le V-s_0 .
 \end{gathered}
$$
The estimates and integrality follow from §§3 and 5 of
[the one-sixth proof](half-reversal-jump.md) as used in the
[reduction](half-reversal-reduction.md). In particular
$3^{na}h_1=x_2+2^{nr_0}D_1$ and
$3^{nb}h_2=2^{n(D+j)}h_3+(2^{nj}-1)x_3$. We have
$$
       T_0=3^{n(b-a)}D_1h_2-2^{n(D-s_0)}h_1h_3 .              \tag{1}
$$
Indeed, multiply the right side by $3^{na}$ and use the two
identities to get $(2^{nj}-1)D_1x_3-2^{n(D-s_0)}x_2h_3$,
which equals $3^{na}T_0$.

Define
$$
 P'=D+B-m-e,\qquad R=2^{nP'}h_2h_3-x_2x_3 .
$$
Then $R$ is rational, possibly with a power of 2 in the denominator,
and
$$
                   R>0,\qquad L(R)\le u+E_3+40/n .            \tag{2}
$$
Here only the first half of the common correction argument in
[the one-fifth jump proof, §4](half-over-fifth.md) is needed.
To recall it, let $G_+,G_-$ be the sums of $\ln(1+1/(3X))$
on $x_3\to y_3$ and $y_2\to x_2$, and write
$K=2^{nD}y_1/(3^{nc}x_3)$. The two half-lap identities give
$$
   1+\frac{R}{x_2x_3}
       =(1-x_2/y_2)(1-x_3/y_3)\exp(G_+-G_-).
$$
We have $1/(3x_3)\le K-1\le(2q/3)2^{-n(v-E_3)}$.
All the inputs contributing to $G_+-\ln K$ or $G_-$ have
normalized log above $0.164$. Indeed the block bounds are
$a,b$ on the first path after its initial block and $b,c,h$
on the second, using $h>0.2145$ and $a>0.2104$.
Since $m>0.454$, $e>m/2$ and $v<0.161$, the difference between
$R/(x_2x_3)$ and $K-1$ is less than $2^{45-0.164n}<(K-1)/8$.
This proves (2) and uses no comparison of $j$ with $v$.

Put $\theta=m+k-B$, so $P'+\theta=D-s_0$, and define
$$
 M=2^{n(-\theta)_+},\qquad N=2^{n\theta_+},\qquad
 C_1=M D_1h_2,\qquad C_2=N x_2^2 .
$$
Both $n\theta$ and $nP'$ are integers since $nd,nm,ne$ are
half-integers with fractional part $1/2$. The key identity is
$$
 \begin{aligned}
  &2^{nj}C_1 T-2^{ns_0}(C_1+C_2)T_0\\
  &\hspace{8mm}= M x_2h_2 T_0+N x_2h_1R+(C_1+C_2)T .
 \end{aligned}                                                   \tag{3}
$$
To verify it, replace $2^{ns_0}T_0$ by $h_1x_3-T$.
The first two terms remaining after removal of $(C_1+C_2)T$ are
$$
 M x_2h_2 (3^{n(b-a)}D_1h_2)-N x_2^2h_1x_3 .
$$
Use (1) and $M2^{n(D-s_0)}=N2^{nP'}$. All terms on the right of
(3) are positive. The left side is an integer divisible by
$2^{n\min(j,s_0)}$, including when $P'<0$.

Write $F_*=u+\max(u,k+y)$. Since $|B+y-u-m|<3/n$,
we have $|\theta-k-y+u|<3/n$ and $L(C_i)\le F_*+4/n$.
The first two terms on the right of (3) have normalized logs
at most $F_*+Z_1+v-e+3/n$ and $F_*+Z_1+E_3+43/n$ respectively.
The last has log at most $F_*+Z_1+v-j+8/n$. We conclude
$$
        \min(j,s_0)\le F_*+Z_1+\max(E_3,v-j)+46/n .           \tag{4}
$$
This comparison holds throughout the range $Q\le0.4$.

## 2. Consequences of a small reversing jump

Suppose for contradiction that $Q\le t=0.361$.
Set $\delta=0.4178-b$. In addition to (1)–(2) of
[the length bounds](half-reversal-lengths.md), use (7) there,
$$
    2a+Q+(k-d)+(e-h)_+
      \gtrsim 0.8427+4.1698\delta-2u-y-E_1+E_3 .
$$
The comparison signs $\lesssim$ and $\gtrsim$ allow $10^{-7}$,
using the original errors before rounding. As in that proof,
$k-d\le(y-u)_++3/n$ and $u+y+E_1+E_3<\delta$.
If $e\le h$, then $2a\gtrsim0.8427-t+2.1698\delta$.
Otherwise $(2+\beta)a\gtrsim1.3441-2t+2.1698\delta$
by $e-h\le Q-m-u+\beta a+1/n$ and $m>0.5014-\delta+y$.
Combining both with the upper bound on $a$ gives
$$
 \begin{gathered}
  0.2406+0.839\delta<a<0.2607-0.05\delta,\qquad
   0<\delta<0.0227,\qquad \alpha a>0.3813+1.329\delta,\\
  m>0.5014-\delta+y,\qquad m+u+E_1+E_3<0.5014,\qquad
  v<0.160813-0.585\delta,\qquad V<0.281 .
 \end{gathered}                                                    \tag{5}
$$

We claim
$$
           k=d,\qquad 2e\gtrsim1-b+\beta a-2u-v+E_3 .           \tag{6}
$$
The divisibility of $x_2T_0+D_1T$ gives (9) of
[the one-sixth proof](half-reversal-jump.md), namely
$$
                 \min(j,s_0,D-s_0)+j\le u+k+V+5/n .
$$
Here $e>j$, $|Z_1-u-m+\alpha a|<4/n$ and $s_0\le V$.

* If $s_0$ realizes the minimum, then
  $\alpha a\lesssim2u+2k+v<0.364$ since
  $u+d<0.1014$ and $u+m-B\le y+3/n$. This contradicts (5).
* If $j$ realizes the minimum, then
  $\alpha a\lesssim2u+2e-m+k+v$.
  For $k=m-B$ we have $2u+k\le\delta+3/n$ and
  $e\le V+y-u+3/n<0.304$, giving $\alpha a<0.315$.
  For $k=d$, use $2e=Q+s_0\le t+V$, so
  $2e+k=e+Q\le(3t+V)/2$. After substituting for $V$,
  $$\alpha a\lesssim t+v-m/3+5u/3
                         <0.355+1.416\delta,$$
  again impossible by (5).
* Thus $D-s_0$ attains the minimum. It gives
  $D\lesssim2u+2e-\alpha a+v$, which proves the second part
  of (6). If $k=m-B$, then $e\le V+y-u+3/n$ and
  $c\lesssim2u+2m+2y+3v-3\alpha a$. Hence
  $(3\alpha-1)a\lesssim0.903039-0.755\delta$.
  But $3.7547\cdot0.2406>0.9033$. This proves $k=d$.

In particular $2e=Q+s_0\le t+V<0.642$, so $j>v$ by (5).
The lower bound in (6) gives
$$
     2e\gtrsim0.421387+1.585\delta+0.5849a-2u+E_3>0.552 ,
                      \qquad s_0=2e-Q>0.191-10^{-7}.           \tag{7}
$$

## 3. Applying the new divisibility

By $j>v$ and $k=d$, inequality (4) becomes
$$
            \min(j,s_0)\lesssim u+\max(u,d+y)+Z_1+E_3 .
$$
If the maximum is $u$, then the right side is at most
$2u+0.5014-\alpha a+4/n<0.166$. This excludes $s_0$ by (7).
For $j$ it would imply
$\alpha a\lesssim3u+e+E_3<0.321+3\delta$,
contradicting (5).

If the maximum is $d+y$ and $j$ attains the minimum, then
$$
            \alpha a\lesssim 2u+y+Q+E_3\le0.361+2\delta ,
$$
again contrary to (5).
It remains to take $s_0=e-d$ as the minimum and $d+y$ as the
maximum. In this case
$$
       3e\lesssim2Q+u+y+Z_1+E_3
                 \lesssim0.722+u+y+0.5014-\alpha a-E_1 .
$$
Combine this with (7) and use $4u+y\le4\delta$ to get
$$
            2.46225a\lesssim0.5913195+1.6225\delta .
$$
But $2.46225(0.2406+0.839\delta)>0.5924+2.065\delta$.
This is the final contradiction.

## Scope

The [one-fifth jump theorem](half-over-fifth.md) places a larger
lower bound on the maximum over the three pairs. Here the bound
holds at the specific reversing pair. The argument leaves open both
the six-mismatch case and the existence of a cycle at these counts.
This research manuscript awaits independent review.

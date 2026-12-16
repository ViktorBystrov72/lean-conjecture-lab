# The order of the three lengths under a bound on the reversing jump

Assume the hypotheses and notation of
[the reversing jump reduction](half-reversal-reduction.md).
In particular, $q=137528045312$, $n=q/2$, the cycle stays at or
above $2^{71}$ and has $p=217976794617$ halvings. The exponent word
has six half-turn mismatches, and the jump at the reversing pair
has size $nQ\le q/5$. The lengths in each half are $na,nb,nc$,
with $3\to1$ the transition reversing the order. Set
$\delta=0.4178-b$.

**Proposition.** We have
$$
 \begin{gathered}
        a<c<b,\qquad 0<\delta<0.047,\qquad
        0.2104+0.839\delta<a<0.2607-0.05\delta,\\
        c>0.3215+1.05\delta .
 \end{gathered}
$$

We first compare two quotients modulo powers of 2. An equality
between them leaves a difference of powers of 2 whose valuation
at 3 is too small. For the lower bound we use the positive
additive term of the first block to obtain a second small integer.

## 1. Bounds from the reduction

In the notation of [(1)–(3) of the reduction](half-reversal-reduction.md),
$L(X)=\log_2(X)/n$, $\alpha=1+\beta=\log_2 3$,
$0.5849<\beta<0.585$. Write
$$
 \begin{gathered}
  r=m-d,\quad j=m-e,\quad Q=d+e,\quad s=e-d,\quad
  k=\max(d,m-B),\quad r_0=m-k=\min(B,r),\quad s_0=e-k,\\
  \omega=r-r_0=k-d,\quad h=l-E_1,\quad y=Z_2,\quad V=Z_1+v .
 \end{gathered}
$$
The reduction gives
$$
 \begin{aligned}
 &0<\delta<0.054,\qquad a+c=0.5822+\delta,\qquad c<b,\qquad
          u+y+E_1+E_3<\delta,\\
 &m+u+E_1+E_3<0.5014,\qquad m>0.5014-\delta+y,\qquad e>j,\\
 &B>0.5014-\delta+u,\qquad r>0.4\ge Q,\qquad
               |B+y-u-m|<3/n,\qquad v<0.160813-0.585\delta,\\
 &|h-u-r+\beta a|<1/n,\qquad |Z_1-u-m+\alpha a|<4/n,\\
 &j\le V+3/n,\qquad s_0\le V,\qquad
             D>u+V+0.015,\qquad r_0=j+s_0\le2V+3/n .
 \end{aligned}                                                    \tag{1}
$$
In particular,
$$
           0.1999<V<0.662213-0.585\delta-1.5849a+4/n,
                     \qquad a<0.292 .                         \tag{2}
$$
As before, $\lesssim$ and $\gtrsim$ allow $10^{-7}$ on the
appropriate side, using the original errors before rounding.

## 2. Upper bound for $a$

Suppose $a\ge0.2607-0.05\delta$. By (1)–(2),
$$
   V<0.2491,\qquad B-2V>0.003+u,\qquad
                   D+m>2.5V+0.2 .                            \tag{3}
$$
For the last estimate, $D+m>1.0836-a$ and
$$
      D+m-2.5V-0.2>2.96225a+1.4625\delta-0.7719325-10/n .
$$
It follows that $r_0=r$, $k=d$, $s_0=s$, $B-r>0.003+u$
and $d>0.0029$. Both $s$ and $j$ exceed $0.1509-4/n$.

Consider the positive integers of
[the reversing jump bound](half-reversal-jump.md), §§3 and 5,
$$
 D_1=2^{n(B-r)}h_2-x_2,\qquad
 T=\frac{h_1x_3+3^{n(b-a)}h_2x_2}{2^{nj}},\qquad
 T_0=\frac{h_1x_3-T}{2^{ns}}.
$$
We have
$$
 \begin{aligned}
 &1.99<2^{nj}T/(h_1x_3)<2.01,\qquad
          L(T)\le V-j+2/n,\qquad L(T_0)\le V-s,\\
 3^{na}(T-T_0)&=2^{n(B-r)}h_2x_3+(2^{ns}-2^{nj})D_1x_3
                    +(2^{nD}+2^{n(D-s)})x_2h_3 .
 \end{aligned}                                                   \tag{4}
$$
The first line follows from the ratio in §1 of the reduction using
$d>0.0029$. The second is the identity (17) of the reversing jump
bound, valid in either order of $s$ and $j$.

We claim that $T\ne T_0$. Equality would give
$2^{nj}/(1+2^{ns})\in(1.99,2.01)$, hence $nj=ns+1$.
The definition of $T$ would then give
$$
                   (2^{ns}-1)T=3^{n(b-a)}h_2x_2 .
$$
For an integer $t\ge1$, $\nu_3(2^t-1)$ vanishes for odd $t$
and equals $1+\nu_3(t/2)$ for even $t$. This follows by factoring
$4^k-1$ first for $3\nmid k$, then cubing repeatedly.
Thus $3^{\nu_3(2^{ns}-1)}\le3n$. But (4) gives
$L(T)<0.099$, whereas $\alpha(b-a)>1.5849(0.3638-0.292)>0.113$.
The identity is impossible.

By (4) we must have
$$
                      \min(B-r,j,s,D-s)\le V-\min(j,s)+2/n .
$$
The right side is at most $2V-r+5/n<0.099$, excluding $j,s$.
Also $B>2V+0.003$ excludes $B-r$.
If $s\le j$ we have $D-s>V-s+0.015$. If $s\ge j$, then
$$
 s-j=2s-r=1.5s+Q/2-m\le1.5V+0.2-m,
$$
so $D-s>V-j+2/n$ by the explicit margin in (3).
This contradiction proves $a<0.2607-0.05\delta$.
Consequently $c>0.3215+1.05\delta>a$.
Since $c<b=0.4178-\delta$, we have $2.05\delta<0.0963$ and
$\delta<0.047$.

## 3. A positive integer from the first block

Return to arbitrary $B,r$ and set
$$
       D_1=2^{n(B-r_0)}h_2-2^{n\omega}x_2,\qquad
               U=2^{n(A+\omega)}x_2h_1-D_1x_1 .
$$
We have $3^{na}h_1=x_2+2^{nr_0}D_1$, $D_1>0$ and
$L(D_1)\le u+k+1/n$ by the argument in §3 of
[the reversing jump bound](half-reversal-jump.md).
Write $S_1$ for the common additive numerator of the first pair,
so that $2^{n(A+r)}x_2=3^{na}x_1+S_1$. Each proper prefix
has exponent sum at most its length plus $nE_1$. Thus
$$
 0<S_1\le 2^{nE_1}\sum_{i=0}^{na-1}2^i3^{na-1-i}
                 < 2^{nE_1}3^{na}.
$$
Direct substitution gives
$$
           3^{na}U=D_1 S_1+2^{n(A+\omega)}x_2^2 .
$$
It follows that
$$
                        U>0,\qquad L(U)\le u+k+E_1+3/n,        \tag{5}
$$
since $u<0.054<\beta a$ and $\omega\le k$.

Set $P=D+j-Q=D-s_0+r_0-Q>0$. The integer
$$
                     I=3^{n(b-c)}x_1h_2-2^{nP}h_3^2
$$
is positive and $L(I)\le\alpha(b-c)+l+y-e+5/n$.
Indeed the ratio of its second term to its first equals $R_3/R_2$
of §2 of the reduction, still strictly between $1-2^{4-ne}$ and
$1$ for $c<b$.

The positive integer
$$
  3^{n(b-c)}h_2 U+D_1 I
     =2^{n(A+\omega)}3^{n(b-c)}x_2h_1h_2-2^{nP}D_1h_3^2
$$
is divisible by $2^{n\min(A+\omega,P)}$. By (5) it yields
$$
      \min(A+\omega,P)\lesssim
              u+k+E_1+\alpha(b-c)+y+(h-e)_+ .                \tag{6}
$$

## 4. Lower bound for $a$

Suppose $A+\omega$ attains the minimum. Using $k=d+\omega$
in (6) gives
$$
              \alpha(1-2b)\lesssim\beta a+u+y+d+(h-e)_+ .
$$
If $h\ge e$ then $\alpha(1-2b)\lesssim 2u+y+j$.
But $\alpha(1-2b)>0.2605+3.1698\delta$ and
$2u+y+j<2\delta+0.2507$ since $j<m/2$.
If $h<e$, use $u+d=u+m-r<0.1014$ and $a<0.2607$.
This gives $\alpha(1-2b)\lesssim0.585\cdot0.2607+0.1014+\delta$,
again impossible.

Hence $P<A+\omega$. Substitute $P=D+r-2e$ and
$(h-e)_+=h-e+(e-h)_+$ in (6). By (1) this gives
$$
     2a+Q+\omega+(e-h)_+\gtrsim
                   0.8427+4.1698\delta-2u-y-E_1+E_3 .         \tag{7}
$$
Here $1-b+\alpha(1-2b)>0.8427+4.1698\delta$.
Since $\omega\le(y-u)_++3/n$, we have
$2u+y+E_1+\omega\le2\delta+3/n$.
If $e\le h$ we get $2a\gtrsim0.4427+2.1698\delta$.
If $e>h$, then $e-h\le Q-m-u+\beta a+1/n$.
Use $m>0.5014-\delta+y$ and $u+E_1+\omega\le\delta+3/n$
to obtain
$$
              (2+\beta)a\gtrsim0.5441+2.1698\delta .
$$
Both estimates imply $a>0.2104+0.839\delta$.

## Scope

The bounds concern cycles with six half-turn mismatches and
$Q\le0.4$. This research manuscript awaits independent review.

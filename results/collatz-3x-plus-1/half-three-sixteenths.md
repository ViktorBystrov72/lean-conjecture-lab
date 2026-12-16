# A jump larger than three sixteenths of the odd period at six half-turn mismatches

Suppose a positive integer Collatz cycle at or above $2^{71}$ has
$q=137528045312$ odd operations and $p=217976794617$ halvings.
These are the [counts at ordinary period $355504839929$](../../ConjectureLab/CollatzHeightPeriods.lean).
Let $n=q/2=68764022656$ and write $2^{e_i}X_{i+1}=3X_i+1$ on the
odd inputs, cyclically modulo $q$.

**Theorem.** If exactly six indices satisfy $e_i\ne e_{i+n}$, then
$$
                 \Delta=\max_i |e_i-e_{i+n}|>\frac{3q}{16}.
$$

Two integer comparisons involve the correction from the same
block. In one comparison that correction has coefficient $1$ and
in the other it has coefficient $1/2$. Their difference is positive
and divisible by a large power of two. A second division then gives
a further congruence which excludes the remaining case.

## 1. The six blocks

Suppose $\Delta/n\le t=3/8$. We use the
[one-fifth theorem](half-fifth.md), the
[length comparison](half-lengths.md) and
[the middle length bound, §§1–2](half-rational.md).
All three apply for $\Delta/n\le 0.4$.

Cut just after the mismatches. In cycle order the block starts are
$x_1,x_2,x_3,y_1,y_2,y_3$ with $x_i<y_i$. Write $na,nb,nc$ for
the lengths of the three pairs of opposite blocks, and $nA,nB,nD$
for the smaller exponent sums in the pairs. Use
$$
 \begin{gathered}
 L(z)=\frac{\log_2 z}{n},\quad \alpha=\log_2 3=1+\beta,\quad
 \gamma=1-\beta,\quad 0.5849<\beta<0.585,\\
 a+b+c=1,\qquad
 (A_1,A_2,A_3)=(A,B,D)=(a+E_1,b+E_2,c+E_3),\qquad E_i\ge0,\\
 (l,u,v)=(L(x_1),L(x_2),L(x_3)),\quad h=l-E_1,\qquad
 h_i=(y_i-x_i)/2^{nA_i},\quad Z_i=L(h_i).
 \end{gathered}
$$
Each $h_i$ is a positive odd integer. The half-laps starting at
$x_i$ have exponent sums $p/2-nd_i$ with $(d_1,d_2,d_3)=(d,m,e)$.
Each $nd_i$ is a positive half-integer. Put
$$
 \begin{gathered}
 r=m-d,\quad j=m-e,\quad Q=d+e,\qquad
 0<r,j,Q\le t,\quad r+Q=m+e\le 2t,\\
 s=r-j=2e-Q,\qquad w=Q-j=2e-r .
 \end{gathered}
$$
The six exponent sums divided by $n$ are $A+r,B,D,A,B+j,D+Q$
in cycle order. Thus
$$
 \begin{aligned}
 3^{na}h_1&=2^{nB}h_2-(2^{nr}-1)x_2=y_2-2^{nr}x_2,\\
 3^{nb}h_2&=2^{n(D+j)}h_3+(2^{nj}-1)x_3=2^{nj}y_3-x_3,\\
 3^{nc}h_3&=2^{nQ}x_1-y_1 .
 \end{aligned}                                                   \tag{1}
$$

Here are the bounds used from the three earlier results. They are
also collected in [(1)–(2) of the 18.4 percent argument](half-184.md)
before the use of its smaller jump bound. For the weight $W>0.0836$
of the second pair put $C=\beta-W<0.5014$ and $F=C-W<0.4178$.
Then
$$
 \begin{aligned}
 &0.3578<b\le F,\quad a,c<b,\qquad a<0.317,\\
 &m+u+E_1+E_3<C,\quad B\ge b+u+W,\quad m\ge b+W+Z_2,\\
 &u+E_1+E_3+Z_2<F-b,\quad v\le\beta b-W,\quad
                                    e\ge 1+W-a-\alpha b,\\
 &u+r-\beta a-1/n<h\le u+r-\beta a,\quad |Z_1-u-m+\alpha a|<4/n,\\
 &|B+Z_2-u-m|<3/n,\qquad |D+Z_3-v-e|<3/n,\\
 &\min(r,j)\le v+Z_1+6/n,\quad
                 \max(d,e)\ge\alpha a-\beta b+W-u-10/n .
 \end{aligned}                                                   \tag{2}
$$
The bound including $E_3$ in the third line follows by combining
the two bounds on $m$. Let $\tau=p-q\alpha$. The
[logarithm bounds](score.md) give $0<\tau<10^{-10}$.
The total natural log correction over a lap is $\tau\ln 2$, and
$2^{-\tau/2}<y_i/(2^{nd_i}x_i)<2^{\tau/2}$.

Below, $\lesssim$ allows an additive $10^{-7}$ on the right,
and $\gtrsim$ is its reverse. In each linear comparison this
covers the errors from (2) and the explicit errors in the proof
before rounding. All such comparisons use less than $1000/n$
in total error.

If $d\ge e$, add the lower bounds for $d,e$ in (2) and use
$u\le F-b$ and $Q\le t$. This gives
$\beta a\lesssim2\beta b-0.3744$, so $a<0.196$ and $e>0.225$,
contrary to $2e\le t$. Hence $e>d$. We now have
$$
       e\gtrsim\max(1+W-a-\alpha b,\ \alpha a+\gamma b+W-F).
$$
Taking the weighted mean with weights $\alpha,1$ gives $e>0.196$
using $b<0.4178$. For $h$ use $r\ge m+e-t$ in (2) and the same
two bounds for $e$, retaining $-u$ in place of $b-F$ in the
second. Taking weights $1,\alpha$ now gives
$$
   h\gtrsim Z_2+\frac{1-b+u}{1+\alpha}+\gamma b+2W-t>0.189 .
$$
The lower bound obtained by setting $Z_2=u=0$, replacing
$\alpha,\gamma,W$ by $1.585,0.415,0.0836$ respectively, is
increasing in $b$ and exceeds $0.1891$ at $b=0.3578$.

We collect consequences for use throughout the proof.
$$
 \begin{aligned}
 &a>1-2b>0.1644,\quad m>0.4414,\quad d>0.0664,\quad
                   e<0.3086,\quad v<0.161,\\
 &0.017<s,w\le3t-2m<0.2422,\quad B-j>s,\quad
                   j\ge2m-2t\ge 2b-0.5828+2Z_2>0.1328,\\
 &j-v>0.006,\qquad j\le v+Z_1+6/n\le F+\beta b-\alpha a+10/n,\\
 &\alpha a\lesssim1.0006-1.415b-2Z_2,\qquad
       1.5849c\gtrsim0.5843-0.1699b+2Z_2,\qquad
                       c>0.3235+1.26Z_2 .
 \end{aligned}                                                   \tag{3}
$$
Indeed $s=e-d$ and $w=Q-j$, while $B-j-s=B-r>0$.
For $j-v$ use $1.415b-0.4992>0.006$.
The two bounds on $j$ give the last line using $a=1-b-c$.
In particular $D>2v$ and $c-e>0.014$.

## 2. Two integer comparisons

Define
$$
 \begin{gathered}
 P=D-w,\quad P'=D+B-m-e,\quad G=v+Z_3,\quad z=v+e-c,\\
 I=3^{n(b-c)}x_1h_2-2^{nP}h_3^2,\qquad
 T=\frac{h_1x_3+3^{n(b-a)}h_2x_2}{2^{nj}} .
 \end{gathered}
$$
Here $P>0.08$ and $P'>0.014$, since
$|P'-(D-e+u-Z_2)|<3/n$ and (3) retains the term in $Z_2$.
Both $nP$ and $nP'$ are integers. Also
$|z-Z_3-E_3|<3/n$. Identities (1) give
$$
 \begin{aligned}
 3^{nc}I&=(2^{nj}-1)x_1x_3+2^{nP}h_3y_1,\\
 3^{na}T&=2^{n(B-j)}h_2x_3-2^{ns}x_2x_3+x_2y_3 .
 \end{aligned}                                                   \tag{4}
$$
In particular $I,T$ are positive integers, using coprimality
with $2^{nj}$ for $T$. We will need
$$
 \begin{aligned}
 I-h_3x_3&=2^{nQ}I-2^{nj}h_3x_3-2^{nP}h_3^2
                       -2^{nA}3^{n(b-c)}h_1h_2,\\
 T&\equiv (1-2^{ns})h_1x_3\pmod{2^{n\min(B-j,D,r)}} .
 \end{aligned}                                                   \tag{5}
$$
The first line follows on substituting
$x_3=2^{nj}y_3-3^{nb}h_2$ and
$x_1+3^{nc}h_3=2^{nQ}x_1-2^{nA}h_1$.
For the second use $3^{na}h_1\equiv x_2$ in (4).

Let $K$ be the product of $1+1/(3X)$ over the inputs on
$x_3\to y_1$. Then $K=2^{nD}y_1/(3^{nc}x_3)$. From (1), (4),
$$
 \begin{aligned}
 \frac{2^{nw}I}{h_3x_3}
          &=\frac{1-2^{-nj}}{1-y_1/(2^{nQ}x_1)}+K,\\
 \frac{2^{nj}T}{h_1x_3}
          &=1+\frac{2^{nj}y_3/x_3-1}{y_2/x_2-2^{nr}} .
 \end{aligned}                                                   \tag{6}
$$
Both ratios are between $1.99$ and $2.01$. For the first,
$y_1/(2^{nQ}x_1)<2^{1-ne}$ and $1<K<2^\tau$.
For the second, the numerator and denominator of the fraction
divided by $2^{nm}$ are both within $10^{-8}$ of $1$ by (3) and
the half-lap estimates. Thus
$$
              L(I)\le G-w+2/n,\qquad
              L(T)\le Z_1+v-j+2/n .
$$

The first line of (5) implies $I\equiv h_3x_3\bmod 2^{n\mu}$
where $\mu=\min(A,Q,j,P)$. Since $0<I<h_3x_3$, we get $\mu\le G$.
But
$$
 G\le2v+e-D+3/n\lesssim 0.4992+0.17b-c<A .
$$
Here $e\le2t-m$ and $1.17b<0.5008$. Also $G<Q$ since
$2v<D-0.001$ and $Q>e$. Therefore
$$
        j\le G+(Q-D)_+,\qquad
        2e\ge m+D-2v-(Q-D)_+-3/n .                            \tag{7}
$$
We write $x_+=\max(x,0)$.

A useful strict separation is
$$
                          w>u+z+0.005 .                      \tag{8}
$$
Indeed $w-u-z=e-r-u-v+c$ and
$r+u+v\le0.7092-0.415b$. By (7),
$$
 2(w-u-z)\gtrsim 0.66b+3c-(0.375-c)_+-1.1676 .
$$
Set $c_0=(0.5843-0.1699b)/1.5849<0.375$.
Using (3), the right side is at least
$0.66b+4c_0-1.5426$ up to the indicated errors.
This affine function increases with $b$ and exceeds $0.014$
at $b=0.3578$, proving (8).

## 3. Keeping the correction from the common block

Consider the integers
$$
       R=2^{nP'}h_2h_3-x_2x_3,\qquad I_0=2^{nw-1}I-h_3x_3 .
$$
We claim
$$
        0<\frac{I_0}{h_3x_3}<\frac{R}{x_2x_3}
                     <2^{40-n(v-E_3)} .                      \tag{9}
$$

Let $G_+$ and $G_-$ be the sums of $\ln(1+1/(3X))$ on the
half-laps $x_3\to y_3$ and $y_2\to x_2$ respectively.
Their exponent sums are $p/2-ne$ and $p/2+nm$. Consequently
$$
       1+\frac{R}{x_2x_3}
          =(1-x_2/y_2)(1-x_3/y_3)\exp(G_+-G_-) .
$$
On $x_3\to y_1$ every input has normalized log at least $v-E_3$.
On $y_1\to y_2\to y_3$ the two bounds are $a,b$, and on
$y_2\to y_3\to x_1\to x_2$ they are $b,c,h$.
In fact the exponent excess over length on any proper prefix
of block $i$ is at most $nE_i$, since the two copies differ
only at the last exponent. Also $L(y_i)\ge A_i$.
Thus $v-E_3\ge c-e-3/n>0.014$ and
$$
 \begin{gathered}
      \frac1{3x_3}\le K-1\le (2q/3)2^{-n(v-E_3)},\\
      0<G_+-\ln K,\ G_-\le(q/3)2^{-0.164n}.
 \end{gathered}
$$
For the first lower bound we used just the first input.
Since $q<2^{38}$, $x_i/y_i<2^{1-nd_i}$ and $m,e>0.196$,
the product formula and (6) give
$$
 \begin{aligned}
 \left|\frac{R}{x_2x_3}-(K-1)\right|&<2^{45-0.164n},\\
 \left|\frac{I_0}{h_3x_3}-\frac{K-1}{2}\right|
                                   &<2^{3-n\min(j,e)} .
 \end{aligned}
$$
Here one may use $|\exp(y)-1|\le2|y|$ for $|y|\le1/2$.
Each error is smaller than $(K-1)/8$ by (3), which proves (9).
In particular
$$
                L(R)\le u+E_3+40/n,\qquad
                L(I_0)\le z+43/n .                            \tag{10}
$$

Now
$$
          0<h_3R-x_2 I_0
            =2^{nP'}h_2h_3^2-2^{nw-1}x_2 I .
$$
This integer has normalized log at most $u+z+43/n$ by (10)
and is divisible by $2^{\min(nP',nw-1)}$. By (8),
$$
        P'\le u+z+43/n,\qquad w>P'+1/n,\qquad
                       2(c-e)+E_3\le v+Z_2+46/n .            \tag{11}
$$
The last inequality follows by substituting $P',z$.
In particular the quotient
$$
             M=\frac{h_3R-x_2 I_0}{2^{nP'}}
                 =h_2h_3^2-2^{n(w-P')-1}x_2 I                \tag{12}
$$
is a positive integer of normalized log at most $u+z-P'+43/n$.

## 4. The larger values of $w$

By (5) the positive integer $I+I_0$ is divisible by
$2^{\min(nw-1,n\mu)}$. Since $A,Q>G\ge\mu$, (6), (10) give
$$
               \min(w,j,P)\le\max(G-w,z)+45/n .             \tag{13}
$$

Suppose $w\ge v-E_3$. Then $G-w\le z+3/n$. By (8) and
$j>v>z+0.014$ we must have $P\le z+48/n$. Inserting
$P=D-w$ gives
$$
      3e\gtrsim2c+E_3+r-v,\quad
      2e\gtrsim2c+m-t-v,\quad 2c+3m-v\lesssim5t .
$$
Here $r\ge m+e-t$ and $m+e\le2t$.
Hence $2c+2.415b\lesssim1.5406$, so
$$
             a\gtrsim0.2297+0.2075b>0.3039,\qquad
                         Z_1<0.020 .
$$
We also have $s=2e-Q\gtrsim2c+m-2t-v>0.17$ by (3).
On the other hand (5) and the definition of $R$ give
$$
            h_1R+x_2T\equiv0\pmod{2^{n\min(P',s)}} ,
$$
since $B-j,D,r>s$. This is a positive integer. The upper bounds
for $L(T),L(R)$ and $v<j$ imply
$$
          \min(P',s)\le Z_1+u+E_3+42/n<0.081 .
$$
Thus $P'$ realizes this minimum. Substituting
$P'=c+E_3+B-m-e$, $B\ge b+u+W$ and
$Z_1\le u+m-\alpha a+4/n$ gives
$$
        1+\beta a+W\le(m+e)+(u+m)+46/n,\qquad
                             \beta a\lesssim0.1678 .
$$
This contradicts $a>0.3039$.

## 5. The smaller values of $w$

It remains to consider $w<v-E_3$. Then $P=D-w>w$ and $j>w$
since $D>2v$ and $j>v$. In particular $A,Q\ge\mu>w$.
From (13) and $z\le G-w+3/n$,
$$
             2w\le G+48/n,\qquad
                 3e\le2r+2v-D+51/n<2r,\qquad e<0.25 .       \tag{14}
$$
Divide the sum in (13) to form the positive integer
$$
          L_0=\frac{I+I_0}{2^{nw-1}},\qquad
                         L(L_0)\le G-2w+48/n .
$$
The first identity in (5) yields
$$
      I-L_0=\frac{h_3x_3-I}{2^{nw-1}}
        \equiv 2^{n(P-w)+1}h_3^2
                   \pmod {2^{n(\min(j,A,Q)-w)+1}} .
$$
Also $I+I_0\equiv0\bmod 2^{nw-1}$, and (12) gives
$M\equiv h_2h_3^2\bmod 2^{n(w-P')-1}$. Combining the three
congruences gives
$$
 \begin{gathered}
       h_2(I_0+L_0)+2^{n(P-w)+1}M\equiv0\pmod{2^{n\Lambda-1}},\\
              \Lambda=\min(w,j-w,A-w,Q-w,P-P') .
 \end{gathered}                                                  \tag{15}
$$
All summands are positive. Applying the bounds in (10), (12)
and the bound for $L(L_0)$ gives
$$
       \Lambda\le\max(Z_2+z,\ Z_2+G-2w,\ P-w+u+z-P')+53/n .
$$

Put $Y=Z_2+v-c+r-w$. The last entry of this maximum is within
$3/n$ of $Y$, by the definition of $P'$. The first entry is
smaller than $Y$ since $Y-Z_2-z=2r-3e>0$ by (14).
For the second, $Y-Z_2-G+2w\ge e+E_3-v-3/n>0$.
We conclude $\Lambda\le Y+56/n$.

In fact every entry of the minimum in (15) exceeds $Y+0.004$.
To check this, first use $w=2e-r$ and (11) to get
$$
 \begin{aligned}
  w-Y&\ge 5c-3(v+Z_2)-3r-92/n\\
     &> 5\cdot0.3235-3\cdot0.161-3\cdot0.375-92/n>0.009 .
 \end{aligned}
$$
Here we used the coefficient $1.26$ of $Z_2$ in (3).
Next,
$$
 \begin{aligned}
  j-w-Y&\ge b+W-e-v+c-r
                     >0.415b+0.1672-0.25+0.3235-0.375>0.014,\\
  A-w-Y&\ge 1-b-v-Z_2-r
                     >1-0.4178-0.161-0.375>0.046,\\
  P-P'-Y&\ge e-u-v+c-r-3/n=w-u-z-3/n>0.004 .
 \end{aligned}
$$
These use (2), (3), (8) and (14). Finally $Q>j$.
This contradicts (15) and proves the theorem.

## Scope

This strengthens the [18.4 percent bound](half-184.md) under
the same cycle and mismatch hypotheses. It uses only the length
bound from [the rational approximation argument](half-rational.md).
No continued fraction test is assumed. For the earlier integer
comparisons and sources see [the eighteen percent argument](half-eighteen.md).
This research manuscript awaits independent review. It leaves
the existence of a cycle at this period open.

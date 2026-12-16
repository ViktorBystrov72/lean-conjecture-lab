# A jump larger than one fifth of the odd period at six half-turn mismatches

Suppose a positive integer Collatz cycle at or above $2^{71}$ has
$q=137528045312$ odd operations and $p=217976794617$ halvings.
These are the [counts at ordinary period $355504839929$](../../ConjectureLab/CollatzHeightPeriods.lean).
Let $n=q/2=68764022656$. Write $2^{e_i}X_{i+1}=3X_i+1$ on the
odd inputs, cyclically modulo $q$.

**Theorem.** If exactly six indices satisfy $e_i\ne e_{i+n}$, then
$$
                \Delta=\max_i |e_i-e_{i+n}|>\frac q5 .
$$

The [one-fifth reduction](half-fifth.md) and two later length
estimates describe the three pairs of blocks under the assumption
$\Delta\le q/5$. We show that those blocks cannot coexist.
The proof uses the common correction introduced in the
[three-sixteenths argument](half-three-sixteenths.md). A further
comparison uses a square of the ratio $(y_2-x_2)/x_2$ to retain
the sign of the difference between two products. We give the
details for the full range $\Delta/n\le 0.4$.

## 1. Input bounds

Suppose $\Delta/n\le t=0.4$. Use the
[one-fifth reduction](half-fifth.md), the
[comparison of lengths](half-lengths.md) and the
[lower bound on the middle length, §§1–2](half-rational.md).

Cut immediately after the six mismatches. In cyclic order the
block starts are $x_1,x_2,x_3,y_1,y_2,y_3$, with $x_i<y_i$.
Write $na,nb,nc$ for the three lengths in each half and $nA,nB,nD$
for the smaller exponent sums of the three pairs. Put
$$
 \begin{gathered}
 L(z)=\frac{\log_2 z}{n},\qquad \alpha=\log_2 3=1+\beta,\qquad
 \gamma=1-\beta,\qquad 0.5849<\beta<0.585,\\
 a+b+c=1,\qquad
 (A_1,A_2,A_3)=(A,B,D)=(a+E_1,b+E_2,c+E_3),\quad E_i\ge0,\\
 (l,u,v)=(L(x_1),L(x_2),L(x_3)),\qquad h=l-E_1,\qquad
 h_i=(y_i-x_i)/2^{nA_i},\quad Z_i=L(h_i).
 \end{gathered}
$$
Each $h_i$ is a positive odd integer. The exponent sums over $n$
steps starting at $x_i$ are $p/2-nd_i$, with
$(d_1,d_2,d_3)=(d,m,e)$. Each $nd_i$ is a positive half-integer.
Define
$$
 \begin{gathered}
 r=m-d,\quad j=m-e,\quad Q=d+e,\qquad
 0<r,j,Q\le t,\qquad r+Q=m+e\le2t,\\
 s=r-j=2e-Q,\qquad w=Q-j=2e-r .
 \end{gathered}
$$
The six exponent sums divided by $n$ are $A+r,B,D,A,B+j,D+Q$
in cyclic order. The paired differences satisfy
$$
 \begin{aligned}
 3^{na}h_1&=2^{nB}h_2-(2^{nr}-1)x_2=y_2-2^{nr}x_2,\\
 3^{nb}h_2&=2^{n(D+j)}h_3+(2^{nj}-1)x_3=2^{nj}y_3-x_3,\\
 3^{nc}h_3&=2^{nQ}x_1-y_1 .
 \end{aligned}                                                   \tag{1}
$$

For the weight $W>0.0836$ of pair 2 set $C=\beta-W<0.5014$
and $F=C-W<0.4178$. We use the following input bounds, from
[(1)–(3) of the length comparison](half-lengths.md) and
[(6) and §2 of the middle length argument](half-rational.md).
$$
 \begin{aligned}
 &0.3578<b\le F,\quad a,c<b,\qquad a<0.317,\\
 &m+u+E_1+E_3<C,\qquad B\ge b+u+W,\qquad m\ge b+W+Z_2,\\
 &v\le\beta b-W,\qquad e\ge1+W-a-\alpha b,\\
 &u+r-\beta a-1/n<h\le u+r-\beta a,\qquad
                                 |Z_1-u-m+\alpha a|<4/n,\\
 &|B+Z_2-u-m|<3/n,\qquad |D+Z_3-v-e|<3/n,\\
 &\min(r,j)\le v+Z_1+6/n,\quad
                 \max(d,e)\ge\alpha a-\beta b+W-u-10/n .
 \end{aligned}                                                   \tag{2}
$$
By the [logarithm bounds](score.md), $0<\tau=p-q\alpha<10^{-10}$.
The total natural log correction over a lap is $\tau\ln 2$ and
$2^{-\tau/2}<y_i/(2^{nd_i}x_i)<2^{\tau/2}$. In particular
$|v-u-\alpha b+B|<1/n$ along $x_2\to x_3$, so
$|m+v-\alpha b-Z_2|<4/n$.

For brevity put $y=Z_2$, $\delta=0.4178-b$ and $f=\max(u,y)$.
Combining the two bounds for $m$ gives
$$
 \begin{aligned}
 &0<\delta<0.060,\quad u+E_1+E_3+y<\delta,\quad
             m>0.5014-\delta+y,\quad v<0.160813-0.585\delta,\\
 &a>1-2b>0.1644,\quad d>0.0414,\quad j>0.0828,\quad B>r,\\
 &s,w\le1.2-2m<1.0328-2b,\qquad D-\max(s,w)>0.008 .
 \end{aligned}                                                   \tag{3}
$$
For the last bound use $c>0.683-b$.

We write $\lesssim$ for $\le$ allowing $10^{-7}$ on the
right, and $\gtrsim$ for the reverse comparison. These symbols
allow for the original errors before decimal rounding. The linear
comparisons below use less than $2000/n<10^{-7}$ in total error
each. All strict decimal bounds leave room for those errors.

## 2. The order of the imbalances

Put
$$
 \begin{gathered}
 P=D-w,\qquad G=v+Z_3,\qquad z=v+e-c,\qquad
                       |z-Z_3-E_3|<3/n,\\
 I=3^{n(b-c)}x_1h_2-2^{nP}h_3^2 .
 \end{gathered}
$$
This is a positive integer. Indeed (1) gives
$$
 \begin{aligned}
 3^{nc}I&=(2^{nj}-1)x_1x_3+2^{nP}h_3y_1,\\
 I-h_3x_3&=2^{nQ}I-2^{nj}h_3x_3-2^{nP}h_3^2
                       -2^{nA}3^{n(b-c)}h_1h_2 .
 \end{aligned}                                                   \tag{4}
$$
The second identity follows by substituting
$x_3=2^{nj}y_3-3^{nb}h_2$ and
$x_1+3^{nc}h_3=2^{nQ}x_1-2^{nA}h_1$.
Let $K$ be the product of $1+1/(3X)$ on $x_3\to y_1$.
Then $K=2^{nD}y_1/(3^{nc}x_3)$, and the first identity gives
$$
 \frac{2^{nw}I}{h_3x_3}
       =\frac{1-2^{-nj}}{1-y_1/(2^{nQ}x_1)}+K .              \tag{5}
$$
For $e>0.18$ this ratio lies between $1.99$ and $2.01$ by
$y_1/(2^{nQ}x_1)<2^{1-ne}$, $j>0.0828$ and $1<K<2^\tau$.
In particular $L(I)\le G-w+2/n$. Put $\mu=\min(A,Q,j,P)$.
By (4), $I\equiv h_3x_3\bmod 2^{n\mu}$.

Suppose $d\ge e$. Adding the two lower bounds for $d,e$ in
(2) and using $u\le F-b$ gives
$\beta a\lesssim2\beta b-0.3494$. Hence $a<0.2384$ and
$b>0.399$ by $a>1-2b$. Thus $c>0.3438$ and
$0.1829<e\le0.2$ by (2) and $2e\le Q$.
It follows that $r<0.3185$, $j>0.2826$ and
$0.047<w<0.1174$. Now $0<I<h_3x_3$ by (5), giving $\mu\le G$.
Yet $G\le2v+e-D+3/n<0.179$, while $P>0.226$, $Q>0.36$ and
$A-G\ge1-b-2v-e-3/n>0.06$. This is impossible.

Thus $e>d$, so $s>0$. Using both lower bounds for $e$ in (2)
gives
$$
           e\gtrsim\max(1+W-a-\alpha b,\ \alpha a+\gamma b+W-F).
$$
Taking the weighted mean with weights $\alpha,1$ gives $e>0.196$
since $b<0.4178$. Also $r\ge m+e-t$. Use the two bounds for
$e$ before replacing $-u$ by $b-F$, this time with weights
$1,\alpha$, in the lower bound for $h$ in (2). We obtain
$$
          h\gtrsim y+\frac{1-b+u}{1+\alpha}+\gamma b+2W-t>0.164 .
$$
The last inequality follows already at $b=0.3578$ and increases
with $b$ after setting $u=y=0$, $\alpha=1.585$, $\gamma=0.415$.

## 3. Separation of the exponents

Define
$$
            T=\frac{h_1x_3+3^{n(b-a)}h_2x_2}{2^{nj}},
                     \qquad V=Z_1+v .
$$
It is a positive integer by (1), since
$$
 \begin{aligned}
  3^{na}T&=2^{n(B-j)}h_2x_3-2^{ns}x_2x_3+x_2y_3,\\
  T&\equiv(1-2^{ns})h_1x_3\pmod{2^{n\min(B-j,D,r)}} .
 \end{aligned}                                                   \tag{6}
$$
For the congruence use $3^{na}h_1\equiv x_2$ modulo the same
power of two. The ratio
$$
     \frac{2^{nj}T}{h_1x_3}
       =1+\frac{2^{nj}y_3/x_3-1}{y_2/x_2-2^{nr}}
$$
is between $1.99$ and $2.01$ by the half-lap bounds and
$d>0.0414$. In particular $L(T)\le V-j+2/n$.
Since $0<T<h_1x_3$ and $B-j,D,r>s$, (6) gives $s\le V$.

We claim
$$
           e<0.328,\quad j>v+0.001,\quad w>0.01,\quad
                              w>u+z+0.002 .                  \tag{7}
$$
First $L(I)\ge0$ gives $e\lesssim0.2328+1.17b-c$ by (5),
and $s\le V$ gives $2e\lesssim0.8178+0.585b-\alpha a$.
Eliminating $a$ yields
$$
          3.5849e\lesssim4.0245b-0.3982 .
$$
For $b\le0.389$ this gives $e<0.326$ and
$j-v\ge0.415b+0.1672-e>0.002$ by taking the endpoint in
the resulting affine bounds. For $b\ge0.389$ use
$e\le0.7164-b$ and $j-v\ge1.415b-0.5492>0.001$.

Suppose $w\le0.01$. Then $e\le0.205$, $j>0.236$ and
$\alpha a\lesssim e+u+v\le0.5392-0.415b$ by $j\le V+6/n$.
Consequently $c>0.351$ using $b<0.4178$.
The ratio in (5) exceeds $2$ since $j>e+0.03$.
Thus $I\ne h_3x_3$, as $nw$ is integral and the ratio is below
$2.01$. Since $w> -0.008$, the congruence in (4) implies
$\mu<G+0.009$. This is impossible by
$G\le 2v+e-D+3/n<0.177$, $P>0.341$, $Q>0.196$ and
$A-G\ge1-b-2v-e-3/n>0.055$.

We now have $0<I<h_3x_3$ and $\mu\le G$.
Suppose $w\le u+z+0.002$, so $e\le r+u+v-c+0.002$.
Together with $\alpha a\lesssim e+u+v$ this gives
$\beta a\lesssim0.0704+0.17b$, using
$u+v\le0.3342-0.415b$. Hence $a<0.242$,
$b>0.379$, $c>0.758-b>0.340$ and $e<0.24$.
It follows that $G<\min(A,Q)$ by $2v<D$ and $2v+e<1-b$.
Therefore $j\le G+(Q-D)_+$, where $x_+=\max(x,0)$, and
$$
              2e\ge m+D-2v-(Q-D)_+-3/n .
$$
Combining this with $e\le0.7362-0.415b-c$ gives
$0.66b+3c-(0.4-c)_+\lesssim1.2216$.
Replacing $c$ by $0.758-b<0.4$ gives
$3.032-3.34b\lesssim1.6216$, contrary to $b<0.4178$.
This proves (7).

## 4. A common correction

Set
$$
   P'=D+B-m-e,\qquad R=2^{nP'}h_2h_3-x_2x_3,\qquad
                       I_0=2^{nw-1}I-h_3x_3 .
$$
Here $nP'$ is an integer of either sign. We treat $R$ as a
rational number. We have
$$
              0<\frac{I_0}{h_3x_3}<\frac{R}{x_2x_3}
                           < 2^{40-n(v-E_3)} .                \tag{8}
$$

Indeed, let $G_+,G_-$ be the sums of $\ln(1+1/(3X))$ over
$x_3\to y_3$ and $y_2\to x_2$ respectively. Their exponent sums
are $p/2-ne$ and $p/2+nm$. Multiplying the half-lap relations gives
$$
   1+\frac{R}{x_2x_3}
       =(1-x_2/y_2)(1-x_3/y_3)\exp(G_+-G_-) .
$$
The normalized input logs in the successive blocks along
$x_3\to y_1\to y_2\to y_3$ are at least $v-E_3,a,b$.
Along $y_2\to y_3\to x_1\to x_2$ they are at least $b,c,h$.
For each block $i$ the excess of the exponent sum over length
in any proper prefix is bounded by $nE_i$, as the two copies
differ only at the last exponent. Also $L(y_i)\ge A_i$.
Hence
$$
 \begin{gathered}
    \frac{1}{3x_3}\le K-1\le(2q/3)2^{-n(v-E_3)},\\
    0<G_+-\ln K,\ G_-\le(q/3)2^{-0.164n}.
 \end{gathered}
$$
Here $c>0.265$ by (2) and the first lower bound uses just
the first input. Since $q<2^{38}$ and $m,e>0.196$, the
product formula and (5) give
$$
 \begin{aligned}
  \left|\frac{R}{x_2x_3}-(K-1)\right|&<2^{45-0.164n},\\
  \left|\frac{I_0}{h_3x_3}-\frac{K-1}{2}\right|
                                &<2^{3-n\min(e,j)} .
 \end{aligned}
$$
One may use $|\exp(y')-1|\le2|y'|$ for $|y'|\le1/2$.
Both errors are below $(K-1)/8$ by (3) and (7), proving (8).
In particular
$$
             L(R)\le u+E_3+40/n,\qquad L(I_0)\le z+43/n .
$$

The positive difference
$$
       h_3R-x_2 I_0=2^{nP'}h_2h_3^2-2^{nw-1}x_2 I
$$
has normalized log at most $u+z+43/n$. Dividing it by
$2^{\min(nP',nw-1)}$ gives a positive integer even for $P'<0$.
By (7),
$$
 \begin{aligned}
 &P'\le u+z+43/n,\qquad w>P'+1/n,\qquad
                      2(c-e)+E_3\le v+y+46/n,\\
 &M=h_2h_3^2-2^{n(w-P')-1}x_2 I\ \in\mathbb Z_{>0},
                    \qquad L(M)\le u+z-P'+43/n .
 \end{aligned}                                                   \tag{9}
$$
The third inequality uses $|P'-(D-e+u-y)|<3/n$.
We will also use
$$
                \min(w,A,Q,j,P)\le\max(G-w,z)+45/n .        \tag{10}
$$
Indeed $I+I_0$ is positive and divisible by
$2^{\min(nw-1,n\mu)}$ by (4).

## 5. Two further bounds from the quotient $T$

Define the integers
$$
 \begin{gathered}
     p_1=2^{2n(B-m)_+}h_2^2,\qquad
     p_2=2^{2n(m-B)_+}x_2^2,\qquad p_* = p_1+p_2,\\
     N=p_1\,3^{n(b-a)}h_2x_2-p_2h_1x_3
                        =2^{nj}p_1 T-p_*h_1x_3 .
 \end{gathered}
$$
Each of $p_1,p_2$ has normalized log at most $2f+6/n$ by (2).
Writing $U_i=(y_i-x_i)/x_i$, the ratio of the two terms in
the first expression for $N$ is
$$
  \frac{U_2^2}{2^{2nm}}\frac{2^{nj}y_3/x_3-1}{y_2/x_2-2^{nr}}
    =\left(1+\frac{R}{x_2x_3}\right)
       \frac{1+(1-2^{-nj})/U_3}{1-(2^{nr}-1)/U_2}.
$$
This identity uses $U_2U_3=2^{n(m+e)}(1+R/(x_2x_3))$.
The square in the first expression is important because the
two half-lap relations have opposite signs for the contribution
of $\tau$. The ratio exceeds $1$ and its excess is bounded by
$2^{45-n\min(v-E_3,d)}$, using (8), $e>v$, $U_2>2^{nm-2}$
and $U_3>2^{ne-2}$. Consequently
$$
              N>0,\qquad
              L(N)\le2f+Z_1+\max(E_3,v-d)+51/n .
$$

By (6), $N+p_*T$ is divisible by $2^{n\min(j,s)}$, while
$N+p_*(1+2^{ns})T$ is divisible by $2^{n\min(j,2s,B-j,D)}$.
For the second modulus use $(1+2^{ns})(1-2^{ns})=1-2^{2ns}$
and $r>j$. Both integers are positive. Using $d<j$ since $Q<m$,
and $s-j+d=2e-m$, we obtain
$$
 \begin{aligned}
   \min(j,s)&\le 2f+Z_1+\max(E_3,v-d)+55/n,\\
   \min(j,2s,B-j,D)&\le
      2f+Z_1+\max(E_3,v-d+(2e-m)_+)+55/n .
 \end{aligned}                                                   \tag{11}
$$

One more comparison will be used when $s\ge j$. The quotient
$T_s=(h_1x_3-T)/2^{ns}$ is a positive integer by (6). Moreover
$$
   3^{na}T_s=(2^{n(B-s)}-2^{n(B-r)})h_2x_3+
              (1-2^{nj})x_2x_3-2^{n(D-s)}x_2h_3 .
$$
Thus $T_s\equiv T\bmod 2^{n\min(s,j,B-r,D-s)}$. For $s\ge j$
we have $T_s<2^{-nj}h_1x_3<T$, so
$$
                  \min(j,B-r,D-s)\le V-j+2/n .             \tag{12}
$$

## 6. Excluding $w\ge v-E_3$

Here $G-w\le z+3/n$. In (10) only $P$ can be as small as
$z+48/n$. For $w$ use (7), for $A$ use
$A-z\ge1-b-v-e\ge0.2836-v$, and $Q-z=d+c-v>0.14$.
For $j$ use $j>v+0.001$ when $a<0.28$, since
$c-e\ge0.2836-a$. When $a\ge0.28$, use
$2e\lesssim0.8178+0.585b-\alpha a$ from §3, giving
$j-z\gtrsim0.3494-1.17b+\beta a>0.024$.

It follows that $P\le z+48/n$. As $r\ge m+e-0.4$, we get
$$
 \begin{aligned}
   3e&\gtrsim2c+r-v+E_3,\qquad
   2e\gtrsim2c+m-0.4-v+E_3,\\
   a&\gtrsim0.1672+0.2075b,\qquad
                  0.4151a+2.17b\gtrsim0.9494,\quad b>0.376 .
 \end{aligned}                                                   \tag{13}
$$
For the lower bound on $a$ use $m+e\le0.8$ to obtain
$2c+2.415b\lesssim1.6656$. For the other bound use
$2e\le0.4+V$ to obtain $2c+\alpha a\lesssim0.8+u+2v$.
Now $a<0.317$ gives the bound on $b$.

### 6.1. Restricting the lengths

We first prove that the first line of (11) requires
$$
                         j\lesssim2f+Z_1+v-d .                \tag{14}
$$
Indeed, if $s\lesssim2f+Z_1+E_3$, (13) and $2e\le0.4+s$ give
$$
      0.8658-1.585b-0.4151a\lesssim2f\le0.8356-2b ,
$$
contrary to $a<b$. If $s\lesssim2f+Z_1+v-d$, then
$e\lesssim2f+C-\alpha a+v$. Combining with (13) gives
$$
       2\beta a\lesssim-0.9316+2.755b+4f .
$$
After substituting the lower bound on $a$ and $f\le0.4178-b$,
this would give $1.127\lesssim1.6712-1.487b$, impossible for
$b>0.376$.

Finally, if $j\lesssim2f+Z_1+E_3$ and $v-d\le E_3$, then
$\alpha a\lesssim e+u+E_3+2f\le0.328+3\delta$.
But $e\le0.4-v+E_3$ gives $2c+m+v\lesssim1.2+E_3$ by (13).
Since $m+v\ge\alpha b+y-4/n$, this gives
$a\gtrsim0.1911+0.29245b$. The two bounds are incompatible
for $b>0.376$. This proves (14).

Use (14) in the form $\alpha a\lesssim u+s+v+2f$.
By $s\le V$ we get $2\alpha a\lesssim C+u+2v+2f$.
Using also $s<1.0328-2b-2y$ as an alternative yields
$$
           1.5849a\lesssim
                \min(0.7938-0.915b,\ 2.2026-4.415b).         \tag{15}
$$
Together with $0.4151a+2.17b\gtrsim0.9494$ the first bound
gives $b>0.383$. Also $6c-0.755b>1.669$.
For the latter use the first bound up to $b=0.4025$ and the
second above it. The resulting lower bounds decrease and increase
respectively, and both give $c>0.3289$ at that endpoint.
Thus
$$
             6c+m-3v\ge6c-0.755b+0.3344>2.003 .
$$
Now (13) implies $3e>m+0.4$, so $s\ge2e-0.4>j$.

Apply (12). By (13),
$V\lesssim0.4178+0.585b-\alpha a<0.261$, whereas
$2j\ge4b-1.2656>0.266$. Moreover
$$
        D-s-(V-j)\gtrsim2.415b+0.5849a-1.0834>0.003 .
$$
For this use $j\ge2b-0.6328$, $s\le1.0328-2b$.
The last inequality uses $a\gtrsim(0.9494-2.17b)/0.4151$
for $b\le0.390$ and $a\gtrsim0.1672+0.2075b$ for
$b\ge0.390$. The minimum in (12) must therefore be $B-r$.
Using $B-r\ge u+d-y-3/n$ gives
$$
 \begin{aligned}
       \alpha a&\lesssim s+v+y\le0.9492-1.415b-y,\\
       0.389&<b<0.393,\qquad 0.247<a<0.252,\qquad c>0.355,\\
       y&<0.007,\qquad v<0.147,\qquad u<0.029 .
 \end{aligned}                                                   \tag{16}
$$
For the endpoints on $b$ combine the first line with each
of the two lower bounds for $a$ in (13).

### 6.2. Increasing the power of two

By (13) and (16),
$$
 \begin{gathered}
  m>0.4726,\quad e>0.3178,\quad 0.1452<j<0.1836,\qquad
  w>0.2356,\quad P>0.100,\quad D-P'>0.288,\\
                G<0.267,\qquad Y=y+v-c+r<0.199 .
 \end{gathered}
$$
Here $G\le2v+e-D+3/n$ and $e<0.328$. The positive integer
$$
               J=h_2\big((1+2^{nj})I+I_0\big)+2^{nP}M
$$
is divisible by $2^{n\lambda-1}$ for
$$
               \lambda=\min(w,A,Q,2j,j+P,D-P') .
$$
Indeed (4) gives $I+I_0=2^{nw-1}I+(I-h_3x_3)$.
The term $-2^{nj}h_3x_3$ in (4) is paired with $2^{nj}I$,
and $-2^{nP}h_2h_3^2$ is paired with $2^{nP}M$ by (9).
The remaining power from this last pair has exponent
$n(P+w-P')-1=n(D-P')-1$.

By (9), $L(2^{nP}M)\le Y+46/n$.
Also $y+z<Y$ since $r-e=m-Q>0$. Thus
$$
         \lambda\le \max(Y,\ j+y+G-w)+50/n<0.223 .
$$
Yet all six entries defining $\lambda$ exceed $0.235$.
This excludes $w\ge v-E_3$.

## 7. Excluding $w<v-E_3$

### 7.1. The length of the third pair

First we show
$$
                     c>0.3224+0.4\delta+0.32y .              \tag{17}
$$
Consider the first line of (11). If $\min(j,s)\lesssim
2f+Z_1+v-d$, then
$$
                    2\alpha a\lesssim C+u+2v+2f .
$$
For $j$ this is the same argument as in (14)–(15).
For $s$ use $e\lesssim2f+Z_1+v$ and $\alpha a\lesssim e+u+v$.
As $a+c=0.5822+\delta$ and $v<0.160813-0.585\delta$, this gives
$$
                  c\gtrsim0.3225+1.369\delta-0.316(u+2f).
$$
If $s\lesssim2f+Z_1+E_3$, use
$2e\lesssim0.4+C-\alpha a+2f$ to obtain
$$
  3\alpha a\lesssim0.4+C+2v+2u+2f,\qquad
                  c\gtrsim0.3248+1.246\delta-0.421(u+f).
$$
Both lower bounds imply (17), by using $u\le\delta-y$ for
$f=u$ and for $f=y$ separately. Finally,
$j\lesssim2f+Z_1+E_3$ implies
$\alpha a\lesssim e+u+E_3+2f\le0.2805+3\delta-y$,
since $2e=r+w<0.4+v$. This gives
$c\gtrsim0.4052-0.893\delta+0.63y$, also sufficient for
$\delta<0.060$.

In particular $D>2v+0.0007$, so $P>w$.
Also $A,j,Q>w$ by (3), (7). With $z\le G-w+3/n$,
(10) now gives
$$
           2w\le G+48/n,\qquad
             3e\le2r+2v-D+51/n<2r,\qquad e<0.2667 .          \tag{18}
$$

### 7.2. A second quotient

By (4) the sum $I+I_0$ is divisible by $2^{nw-1}$.
Define the positive integer
$$
        L_0=\frac{I+I_0}{2^{nw-1}},\qquad
                          L(L_0)\le G-2w+48/n .
$$
The bound follows from $L(I)\le G-w+2/n$,
$L(I_0)\le z+43/n$ and $z\le G-w+3/n$.
By (4),
$$
       I-L_0=\frac{h_3x_3-I}{2^{nw-1}}
         \equiv2^{n(P-w)+1}h_3^2
                    \pmod{2^{n(\min(j,A,Q)-w)+1}} .
$$
Combining this with $I+I_0\equiv0\bmod 2^{nw-1}$ and
$M\equiv h_2h_3^2\bmod 2^{n(w-P')-1}$ from (9) gives
$$
 \begin{gathered}
          h_2(I_0+L_0)+2^{n(P-w)+1}M
                           \equiv0\pmod{2^{n\Lambda-1}},\\
                   \Lambda=\min(w,j-w,A-w,Q-w,P-P') .
 \end{gathered}
$$
All terms on the left are positive. Hence
$$
        \Lambda\le\max(y+z,\ y+G-2w,\ P-w+u+z-P')+53/n .
$$
With $Y=y+v-c+r$ as in §6, the last entry is within $3/n$
of $Y-w$. The first entry is smaller than $Y-w$ since
$Y-w-y-z=2r-3e>0$. For the second,
$Y+w-y-G\ge e+E_3-v-3/n>0$.

It follows that $\Lambda\le Y-w+56/n$.
But $A-Y\ge1-b-v-y-r>0.021$ and
$P-P'-(Y-w)\ge w-u-z-3/n>0.001$ by (7).
Since $Q>j$, only the following alternatives remain.
$$
            \text{(i)}\quad 4e\lesssim3r+v+y-c,\qquad
            \text{(ii)}\quad j\lesssim Y .                   \tag{19}
$$

### 7.3. The final bounds on $T$

We record the consequences of each alternative.

* In (i), (9) gives $5c\lesssim3(r+v+y)$, whence
  $c<0.3367-0.351\delta+0.6y$. Comparing with (17) gives
  $0.751\delta<0.0143+0.28y$ and $\delta<0.031$.
  Moreover $r\gtrsim5c/3-v-y>0.375$ by (17).
  Substituting (17) into (i) gives
  $e<0.2597-0.246\delta+0.17y$. Hence
  $j>0.2417-0.754\delta+0.83y>0.218$ and
  $(2e-m)_+\le0.018+0.508\delta$.
* In (ii) we have $e\gtrsim c+0.415b-0.2328$.
  Together with (18) this gives
  $4c\lesssim1.3312-0.075b$, so $c<0.325+0.019\delta$.
  By (17), $\delta<0.008$.
  Thus $c<0.3367-0.351\delta+0.6y$ here too.
  Now $r\gtrsim0.415b+0.1672+c-e>0.395$ by (17)–(18).
  Also $j>0.2347-\delta>0.226$ and
  $(2e-m)_+\le0.032+\delta$.

In both cases $a>0.2455+1.351\delta-0.6y$.
Consequently
$$
 \begin{aligned}
 \alpha a-u-v-2f
       &>0.228+2.726\delta-0.951y-u-2f
                                  \ \ge\ 0.228-0.275\delta,\\
 C-\alpha a+2f &<0.138 .
 \end{aligned}
$$
For the first line use $u+y\le\delta$ separately for $f=u$ and
$f=y$. For the second use $y,f\le\delta<0.031$.
The right side of the second inequality of (11) is at most
$$
     \max(C-\alpha a+2f,\ r-(\alpha a-u-v-2f)+(2e-m)_+)+59/n .
$$
Its second entry before adding $59/n$ is less than
$0.190+0.783\delta$ in (i) and $0.204+1.275\delta$ in (ii).
Using the respective bounds on $\delta$, (11) therefore implies
$$
                        \min(j,2s,B-j,D)<0.215 .
$$
However (9), (17) give
$e>0.2418+0.6925\delta-0.18y$.
Thus $2s=2(e+r-m)>0.230$ and
$B-j\ge e+u-y-3/n>0.226$. We already have $D>0.322$ and
$j>0.218$. This is the final contradiction.

## Consequences and scope

By the [lower bound of six mismatches](half-turn.md), a cycle
at these counts with $\Delta\le q/5$ must have at least eight
mismatches at the half-turn. The mismatch count is even because
the indices are paired. In particular, six mismatches force some
exponent to exceed $q/5+1$ since every exponent is at least one.

The proof uses the [one-fifth reduction](half-fifth.md),
[the length comparison](half-lengths.md),
[the middle length estimate](half-rational.md) and their
[logarithm and reciprocal estimates](score.md). The earlier
[18.4 percent](half-184.md) and
[three-sixteenths](half-three-sixteenths.md) arguments give
the preceding integer comparisons. No separate arithmetic test
on a convergent is assumed. This research manuscript awaits
independent review. The existence of a cycle at this period
remains open.

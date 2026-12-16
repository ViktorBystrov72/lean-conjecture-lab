# The reversing jump exceeds three sixteenths of the odd period

Let a positive integer Collatz cycle at or above $2^{71}$ have
$q=137528045312$ odd operations and $p=217976794617$ halvings.
Set $n=q/2$ and write $2^{e_i}X_{i+1}=3X_i+1$ at the odd inputs.
Assume exactly six indices satisfy $e_i\ne e_{i+n}$.

**Theorem.** At the unique opposite pair of mismatches reversing
the order of the inputs,
$$
                       |e_i-e_{i+n}|>\frac{3q}{16}.
$$

The proof uses the [preceding bound](half-reversal-361.md) twice.
It first places the other exponents on the appropriate sides of
a divisibility threshold. Then it bounds the height of a positive
integer in which the contribution containing $2^{nA}$ cancels.

## 1. Restrictions on the lengths and imbalances

Use the notation of the [length bounds](half-reversal-lengths.md)
and the [preceding argument](half-reversal-361.md).
In particular $na,nb,nc$ are the lengths between the mismatches,
with the unique reversal at $3\to1$, and $nA,nB,nD$ are the
smaller exponent sums in the three pairs. The half-laps beginning
at the smaller inputs $x_1,x_2,x_3$ have exponent sums $p/2$
minus $nd,nm,ne$ respectively. Their opposite starts are
$y_1,y_2,y_3$. Put
$$
 \begin{gathered}
   L(X)=\log_2(X)/n,\quad \alpha=1+\beta=\log_2 3,\quad
       \gamma=1-\beta,\quad 0.5849<\beta<0.585,\\
   (A_1,A_2,A_3)=(A,B,D)=(a+E_1,b+E_2,c+E_3),\quad
   h_i=(y_i-x_i)/2^{nA_i},\quad Z_i=L(h_i),\\
   (l,u,v)=(L(x_1),L(x_2),L(x_3)),\quad h=l-E_1,\quad
   y=Z_2,\quad V=Z_1+v,\quad \delta=0.4178-b,\\
   r=m-d,\qquad j=m-e,\qquad s=e-d,\qquad Q=d+e,\qquad
   k=\max(d,m-B),\qquad s_0=e-k .
 \end{gathered}
$$
The reversing jump has size $nQ$. Suppose for contradiction that
$$
                        0.361<Q\le0.375 .
$$
The lower endpoint follows from [the preceding bound](half-reversal-361.md).
All the length estimates there that were proved for $Q\le0.4$
remain available. As before, $\lesssim$ and $\gtrsim$ allow
$10^{-7}$ using the original errors before rounding.

We recall the needed bounds from
[(1)–(2) and (7) of the length argument](half-reversal-lengths.md).
$$
 \begin{aligned}
 &a+c=0.5822+\delta,\qquad a<c<b,\quad
    m+u+E_1+E_3<0.5014,\qquad m>0.5014-\delta+y,\\
 &u+y+E_1+E_3<\delta,\quad v<0.160813-0.585\delta,\quad
         r>0.4,\quad e>j,\quad j\le V+3/n,\quad s_0\le V,\\
 &|m+v-\alpha b-y|<4/n,\quad |Z_1-u-m+\alpha a|<4/n,\quad
              |h-u-r+\beta a|<1/n,\quad |B+y-u-m|<3/n,\\
 &2a+Q+k-d+(e-h)_+\gtrsim
            0.8427+4.1698\delta-2u-y-E_1+E_3 .
 \end{aligned}                                                     \tag{1}
$$
As in §2 of the preceding argument, the last inequality gives
$2a\gtrsim0.8427-Q+2.1698\delta$ if $h\ge e$ and
$(2+\beta)a\gtrsim1.3441-2Q+2.1698\delta$ otherwise.
Consequently
$$
 \begin{gathered}
  0.2298+0.839\delta<a<0.2607-0.05\delta,\quad
       0<\delta<0.0348,\qquad c>0.3215+1.05\delta,\\
  \alpha a>0.3642+1.329\delta,\qquad V<0.2981-1.914\delta,\quad
  D<0.3524+0.161\delta+E_3<0.393 .
 \end{gathered}                                                     \tag{2}
$$

If $k=m-B$, then $Q\le V+2k\lesssim V+2\delta<0.302$.
Thus $k=d$ and $s_0=s$. Since $2e=Q+s\le Q+V$ and
$2d=Q-s\ge Q-V$, we get
$$
 \begin{gathered}
  e<0.33655-0.957\delta,\qquad 0.03145+0.957\delta<d<0.1014,\\
  j>v+0.004,\qquad t=B-r>0,\qquad |t-u-d+y|<3/n,\qquad
  d+y>u .
 \end{gathered}                                                     \tag{3}
$$
We will use
$$
         2e\gtrsim 1-b+\beta a-2u-v+E_3 .                        \tag{4}
$$
Indeed (9) of [the one-sixth proof](half-reversal-jump.md) gives
$\min(j,s,D-s)+j\le u+d+V+5/n$.
The minimum cannot be $j$, since $j+s=r>D$ by (2).
The minimum $s$ would give $\alpha a\lesssim2u+2d+v<0.364$
by $u+d<0.1014$. The remaining minimum gives (4).

## 2. Comparing the third pair with the second

Set
$$
 \begin{gathered}
  w=Q-j=2e-r,\qquad P=D-w=D-s+r-Q,\qquad
   G=v+Z_3,\qquad z=v+e-c,\quad |Z_3+E_3-z|<3/n,\\
   I=3^{n(b-c)}x_1h_2-2^{nP}h_3^2,\qquad
                    I_0=2^{nw-1}I-h_3x_3 .
 \end{gathered}
$$
Here $w>0$ since $e>j$, and $P>0$ since $D>s$ by (2)–(3)
and $r>Q$. By the block identities of
[the one-fifth jump proof, §§2 and 4](half-over-fifth.md),
$$
 \begin{aligned}
 I-h_3x_3
   &=2^{nQ}I-2^{nj}h_3x_3-2^{nP}h_3^2
                   -2^{nA}3^{n(b-c)}h_1h_2 ,\\
 I,\ I_0&>0,\qquad
 L(I)\le \min(G-w+2/n,\ \alpha(b-c)+l+y-e+5/n),\\
 &\hspace{22mm} L(I_0)\le z+43/n .
 \end{aligned}                                                     \tag{5}
$$
For the last estimate, the exact identity with
$K=2^{nD}y_1/(3^{nc}x_3)$ is
$$
 \frac{2^{nw}I}{h_3x_3}
     =\frac{1-2^{-nj}}{1-y_1/(2^{nQ}x_1)}+K.
$$
The difference of the fraction from $1$ is bounded by
$2^{3-nj}$ because $y_1/(2^{nQ}x_1)<2^{1-ne}$ and $e>j$.
As $1/(3x_3)\le K-1\le(2q/3)2^{-n(v-E_3)}$, (3) proves the
positivity and height bound for $I_0$.
The second estimate on $I$ is also given in §3 of the length bounds.
By the first line of (5), $I+I_0$ is divisible by
$2^{n\min(w,A,Q,j,P)-1}$. Hence
$$
                  \min(w,A,Q,j,P)\lesssim\max(G-w,z) .          \tag{6}
$$

We claim $w\ge v-E_3$. Otherwise the right side of (6) is at
most $G-w+3/n$ and $A,Q,j>w$. If $P$ realizes the minimum,
then $D\lesssim G$, giving $2D\lesssim2v+e$. But
$$
       2D-2v-e\gtrsim 0.324167-1.20755a+3.4625\delta>0.009 .
$$
Here $2e\le0.375+V$ and $V<0.662213-0.585\delta-1.5849a+4/n$.
If $w$ realizes the minimum, then $2w\lesssim G$, so
$e+2Q+D\lesssim2(m+v)$. By (4),
$$
 e+c\gtrsim1.5(1-b)-(1-\beta/2)a-u-v/2>0.608 .
$$
Yet $2(m+v)-2Q<2\alpha b+2y-0.722+8/n<0.603$.
This proves the claim.

Now (6) has right side at most $z+3/n$.
Only $P$ can realize the minimum. In fact
$$
 c-e\gtrsim0.0635935-0.20755a+1.2925\delta>0.009,\qquad
 w-z=Q+c-m-v>0.020 ,
$$
and $z<v<\min(A,Q,j)$. Thus
$$
     P\lesssim z,\qquad 3e\gtrsim2c+r-v+E_3,\qquad
                  2e\gtrsim2c+m-Q-v+E_3 .                     \tag{7}
$$

## 3. Restricting the lengths

We have $s-j=3e-Q-m\gtrsim2c-d-Q-v+E_3>0.005$.
By the new divisibility
[(4) of the preceding argument](half-reversal-361.md),
$$
      j\lesssim u+\max(u,d+y)+Z_1+\max(E_3,v-j).
$$
Use (3), then combine (7) with $2e\le Q+V$, to get
$$
 \begin{aligned}
  \alpha a&\lesssim Q+2u+y+E_3\le0.375+2\delta,\\
   2c+\alpha a&\lesssim 2Q+u+2v-E_3,\qquad
       \gamma a\gtrsim0.092774+2.17\delta .
 \end{aligned}                                                     \tag{8}
$$
Combining the bounds on $a$ with $\gamma<0.4151$ and
$\alpha>1.5849$ gives
$$
  \delta<0.0034,\qquad a<0.241,\qquad c>0.3412+\delta,\qquad
           b_*= \alpha(b-c)<0.1145-1.1698\delta .               \tag{9}
$$
For the last estimate use
$b_*=\alpha a-\alpha(1-2b)$ and
$\alpha(1-2b)>0.2605+3.1698\delta$.
By (7) we also have $w-j=Q+2e-2m\gtrsim2c-m-v+E_3>0.019$.

## 4. Cancelling the term with exponent $nA$

By §3 of [the length bounds](half-reversal-lengths.md), the integers
$$
  D_1=2^{nt}h_2-x_2,\qquad U=2^{nA}x_2h_1-D_1x_1
$$
are positive and $L(U)\le u+d+E_1+3/n$.
Consider the positive integer
$$
       J=3^{n(b-c)}h_2U+2^{nt}h_2 I+x_2 I_0 .
$$
Expanding $U$ and $I$ gives
$$
    3^{n(b-c)}h_2U+D_1 I
       =2^{nA}3^{n(b-c)}x_2h_1h_2-2^{nP}D_1h_3^2 .
$$
Add $x_2(I+I_0)$ and use (5). The two terms containing
$2^{nA}$ cancel and $D_1+x_2=2^{nt}h_2$. Thus
$$
 J=(2^{nw-1}+2^{nQ})x_2 I
                       -2^{nj}x_2h_3x_3-2^{n(P+t)}h_2h_3^2 .
$$
Since $w>j+0.019$ and $Q>j$, (3), (5) give
$$
 \min(j,P+t)\lesssim\max(\chi,u+z),\qquad
        \chi=u+d+E_1+b_*+y+(h-e)_+ .                           \tag{10}
$$

Both entries on the left exceed both entries on the right.

* If $h\le e$ then
  $j-\chi=m-Q-u-E_1-b_*-y>0.008$ by (1), (9).
  If $h>e$ then
  $j-\chi\gtrsim\alpha(1-2b)-a-2u-y-E_1>0.019$.
* From $2e\le Q+V$ we get
  $j-u-z\gtrsim1-b+\beta a-Q-2u-2v>0.019$.
* By $P+t=D+B-2e$,
  $P+t-\chi\gtrsim c+m-Q-E_1-b_*-2y-\max(e,h)$.
  When $e\ge h$, use $e<0.33655$ from (3) and (9) to
  bound this below by $0.013$.
  When $h>e$, the lower bound is at least
  $c-Q-E_1-2y-u+d+\alpha(1-2b)-a-1/n>0.017$,
  using $d>0.03145$ and (9).
* Lastly,
  $P+t-u-z\gtrsim2c+m-v-y-3e$.
  Use $2e\le0.375+V$ as in §2 to get
  $2c+m-v-y-3e\gtrsim-0.0508325+0.37735a+2.4625\delta>0.035$.

This contradicts (10), proving the theorem.

## Scope

The theorem concerns the reversing pair itself. The larger bound
in [the one-fifth jump theorem](half-over-fifth.md) concerns the
maximum over the three pairs. These estimates leave the existence
of such cycles open. This research manuscript awaits independent
review.

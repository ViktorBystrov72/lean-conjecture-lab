# All small inputs in less than one fifth of the odd period

Consider a positive integer Collatz cycle at or above $2^{71}$ with
$q=137528045312$ odd operations and $p=217976794617$ halvings.
These are the [counts at ordinary period $355504839929$](../../ConjectureLab/CollatzHeightPeriods.lean).
Write $n=q/2$ and $2^{e_i}X_{i+1}=3X_i+1$ at the odd inputs,
indexed modulo $q$. Suppose exactly six indices have $e_i\ne e_{i+n}$.

**Theorem.** All the inputs $X_i\le 2^{1000000}$ lie in an arc of
strictly fewer than $q/5$ consecutive odd positions.

There is no restriction on the sizes of the jumps at the six
mismatches. The [reversing-block argument](reversing-block.md)
gives an arc of length less than $q/4$. We use its description of the
blocks and compare three ratios close to one. A positive sum rules
out a short third block. The remaining case yields an integer $I$
that cannot be a square. We then construct an integer $J$ whose
square agrees with a power of $4$ times $I^3$ modulo a large product
of powers of $2$ and $3$. The size bounds force equality.

## 1. Two blocks with small inputs

Call an input small if it is at most $2^{1000000}$. Cut immediately
after each mismatch. By the [reversing-block result, §§1 and 8](reversing-block.md)
the starts in cyclic order are $x_1,x_2,x_3,y_1,y_2,y_3$, where
$x_i<y_i$. The lengths in each half are $na,nb,nc$, with $a+b+c=1$.
Only the two blocks starting at $x_1,x_2$ can have small inputs.
If only one of them contains small inputs, take its last small
offset $k$, numbering from zero. If $(k+1)/n\ge 2/5$, use the
weight $w=(\beta k-1000002)/n>0.2339$, where $\beta=\log_2(3/2)$.
As in the cited prefix estimate, the normalized block length plus
$w$ is at most its normalized half-lap imbalance, itself at most
$\beta-w$. This contradicts $2/5+2w>\beta$. Thus in this case the
arc from the start of the block through offset $k$ suffices.

Suppose both contain small inputs. Let $k_i$ be the last small
offset in block $i$ for $i=1,2$, numbering from zero. We prove
$$
                         a+(k_2+1)/n<2/5 .                    \tag{1}
$$
This counts the positions from $x_1$ through the last small input
in the second block, including both endpoints. Assume the reverse
weak inequality for the rest of the proof.

Use the notation
$$
\begin{gathered}
 L(X)=\log_2(X)/n,\qquad \alpha=1+\beta=\log_2 3,\qquad
       \gamma=1-\beta,\quad 0.5849<\beta<0.585,\\
 (l,u,v)=(L(x_1),L(x_2),L(x_3)),\qquad Y_i=L(y_i),\\
 (A_1,A_2,A_3)=(A,B,D)=(a+E_1,b+E_2,c+E_3),\qquad
 h_i=(y_i-x_i)/2^{nA_i},\qquad Z_i=L(h_i).
\end{gathered}
$$
Here $nA_i$ is the smaller exponent sum in pair $i$, $E_i\ge0$,
and $h_i$ is a positive odd integer. The exponent sums on the
half-laps starting at $x_1,x_2,x_3$ are $p/2$ minus $nd,nm,ne$
respectively. These last three numbers are positive half-integers.
Put
$$
 p_\pm=(\pm(d-m))_+,\qquad j_\pm=(\pm(m-e))_+,\quad
 Q=d+e,\qquad M=m+p_++j_-,\qquad \lambda=\min(m,e),
$$
where $t_+=\max(t,0)$. By the [half-turn identities](half-six.md),
$$
\begin{aligned}
 & |Y_1-l-d|,\ |Y_2-u-m|,\ |Y_3-v-e|<1/(2n),\qquad
             A_i+Z_i\le Y_i,\\
 & d,m,e\le M=\beta+(p-q\alpha)/(2n)-E_1-E_2-E_3 .
\end{aligned}                                                   \tag{2}
$$
The sums in cycle order, divided by $n$, are
$A+p_-,B+j_-,D,A+p_+,B+j_+,D+Q$.

Take the weights $w_1,w_2$ of [§8 of the reversing-block proof](reversing-block.md).
They are at least $(\beta k_i-1000002)/n$, retaining any larger
positive weight from the original projection estimate. Write
$W=w_1+w_2$, $C=\beta-W$, $F=C-W$. The weight and prefix bounds give
$$
 \begin{gathered}
 w_i>-0.00002,\quad W>0.08356,\quad C<0.50144,\quad F<0.41788,\\
 E_1\ge l+w_1+2/n,\qquad E_2\ge u+w_2+2/n,\\
 d\ge a+w_1,\qquad m\ge b+w_2,\qquad M+l+u<C .
 \end{gathered}                                                 \tag{3}
$$
The failure of (1) gives
$$
      a+b\ge2/5,\qquad w_2+\beta a>\rho=0.2339 ,
                                                                    \tag{4}
$$
since $2\beta/5-(1000002+\beta)/n>0.2339$.

The correction to $L$ along any segment of a lap is at most
$(p-q\alpha)/n<1/n$. Follow $x_1$ to $x_2$, then $x_2$ to $x_3$
and $y_1$, using the respective excesses in (3). We obtain
$$
\begin{aligned}
 &m-d\le p_-\le\beta a-w_1-u,\qquad
           v\le\beta b-w_2-j_-,\qquad l+d\le\beta(1-a)-w_2-j_-,\\
 &l+Z_1\le C-\alpha a-j_-,\qquad Z_1\le d-a-w_1,\qquad
          Z_2\le m-b-w_2,\qquad Z_3\le \beta b-w_2+\lambda-c .
\end{aligned}                                                     \tag{5}
$$
For the last entry use $e-j_-=\lambda$ and retain the slack
$1/n$ in the bound on $v$ before applying (2).

In particular,
$$
\begin{aligned}
 &0.1303<a<0.3164,\qquad w_2>0.0488,\qquad
                   b<0.4527,\quad c>0.2309,\\
 &0.1302<d<0.3511,\qquad m>0.132,\qquad
                    \lambda>0.014,\qquad d-v>0.05 .
\end{aligned}                                                     \tag{6}
$$
Indeed $a\le C/\alpha$, $b\le C-w_2<\beta-2w_2+0.00002
<0.11722+1.17a$, and $a+b\ge2/5$. The upper bound on $d$ is
$\beta-\rho$. For the other bounds use (3)–(5), in particular
$\lambda\ge c-\beta b+w_2$ and
$d-v\ge a+W-\beta b>a+W-\beta(0.11722+1.17a)$.

## 2. The three ratios

Subtract the recurrences within each pair, as in
[the reversing-block proof, equation (2)](reversing-block.md).
This gives
$$
\begin{aligned}
 3^{na}h_1&=2^{n(B+p_+)}h_2+(2^{np_+}-2^{np_-})x_2,\\
 3^{nb}h_2&=2^{n(D+j_+)}h_3+(2^{nj_+}-2^{nj_-})x_3,\\
 3^{nc}h_3&=2^{nQ}x_1-y_1 .
\end{aligned}                                                     \tag{7}
$$
We will use two small valuations. Since
$3^{nc}h_3=(2^{nQ}-1)x_1-2^{nA}h_1$ and $3\nmid x_1$ by its
incoming step,
$$
                      \nu_3(h_1)=\nu_3(2^{nQ}-1)<30.           \tag{8}
$$
For odd $nQ$ the valuation on the right is zero. For even $nQ$,
factoring powers of $4$ gives $1+\nu_3(nQ/2)$ by lifting the
exponent. This is below $30$ since $nQ<2n$, and $nc>30$ by (6).
Likewise $nb>30$ and $3\nmid x_3$. The middle line of (7) gives
$\nu_3(h_3)=\nu_3(2^{n|m-e|}-1)<30$, since $m\ne e$.

Put
$$
 R_1=\frac{3^{na}h_1}{2^{n(B+p_+)}h_2},\quad
 R_2=\frac{3^{nb}h_2}{2^{n(D+j_+)}h_3},\quad
 R_3=\frac{3^{nc}h_3}{2^{nQ}x_1} .
$$
By (2), (6), (7),
$$
 \begin{aligned}
 |1-R_1|&<2^{2-n\min(d,m)},\qquad
 |1-R_2|<2^{2-n\lambda},\qquad 0<1-R_3<2^{1-ne},\\
 2^{-nd-2}&<1-R_1<2^{2-nd}\qquad(m>d).
 \end{aligned}                                                    \tag{9}
$$
For the first bound use $2^{np_-}x_2/(y_2-x_2)$, and for the
second use $2^{nj_-}x_3/(y_3-x_3)$. For the lower bound,
$2^{n(m-d)}-1\ge2^{n(m-d)-1}$.

The product of the last two ratios admits a stronger estimate,
$$
    R_2R_3=\frac{3^{n(b+c)}h_2}{2^{n(D+j_++Q)}x_1},\qquad
                  0<1-R_2R_3<2^{42-n\min(m,c)} .              \tag{10}
$$
In fact this product is $(1-x_2/y_2)\exp(-G)$, where $G$ sums
$\ln(1+1/(3X))$ along $y_2\to y_3\to x_1$. Throughout the first
block the ratio to the corresponding smaller input stays above
$2^{nm-2}$, by (2) and the common exponents before the terminal.
In the second block the initial log is at least $c+E_3$, and
every proper prefix has excess at most $nE_3$. Thus all inputs
in this block have normalized log at least $c$. Now use $q<2^{38}$
and $\ln(1+t)\le t$.

In the remaining estimates $\lesssim$ allows an additive $10^{-7}$
on the right, with $\gtrsim$ for the reverse. The errors before
rounding are at most $100/n$ per ratio comparison. We use the
unrounded comparisons in substitutions, with less than $2000/n$
total error per displayed conclusion.

Two simple ways of separating $R_1$ from $R_3$ will be useful
when $m>d$. If $Q>B$, clearing powers of 2 and 3 gives different
parities. If $e<d$ then $n(d-e)\ge1$ and $R_1>R_3$, since
$$
 \frac{1-R_1}{1-R_3}
  =(1-2^{-n(m-d)})\,2^{n(e-d)}
   \frac{2^{nm}x_2}{y_2-x_2}\frac{2^{nd}x_1}{y_1}<1 .
$$
For the strict bound, the half-lap ratios $y_i/(2^{nd_i}x_i)$,
with $(d_i)=(d,m,e)$, lie between $2^{-\tau/2}$ and $2^{\tau/2}$
where $\tau=p-q\alpha<10^{-10}$ by [the logarithm bounds](score.md).
Also $x_2/y_2<2^{1-nm}$.

## 3. Comparing the first length with the third

We will repeatedly clear powers of 2 and 3 in a quotient close to
one. For positive integers $U,V$ with $|1-U/V|<2^{K-n\eta}<1/2$
and $U\ne V$, one has
$$
          \eta\le\min(L(U),L(V))+(K+1)/n .
$$
Indeed $|U-V|\ge1$, and $|1-V/U|<2^{K+1-n\eta}$. We use the term
with no remaining power of 2, bounding its log by the maximum of
the two possible logs when needed.

By (9)–(10), $R_2R_3/R_1^2$ differs from one by less than
$2^{47-n\min(d,m,c)}$. In this quotient the two terms, before
clearing powers of 2, are $3^{n(1-3a)}h_2^3$ and $x_1h_1^2$.
They cannot be equal up to a power of 2, by (8) and
$1-3a>0.0508$. Consequently
$$
 \min(d,m,c)\lesssim\max(H,L_0),\qquad
 H=\alpha(1-3a)+3Z_2,\qquad L_0=l+2Z_1 .                     \tag{11}
$$
The useful upper bounds are
$$
 \begin{aligned}
 H&\le 3c+\alpha-3+3C-3\rho<3c-0.6123,\\
 H-d&\le3c+\alpha-3+2C-W-2\rho<3c-0.9634,\\
 L_0&\le2C-2\alpha a .
 \end{aligned}                                                  \tag{12}
$$
For the first two lines insert $Z_2\le m-b-w_2$ and (4).
In the second line also use $m-d\le\beta a-w_1$.

We claim
$$
                               c>a .                            \tag{13}
$$
Otherwise $1-2a\le b\le C-\rho+\beta a$, so $a>0.283$.
In this case $m\ge b+w_2>0.416>d$ and $d>0.2829$.
By (12), $L_0<0.107<c$ and $H<d-0.014$. Hence (11) gives
$c\lesssim H$, implying $c>0.306$.

We may replace $c$ in the minimum of (10) by $c+Z_3$, since
$Y_3\ge c+E_3+Z_3$ and the same prefix bound applies. Thus (11)
also gives $c+Z_3\lesssim H$ and
$Z_3\lesssim 2c-0.6123<0.021$. Now $b\le1-2c<0.388$, so
$e\ge c-\beta b+w_2>0.127$ and $Z_2\le C-b-w_2<0.086$.
If $e\ge d$, then $Q\ge2d>B$ by $B\le u+m+1/n\le C+1/n$.
Thus $R_1\ne R_3$ in either order of $d,e$ by §2. Comparing
these ratios gives
$$
       \min(d,e)\lesssim\max\big(\alpha(a-c)+l+Z_1,\ Z_2+Z_3\big).
$$
The first term is at most $C-\alpha c<0.017$ and the second below
$0.107$. This proves (13).

## 4. Separating the three errors

### 4.1. When $c<b$

Here $b>(1-a)/2>0.3418$, so $m>b+0.0488>d$. In addition,
$$
                  a>0.229,\quad 0.2736<c<0.3855,\quad d>0.279 .
                                                                    \tag{14}
$$
Indeed $1-2b<a$ and $b<0.11722+1.17a$ by §1. Use
$(1-b)/2<c<(1-a)/2$ and
$d\ge\max(a+w_1,b+W-\beta a)$, splitting at $a=0.2791$.

Suppose $e<d$. By §2, $R_1>R_3$. Comparing them via (9) and
(13) gives
$$
              e\lesssim\max(l+Z_1,\ \alpha(c-a)+Z_2+Z_3).
$$
But (3)–(5) give
$$
 \begin{aligned}
 l+Z_1-e&\le C-1-\rho+\alpha b<-0.014,\\
 \alpha(c-a)+Z_2+Z_3-e&\le\beta+C-2\rho-1+c .
 \end{aligned}                                                   \tag{15}
$$
For $c\le0.381$ the last bound is less than $-0.0003$.
For $c>0.381$ we have $a<1-2c<0.238$, hence
$C<\beta-\rho+\beta a+0.00002<0.4904$.
The last bound is then below $-0.006$ by (14).
This proves $\lambda\ge d$ when $c<b$.

### 4.2. Both orders of $b,c$

We have $R_2\ne R_3$. If $m>e$ then $R_2>1>R_3$.
Otherwise $j_+=0$ and $Q-D\ge d-v-1/n>0$ by (2), (6).
After clearing powers the two integers have different parities.
Comparing these ratios gives
$$
 \lambda\lesssim
 \max\big(\alpha(b-c)_++l+Z_2,\ \alpha(c-b)_++2Z_3\big).
                                                                    \tag{16}
$$
For $c\ge b$ the first term minus $\lambda$ is at most
$C-1+a+\beta b-2w_2<-0.014$ by (5)–(6).
For $c<b$ the first term minus $d$ is at most
$F-1+\alpha b-\beta c<-0.02$ by (5), (6), (14).
Thus in (16) the second term applies, giving
$$
\begin{array}{ll}
 \lambda\gtrsim\gamma(1-a)+2w_2 & (c\ge b),\\
 \lambda\gtrsim2(c-\beta b+w_2)\ge 2(\alpha c-\beta+\rho)
                                                     & (c<b).
\end{array}                                                       \tag{17}
$$

For $c\ge b$ this gives $\lambda>0.381$ and
$\alpha a\gtrsim\gamma+2\rho-C$, so $a>0.2405$.

For $c<b$ use $\lambda\le C$ in (17) to get $c<0.380$.
In this case $Q\ge2d>B$ by (14), so $R_1\ne R_3$.
If $d\le e\le d+0.001$, compare $R_1,R_3$ again, now at precision
$d$. The two terms in (15), with $d$ subtracted in place of $e$,
are bounded by $-0.013$ and
$\beta+C-2\rho-1+0.380+0.001<-0.0003$ respectively.
The bounds in (15) used only $\lambda\le e$.
Thus $e>d+0.001$. We also have $m>d+0.001$ by (6), (14).

In summary,
$$
\begin{aligned}
 &\lambda>d+0.001,\quad m>d,\quad p_+=0,\qquad r=m-d,\\
 &c\ge b\ \Longrightarrow\ \lambda>0.381,\quad a>0.2405,\\
 &c<b\ \Longrightarrow\ c<0.380,\quad d>0.279,\quad a>0.229 .
\end{aligned}                                                     \tag{18}
$$
In particular $R_1$ is strictly below both $R_2$ and $R_3$, and
$R_1R_2<R_3$. Indeed the deficit of $R_1$ exceeds
$|1-R_2|+|1-R_3|$ by (9).

## 5. A positive sum forces $c>0.381$

Suppose $c\le0.381$. Then $B\ge b>0.302$ and
$r\le\beta a-w_1<0.186$. Also $Q>B$ by (18),
$d\ge a+w_1$ and $B\le C+1/n$. Put
$$
        K=3^{n(c-a)}h_2h_3-2^{n(Q-B)}x_1h_1,\qquad
        S=x_2 K+x_1 h_1 h_2 .
$$
The ratio of the subtracted term in $K$ to the first is $R_1/R_3$.
Thus $K,S$ are positive integers and
$$
 L(K)\le Q-B+l+Z_1-d+6/n,\qquad
 L(S)\le U+10/n,\qquad U=l+Z_1+Z_2+j_- .
$$
For the second bound use $u+m-B\le Z_2+3/n$.
This follows from $y_2-x_2=2^{nB}h_2$ and $x_2/y_2<2^{1-nm}$.

By (7) we have $3^{na}h_1\equiv x_2\bmod 2^{nr}$ since $B>r$.
Also $3^{nc}h_3=2^{nQ}x_1-x_1-2^{nA}h_1$. Substituting these
into $S$ gives
$$
                      2^{n\min(r,A,Q-B)}\mid S .              \tag{19}
$$
By (4)–(5),
$$
              U\le C-\alpha a+m-b-w_2\le C+m-\rho-1+c .
$$
Consequently
$$
\begin{aligned}
 r-U&\ge1-C+\rho-c-d>0.0003,\\
 A-U&\ge a+w_1-2C+\rho+1-c>0.07,\\
 Q-B-U&\ge d+\lambda-l-Z_1-u-m-1/n\\
      &\ge a+w_1+\lambda-C-1/n>0.006 .
\end{aligned}
$$
For the last inequality use (18) and $\lambda>d$.
This contradicts (19). Hence $c>0.381$, and $c\ge b$ by (18).

## 6. Lower bounds on the sizes of $h_2^2$ and $h_3^2$

By (9), (18) we have $|1-R_2/R_1|<2^{5-nd}$. Use
$$
 \frac{R_2}{R_1}
    =2^{n(B-D-j_+)}3^{n(b-a)}\frac{h_2^2}{h_1h_3}
$$
to deduce
$$
 d\lesssim\max(H_+,H_-),\qquad
 H_+=\alpha(b-a)_++2Z_2,\qquad H_-=\alpha(a-b)_++Z_1+Z_3 .
                                                                    \tag{20}
$$
Two bounds from (3)–(5) are
$$
\begin{aligned}
 H_+-d&\le F-\rho-\gamma(a+b) &&(b\ge a),\\
 H_--d&\le F-1+\alpha\max(a,b) &&\text{in either order}.
\end{aligned}                                                     \tag{21}
$$
For the first bound start with
$2m-d-\gamma b-\alpha a-2w_2$, use $m-d\le\beta a-w_1$,
and apply (4). For the second use
$Z_1\le d-a-w_1$ and $Z_3\le\beta b-w_2+\lambda-c$.

Suppose $b\ge a$. Then $a+b>0.481$ by (18), and $H_+-d<-0.015$.
Also $F<\beta-2\rho+2\beta a+0.00004$ and $b<0.619-a$, so
$$
     H_--d<\beta-2\rho+0.00004-1+0.619\alpha-\gamma a<-0.001 .
$$
This contradicts (20). Thus $b<a$, giving $H_--d<-0.08$
by (21). We conclude
$$
           D+j_+>B,\qquad 2Z_2\gtrsim d .
$$
In fact for $D+j_+\le B$ the denominator with log $H_-$ in
$R_2/R_1$ would already give a contradiction. We therefore have
$$
         2b\lesssim 2m-2w_2-d\le F+2\beta a-\rho<0.5542 .      \tag{22}
$$

Now compare $R_1R_2$ with $R_3$ using (18). We have
$$
  \frac{R_1R_2}{R_3}
    =2^{nT}3^{n(1-2c)}\frac{x_1h_1}{h_3^2},\qquad
                        T=Q-B-D-j_+ .
$$
It follows that
$$
         d\lesssim\max(\alpha(1-2c)_++l+Z_1,\
                                    \alpha(2c-1)_++2Z_3).
$$
If $c\ge1/2$, the terms on the right are bounded respectively by
$C-\alpha a$ and $2C-\gamma-2\rho$, both below $0.121$,
contrary to $d\ge a+w_1>0.2404$.
Thus $c<1/2$. In this case the first term minus $d$ is at most
$$
 C+\alpha(a+2b-1)-d\lesssim C+\alpha(a+0.5542-1)-a+0.00002
 <-0.019
$$
by (22) and $a<0.3164$. Therefore $T>0$ and $2Z_3\gtrsim d$.
We have obtained a positive integer
$$
 I=h_3^2-2^{nT}3^{n(1-2c)}x_1h_1,\qquad
                 0\le L(I)\le2Z_3-d+6/n .                    \tag{23}
$$

From $2Z_3\gtrsim d$, (5) and (22) we have
$$
 \begin{aligned}
 0&\lesssim 2m-2w_2-d+2\alpha b+2a-2\\
  &\lesssim (1+\alpha)(F+2\beta a-\rho)+2a-2 .
 \end{aligned}
$$
The second line gives $a>0.303$, and the first with (22) gives
$b>0.256$. In summary,
$$
  0.303<a<0.3164,\quad 0.256<b<0.2771,\quad
  0.4065<c<0.441,\quad 2\lambda\gtrsim 2(c-\beta b+w_2)+d .
                                                                    \tag{24}
$$
The strict bounds use the unrounded $F+2\beta a-\rho<0.55417$
in (22).

## 7. A square and a cube

First, $I$ is not a square. If $I=t^2$ with $t>0$, then
$(h_3-t)(h_3+t)$ is divisible by $3^{n(1-2c)}$. Both factors are
positive and the smaller of their 3-adic valuations is at most
$\nu_3(2h_3)<30$ by §2. Thus one factor is at least
$3^{n(1-2c)-30}$. Yet both are smaller than $2h_3$, and
$$
       \alpha(1-2c)-Z_3\ge 1-C+\rho-\alpha c>0.03
$$
by (5), (24). This proves the assertion.

Set $P=Q-2D-2j_+$ and $P_\pm=(\pm P)_+$. By (24) we have
$2b-c>0$. Form the integer
$$
 J=2^{nP_+}3^{n(2b-c)}x_1h_2^2-2^{nP_-}h_3^3 .
$$
The ratio of its terms is $R_2^2/R_3$. It differs from one by
less than $2^{6-n\lambda}$ by (9). Hence
$$
 \begin{aligned}
 |J|&\le 2^{n(P_-+3Z_3-\lambda)+6},\\
 \left|P+\alpha(2b-c)+l+2Z_2-3Z_3\right|&<1/n .
 \end{aligned}                                                     \tag{25}
$$
No assumption on the sign or nonvanishing of $J$ is needed.

The integer
$$
                         V=J^2-2^{2nP_-}I^3
$$
is nonzero, since $I$ is positive and not a square. Also
$$
                      2^{nP_+}3^{n(2b-c)}\mid V .              \tag{26}
$$
Indeed $T-P=D+j_+-B>0$ and $T>0$, so $T\ge P_+$.
Moreover $1-2c>2b-c$ since $a>b$. Modulo the product in (26)
we have $I\equiv h_3^2$ and $J\equiv-2^{nP_-}h_3^3$.

By (23), (25), (26),
$$
 \begin{aligned}
 \min(2\lambda,3d)
    &\lesssim 6Z_3+2P_--P_+-\alpha(2b-c)\\
    &\lesssim 3Z_3+P_-+l+2Z_2
     \lesssim\max(N_1,N_2),\\
 N_1&=3Z_3+l+2Z_2,\qquad
 N_2=\alpha(2b-c)+2l+4Z_2 .
 \end{aligned}                                                     \tag{27}
$$
The first line bounds $|V|$ by the sum of the absolute values
of its terms. The second line uses the log comparison in (25)
once to substitute for $-P-\alpha(2b-c)$ and again if $P<0$
to substitute for $3Z_3+P_-$.

For completeness, the four linear upper bounds contradicting
(27) are
$$
 \begin{aligned}
 N_1-2\lambda
   &\le 3C-3+(3+5\beta)a+(3\alpha-2)b-5\rho<-0.026,\\
 N_1-3d
   &\le 2C-3+(3+5\beta)a+(3\alpha-2)b-3W-2\rho<-0.077,\\
 N_2-3d
   &\le 2C-3W-\rho+4\beta a+(3\alpha-4)b-\alpha<-0.11,\\
 N_2-2\lambda
   &\lesssim 3C-W-5\rho+(3+7\beta)a+(1+5\beta)b-\alpha-2<-0.001 .
 \end{aligned}                                                     \tag{28}
$$
To check them, insert $Z_3\le\beta b-w_2+\lambda-c$,
$Z_2\le m-b-w_2$ and $c=1-a-b$. In the first line use
$\lambda+2m+l\le3C$. In the second use
$\lambda-d\le\beta a-w_1$ and $2m+l\le2C$.
For the third use $m-d\le\beta a-w_1$ three times and
$m+2l\le C+l\le2C-\alpha a$. In the last line first use the
lower bound on $2\lambda$ in (24), then
$4m+2l-d\le3C+\beta a-w_1$. In all lines collect
$w_1+w_2=W$ where available and use $w_2>\rho-\beta a$.
The tightest numerical comparison is
$$
 3(0.50144)-0.08356-5(0.2339)+7.095(0.3164)
             +3.925(0.2771)-1.5849-2<-0.0011 .
$$
All constants here are rational bounds. This contradicts (27)
and proves (1), completing the proof.

## Scope

This argument uses the [reversing-block theorem](reversing-block.md),
the [half-turn identities](half-six.md) and the
[logarithm bounds](score.md). It does not use a bound on the jump
at the reversal or the maximum jump. It gives a necessary condition
at six mismatches and leaves the existence question open.
The argument awaits independent review.

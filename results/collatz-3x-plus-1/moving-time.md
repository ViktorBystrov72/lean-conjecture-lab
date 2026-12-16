
# A time bound with one term per translated block and tail

Consider the shortcut Collatz map on positive integers. We also allow a fixed common odd denominator $Q_0\ge1$ and work with the positive integer numerators, updated by
$$
          T(z)=z/2\quad(z\ {\rm even}),\qquad
          T(z)=(3z+Q_0)/2\quad(z\ {\rm odd}).
$$
Write
$$
 H(z)=\log_2(z+Q_0),\qquad \gamma=\log_2 3,\quad \rho=\gamma-1,\quad
                      C=\log_2\gamma .
$$
The integer problem corresponds to $Q_0=1$. Every step increases $H$ by at most $\rho$.

We prove a uniform rate with leading constant $C$ for a number of descriptions of a parity word, including one block per run of ones and one block per error of a short-lag predictor on the **odd-step exponent word**. The main input is the [interval estimate for varying rational systems](moving-intervals.md), used only for the coordinates and their sum with varying weights. The grouping arguments follow the [height-increment](sparse-height-increments.md), [positive-run](sparse-positive-runs.md) and [odd-lag](odd-lag-growth.md) estimates. We give a common proof using an exact budget for the affine coefficient of a tail.

This paper uses no conjectural arithmetic hypothesis. The varying-systems proof and the results below are research manuscripts pending independent review. The time bound requires an upper bound on the number of blocks. It does not bound the number of blocks before a first visit.

## 1. Blocks, tails and the rate

Fix integers $L\ge1$, $A\ge 2$, and put $W=L+\log_2(Q_0+1)$. A block is a nonempty true segment composed of two successive parts, either of which can be empty.

1. The **translated part** from $z$ to $w$ has length $g$, with $a$ odd inputs, and satisfies
   $$
          2^g(dw+c)=3^a(dz+f)\ne0,\qquad
          1\le d\le3^L,\qquad |f|,|c|\le Q_0 3^L                 \tag{1}
   $$
   with integers $d,f,c$. Use $d=1$, $f=c=0$ for the empty part.
2. The **tail** $v$ from $w$ to $z'$ has length $b$, with $r$ odd inputs at $0\le i_1<\cdots<i_r<b$, and satisfies
   $$
      \begin{split}
           c_v&=\sum_{j=1}^r 2^{i_j}3^{r-j},\qquad
                        2^b z'=3^r w+Q_0 c_v,\\
           u(v)&=\log_2\max(2^b,3^r,c_v)-b,\\
           H(z')-H(w)+\rho\,u(v)&\le A W-b/A.                   \tag{2}
      \end{split}
   $$
   In particular an empty tail is admissible. Section 5 gives criteria for (2) in terms of the word alone.

**Theorem 1.** If the first $t$ input parities from $x$ are covered by at most $K$ consecutive blocks as above, then for fixed $A$, uniformly in $L,Q_0,x$,
$$
 \log_2\left(1+\frac{t}{H(x)+W}\right)
                 \le (C+o_A(1))\frac{K}{\log_2 K}
                                      \qquad(K\longrightarrow\infty).
                                                                    \tag{3}
$$
For $R=t/(H(x)+W)\to\infty$ this implies
$$
            K\ge (1/C-o_A(1))\log_2 R\,\log_2\log_2 R .           \tag{4}
$$
The estimates are effective. Here is a finite version, for any integer $m\ge1$:
$$
 \begin{gathered}
   \varepsilon=1/(16Am),\qquad \eta=\varepsilon/8,\qquad
               \Lambda=64 A m^2/\varepsilon,\\
   P_m=2^m(2^{15}m^2/\varepsilon)^{100},\qquad
   D_m=6m P_m\bigl(2+\log_2(4m/\varepsilon)\bigr),\\
   F_m=(2/\eta)\,D_m m\log_2(1+4A^2),\\
   \log_2\left(1+\frac{t}{H(x)+W}\right)
    \le 1+\log_2(\Lambda/\eta)
        +\lceil K/m\rceil\log_2(\gamma+\varepsilon)+F_m .        \tag{5}
 \end{gathered}
$$

For integer inputs one can use (3) with denominator $H(x)$ alone for words with $K$ pairs $1^{a_i}0^{b_i}$, by taking $L=1$ and absorbing a bounded additive change in the logarithm. In particular $K$ can be the number of runs of ones when the input is odd. The result also gives effective separation for near returns in §6. For arbitrary initial parity at most one extra pair is needed.

## 2. A coefficient budget with no rounding of weights

For later use suppose that a positive integer $R$ admits $2\le d\le m$ nonzero integers
$$
        z_i=C_i2^{p_i}3^{u_i},\qquad p_1=0,\qquad
        0\le p_i,u_i\le R,\qquad
        \sum_i\log_2 |C_i|\le(1-\varepsilon/4)R                  \tag{6}
$$
with integral coefficients and exponents, no nonempty zero subsum and $2^R\mid\sum_i z_i$. A single term could not satisfy these conditions, by the bound on $C_1$. Then the total number of possible $\lfloor\log_2 R\rfloor$ is at most $6mP_m$.

Use coordinates at infinity and 3 and replace the first coordinate at 2 by the sum. Take raw bounds for the binary logarithms of the local absolute values as follows:
$$
 \begin{split}
       l_{i\infty}&=p_i+\gamma u_i+\log_2 |C_i|,\qquad
       l_{i3}=-\gamma u_i,\\
       l_{12}&=-R,\qquad l_{i2}=-p_i\quad(i>1).
 \end{split}
$$
Their total is at most $-\varepsilon R/4$, and the sum of their three local ranges is at most $8R$. Center at each place's mean and divide by $8R$. At $Q=2^{8R}$ the twisted height is at most $Q^{-\lambda}$ with $\lambda=\varepsilon/(32m)$, since all other local coordinate maxima are at most one. The coordinate-sum case of [Theorem 1 of the varying-systems estimate](moving-intervals.md) applies with height parameter one. Its parameter $P$ is at most $P_m$. Above $\ln Q\ge2^{P_m}$ it gives at most $P_m$ indices $\lfloor\log_2\ln Q\rfloor$ per dimension. Each costs at most two indices of $R$. The initial range adds at most $P_m+1$ indices. This proves the claimed bound. In particular it imposes no ordering condition on the exponents.

## 3. A long group with large height gain

Consider any segment of length $t$ from $x$ to $y$ covered by $q\le m$ blocks. Suppose
$$
         t\ge\Lambda W,\qquad
                   H(y)-H(x)+\eta t>(\rho+\varepsilon)H(x).     \tag{7}
$$
We prove that all such $t$ together have at most $D_m$ dyadic indices, including variation of $x,L,Q_0$.

### 3.1. Total coefficient cost

Use (1) and (2) with subscripts $i=1,\ldots,q$ for the blocks. Denote their successive starts by $z_i$, the ends of translated parts by $w_i$, and the next starts by $z_{i+1}$, with $z_1=x$, $z_{q+1}=y$. Write $u_i=u(v_i)$,
$$
            G=\sum_i g_i,\qquad B=\sum_i b_i,\qquad
                         U=\sum_i u_i,\qquad t=G+B .
$$
Always $0\le u_i\le\rho r_i\le\rho b_i$. Indeed $i_j\le b-r+j-1$ gives $c_v\le 2^{b-r}(3^r-2^r)$ in (2), and $3^r\le2^{b+\rho r}$. By (7), the height increase bound on the translated parts and (2),
$$
       (\rho+\varepsilon)H(x)
              <\rho(G-U)-B/A+A m W+\eta t .
$$
Since $G-U\ge t-\gamma B$ and $\varepsilon\gamma\le1/A$, this gives
$$
 \begin{split}
      (\rho+\varepsilon)(t-B-U-H(x))
        &>\varepsilon(G-U)+B/A-A m W-\eta t\\
        &\ge 3\varepsilon t/4 .
 \end{split}
$$
Here $A m W\le\varepsilon t/64$. In particular, as $\rho+\varepsilon<1$,
$$
                       t-B-U-H(x)>3\varepsilon t/4 .             \tag{8}
$$

### 3.2. A prefix and the surviving terms

Use $\alpha_i=f_i/d_i$, $\beta_i=c_i/d_i$ from (1). Put
$$
     D=\prod_i d_i,\qquad
     A_i=Q_0c_{v_i}+2^{b_i}\alpha_{i+1}-3^{r_i}\beta_i
                                                       \quad(i<q).
$$
Write $T_i$ for elapsed length through the translated part of block $i$, $a'_i$ for the number of odd inputs up to that time, and $B_i,U_i$ for the sums of $b_j,u_j$ over $j<i$. Put $T_0=B_0=U_0=0$. For every $1\le h\le q$,
$$
 D3^{a'_h}(x+\alpha_1)
    +\sum_{i=1}^{h-1}D A_i\,2^{T_i}3^{a'_h-a'_i-r_i}
                     =D2^{T_h}(w_h+\beta_h)\ne0.               \tag{9}
$$
Indeed $2^{b_i}(z_{i+1}+\alpha_{i+1})=3^{r_i}(w_i+\beta_i)+A_i$ and (1) gives the next translated part. This proves (9) by induction. The coefficients are integral, with bounds for nonzero terms
$$
     \log_2 |D(x+\alpha_1)|\le H(x)+8m W,\qquad
                       \log_2 |D A_i|\le b_i+u_i+8m W.         \tag{10}
$$
Here $D\le3^{mL}$, $|\alpha_i|,|\beta_i|\le Q_0 3^L$, and each of $2^{b_i},3^{r_i},c_{v_i}$ is at most $2^{b_i+u_i}$.

For $0\le j\le q$ maximize
$$
            (1-\varepsilon/4)T_j-B_j-U_j
                                      -\varepsilon jt/(4m)
$$
at $h$. The score at $q$ is greater than $H(x)$ by (8), since omitting the final tail only increases the score compared with using $t,B,U$ there. Thus $h\ge1$. In (9) at $h$ remove zero terms and then delete nonempty vanishing subsums until none remains. At least one term survives. Retain the original order, with the initial term numbered zero. Let $i$ be the index of the first survivor, $d$ the number of survivors and $R=T_h-T_i$. Then $d\le h-i$, and comparison with the score at $i$, or with $H(x)$ for $i=0$, gives
$$
  B_h-B_i+U_h-U_i+H(x){\bf1}_{i=0}
       +\frac{\varepsilon(h-i)t}{4m}
                         \le(1-\varepsilon/4)R .                \tag{11}
$$
In particular $\varepsilon t/(4m)\le R\le t$. Divide all survivors by $2^{T_i}$. Their binary exponents begin at zero and lie in $[0,R]$. Their ternary exponents count odd inputs remaining through $T_h$, after the relevant tail for each correction, so they also lie in $[0,R]$. Their sum is a nonzero multiple of $2^R$. The coefficient cost in (10) is covered by (11), since
$$
                 8dm W\le \varepsilon(h-i)t/(4m)
$$
by $t\ge\Lambda W$. This gives (6), including when the initial term was lost. As observed there, $d=1$ is impossible. Each index of $R$ allows at most $2+\log_2(4m/\varepsilon)$ indices of $t$. Section 2 now gives the bound $D_m$ under (7).


## 4. Proof of Theorem 1

For one translated part (1) and coprimality give $2^g\mid dz+f\ne0$, hence $g\le H(z)+2W$. This gives $H(w)\le 2(H(z)+W)$. From (2) we have $b\le A H(w)+A^2 W$. Thus one whole block has length at most $4A^2(H(z)+W)$.

Partition the cover from the left into successive groups of $m$ blocks, allowing a shorter final group. At elapsed time $a$ put
$$
                    V_a=H(T^a x)+\Lambda W+\eta a .
$$
One step increases $V$ by at most $\rho+\eta<1$, so a single block multiplies $V$ by at most $1+4A^2$. Call a change over a group of length $l$ large if
$$
                    V_{a+l}-V_a>(\rho+\varepsilon)V_a .
$$
Then $l>V_a$ since $\eta<\varepsilon$. This group by itself satisfies (7), with its own starting state and with $l$ in place of $t$. In particular there are at most $D_m$ different indices of lengths of groups making large changes. In a dyadic interval $[b,2b)$ the $j$th such group starts at $a\ge(j-1)b$, while $2b>l>V_a\ge\eta a$. Hence there are at most $2/\eta$ such groups per index, using that $2/\eta$ is an integer. No monotonicity of the height is required.

Each remaining group multiplies $V$ by at most $\gamma+\varepsilon$. Thus
$$
    \eta t\le V_t\le \Lambda(H(x)+W)
                        (\gamma+\varepsilon)^{\lceil K/m\rceil}2^{F_m}.
$$
This proves (5). At fixed $A$, $P_m=O_A(2^m m^{300})$, $D_m=O_A(2^m m^{302})$ and $F_m=O_A(2^m m^{304})$. For sufficiently large $K$ take
$$
       m=\left\lfloor\log_2 K-308\log_2\log_2 K\right\rfloor .
$$
Then $m\sim\log_2 K$, $F_m=O_A(K/(\log_2 K)^4)$ and $\log_2(\gamma+\varepsilon)=C+O_A(1/m)$. This proves (3). If $R\to\infty$ then $K\to\infty$ by (5), and (3) gives $K\gg_A\log_2 R$, so $\log_2 K\ge\log_2\log_2 R-O_A(1)$. Substitution proves (4).

## 5. Word classes

### 5.1. Runs, powers and partial copies

A string $1^g$ is translated with $d=1$, $f=c=Q_0$ by $2(Tz+Q_0)=3(z+Q_0)$ on odd inputs. For a tail $0^b$ one has $u(v)=0$ and $2^b\mid w$, $w\ge2^b$. Hence
$$
          H(w/2^b)-H(w)\le -b+\log_2(Q_0+1).
$$
This verifies (2) even for arbitrary rational trajectories with a fixed odd denominator. Thus (3)–(5) hold with $L=1$, $A=2$ and one block per pair $1^g0^b$. Empty first or last stretches are permitted. There is no simplicity restriction.

For a word of period $l\le L$ on an interval of length $t\ge l$, assume that the first $l$ steps move their source. Let its first and last $l$ steps have $j$ odd inputs and intercepts $Q_0 c_1,Q_0 c_2$. The counts are equal since the first and last $t-l$ letters coincide. Write $x,w,z,y$ for the states at times $0,l,t-l,t$ and $a$ for the full odd count. Set $D=3^j-2^l\ne0$. The overlapping portions have equal affine parts, so
$$
  2^{t-l}(y-z)=3^{a-j}(w-x),\qquad
  Dx+Q_0 c_1=2^l(w-x),\qquad Dy+Q_0 c_2=3^j(y-z).
$$
Consequently $2^t(Dy+Q_0 c_2)=3^a(Dx+Q_0 c_1)\ne0$. Multiplying by the sign of $D$ gives (1), since each $c_i\le3^l$. This covers full powers as well as incomplete final copies. Any word of length at most $L$ with $a$ odd inputs and intercept $Q_0 c_v$ is already translated by its own affine equation with $d=3^a$, $f=Q_0 c_v$, $c=0$. Indeed $2^t d y=3^a(d x+Q_0 c_v)$. This last choice works also when the short word returns.

### 5.2. Tails specified by their number of ones or by suffixes

For $Q_0=1$ assume the inputs of an individual nonempty tail are distinct. Direct multiplication along it gives
$$
          H(z')-H(w)\le\gamma r-b+2+\log_2 b                     \tag{12}
$$
by bounding the log correction over distinct positive odd inputs by $(1+\ln b)/(3\ln 2)$ and changing from $\log_2 z$ to $H(z)$. The following two sufficient conditions allow an unrestricted order of the letters subject to the stated counts.

* If $r\le\theta b+L$ for any fixed $0\le\theta<1/(\gamma+\rho^2)$, then $u(v)\le\rho r$ gives
  $$
     H(z')-H(w)+\rho u(v)
        \le -[1-(\gamma+\rho^2)\theta] b+(\gamma+\rho^2)L+2+\log_2 b.
  $$
  Thus (2) holds for some effective $A$ depending only on $\theta$. In particular $\theta=1/2$ works, as does $\theta=33/64$, by $\gamma<27/17$ and $\rho<10/17$.
* For every suffix $v'$ let $r(v')$ be its odd count and let
  $$
          M_v=\max_{v'\ {\rm suffix\ of}\ v}
                                  (\gamma r(v')-|v'|)
  $$
  including the empty suffix. Each term in $c_v$ has binary logarithm at most $b+M_v$, by using the suffix after the corresponding odd input. The full suffix also bounds $\gamma r-b$. Hence $u(v)\le M_v+\log_2 b$. If $r\le\theta b+L$ and $M_v\le\sigma b+L$ with $\gamma\theta+\rho\sigma<1$, (12) again implies (2) for some effective $A$ depending only on $\theta,\sigma$. In particular a fixed excess bound on all suffixes allows any fixed $\theta<1/\gamma$.

For explicit choices, if either right side is bounded by $-\mu b+4W+2+2\log_2 b$ with $0<\mu\le1$, use $\log_2 b\le\mu b/4+\log_2(4/\mu)$ from $\log_2 u\le u$ for $u>0$. It suffices to take $A\ge\max(2/\mu,6+2\log_2(4/\mu))$.

### 5.3. Short lags in the odd-step exponent word

For $Q_0=1$ write $2^{e_i}X_{i+1}=3 X_i+1$ for successive odd states. The letter $e_i$ expands to $10^{e_i-1}$ on the shortcut clock. Suppose $q$ consecutive letters have a simple full shortcut segment, and let
$$
 s=\#\{d\le i<q:e_i\ne e_{i-d}\},\qquad 1\le d<q .
$$
Then (5) applies with $K=s+2$, $L=2d$ and a fixed $A$ for $\theta=1/2$ in §5.2. In fact the first $d$ letters form one tail. In the remaining word cut just after each failed comparison. Each piece is a number of full copies of a $d$-letter word followed by at most $d$ letters, allowing zero full copies. All complete copies are taken from the correctly predicted part. If one copy has binary length at most $2d$, use §5.1 and the remaining letters as the tail. Otherwise the copies together have fewer than half their binary positions odd and the entire piece is a tail by §5.2. This proof requires no bound on the maximum letter.

On a primitive cycle of odd period $q$, start at a minimum and take $q-1$ odd departures, using $d=\min(h,q-h)$ for any nonidentity shift $h$. The segment is simple, and its number of errors is at most the cyclic mismatch count $s_e(h)$. The binary period is at most $2q$, so the [uniform two-logarithm bound](approximations.md) and the cycle product give $H(X_0)\le21+16\log_2 q$. Consequently (4) gives
$$
      s_e(h)\ge(1/C-o(1))\log_2(q/d)\,\log_2\log_2(q/d)
                                             \quad(q/d\to\infty).
                                                                    \tag{13}
$$
Indeed $\log_2((q-1)/(22+16\log_2 q+2d))\sim\log_2(q/d)$ in this limit, by separating $d\le\log_2 q$ and $d>\log_2 q$.

The [predictor and packing arguments](odd-lag-growth.md#4-the-word-of-exponents) give two further consequences. For a deterministic predictor with $d$ states and $s$ errors on a simple segment, $K=s+2$, $L=2d$ still work. A correct stretch has a transient and repeated copies of a period, with a possible unfinished copy. Combine that last copy, the next error and the next transient into a tail of at most $2d$ letters, using the same test on complete copies. For the number $N(S)$ of rotations of a primitive cycle at distance at most $S$, including the identity,
$$
                N(S)\le 2^{(2C+o(1))S/\log_2 S}                  \tag{14}
$$
uniformly in the period. Indeed two of the rotations have circular distance $d\le q/N(S)$ and hence give a shift of distance at most $2S$ by the triangle inequality. Along any sequence with $N(S)\to\infty$ apply (13) and invert its increasing asymptotic bound. Bounded $N(S)$ already satisfies (14) as $S\to\infty$.


## 6. Cycles, near returns and binary shifts

For the near-return assertion suppose that $Q_0=1$ and every tail is empty or consists only of zeros. Both allow $A=2$. Put $y=T^t x$, let $o$ be the number of odd inputs, and set $X=2^r x$ and $p=t+r\ge1$ for any integer $r\ge0$. Suppose at least one of
$$
       \operatorname{sgn}(y-X)=\operatorname{sgn}(3^o-2^p),
                    \qquad |y-X|>X/(32p^{15})                   \tag{15}
$$
fails. Then (3) and (4) hold with
$$
                      R=\frac p{W+5+16\log_2 p}
$$
in place of $t/(H(x)+W)$. A finite bound in place of (5) is
$$
     \log_2(1+R)
       \le 5+\log_2(\Lambda/\eta)
                 +(\lceil K/m\rceil+1)\log_2(\gamma+\varepsilon)+F_m .
                                                                    \tag{16}
$$

To see this, let $z$ be a minimum over the true states, including the endpoints. By the [uniform logarithm estimate](approximations.md),
$$
       |g|\ge1/(16p^{15}),\quad g=p\ln2-o\ln3,\qquad
       \ln(y/X)=-g+E,\qquad 0\le E\le o/(3z).
$$
If $g<0$, (15) follows from $e^a\ge1+a$ for $a>0$. If $g>0$ and (15) fails then $y/X\ge1-1/(32p^{15})$, $X<2y$ and $E\ge1/(16p^{15})-1/(32p^{15}-1)>1/(48p^{15})$. Thus $z<16p^{16}$ and $H(z)\le5+16\log_2 p$. Also $r\le1+H(z)+t$, since $2^r\le X<2y$ and height increases by at most one per step from $z$ to $y$.

If a minimum occurs at a block boundary, cut there. If it lies $j$ steps into a translated part of length $g'$ with source $z_0$, then $z_0\le2^j z$. From (1) and the nonzero translated input one gets
$$
               2^{g'-j}\le 3^L(z+1).
$$
Move forward to the end of that block. The zero tail can only lower the height, so the resulting boundary $w$ satisfies $H(w)\le 2(H(z)+W)$ by the growth bound on the remaining translated steps. A minimum in a zero tail is already at its end.

Group first from $w$ to $y$, then separately from $x$ to $w$. Use one elapsed time throughout, with at most $\lceil K/m\rceil+1$ groups and a single join. The join multiplies $V$ by at most two by $H(x)\le1+H(y)$. The count of large changes uses only elapsed time, so it is unchanged. With
$$
            P=(\gamma+\varepsilon)^{\lceil K/m\rceil+1}2^{F_m}
$$
we get $\eta t\le2P(\Lambda+2)(H(z)+W)$ and $p\le2t+1+H(z)$. Since $\Lambda\ge2$, these bounds imply (16). For a positive cycle one may rotate to the minimum or use (16) directly with $r=0$. A [record return](markers.md) also violates (15), since $y>2^r x$ and $3^o<2^p$. No cut through an arbitrary tail from §5.2 is needed or assumed in this argument.

For a cycle with common odd denominator $Q_0$, the analogous product bound is $z\le16Q_0 p^{16}/3$ for its minimum numerator. Indeed $0<p\ln2-o\ln3\le oQ_0/(3z)$, using the existence of an odd input. Thus $H(z)\le\log_2 Q_0+5+16\log_2 p$. The same cut through a translated part works since $2^{g'-j}\le3^L(z+Q_0)$, and zero tails still lower the height. For a cycle with such blocks we obtain (16) with denominator $W+\log_2 Q_0+5+16\log_2 p$. The extra term $\log_2 Q_0$ may also be absorbed into a factor two in the denominator since $\log_2 Q_0\le W$.

### 6.1. Consequences for binary predictions and shifts

For a simple binary word, a lag $L$ with $s$ errors cuts the segment into at most $s+1$ pieces of period $L$ by cutting at the errors. Here a piece shorter than $L$ is a short word. More generally one may use a cover by partial copies of periods of lengths at most $L$, provided each first complete copy moves its source. This gives (3) and (16) by §5.1. Deterministic predictors with at most $L$ states give the same rate with $K=s+1$ and $L$ replaced by $3L+1$. Indeed a correct stretch consists of a transient and a periodic part. Prepend the possible single error and transient to that part, using a total of at most $L+1$ initial extra symbols. To prepend $j$ symbols with $a$ ones and intercept $Q_0 c_0$ to a translated part (1), replace $(d,f,c)$ by
$$
                    (3^a d,\ d Q_0 c_0+2^j f,\ 3^a c).
$$
This follows by substitution, preserves nonvanishing and costs at most $j+1$ in the level since $c_0\le3^j$. A stretch with no periodic part is just a short word. These assertions assume there is no short return within a repeated part.

In particular the binary order estimate in [Shift-order growth, §§3–4](shift-order-growth.md) can use the constant $C$ in its bound for a short-lag window. We spell out the substitution to make its uniformity clear. A window of length $d'$ with a lag $a<d'$ and $s'$ mismatches within it can be cut into at most $s'+1$ pieces as above on a true simple segment. On a record lap, splitting first at the at most two changes between true arrows and final binary deletions costs at most two further cuts. On deletion pieces the length is at most the initial height. On true pieces apply (5) with $L=a$ and $A=2$, using all such pieces in chronological order, with a common clock. More explicitly, a deletion piece can be taken as a single additional segment of length at most $H$ at its start, whose height does not increase. It multiplies $V$ by at most two. Group the true parts separately, giving at most $\lceil(s'+3)/m\rceil+1$ groups, and allow two factors of two for the deletion portions. Thus
$$
 d'\le \mathcal F(s')\,(H_{\rm start}+a+\log_2(Q_0+1)),\qquad
             \log_2\mathcal F(s')\le(C+o(1))s'/\log_2 s',       \tag{17}
$$
with an effective nondecreasing $\mathcal F$. For example take the maximum over $0\le j\le s'$ of the minimum over $1\le m\le j+3$ of $4(\Lambda/\eta)(\gamma+\varepsilon)^{\lceil(j+3)/m\rceil+1}2^{F_m}$ for $A=2$. When the lag is at least the window length, (17) holds trivially. A full simple cyclic lap may repeat its source at the endpoint. If a period used equals the entire lap, the trivial alternative already applies. Otherwise the first copy of a periodic part of a least lap moves its source.

The rest of the binary shift argument uses only such a uniform window bound, the height comparison for shifted inputs and the elementary packing of windows. Consequently, for a least integer binary lap or a record lap of length $p$ and a shift of order $r$, the number $s$ of mismatches satisfies
$$
       s\ge(1-o(1))\,\frac{\log_2 p}{\log_2\gamma}
                            \min\{r,\log_2\log_2 p\}.            \tag{18}
$$
For clarity, in the notation of [that argument](shift-order-growth.md#4-from-a-short-multiple-back-to-the-original-shift), its (5) and (13) apply with $F_s$ replaced by $\mathcal F(s)$, since $H+a+1\le H+6a$ for $Q_0=1$. One may assume $s\le 2\log_2 p\,\log_2\log_2 p$, as larger counts already imply (18) and $C>1/2$. Then $B_{s+1}=O((1+\log_2 p+s)^2)$ there. If $r\le s+1$, the disjoint low windows in (5) give $\log_2 p\le Cs/r+O(\log_2\log_2 p)$. If $r>s+1$, the short multiple used in (13) gives $\log_2 p\le(C+o(1))s/\log_2 s+O(\log_2\log_2 p)$ by (17). In the second case $s$ must grow, and $\log_2 s\ge\log_2\log_2 p-O(1)$. These two inequalities give (18).

This is a statement on the binary clock. The [order bound on the odd-step word](moving-rotation-order.md) has different hypotheses and growth.

## Scope and references

The arithmetic input is [the uniform count for varying rational systems](moving-intervals.md), proved using results of J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), Annals of Mathematics **177** (2013), 513–590. Sections 5 and 6 use the [odd-lag reduction](odd-lag-growth.md), the [uniform bound on two logarithms](approximations.md) with its [Lean certificate](../../ConjectureLab/LogTwoThreeCertificate.lean), and [the window argument for binary shifts](shift-order-growth.md).

For a first visit, the ordinary elapsed time is the shortcut time plus the odd count, hence lies between $t$ and $2t$. The change in the logarithmic bound is at most one. None of these estimates supplies a universal bound on the number of runs, incorrect guesses or translated parts needed to reach 1.

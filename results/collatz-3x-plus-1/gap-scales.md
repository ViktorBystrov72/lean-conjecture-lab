# Quantitative meeting times for two Collatz paths with an odd-step budget

Use the shortcut map $T(2z)=z$, $T(2z+1)=3z+2$. Write $u_i(z)$ for the number of odd inputs before time $i$. Two starts have met at time $i$ if both their states and their counts agree. This persists. All starts are positive integers. Write $\gamma=\log_2 3$, and use $\log$ for the natural logarithm.

The [qualitative bound for gaps](gap-bound.md) is uniform in the starts and the size of their difference. We give quantitative estimates, including a bound on the number of exceptional dyadic scales. The count is unconditional. It does not locate the last exception. A separate conditional statement gives computable thresholds under an effective truncated Vojta inequality.

## 1. Results

For an integer $M\ge1$ let $F(M)$ be the supremum of $(t-b)_+=\max(t-b,0)$ over integers $t,b\ge0$ and pairs $x,y$ such that
$$
      |x-y|\le 2^b,\qquad u_t(x),u_t(y)\le M,
      \qquad (T^t x,u_t(x))\ne(T^t y,u_t(y)).
                                                               \tag{1}
$$
A scale of $M$ means $\lfloor\log_2 M\rfloor$. For a positive integer $s$ put
$$
             B(M,s)=\frac{2M^2}s+\frac{4M^2}{s^2}+28M .
$$

**Theorem 1.** For each integer $s\ge2$, the number of scales on which **some** $M\ge128s^3$ has $F(M)>B(M,s)$ is at most
$$
                   D(s)=2^{7s+O(\log(s+1))}.                     \tag{2}
$$
An explicit upper bound is given in (12). The statement is simultaneous for all $x,y,b,t$. In particular it bounds the least uniform meeting deadline $H^*(M)$ for neighbours by $1+\lfloor B(M,s)\rfloor$ on every remaining scale.

For every fixed $0<c<1/7$, outside a set of at most $J^{7c+o(1)}$ scale indices in $0,\ldots,J$, one has
$$
       F(M)\le \left(\frac2c+o(1)\right)
                     \frac{M^2}{\log_2\log_2 M}.                 \tag{3}
$$
One can also obtain $14+o(1)$ in place of $2/c+o(1)$ with an exceptional set of natural density zero. Density here always refers to scale indices. Taking $s=o(\log_2\log_2 M)$ instead gives $J^{o(1)}$ exceptions with the corresponding bound $B(M,s)$.

In the [leading-prefix decoder](odd-budget.md) under the promise $u_{n-1}(x)\le M$, the rows must agree by precision
$$
                       R\ge3M+2+\lfloor B(M,s)\rfloor             \tag{4}
$$
on the good scales, unless the entire $n$-bit input is read sooner. This reduces the number of leading bits needed for the intermediate state and count, and for the exact first visit under the corresponding promise. The decoder tests agreement itself and needs no list of good scales.

For every fixed $s$, $F(M)\le B(M,s)$ eventually, and therefore $F(M)=o(M^2)$, recovering the qualitative estimate. In §6 we address two issues concerning effective thresholds. The first is a precise limitation of using monotonicity with an interval count. The second is a necessary arithmetic consequence of any effective uniform $o(M^2)$ estimate.

The argument has two steps. A short list of odd inputs over a long interval yields an exceptional scale for a sum of powers of two and three. We choose the end of the interval before deleting vanishing subsums. This keeps a divisibility gain proportional to the number of surviving terms. The two lists of exponents of three vary over short intervals separately. These facts keep the count in (2) exponential in $s$. To apply the estimate over a whole trajectory we use the **current difference of counts** as a local budget. The sum of these differences, taken before the individual odd inputs, is at most $M^2$.

## 2. An interval estimate for a sparse sum

The analytic input is [Evertse and Ferretti, Theorem 1.2 and (1.7)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4), with $S=\{\infty,2,3\}$. Here is the specialization. For each $v\in S$ take $m\ge2$ independent forms from
$$
                   X_1,\ldots,X_m,\quad X_1+\cdots+X_m .
$$
Take rational weights $c_{iv}$ with $\sum_i c_{iv}=0$ at each place and $\sum_v\max_i c_{iv}\le1$. Use the coordinates and zero weights elsewhere. Set
$$
     H_Q(z)=\prod_v\max_i\bigl(|L_{iv}(z)|_v Q^{-c_{iv}}\bigr),
       \qquad |p|_p=p^{-1}.
$$
Fix $0<\lambda\le1$. If $z$ is a rational vector with no nonempty vanishing subsum and $H_Q(z)\le Q^{-\lambda}$, then $Q<m^{1/\lambda}$ or $Q$ belongs to one of at most
$$
             10^5\,4^m m^{10}\lambda^{-2}\log(6m/\lambda)
$$
intervals $[Q_i,Q_i^\omega)$, where $\omega=\lambda^{-1}\log(6m)$. Indeed the distinguished proper subspace in their theorem requires a vanishing subsum by (1.7) and Lemma 15.3. The number of intervals is uniform. Their locations can depend on the chosen weights.

Fix $s\ge2$. Consider integers $K\ge128s^2$, a nonzero integer $G$ with $|G|\le3^K$, and a list of at most $s-1$ signed events
$$
       \epsilon_j 2^{p_j}3^{v_j},\qquad
       \epsilon_j\in\{-1,1\},\qquad 0\le p_j<2K,\qquad 0\le v_j\le K,
$$
with integral exponents. The events come from two rows. In each row the $v_j$ in chronological order are nonincreasing and vary by at most $s$. Ties in the binary exponents may be ordered consistently with each row. Assume that for each integer $1\le u\le2K$
$$
        0\ne G+\sum_{p_j<u}\epsilon_j 2^{p_j}3^{v_j}
                                        \in 2^u\mathbb Z .        \tag{5}
$$

**Lemma 2.** The number of distinct scales of $K$ satisfying these conditions is at most $D_0(s)$, where
$$
 \begin{aligned}
 \lambda&=1/(512s),\qquad
 \omega_s=\lambda^{-1}\log(6s),\qquad
 A_s=10^5 4^s s^{10}\lambda^{-2}\log(6s/\lambda),\\
 C_s&=2s\,2^s(128s+1)^2(s+1)^2
                     \binom{\lfloor19s/3\rfloor}{s},\\
 D_0(s)&=2+\log_2\bigl(1+64s\log_2 s\bigr)
                             +C_s A_s(2+\log_2\omega_s).          \tag{6}
 \end{aligned}
$$

### 2.1. Choosing the prefix

Treat $G$ as an extra entry at position zero, placed first. For $0\le u\le2K$ let $N(u)$ count all entries at positions strictly less than $u$, including $G$ if $u>0$. Put
$$
             a=27/17,\qquad e=2-a=7/17 .
$$
We have $\gamma<a$ by $3^{17}<2^{27}$. Choose the largest integer $u$ maximizing
$$
                  u-aK\,\mathbf1_{\{u>0\}}-eK N(u)/s .
$$
The value at $2K$ is nonnegative since $N(2K)\le s$. Thus $u>0$, including the case of a tie with zero.

From the entries at positions less than $u$ delete vanishing nonempty subsums until none remain. The remaining $m$ entries have nonzero total by (5). Let $p$ be their least position, and let $I$ be one if $G$ remains and zero otherwise. Comparing the maximum with the score at $p$ gives
$$
      H:=u-p\ge aK I +eK m/s .                                   \tag{7}
$$
Indeed $N(u)-N(p)\ge m$ and if $G$ remains then $p=0$. Divide all remaining entries by $2^p$. In order of position write them as $z_i=c_i2^{r_i}3^{w_i}$ with
$$
       0=r_1\le\cdots\le r_m<H,\quad 0\le w_i\le K,\quad
       2^H\mid\sum_i z_i .
$$
The $c_i$ are signs, except that when $I=1$ we put $c_1=G$ and $w_1=0$. The case $m=1$ is impossible by (7) since $0<|c_1|\le2^{aK I}<2^H$. The surviving events retain the two row conditions.

### 2.2. A grid uniform in the local budget

Round $r_i/K$ and $\gamma w_i/K$ down to multiples of $3/(8s)$ and $1/(64s)$ respectively, writing the results as $P_i,V_i$. At infinity and 3 take all coordinates. At 2 replace the first coordinate by the sum of all coordinates. Upper bounds $l_{iv}$ for $K^{-1}\log_2|L_{iv}(z)|_v$ are
$$
 \begin{aligned}
  l_{i,\infty}&=P_i+V_i+\frac{25}{64s}+a I\mathbf1_{\{i=1\}},\\
  l_{i,3}&=-V_i,\\
  l_{1,2}&=-aI-e m/s,\qquad l_{i,2}=-P_i\quad(i>1).
 \end{aligned}                                                    \tag{8}
$$
In the first row the total rounding loss is at most $3/(8s)+1/(64s)$. At 2 use (7). Since $P_1=0$,
$$
              \sum_{i,v} l_{iv}
                 \le-(e-25/64)m/s\le-m/(64s).
$$
The three ranges sum to less than 8. At infinity the large coefficient occurs only with $P_1=V_1=0$. At 2 use $a+e=2$. Center the lists with their placewise means $\bar l_v$ and take
$$
     c_{iv}=(l_{iv}-\bar l_v)/8,\qquad Q=2^{8K}.
$$
Integrality elsewhere gives $H_Q(z)\le2^{K\sum_v\bar l_v}\le Q^{-\lambda}$.

There are at most $s$ choices of $m$ and two of $I$. The sorted $P_i$ take values on a grid with indices between zero and $\lfloor16s/3\rfloor$, giving at most $\binom{\lfloor19s/3\rfloor}{s}$ lists. For the $V_i$ specify the row of each event in at most $2^s$ ways. Within a row the range before rounding is at most $\gamma s/K<1/(64s)$. Thus the rounded row uses at most two adjacent values in monotone order. An upper index and a splitting location specify the row, giving at most $(128s+1)(s+1)$ choices including an empty row. All systems are therefore covered by $C_s$ choices.

The initial range of the interval theorem gives $K<64s\log_2 s$. Each other interval gives a ratio at most $\omega_s$ in $K$, meeting at most $2+\log_2\omega_s$ dyadic scales. This proves Lemma 2. Finally,
$$
     \binom{\lfloor19s/3\rfloor}{s}
       \le \left(\frac{19}3(19/16)^{16/3}\right)^s<16^s ,
$$
by the binomial theorem with ratio $3/16$ and $(19/16)^{19}<27$. In particular $D_0(s)\le 2^{7s+O(\log(s+1))}$.

## 3. The local budget and the whole path

Write $X_i=T^i x$, $Y_i=T^i y$, $a_i=u_i(x)$, $b_i=u_i(y)$, and
$$
        j_i=\max(a_i,b_i),\qquad m_i=\min(a_i,b_i),
                      \qquad h_i=j_i-m_i .
$$
Here $b_i$ is a count and $b$ without a subscript is the initial distance exponent in (1). Define
$$
       d_i=3^{-a_i}X_i-3^{-b_i}Y_i,\qquad
       Z_i=3^{m_i}d_i,\qquad g_i=3^{j_i}d_i=3^{h_i}Z_i .
$$
For every $i\le t$, $g_i$ is a nonzero integer. Indeed a state with positive odd count is prime to three, by the last odd step and the subsequent halvings. If the counts differ, one term of $g_i$ is a multiple of three and the other is a unit. At equal counts, zero means that the paths have met, contrary to (1).

For the input parities $\sigma_i,\tau_i$ the recurrences give
$$
          2d_{i+1}=d_i+\sigma_i3^{-a_{i+1}}-\tau_i3^{-b_{i+1}}.  \tag{9}
$$
The two correction terms before subtraction lie in $[0,1/3]$. Thus $|d_i|\le2^{b-i}+1/3$. Also
$$
              2|Z_{i+1}|\le3^{m_{i+1}-m_i}|Z_i|+1 ,
$$
since the corrections after multiplication by $3^{m_{i+1}}$ lie in $[0,1]$.

Suppose $t>b$ and put $V_i=\max(0,\log_2|Z_i|)$. We have $V_b\le1+\gamma M$. At a step increasing the lower count $m_i$ the increase in $V_i$ is at most one. There are at most $M$ such steps. At every other step $V_i$ cannot increase, and if $|Z_i|>2$ it decreases by at least $\log_2(4/3)=2-\gamma$ since $(|Z_i|+1)/2\le3|Z_i|/4$. Hence
$$
 \#\{b\le i<t: |Z_i|>2\}\le M+\frac{1+(\gamma+1)M}{2-\gamma}
                             \le10M .                            \tag{10}
$$

Suppose $M\ge128s^3$. At each time $i$ with $|Z_i|\le2$ use the integer
$$
                       K_i=h_i+s+1+\lceil M/s\rceil .
$$
We have $128s^2\le M/s\le K_i\le3M$. Suppose there are $2K_i$ steps left. If the two paths together have fewer than $s$ odd inputs in those steps, multiply (9) by $3^{j_i+s}$ throughout this block. The initial integer
$$
                       G=3^s g_i
$$
satisfies $0<|G|\le2\cdot3^{h_i+s}\le3^{K_i}$. An odd input of the first path at relative time $p$ contributes $2^p3^{j_i+s-a_{i+p+1}}$ to the expanded numerator. The second path contributes the analogous term with a minus sign and count $b_{i+p+1}$. All ternary exponents are nonnegative because the block spends fewer than $s$ odd inputs. In each row they decrease by one at each of its odd inputs and are bounded above by $h_i+s$. The prefix numerator through $u$ steps is $2^u3^{j_i+s}d_{i+u}$, a nonzero multiple of $2^u$. All hypotheses of Lemma 2 hold.

It follows that outside at most $(3+\lceil\log_2 s\rceil)D_0(s)$ scales of $M$, every such block contains at least $s$ odd inputs. Indeed a scale $j$ of $M$ can only use scales of $K_i$ in $[j-\lceil\log_2 s\rceil,j+2]$. This is a simultaneous exclusion, independent of the trajectory.

Process the interval from $b$ to $t$ in order. At a time with $|Z_i|>2$ take one step. Otherwise, if $2K_i$ steps are available, take the full block of that length, marking its first $s$ odd inputs from the two paths together. If fewer steps remain, stop and charge the remaining length to a final interval of length less than $6M$. There are at most $2M/s$ full blocks.

Order the odd inputs on the two paths chronologically, breaking ties in any fixed way. Regard each input as a separate increment of one of the two counts. Let $h(e)$ denote the absolute count difference just before the increment $e$ in this ordering, including the effect of the first increment in a tie when considering the second one. Then
$$
                     \sum_e h(e)\le M^2 .                        \tag{11}
$$
To see this, extend the increments to an increasing lattice path ending at $(M,M)$. After $k$ increments the absolute difference is at most $\min(k,2M-k)$. The sum of these bounds from $k=0$ to $2M-1$ is $M^2$. All summands are nonnegative.

Within a full block starting at $i$, the $l$th marked event has $h(e)\ge h_i-(l-1)$. Therefore its block has length
$$
  2K_i\le\frac2s\sum_{e\ \mathrm{marked\ in\ block}}h(e)
                        +3s+1+2\lceil M/s\rceil .
$$
By (10)–(11) and disjointness of the marked events,
$$
 \begin{aligned}
 t-b
 &\le16M+2M^2/s+(2M/s)(3s+1+2\lceil M/s\rceil)\\
 &\le 2M^2/s+4M^2/s^2+28M .
 \end{aligned}
$$
This proves Theorem 1 with
$$
                 D(s)=(3+\lceil\log_2 s\rceil)D_0(s).              \tag{12}
$$
Starting at $b+1$, the same processing with a fixed parameter $K_i=M$ and the initial difference $3^M d_i$ yields a simpler estimate of order $4M^2/s$, since $|d_i|\le 1/2+1/3$ there. The use of (11) accounts for the smaller leading constant in $B(M,s)$.

## 4. Density and the prefix application

For a scale index $j\ge2$ take $s=\lfloor c\log_2 j\rfloor$ when this is at least two. The lower bound $M\ge128s^3$ holds automatically for all sufficiently large $j$ with an effective threshold. Up to index $J$ the number of exceptional indices is bounded by an effective initial constant plus
$$
                   \sum_{2\le s\le c\log_2 J}D(s)
                       \le J^{7c+o(1)} .
$$
Since $\log_2 j=\log_2\log_2 M+o(1)$, this proves (3). To get the constant 14 take
$$
             s=\left\lfloor
                \frac{\log_2 j-\sqrt{\log_2 j}}7
                \right\rfloor
$$
for large $j$. The same sum is $o(J)$ by (2). For a general schedule $s(j)=o(\log_2 j)$ tending to infinity, use $\max_{j\le J}s(j)$ as the summation limit to get $J^{o(1)}$.

For completeness, the decoder in [Odd budget, §3](odd-budget.md) takes $R+1$ leading bits forming the integer $W$, leaving $q=n-1-R$ bits. A row $a\in[0,M]$ starts at $Y_a=\lceil 3^a W/8^a\rceil$, requires $3\nmid Y_a$ when $a>0$, and proposes the state and total count after $R-3a$ further steps, subject to the cap $M$. The cited inverse construction gives a positive $v$ with
$$
 T^{M+q+3a}v=Y_a,\quad u_{M+q+3a}(v)=a,\quad
                      |v-2^M x|\le 2^{M+q+3M+1}.
$$
Indeed $M+q+3a\ge4a$ permits successive inverse steps to odd units modulo three, padded by halvings. At $t=M+q+R$ the two counts are at most $M$ for every surviving row and the actual input. Taking $b=M+q+3M+1$ gives $t-b=R-3M-1$. Thus (4) forces agreement for all survivors. Existence of a survivor, the unconditional stopping rule and the reduction from the intermediate pair to the first visit are as in [Odd budget, §§1–2](odd-budget.md). With doubling, the number of bits read is at most twice the sufficient precision plus a constant. In particular it is at most $(28+o(1))M^2/\log_2\log_2 M$ outside a set of scales of natural density zero. This does not require a test of membership in the exceptional set.

## 5. Computable pointwise thresholds conditional on V

Let V denote the effective truncated Vojta inequality stated in [the conditional parametric Subspace Theorem](vojta-parametric-subspace.md). The cited December 2026 manuscript is unverified here. Only this section uses V.

For fixed $s$ the systems (8) are effectively enumerable and the weights are rational. Theorem 1 of that conditional reduction bounds the last $Q$ outside the distinguished space of Evertse and Ferretti. In the present systems it suffices to use the qualitative zero-subsum description of that space from (1.7). Hence V gives a computable upper bound $K_0(s)$ on every exceptional $K$ of Lemma 2. For
$$
                    M>\max(128s^3,s K_0(s))
$$
all blocks in §3 have $K_i>K_0(s)$. This makes $B(M,s)$ a pointwise bound with an effective threshold for every $s$, hence makes $F(M)=o(M^2)$ effective under V. There is no claim of a practical size for this threshold.

## 6. What a uniform estimate would require

### 6.1. A limitation of amplification by monotonicity

The function $F$ is nondecreasing. A large value at one budget forces large values at larger budgets compared with the original bound. This does not suffice to extract an effective rate from the count (2). The following model proves the limitation even if a stronger scaling property is added.

Fix any positive candidate rate $\psi(M)\to0$. Choose positive integers $M_j$ increasing so rapidly that $\psi(2M_j)<1/(8j)$. Define, for positive integer $M$,
$$
           f(M)=\max\left(0,\ \max_{M_j\le M}
              \left\lfloor\frac{M_j(M-M_j)}j\right\rfloor\right).
$$
This is nondecreasing, satisfies $f(aM)\ge a f(M)$ for integers $a\ge1$, and $f(M)\le M^2/4$. It is $o(M^2)$ since the first finitely many linear functions contribute $O(M)$ and each later function contributes at most $M^2/(4j)$. Nevertheless $f(2M_j)>\psi(2M_j)(2M_j)^2$ for $M_j$ sufficiently large relative to $j$.

If $f(M)>2M^2/s$, some $j$ satisfies $M_j\le M<sM_j/(2j)$, so $j<s/2$. There are at most $(s/2)(2+\log_2 s)$ such scales in total, far below (12). The example even admits bounds on the number of intervals of fixed multiplicative ratio, by using dyadic intervals. This proves a statement about the **information** in monotonicity and a scale count. It makes no assertion that a Collatz trajectory realizes the model. Any uniform effective argument must use additional structure.

### 6.2. A divisibility obstruction from periodic words

For a binary word $w$ of length $L$ with $a\ge1$ ones at $0\le i_1<\cdots<i_a<L$, put
$$
           C_w=\sum_{r=1}^a2^{i_r}3^{a-r},\qquad Q=2^L-3^a .
$$
Suppose $2^L\ge2\cdot3^a$. For any two such words $u,v$ with the same $L,a$, let $h\ge1$ satisfy
$$
                         Q\mid 3^h C_v-C_u .                   \tag{13}
$$
Then for every $j\ge1$,
$$
                      F(h+aj)\ge Lj-2a-1 .                    \tag{14}
$$

**Proof.** Take an arbitrarily large positive $Y$ with $QY\equiv C_v\bmod 2^{Lj}$ and put
$$
          X=3^hY-(3^h C_v-C_u)/Q .
$$
This is a positive integer for sufficiently large $Y$, and $QX-C_u=3^h(QY-C_v)$. Thus $3\nmid X$, since $Q C_u$ is prime to three. From $QY\equiv C_v\bmod 2^L$ the first $L$ parities are exactly $v$. Indeed $3^aY+C_v\equiv0\bmod2^L$ first forces the initial parity and then gives the corresponding congruence on the suffix by substitution. Moreover
$$
                Q T^L Y-C_v=\frac{3^a}{2^L}(QY-C_v).
$$
Iteration gives $v^j$ from $Y$ and likewise $u^j$ from $X$.

Choose $l=4h$ and prepend $l$ steps with $h$ odd inputs to $X$, obtaining a positive start $x$. This is possible since for each odd-step inverse target $z$ prime to three, at least one of the two $1\le e\le4$ satisfying $2^e z=1\bmod 3$ has $2^e z\ne1\bmod 9$. The two candidates differ by a factor of four before subtraction of 1. Then $(2^e z-1)/3$ is positive, odd and prime to three. Pad the start by halvings. Put $y=2^l Y$.

For a word of length $l$ with $h$ ones, $0\le C\le(3^h-1)2^l/4$ by bounding the individual powers of two by $2^{l-1}$. Apply this to the prepended word and also use $C_u,C_v\le(3^a-1)2^L/4$. We obtain
$$
 \frac{|x-y|}{2^l}
   \le \frac{|C_v-3^{-h}C_u|}{Q}+\frac14
   \le \frac{3^a-1}{2}+\frac14 < 2^{2a+1}.
$$
At time $l+Lj$ the counts are $h+aj$ and $aj$. Taking $b=l+2a+1$ proves (14). $\square$

In particular take $u=v=10^{L-1}$, $L\ge3$, so $C_u=C_v=1$. In this case $1/Q+1/4<1$ permits $b=l$. Thus
$$
              2^L-3\mid3^h-1 \quad\Longrightarrow\quad
                              F(h+j)\ge Lj .                  \tag{15}
$$
This is the repeated difference mechanism of [Late meetings](late-meetings.md), with the choice of arbitrary input distance allowed in (1). Taking $j=h$ shows that an effective uniform $o(M^2)$ bound for $F$ would imply an effective limit
$$
                  \operatorname{ord}_{2^L-3}(3)/L\ \longrightarrow\ \infty.
$$
Indeed $2^L-3\le3^h-1$ already gives $h\ge (L-1)/\gamma$. A purported computable threshold for $F(2h)/(2h)^2$ then bounds $L/(4h)$ effectively. For a fixed $a$, (14) gives an analogous obstruction with two different sparse words.

## Sources and scope

* J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), Annals of Mathematics **177** (2013), 513–590. We use Theorem 1.2, (1.7) and Lemma 15.3.
* [Gap bound](gap-bound.md) gives the normalization behind (9) and the earlier qualitative bound. Choosing a prefix by its penalized length is related to the trimming argument in [Sparse height increments](sparse-height-increments.md).
* [Late meetings](late-meetings.md) constructs genuine neighbours with a repeated difference. [Odd budget](odd-budget.md) supplies the decoder used in §4.
* [An effective rational parametric Subspace Theorem from truncated Vojta](vojta-parametric-subspace.md) gives the conditional input in §5, based on the statement of [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf). That external manuscript has not been verified here.

The argument is a research manuscript. The unconditional rate (3) allows exceptional scales of unknown magnitude. It does not bound all first-visit times, nor does it imply convergence.

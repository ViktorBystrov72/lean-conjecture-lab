
# A smaller exceptional set for the odd-budget prefix bound

Use the shortcut map $T(2z)=z$, $T(2z+1)=3z+2$ on positive integers, and let $u_i(x)$ count odd inputs in the first $i$ steps. A meeting means equality of both current states and both counts. It persists under further steps.

For $M\ge1$, write $F(M)$ for the supremum of $(t-b)_+$ under
$$
     |x-y|\le2^b,\qquad u_t(x),u_t(y)\le M,\qquad
             (T^t x,u_t(x))\ne(T^t y,u_t(y)),\qquad t,b\ge0          \tag{1}
$$
with integer parameters. Put $\gamma=\log_2 3$. A scale of $M$ is the integer $\lfloor\log_2 M\rfloor$. We use the [varying-systems interval bound](moving-intervals.md) to sharpen the [quantitative meeting estimate](gap-scales.md). We include the argument, since the length of the local window and the role of the changing weights affect the leading constant.

## 1. Statements

For integers $s\ge3$ put
$$
 \begin{split}
       B_s(M)&=\gamma M^2/s+5 M^2/s^2+24M,\\
       P_s&=2^s(2^{14}s^3)^{100},\qquad
       D_s=6s(3+\lceil\log_2 s\rceil)P_s .
 \end{split}
$$

**Theorem.** At most $D_s$ scales contain **any** integer $M\ge s^2$ with $F(M)>B_s(M)$. In particular, outside a set of scale indices of natural density zero, uniformly on the remaining scales,
$$
                F(M)\le(\gamma+o(1))\frac{M^2}{\log_2\log_2 M}. \tag{2}
$$

For the [odd-budget decoder](odd-budget.md) at binary length $n$ the same leading constant $\gamma$ suffices for the number of leading digits read if one uses the slower precision growth in §4. The promise is $u_{n-1}(x)\le M$ for the intermediate state and count, or a first visit with at most $M$ odd inputs for the exact first visit. Doubling the precision as in the original rule gives $2\gamma$ instead. Both schedules test agreement directly, without computing any set of exceptional scales.

These are unconditional estimates in the sense of relying on no conjectural arithmetic input. The varying-systems argument is a separate research manuscript pending review. The argument yields a computable bound on the *number* of exceptional scales. It does not give their locations or an effective rate for all $M$.

## 2. A sum allowing arbitrary order of the exponents

Let $K\ge1$ be an integer, $R=\lceil(\gamma+1/s)K\rceil$, and take $0<|G|\le3^K$ integral. Consider at most $s-1$ events
$$
       \epsilon_j2^{p_j}3^{v_j},\qquad
       \epsilon_j\in\{-1,1\},\quad 0\le p_j<R,\quad 0\le v_j\le K
$$
with integer exponents. We allow repeated positions and arbitrary order of the $v_j$. Suppose
$$
         0\ne G+\sum_{p_j<u}\epsilon_j 2^{p_j}3^{v_j}
                                \in2^u\mathbb Z
                  \qquad (1\le u\le R,\ u\in\mathbb Z).           \tag{3}
$$
Then at most $6sP_s$ scales of $K$ admit such data.

To prove this, put $G$ first at position zero. Let $N(u)$ count all entries of position strictly below $u$, including $G$ for $u>0$. Choose the largest integer $u\in[0,R]$ maximizing
$$
               u-\gamma K{\bf1}_{u>0}-K N(u)/s^2 .
$$
The value at $R$ is nonnegative by $N(R)\le s$, so $u>0$. Remove vanishing nonempty subsums from its prefix until none remains. By (3) the total stays nonzero. Let $m$ be the number retained, $p$ their least position and $I$ the indicator that $G$ remains. Comparison with the score at $p$ gives
$$
                      H:=u-p\ge \gamma KI+Km/s^2 .               \tag{4}
$$
Here $N(u)-N(p)\ge m$, and $I=1$ implies $p=0$.

Divide the retained terms by $2^p$ and write them as
$$
          z_i=c_i2^{r_i}3^{w_i},\qquad
          0=r_1\le\cdots\le r_m<H,\qquad 0\le w_i\le K .
$$
The coefficients are signs except that if $G$ remains it is $c_1$ with $w_1=0$. The sum is divisible by $2^H$. A single term is impossible, since then $|c_1|\le2^{\gamma KI}<2^H$.

Use the coordinates at infinity and 3. At 2 replace the first coordinate by the total sum. The following unrounded numbers are upper bounds for the binary logarithms of the corresponding absolute values, normalized by $K$,
$$
 \begin{split}
      l_{i\infty}&=(r_i+\gamma w_i)/K+\gamma I{\bf1}_{i=1},
       \qquad l_{i3}=-\gamma w_i/K,\\
      l_{12}&=-H/K,\qquad l_{i2}=-r_i/K\quad(i>1).
 \end{split}
$$
By (4) their sum over rows and places is at most $-m/s^2$. Their three ranges sum to less than 16 by $H\le R\le3K$. Centering at the respective means and dividing by 16 gives normalized weights for $Q=2^{16K}$, with twisted height at most $Q^{-1/(16s^2)}$ by integrality elsewhere. There is no nonempty vanishing subsum.

The coordinate-sum case of [Theorem 1 for varying systems](moving-intervals.md) applies with $H_{\rm coeff}=1$ and $\lambda=1/(16s^2)$. Its parameter $P$ is at most $P_s$ for all $2\le m\le s$. With $\ln Q\ge 2^{P_s}$ there are at most $P_s$ indices $\lfloor\log_2\ln Q\rfloor$ per dimension. Each costs at most two indices of $K$. The initial range costs at most $P_s+1$ further indices of $K$ in all. This proves the stated $6sP_s$ bound. In particular the changing real weights and the ordering of the ternary exponents cost no extra list count.

## 3. Using the difference of counts at the current time

Let $X_i=T^i x$, $Y_i=T^i y$, $a_i=u_i(x)$, $b_i=u_i(y)$ and put
$$
   j_i=\max(a_i,b_i),\quad m_i=\min(a_i,b_i),\quad h_i=j_i-m_i,
   \quad d_i=3^{-a_i}X_i-3^{-b_i}Y_i,\quad
                   Z_i=3^{m_i}d_i,\quad g_i=3^{j_i}d_i .
$$
Under (1), $g_i$ is a nonzero integer throughout $0\le i\le t$. At unequal counts the state in the row of larger count is prime to 3 by its preceding odd step and subsequent halvings. At equal counts a zero would give a meeting. For parities $\sigma_i,\tau_i$ in the two rows,
$$
       2d_{i+1}=d_i+\sigma_i3^{-a_{i+1}}-\tau_i3^{-b_{i+1}}.    \tag{5}
$$
Consequently $|d_i|\le2^{b-i}+1/3$ and $2|Z_{i+1}|\le 3^{m_{i+1}-m_i}|Z_i|+1$.

Assume $t>b$. As in [the local budget argument](gap-scales.md#3-the-local-budget-and-the-whole-path), at most $10M$ times in $[b,t)$ have $|Z_i|>2$. Indeed $\max(0,\log_2|Z_b|)\le1+\gamma M$. This nonnegative potential increases by at most one on a step increasing $m_i$, of which there are at most $M$. On any other step it does not increase and drops by at least $2-\gamma$ if $|Z_i|>2$. Thus the count is at most $M+(1+(\gamma+1)M)/(2-\gamma)\le10M$.

At a time $i\ge b$ with $|Z_i|\le2$ set
$$
           K_i=h_i+s+1+\lceil M/s\rceil,\qquad
           R_i=\lceil(\gamma+1/s)K_i\rceil .
$$
For $M\ge s^2$, $M/s\le K_i\le 2M$, since $s+2+M/s\le M$ for $s\ge3$. If $R_i$ steps remain and together the paths have fewer than $s$ odd inputs in this window, expand (5) with multiplier $3^{j_i+s}$. The initial term is $G=3^s g_i$, with $0<|G|\le2\cdot 3^{h_i+s}\le3^{K_i}$. A first-row odd input at relative position $p$ contributes
$$
                      2^p 3^{j_i+s-a_{i+p+1}},
$$
and the second row contributes the corresponding negative term with $b_{i+p+1}$. Their ternary exponents are nonnegative and at most $h_i+s$. The prefix sum at length $u$ is $2^u3^{j_i+s}d_{i+u}$, a nonzero multiple of $2^u$. This gives exactly (3).

For any given scale $j$ of $M$, all scales of $K_i$ lie in $[j-\lceil\log_2 s\rceil,j+2]$. Thus outside at most $D_s$ indices of $M$, every available window as above contains at least $s$ odd inputs.

Scan from $b$ to $t$. If $|Z_i|>2$, take a single step. Otherwise take the full window and mark its first $s$ odd inputs across the two rows. Stop if a full window does not fit. There are at most $2M/s$ full windows, and the final remainder has length less than $4M+1$ by $\gamma+1/s<2$. Order all individual odd inputs chronologically with any fixed order on ties. Write $h(e)$ for the count difference in absolute value just before such an increment $e$, including any earlier increment at the same time. Then
$$
                    \sum_e h(e)\le M^2 .                          \tag{6}
$$
Indeed extend the increments from $(0,0)$ to $(M,M)$. After $j$ increments the difference is at most $\min(j,2M-j)$, and summing over $0\le j<2M$ gives (6).

At a full window starting at $i$, its $l$th marked event has $h(e)\ge h_i-(l-1)$. Consequently
$$
     R_i\le\frac{\gamma+1/s}{s}\sum_{e\ {\rm marked}} h(e)
                                 +3s+4+2M/s.
$$
This follows from $K_i\le s^{-1}\sum h(e)+(s-1)/2+s+2+M/s$. The marked lists are disjoint. By (6),
$$
 \begin{split}
 t-b&\le 15M+(\gamma+1/s)M^2/s+(2M/s)(3s+4+2M/s)\\
    &\le \gamma M^2/s+5M^2/s^2+24M .
 \end{split}
$$
This proves the theorem's finite bound.


## 4. Density and first visits

For large $j=\lfloor\log_2 M\rfloor$ take
$$
             s(j)=\left\lfloor\log_2 j-\sqrt{\log_2 j}\right\rfloor .
$$
Then $s(j)\ge3$ and $M\ge s(j)^2$. The number of exceptions through scale $J$ is at most a fixed initial constant plus
$$
              \sum_{3\le s\le s(J)} D_s
                \le 2^{s(J)}(1+s(J))^{O(1)}=o(J).
$$
Since $s(j)\sim\log_2\log_2 M$, this proves (2). Taking instead $s(j)=\lfloor c\log_2 j\rfloor$ for fixed $0<c<1$ gives an upper bound $(\gamma/c+o(1))M^2/\log_2\log_2 M$ with at most $J^{c+o(1)}$ exceptional scale indices through $J$.

The [prefix decoder](odd-budget.md) using $p$ leading bits of an $n$-bit input $x$ has row precision $R=p-1$. Its inverse construction for a surviving row $a$ produces a positive integer $v$ with
$$
   |v-2^M x|\le 2^{M+n-p+3M+1}
$$
such that at time $t=M+n-p+R$ the two states and counts of $v,2^Mx$ equal the row's proposal and the true pair at time $n-1$ respectively. Each count is at most $M$. Thus the excess over the distance exponent in (1) is $R-3M-1$. With $R\ge3M+2+\lfloor B_s(M)\rfloor$ on a good scale, every surviving row agrees with the true pair. The decoder has a surviving row under the promise, and agreement suffices to recover the future, including the first visit under its odd budget. These facts and the fallback cap $P(M)$ are proved in [the original decoder](odd-budget.md).

For a digit bound with the leading constant in (2), leave the initial trial, agreement test and cap unchanged. In place of doubling, advance from $p$ to
$$
     \min\left(n,P(M),\ p+\max(1,\lfloor p/k\rfloor)\right),
       \qquad k=\max(1,\lceil\log_2(M+1)\rceil).
$$
This change costs at most a factor $1+1/k$ in overshooting the sufficient digit threshold once $p\ge k$, which holds at the initial $3M+1$ unless already capped. It retains polynomial cost even by charging one trial per possible digit up to $P(M)=O((M+1)^2)$. Hence the number of bits read has the same upper bound as (2), or at most $n$ when the input is shorter. With doubling the corresponding factor is at most two. No part of the arithmetic procedure needs the numerical constants $P_s,D_s$ or a test of a scale for exceptionality.

## References and limitation

The arithmetic input is [the varying-systems argument](moving-intervals.md), using J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), Annals of Mathematics **177** (2013), 513–590. The local normalization and decoder reduction follow [the earlier gap estimate](gap-scales.md). The [obstruction to obtaining a uniform effective rate from monotonicity](gap-scales.md#61-a-limitation-of-amplification-by-monotonicity) remains applicable. In particular the present proof does not bound the last exceptional index for a given $s$.

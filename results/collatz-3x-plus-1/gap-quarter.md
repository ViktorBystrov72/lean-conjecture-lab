# An effective quadratic bound for every odd-step budget

Let $T(2z)=z$ and $T(2z+1)=3z+2$. For a positive integer $x$ let $u_i(x)$ count the odd inputs in the first $i$ steps. Say two paths have met at time $i$ if their states and their odd counts agree. Set $\gamma=\log_2 3$. All unmarked logarithms are binary, and $\ln$ denotes the natural logarithm.

**Theorem 1.** There is an effective absolute constant $C$ such that for all positive integers $x,y$ and nonnegative integers $M,b,t$ satisfying
$$
      |x-y|\le2^b,\qquad u_t(x),u_t(y)\le M,\qquad
               (T^t x,u_t(x))\ne(T^t y,u_t(y)),
$$
one has
$$
 \boxed{\qquad
             t-b\le (\gamma/4-2^{-69})M^2+C M .
       \qquad}                                                     \tag{1}
$$

In particular this bounds $F(M)$ in [Gap scales](gap-scales.md) at **every** budget. It improves the leading coefficient $\gamma/2$ from the [product bound](odd-budget.md) in an effective inequality. The qualitative $F(M)=o(M^2)$ from the Subspace Theorem is stronger asymptotically. Its threshold for an arbitrary prescribed saving is currently ineffective. The constants used to obtain (1) are very large. This argument gives no practical crossover budget.

The main gain comes from retaining the same signed difference of odd counts at both ends of each of a bounded number of intervals. This forces equal increments $k$ in the two rows. If $H$ is the maximum absolute difference at the endpoints, these increments sum to at most $M-H$. We can charge the time at a rate close to $\gamma H$ per increment. The resulting product $H(M-H)$ is at most $M^2/4$. We also give a strict saving from two consecutive odd inputs of the row with the smaller count.

## 1. A local cost

Put
$$
                            \lambda=2^{-64}.
$$

**Lemma 2.** Let $h,L$ be positive integers, $p\in\{0,1\}$ and $g,g'$ nonzero integers satisfying
$$
     3^{h+p-1}+3^p g=2^L g'+D,\qquad
     D=\begin{cases}
         0,&p=0,\\
         2^r\quad(0\le r<L),&p=1 .
       \end{cases}                                                \tag{2}
$$
Then
$$
                       \max(\log |g|,\log |g'|)\ge\lambda h-8.     \tag{3}
$$

*Proof.* For $h<2^{67}$ the asserted lower bound is negative. For larger $h$ suppose $\max(\log |g|,\log |g'|)<\lambda h$. Write $R=h+p-1$, $A=3^p g$ and $H=2^{-63}h\ge16$. Then $\log|A|,\log|g'|\le H$. In particular $3^R+A>0$, so $g'>0$ since $D<2^L$. Also $L\le 2h$ because $2^L\le3^h+2^H$.

We recall the constants to make the strict saving explicit. We use the forms of Yu's and Matveev's estimates in [Y. Bugeaud, Theorems 2.3 and 2.2](https://arxiv.org/pdf/1609.07926#page=4).

For $p=1$ we have $r=\nu_2(3^R+A)$. The two bases for Yu are $3,-1/A$, with exponents $R,1$. Their product with these exponents differs from one by (2). Take natural logarithmic height bounds $\ln A_1=2$, $\ln A_2=H$, and parameters
$$
               B=4h,\qquad B_2=1,\qquad \delta_0=H/(2h).
$$
The last exponent is a unit at two, $0<\delta_0\le1/2$, and the size conditions hold since $\ln |A|\le H$. The prefactor in Theorem 2.3 is
$$
      (16e)^6 2^{3/2}(\ln 4)^2\frac{2}{(\ln 2)^2}<2^{43}.
$$
The two entries in its maximum are $2H\ln(64e^{51}h/H)$ and $2H$. Thus
$$
       r\le\nu_2(A)+2^{43}\,2H\ln(64e^{51}h/H)
                   <2^{52}H(1+\ln(h/H))\le h/32 .
$$
Here $1+\ln(h/H)=1+63\ln2<64$. Consequently $D\le2^{h/32}$ in both cases.

Now
$$
           0<\left|2^L g'3^{-R}-1\right|
               \le (2^H+2^{h/32})/3^{h-1}<2^{-h}.
$$
Nonvanishing follows from parity. Apply Theorem 2.2 with bases $2,3,g'$, exponents $L,-R,1$, and natural logarithmic height bounds $1,2,H$. Its weighted parameter is at most $2h/H$. Hence
$$
    -\log|2^L g'3^{-R}-1|
       \le \frac{8\cdot30^6\,3^{9/2}}{\ln2}\,2H(1+\ln(2h/H))
       \le 2^{47}H(1+\ln(2h/H))<h .
$$
This contradiction proves (3). $\square$

## 2. A bounded list of count differences

We use the cut construction of [A sparse divisibility obstruction to long delays before a Collatz meeting](gap-obstruction.md), abbreviated GO. Set
$$
      s=2^{78},\quad \delta_0'=384/s,\quad \beta=1/(s+1),
               \quad \eta=\beta/64,\quad \tau=1/(16s).
$$

For $t>b$ divide $[b+1,t)$ into full consecutive intervals of length $24M$ and a remainder. Here and below all intervals of step indices are half open. We can take $M\ge1$. A full interval is good if there are at most $s$ odd inputs in the two rows combined. At most $2M/s$ full intervals fail this condition. In each good interval choose a cut as in GO, §2, at an offset from $4M$ to $8M$ in a stretch of simultaneous halvings. For all sufficiently large $M$, these cuts have absolute count differences at least $\beta M/3$ and pairwise distances at least $20M$.

**Lemma 3.** For all sufficiently large $M$, after dropping fewer than $6M/s$ good cuts, the remaining signed count differences belong to a set of size at most an effective absolute constant $B_*$. The set may depend on the given paths.

*Proof.* The argument of GO, §§2–5, with parameters $\delta=\delta_0'$ and $\eta$ as above, applies to **any selected subset** of the good cuts of size at least $\delta_0'M/64=6M/s$. To check this use of that argument, the lower bound on $t-b$ there is used to produce the initial number of cuts. Each retained cut has its own full interval, giving (5) of GO and the next $8M$ steps there. Separation and the global odd budgets are still available. The determinant and the refinements of GO, §§3–4, apply to the selected subset with the same bounds. Section 5 starts with density $\delta_0'/64$ and the number of types from GO (7), and uses just those bounds and the total budget. It yields at least $cM$ cuts of one fixed orientation and fixed count difference, for an effective absolute $c>0$. In particular we do not require that the retained cuts are consecutive in the original list.

Remove this set of cuts and record its signed difference. Repeat as long as the remaining set has at least $6M/s$ elements. The initial set has at most $M+1$ elements. Indeed the simultaneous halving bound in GO, §2 is $\gamma M$, so an interval of length $20M>2\gamma M+1$ contains at least two odd inputs in the two rows together. The total budget is $2M$. Thus $B_*=\lceil 2/c\rceil$ suffices. Keep the union of the removed sets and drop only the final remainder. $\square$


## 3. Intervals with equal increments

Partition the retained cuts by the value of
$$
          \left\lfloor\frac{u_i(x)+u_i(y)}{\tau M}\right\rfloor .
$$
Within each nonempty bin in chronological order, start at the earliest unused cut and take the interval from that cut up to the last unused cut of **the same signed count difference** in the bin. Include both endpoints in the covered list of cuts. The associated steps have indices in the half-open interval from the first to the last cut. An isolated endpoint gives an interval of length zero. Continue at the first remaining cut. The chosen difference does not occur again in that bin, so we obtain at most
$$
                       P=(1+\lfloor2/\tau\rfloor)B_*
$$
intervals in all. They are disjoint and cover the retained cuts when their endpoints are included. Within any one interval the total increase of the two counts is at most $\tau M$, by monotonicity. Hence the original orientation is maintained since $\tau<\beta/3$.

Let $h_0$ be the positive absolute count difference at both endpoints of an interval. Write $k$ for the common increment of the two counts. Let $H_*$ be the largest $h_0$ among all the intervals, or zero for an empty collection. We have
$$
                            \sum k\le M-H_* .                    \tag{4}
$$
Indeed at an endpoint attaining $H_*$, the smaller count includes all paired increments already completed and the larger count exceeds it by $H_*$. The row with that larger count must still pay all later paired increments. This uses the same row for all increments in the comparison, even if the orientation changes between intervals.

At a time in the interval denote the leading state by $X$, the trailing state by $Y$, their positive count difference by $h$, and write
$$
               g=3^hY-X,\qquad G=|g|,\qquad |h-h_0|\le\tau M .
$$
Then $1\le G\le3^M$. The first inequality holds since the state with the larger count is a unit at three, by its last odd step. For the second write $d_i=3^{-u_i(y)}T^i y-3^{-u_i(x)}T^i x$. The recurrence gives $2|d_{i+1}|\le |d_i|+1/3$, so $|d_i|\le2^{b-i}+1/3\le1$ for $i\ge b+1$. Multiplication by $3^{\max(u_i(x),u_i(y))}$ gives the bound, regardless of orientation.

For the two current input parities $p,q$ in rows $X,Y$ respectively, let primes denote the next state. We have
$$
       2g'=3^p g + q3^{h+p-q}-p,\qquad
       2 G'\le4^p G(1+q3^h/G).
$$
The last bound uses $G\ge1$. Hence
$$
  1+\log G'\le\log G+2p+q\big(1+\gamma h-\min(\log G,\gamma h)\big).
                                                                    \tag{5}
$$

### 3.1. Savings on the trailing row

At each of the $k$ odd inputs of row $Y$ in this interval, record
$$
                          S_j=\min(\log G_j,\gamma h_j)
                   \qquad(1\le j\le k)
$$
just before that step. Consider the $k-1$ successive pairs, when $k\ge1$. Count odd inputs of row $X$ from the first member of a pair up to, but excluding, the second member. These counts sum to at most $k$, so at least $k/2-1$ pairs have count $p\le1$.

For each such pair of distance $L$, subtract the two affine formulas. The sole $Y$ event is at relative position zero, and the $X$ event if present gives $2^r$ with $0\le r<L$. Thus
$$
          2^L g_{j+1}=3^p g_j+3^{h_j+p-1}-D
$$
with $D$ exactly as in (2). By Lemma 2 and $h_j,h_{j+1}\ge h_0-\tau M$,
$$
               S_j+S_{j+1}\ge\lambda(h_0-\tau M)-8 .
$$
Each event is used at most twice, so
$$
              2\sum_j S_j
                    \ge\lambda(h_0-\tau M)(k/2-1)-8k .          \tag{6}
$$
This also holds for $k=0$.

Summing (5) over an interval of length $l$ and using (6) gives
$$
 \begin{split}
       l&\le\gamma M+3k+\gamma(h_0+\tau M)k-\sum_j S_j\\
        &\le(\gamma-\lambda/4)h_0 k
              +(\gamma+\lambda/4)\tau Mk
              +(\gamma+\lambda/2)M+7k .                         \tag{7}
 \end{split}
$$

## 4. Summation

The full intervals of length $24M$ with a retained cut lie within the union of the intervals from Section 3 extended by $24M$ on either side. All other full intervals number at most $(2+6)M/s$. Include the remainder and the step from $b$ to $b+1$. By (4) and (7),
$$
 \begin{split}
 t-b
     &\le \sum l +48MP+\frac{192}{s}M^2+24M+1\\
     &\le (\gamma-\lambda/4)H_*(M-H_*)
              +\left((\gamma+\lambda/4)\tau+\frac{192}{s}\right)M^2
              +(51P+32)M .
 \end{split}
$$
Since $H_*(M-H_*)\le M^2/4$ and
$$
      (\gamma+\lambda/4)\tau+192/s\le193/s
                            <\lambda/64 ,
$$
the quadratic coefficient is at most $\gamma/4-\lambda/32$, proving (1) above the effective threshold $M_0$ of Lemma 3.

For $1\le M<M_0$, at most $2M$ steps after $b+1$ contain an odd input, and each intervening stretch of simultaneous halvings has length at most $\gamma M$. The latter follows from the bound on $d_i$ and the nonzero integer $3^M d_i$. If the counts agree, nonvanishing follows from the nonmeeting hypothesis, since meeting persists. Hence
$$
             t-b\le1+2M+(2M+1)\gamma M\le8M^2 .
$$
At $M=0$, $t>b$ would give $2^t\mid x-y$ and $|x-y|\le2^b$, forcing equality. We may therefore take $C=51P+32+8M_0$. $\square$

## 5. Consequences and limitations

* By the [odd-budget leading-prefix reduction](odd-budget.md), it suffices to read at most
  $$
        \min\{n,\,(\gamma/4-2^{-69}) M^2+O(M+1)\}
  $$
  leading bits at binary length $n$ under the promise $u_{n-1}\le M$ for the intermediate state and count, or a first visit with at most $M$ odd inputs for that visit. Indeed, by [Gap scales, §4](gap-scales.md#4-density-and-the-prefix-application), all survivors agree at precision $R$ once $R\ge3M+2+\lfloor(\gamma/4-2^{-69})M^2+CM\rfloor$, where $R+1$ bits are read. One schedule requiring no value of $C$ keeps the original doubling rule until the following intermediate precision, clipping a jump that would pass it:
  $$
           R_*=3M+\lceil \gamma M^2/4\rceil-\lfloor 2^{-69}M^2\rfloor .
  $$
  Thereafter increase $R$ by $M+1$ until agreement. Keep the original caps at the full input length and the product precision, with their respective stopping rules. The additional number of trials beyond $R_*$ is at most $C+3$ by (1), and also $O(M+1)$ by the product cap. For $M>0$ the ceiling in $R_*$ is the ceiling of the bit length of $3^{M^2}$ divided by four. The case $M=0$ uses the original one-bit rule. This schedule retains the qualitative $o(M^2)$ guarantee as well.
* The [single-slot converse](gap-scales.md) implies an effective restriction on the order of $3$ modulo $2^L-3$. If $L\ge3$ and $(2^L-3)\mid3^h-1$ with $h>0$, then $F(2h)\ge Lh$. Consequently
  $$
                        L\le(\gamma-2^{-67})h+2C .
  $$
  A simpler direct proof of a strict saving in this special case follows by applying a weighted logarithmic form to the quotient $(3^h-1)/(2^L-3)$. The full interval argument also treats paths with many different words.
* The constant $C$ can be determined from Lemma 3, including the bounds in GO. A result making the quadratic coefficient arbitrarily small with effective constants would need further input. This note does not give such a result.

## Sources

* [GO, A sparse divisibility obstruction to long delays before a Collatz meeting](gap-obstruction.md), §§2–5. The use of a bounded number of count differences is the only input from that note.
* [Coalescence](coalescence.md), [Late meetings](late-meetings.md), [Exact first-visit times from a leading prefix under an odd-count bound](odd-budget.md) and [Quantitative meeting times for two Collatz paths with an odd-step budget](gap-scales.md) for the earlier estimates, decoder and converse.
* Y. Bugeaud, [*On the digital representation of integers with bounded prime factors*](https://arxiv.org/abs/1609.07926), Theorems 2.2–2.3, giving the rational logarithmic estimates of [E. M. Matveev](https://doi.org/10.1070/IM2000v064n06ABEH000314) and [K. Yu](https://doi.org/10.1515/forum.2007.009).
* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, [*Linear equations in variables which lie in a multiplicative group*](https://arxiv.org/abs/math/0409604), Annals of Mathematics **155** (2002), 807–836, Theorem 1.1, used in GO.

This is a paper proof pending independent review. No conjectural height inequality or effective Subspace Theorem is used.

# First-visit prefixes and time bounds from polynomially many scales

Use the shortcut Collatz map $T(2z)=z$, $T(2z+1)=3z+2$ and let $u_t(x)$ count the odd inputs in the first $t$ shortcuts. The ordinary time of a first visit at shortcut time $t$ is $t+u_t(x)$. Write $\gamma=\log_2 3$, $\rho=\gamma-1$. All logarithms in this note are binary unless marked $\ln$.

We use [Theorem 1 for polynomially many scales](polynomial-intervals.md), with the normalization by the sum of the ranges and its explicit function $P(n,\lambda)$. In particular
$$
                    P(n,\lambda)\ll n^6\lambda^{-2}\log(2n/\lambda).
$$
All systems in this note use only the coordinates and their sum, with height parameter one, and nonzero vectors without vanishing nonempty subsums. We need no exceptional-subspace computation. For $Q=2^{cT}$ with constant $c\ge 2$ and positive integer $T$, the theorem and its initial range bound together cost at most
$$
                 D(n,\lambda)=4P(n,\lambda)+4                  \tag{1}
$$
different values of $\lfloor\log T\rfloor$. Indeed $\ln Q=c(\ln 2)T\ge1$ and each index of $\ln Q$ covers at most two indices of $T$.

We prove two estimates.

* For the [odd-budget prefix decoder](odd-budget.md), outside a set of dyadic budget indices of density zero, the number of bits needed under budget $M$ is at most
  $$
       O\left(M^2
        \left(\frac{\log\log M\,\log\log\log M}{\log M}\right)^{1/8}\right).
                                                                    \tag{2}
  $$
  This is uniform in the input length. It applies to exact first visits when at most $M$ odd inputs precede the visit.
* On **every** segment covered by $K$ translated blocks with tails as in [the block estimate](moving-time.md), the shortcut length $t$ satisfies
  $$
    \log\left(1+\frac{t}{H(x)+W}\right)
                             \ll_A K^{8/9}(\log(2K))^{1/9}.      \tag{3}
  $$
  In particular for $K$ nonempty runs of ones on a path starting at an odd $x$, one can use $H(x)=\log(x+1)$, $W=2$, with an absolute constant. A possible initial run of zeros costs at most one further block.

These are research results pending independent review, including the polynomial interval bound. None of the estimates here uses an effective Vojta inequality. The distinction between the exceptional indices in (2) and the pointwise bound (3) is essential.

## 1. Windows after the distance exponent

Let $F(M)$ be the supremum of $(t-b)_+$ over positive integer pairs $x,y$ and nonnegative integers $t,b$ with
$$
   |x-y|\le 2^b,\qquad u_t(x),u_t(y)\le M,\qquad
                     (T^t x,u_t(x))\ne(T^t y,u_t(y)).
$$
Equality of the two pairs persists under subsequent steps.

**Proposition 1.** For each integer $s\ge2$, at most $D(s,1/(64s))$ indices $\lfloor\log M\rfloor$ contain any $M\ge\max(4,s)$ with
$$
                           F(M)>4M(1+2M/s).                    \tag{4}
$$
In particular the number of exceptional indices is $O(s^8\log(2s))$ with an effective constant.

**Proof.** Write $X_i=T^i x$, $Y_i=T^i y$, $a_i=u_i(x)$, $b_i=u_i(y)$, $j_i=\max(a_i,b_i)$,
$$
                      d_i=3^{-a_i}X_i-3^{-b_i}Y_i .
$$
For $0\le i\le t$ the integer $3^{j_i}d_i$ is nonzero. At equal counts this follows by persistence of equality. For unequal counts, the row of greater count is a unit at three after its last odd step and all subsequent halvings. For the parities $\sigma_i,\tau_i$ in the two rows,
$$
          2d_{i+1}=d_i+\sigma_i3^{-a_{i+1}}-\tau_i3^{-b_{i+1}} .
$$
Each subtracted or added correction is between zero and $1/3$. Thus $|d_i|\le2^{b-i}+1/3\le4/3$ for $i\ge b$.

Suppose a window of $4M$ steps in $[b,t)$, starting at $i$, has fewer than $s$ odd inputs in the two rows together. Expand the recurrence from $i$ after multiplying by $3^{j_i+s}$. The initial term is an integer
$$
                 0<|G|=|3^{j_i+s}d_i|\le2^{2\gamma M+1}.
$$
At each odd input at relative position $p$ enter a term $\pm 2^p3^v$, with the first row positive and the second negative. For the first row $v=j_i+s-a_{i+p+1}$ and for the second use $b_{i+p+1}$ instead. Thus $0\le v\le2M$. For every integer $1\le u\le4M$, the prefix sum of $G$ and the terms with $p<u$ is $2^u3^{j_i+s}d_{i+u}$, a nonzero multiple of $2^u$.

Give $G$ position zero. Let $N(u)$ count all terms with position below $u$. Maximize
$$
               u-(2\gamma M+1){\bf1}_{u>0}-M N(u)/(2s)
$$
over the integers $0\le u\le4M$. The score at $4M$ is positive by $M\ge4$, $N(4M)\le s$ and $\gamma<8/5$. Thus $u>0$. Remove vanishing nonempty subsums of this prefix until none remains, preserving its nonzero sum. Let $d$ be the number left, $p$ their first position, $R=u-p$, and $I$ indicate that $G$ remains. Comparing with the score at $p$ gives
$$
                       R\ge (2\gamma M+1)I+dM/(2s).             \tag{5}
$$
Indeed $N(u)-N(p)\ge d$ and $I=1$ implies $p=0$.

Divide by $2^p$ and write the survivors as $z_l=C_l2^{r_l}3^{v_l}$, starting with $G$ if present, otherwise with a term of least position. Then $r_1=0$, $0\le r_l<R$, $0\le v_l\le2M$ and $\sum_l\log |C_l|\le(2\gamma M+1)I$. The sum is a multiple of $2^R$. A single term is impossible by (5) and $r_1=0$.

At infinity and 3 keep all coordinates, and at 2 replace the first by the sum. Use raw bounds on the logarithms of the absolute values,
$$
   l_{j\infty}=r_j+\gamma v_j+\log |C_j|,\qquad
   l_{j3}=-\gamma v_j,\qquad
                    l_{12}=-R,\qquad l_{j2}=-r_j\quad(j>1).
$$
Their total is at most $-dM/(2s)$, and the sum of their three ranges is at most $32M$. Center at the mean separately at each place and divide by $32M$. With $Q=2^{32M}$ these weights give twisted height at most $Q^{-1/(64s)}$ by integrality at other places. Equation (1) counts all such scales at once, over $2\le d\le s$.

On every remaining scale each full window contains at least $s$ odd inputs. There are at most $2M/s$ disjoint full windows starting consecutively at $b$, and less than another window remains. This proves (4). $\square$

### 1.1. The prefix consequence

For large $j=\lfloor\log M\rfloor$ take
$$
 s(j)=\left\lfloor
       \left(\frac{j}{\log(j+2)\log\log(j+4)}\right)^{1/8}
                                                    \right\rfloor .
$$
This is eventually nondecreasing by differentiation, or one may use a running maximum of the same asymptotic size. Through index $J$ count all violations by a **single** application of Proposition 1 with $s=s(J)$. A violation at $s(j)$ is one at $s(J)$ since (4)'s threshold decreases. The missing budgets $M<s(J)$ cost $O(1+\log s(J))$ more indices. Hence at most $O(J/\log\log J)$ indices through $J$ are exceptional. This proves the bound (2) for $F(M)$. For any fixed $0<c<1/8$ one can instead take $s(j)=\lfloor j^c\rfloor$, giving $F(M)=O(M^2/(\log M)^c)$ with $O(J^{8c}\log J)$ exceptional indices.

For clarity, the [decoder, §§1–3](odd-budget.md) has two distinct promises. With $n$ the binary length of $x$, the weaker one is $u_{n-1}(x)\le M$, for the pair at time $n-1$. The stronger is the existence of a first visit with at most $M$ odd inputs, for that visit itself. At a precision of $p=R+1$ leading bits each surviving row of the decoder is realized by a positive integer $v$ with
$$
 |v-2^M x|\le2^{M+n-p+3M+1}.
$$
At time $M+n-p+R$ the pairs for $v,2^Mx$ are the proposed and true pairs at time $n-1$ and both counts are at most $M$. This is the inverse-row construction in the cited proof. Thus $R-3M-1>F(M)$ forces agreement. A true row always survives under the promise. The prescribed doubling schedule overshoots a sufficient precision by at most a factor two, with its original cap and full-input fallback unchanged. This gives (2) for the number of leading digits read. The arithmetic decoder needs no test for membership in an exceptional scale.

This argument bounds the number of exceptional indices and supplies no effective last one. The [obstruction to amplification by monotonicity](gap-scales.md#61-a-limitation-of-amplification-by-monotonicity) still applies.


## 2. A bound at every time scale

We recall the data in [the translated-block estimate, §1](moving-time.md). For an odd common denominator $Q_0\ge1$ update positive integer numerators by halving even inputs and sending odd $z$ to $(3z+Q_0)/2$. Put $H(z)=\log(z+Q_0)$, $W=L+\log(Q_0+1)$ for $L\ge1$, and fix an integer $A\ge2$. A step increases $H$ by at most $\rho$. Each nonempty block has two parts, either possibly empty.

* Its translated part from $z$ to $w$ has length $g$, odd count $a$ and integers $d,f,c$ with
  $$
      2^g(dw+c)=3^a(dz+f)\ne0,\qquad
                     1\le d\le3^L,\quad |c|,|f|\le Q_0 3^L .
  $$
* Its tail $v$ from $w$ to $z'$ has length $b$, odd positions $0\le i_1<\cdots<i_r<b$ and intercept $Q_0 c_v$, where
  $$
      c_v=\sum_{j=1}^r2^{i_j}3^{r-j},\qquad
      u(v)=\log\max(2^b,3^r,c_v)-b,\qquad
                 H(z')-H(w)+\rho u(v)\le AW-b/A .
  $$

**Proposition 2.** For $K\ge1$ such blocks from $x$ of total length $t$, (3) holds with effective constants depending only on $A$. A finite bound, for every integer $m\ge2$, uses
$$
 \begin{gathered}
   \varepsilon=1/(16A),\qquad \eta=\varepsilon/8,\qquad
   \Lambda=64Am^2/\varepsilon,\qquad
   D_m=D(m,\varepsilon/(64m)),\\
   \log\left(1+\frac{t}{H(x)+W}\right)
    \le 1+\log(\Lambda/\eta)+\lceil K/m\rceil\log(\gamma+\varepsilon)
        +(2/\eta)D_m\log((1+4A^2)(\gamma+\varepsilon)).
 \end{gathered}                                                    \tag{6}
$$

### 2.1. The saving measured against the whole group

Consider any group of $q\le m$ blocks of total length $l$ from $x$ to $y$ satisfying
$$
             l\ge\Lambda W,\qquad
           H(y)-H(x)+\eta l>(\rho+\varepsilon)H(x).             \tag{7}
$$
We show that only $D_m$ indices $\lfloor\log l\rfloor$ occur among **all** such data. The proof keeps the saving per surviving term relative to $l$, even if a shorter prefix supplies the final congruence.

Use subscripts $i$ for the blocks and set $G=\sum_i g_i$, $B=\sum_i b_i$, $U=\sum_i u(v_i)$, so $l=G+B$. Since $i_j\le b-r+j-1$, the bound $c_v\le2^{b-r}(3^r-2^r)$ gives $0\le u(v)\le\rho b$. By (7) and the definition of a tail,
$$
   (\rho+\varepsilon)H(x)
            <\rho(G-U)-B/A+AmW+\eta l .
$$
Now $G-U\ge l-\gamma B$, $\varepsilon\gamma\le1/A$ and $AmW\le\varepsilon l/64$. Subtraction gives
$$
  (\rho+\varepsilon)(l-B-U-H(x))
        >\varepsilon(G-U)+B/A-AmW-\eta l\ge3\varepsilon l/4 .
$$
As $\rho+\varepsilon<1$, also $l-B-U-H(x)>3\varepsilon l/4$.

Write $T_i$ and $a'_i$ for the elapsed length and odd count through the translated part of block $i$, and let $B_i,U_i$ be the sums of tail lengths and $u(v_j)$ for $j<i$. Put $T_0=B_0=U_0=0$. With $\alpha_i=f_i/d_i,\ \beta_i=c_i/d_i$ and $D_0=\prod_i d_i$, set
$$
    C_0=D_0(x+\alpha_1),\qquad
        C_i=D_0(Q_0 c_{v_i}+2^{b_i}\alpha_{i+1}-3^{r_i}\beta_i)
              \quad(1\le i<q).
$$
These are integers. The affine updates give for $1\le h\le q$
$$
   C_0 3^{a'_h}+\sum_{i=1}^{h-1} C_i 2^{T_i}3^{a'_h-a'_i-r_i}
                     =D_0 2^{T_h}(w_h+\beta_h)\ne0 ,            \tag{8}
$$
where $w_h$ is the end of the translated part. Indeed a tail sends $3^{r_i}(w_i+\beta_i)$ to $2^{b_i}(z_{i+1}+\alpha_{i+1})$ by adding $C_i/D_0$, and then the next translated part has no additive term in these coordinates. From the coefficient bounds and $D_0\le3^{mL}$,
$$
     \log |C_0|\le H(x)+8mW,\qquad
                        \log |C_i|\le b_i+u(v_i)+8mW
$$
for all nonzero terms.

Choose $h$ maximizing $(1-\varepsilon/4)T_j-B_j-U_j-\varepsilon j l/(4m)$ over $0\le j\le q$. The score at $q$ exceeds $H(x)$ by the preceding estimate on $l-B-U-H(x)$, since omitting the final tail only increases the score. Thus $h\ge1$. At that $h$ remove vanishing nonempty subsums from (8) until none remains. Write $i$ for the first remaining index, $d$ for the remaining count and $R=T_h-T_i$. Comparison with the score at $i$ or with $H(x)$ for $i=0$ gives
$$
      B_h-B_i+U_h-U_i+H(x){\bf1}_{i=0}
         +\varepsilon(h-i)l/(4m)\le(1-\varepsilon/4)R .
$$
We have $1\le d\le h-i$ by the nonzero right side. Since $8dmW\le\varepsilon d l/(8m)$, the **retained** coefficients satisfy
$$
           \sum_{\rm retained}\log|C_j|
                     \le(1-\varepsilon/4)R-\varepsilon d l/(8m). \tag{9}
$$
After division by $2^{T_i}$, the binary exponents start at zero and lie in $[0,R]$. The ternary exponents count remaining odd inputs through time $T_h$ after the relevant tail, or from the beginning for the first term. They also lie in $[0,R]$. The nonzero sum is divisible by $2^R$ by integrality of $D_0(w_h+\beta_h)$. A single term is impossible by (9) and its zero binary exponent.

Use the same raw bounds as after (5), with the binary and ternary exponents and the retained coefficients just obtained. The total is at most $-\varepsilon d l/(8m)$, and the sum of the ranges is at most $8l$ since $R\le l$. Center at each mean and divide by $8l$. At $Q=2^{8l}$ the twisted height is at most $Q^{-\varepsilon/(64m)}$. Equation (1) proves the claimed count $D_m$ of indices of $l$.

### 2.2. Closing a group at its first large increase

At elapsed time $a$ put
$$
                   V_a=H(T^a x)+\Lambda W+\eta a .
$$
From $2^g\mid dz+f\ne0$ the translated length satisfies $g\le H(z)+2W$ and $H(w)\le2(H(z)+W)$. A tail satisfies $b\le A H(w)+A^2 W$. Hence a single block has length at most $4A^2(H(z)+W)$ and multiplies $V$ by at most $1+4A^2$.

Start a group at $a$ and close it at the first block endpoint $a+l$ satisfying
$$
                          V_{a+l}>(\gamma+\varepsilon)V_a ,
$$
or after $m$ blocks, or at the end, whichever comes first. Call a group large if it satisfies the displayed inequality, also in case of ties between closing rules. Each large group has $l>V_a$, since a step increases $V$ by at most $\rho+\eta<\rho+\varepsilon$. Therefore it satisfies (7) with its own starting input. By §2.1, $D_m$ indices suffice for all such lengths. In an interval $[b,2b)$ the $j$th such group starts at elapsed time at least $(j-1)b$. Thus $2b>V_a\ge\eta(j-1)b$, allowing at most $2/\eta$ groups since $2/\eta$ is integral.

A large group multiplies $V$ by at most $(1+4A^2)(\gamma+\varepsilon)$ by the closing rule, irrespective of its block count. Every other group multiplies it by at most $\gamma+\varepsilon$, and all these have $m$ blocks except possibly the last. There are at most $\lceil K/m\rceil$ of them. Using $\eta t\le V_t$ and $V_0\le\Lambda(H(x)+W)$ proves (6).

Here $D_m=O_A(m^8\log(2m))$. Taking $m=\max(2,\lceil(K/\log(2K))^{1/9}\rceil)$ proves (3). Equivalently, as $R=t/(H(x)+W)\to\infty$,
$$
                  K\gg_A \frac{(\log R)^{9/8}}{(\log\log R)^{1/8}} .
                                                                    \tag{10}
$$
For the inversion, if $K\ge(\log R)^2$ the assertion is immediate. Otherwise $\log(2K)\ll\log\log R$ in (3).


## 3. Consequences for paths, cycles and shifts

### 3.1. Runs of ones and first visits

For any odd common denominator $Q_0$, take $L=1$, $A=2$ and one block per pair $1^a0^b$. The ones are translated with $d=1$, $f=c=Q_0$ since $2(Tz+Q_0)=3(z+Q_0)$ there. Use the empty translation if $a=0$. For the zero tail one has $u(v)=0$ and $w\ge2^b$, so
$$
               H(w/2^b)-H(w)\le -b+\log(Q_0+1).
$$
This proves (3) with these blocks, including for paths with repetitions and arbitrary terminal values. The ordinary time to a first visit lies between $t$ and $2t$, costing at most one in (3). For a fixed starting point, (10) bounds the number of runs needed by an arbitrarily long trajectory.

For a primitive positive integer cycle with shortcut period $p$, its minimum $z$ satisfies $H(z)\le5+16\log p$ by the [two-logarithm estimate](approximations.md) and the cycle product. Indeed if $o$ is the odd count,
$$
         (16p^{15})^{-1}\le p\ln 2-o\ln3\le o/(3z).
$$
Consequently the number of runs of ones, equivalently the number of local minima of a nontrivial cycle, is $\gg(\log p)^{9/8}/(\log\log p)^{1/8}$. For a positive rational cycle with common odd denominator $Q_0$ the last upper bound becomes $oQ_0/(3z)$, giving (10) with $R=p/(2\log(Q_0+1)+6+16\log p)$ as $R\to\infty$.

### 3.2. Odd-step exponents

Write $2^{e_i}X_{i+1}=3X_i+1$ along successive odd inputs. Each letter expands to $10^{e_i-1}$ on the shortcut clock. For a simple segment of $q$ such letters and $1\le d<q$, let
$$
               s=\#\{d\le i<q:e_i\ne e_{i-d}\}.
$$
The [short-lag decomposition](moving-time.md#53-short-lags-in-the-odd-step-exponent-word) uses $K=s+2$, $L=2d$ and an absolute $A$. In brief, take the first $d$ letters as a tail. Cut the remaining letters just after every mismatch. Use complete correctly predicted copies of at most $2d$ binary positions per copy as a translated part and put the remaining at most $d$ letters in a tail. If a complete copy has more than $2d$ binary positions, use the whole piece as a tail. In both tail cases the odd count is at most half the binary length plus $2d$, which suffices on a simple integer segment by [the tail criterion](moving-time.md#52-tails-specified-by-their-number-of-ones-or-by-suffixes). Thus (3) applies.

For a primitive cycle of odd period $q$, start at its minimum and use $q-1$ odd departures. Write $s_e(h)$ for the cyclic Hamming distance of the exponent word from its shift by $h$, and $d=\min(h,q-h)$. Then
$$
        s_e(h)\gg\frac{(\log(q/d))^{9/8}}{(\log\log(q/d))^{1/8}}
                                                  \quad(q/d\to\infty). \tag{11}
$$
Indeed the starting height is $O(1+\log q)$ by the cycle product since $p\le2q$. For $d\le\log q$ the logarithm of $(q-1)/(O(1+\log q)+2d)$ is asymptotic to $\log q$, and otherwise it is $\log(q/d)+O(1)$. Use (10) and bound the number of errors on the segment by $s_e(h)$. As a further consequence the number of rotations at distance at most $S$, including the identity, is at most
$$
                        2^{O((1+S)^{8/9}(\log(2+S))^{1/9})}.
$$
Two among $N>1$ such rotations have circular distance at most $q/N$, and that shift gives at most $2S$ mismatches by the triangle inequality. Apply (11), or (3) directly.

### 3.3. Binary shifts

For a primitive integer shortcut cycle of length $p$ or a [record lap](shift-order-growth.md#1-two-kinds-of-lap-and-an-exact-height-comparison) of length $p$, let $s$ be the Hamming distance of the binary word from a shift of order $r$. Uniformly for large $p$ one has
$$
      s\gg\min\left(r\log p,\
                            \frac{(\log p)^{9/8}}{(\log\log p)^{1/8}}\right).
                                                                    \tag{12}
$$
In the branch $r\le s+1$ one retains the sharper $s\ge(1-o(1))r\log p/\log\gamma$ whenever $s\le(\log p)^2$.

Here are the details of the substitution in the [binary shift argument, §§2–4](shift-order-growth.md). For a true simple window with lag $a$ and $s'$ local errors, cutting at the errors gives at most $s'+1$ pieces of period $a$, or short words. Each is a translated block with $L=a$ by [the partial-copy formula](moving-time.md#51-runs-powers-and-partial-copies), since a complete copy of a proper segment moves its source. When $a$ is at least the window length use the trivial bound. On a record lap split also at the at most two changes between true steps and deletions. A deletion piece has length at most its starting height and does not increase that height. It multiplies the quantity $V$ from §2.2 by at most two. Apply §2.2 to the true parts separately, with a single elapsed time throughout. This costs at most a constant number of extra factors for the final incomplete groups. The count of large groups uses only elapsed time and the uniform scale bound, so it remains valid. Hence a window starting at height $H$ has length at most
$$
     (H+a+1)\,2^{O((1+s')^{8/9}(\log(2+s'))^{1/9})}.
$$
This is the required replacement for the window function in the cited argument.

One may assume $s\le(\log p)^2$. In the notation of that argument $B_{s+1}=O((1+\log p+s)^2)$. If $r\le s+1$, its (5) gives $\log p\le (\log\gamma)s/r+O(\log\log p)$. If $r>s+1$, its (13) and the new window bound give $\log p\ll (1+s)^{8/9}(\log(2+s))^{1/9}+O(\log\log p)$. These imply (12).

## Inputs and limitations

The external Diophantine results behind [the polynomial interval bound](polynomial-intervals.md) are from J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), Annals of Mathematics **177** (2013), 513–590. The window construction follows [the gap argument](moving-gap.md), and the affine coefficient budget follows [the translated-block argument](moving-time.md). We use the [two-logarithm bound](approximations.md) only in the cycle and record applications.

Neither the first-visit promise in (2) nor an upper bound for the block count before the first visit follows from these results. The interval argument allows exceptional scales of unknown location. The greedy closing rule in §2.2 uses a count of these scales along one clock, which is why (3) holds at every length.

# A power saving for the activity of a Collatz pair

16 December 2026 · Research manuscript

Let $T(2x)=x,\ T(2x+1)=3x+2$ and $u_t(x)$ count odd inputs in the first $t$ shortcut steps. Take two inputs
$$
       y_i=3^{a_i}X+c_i,\qquad i=1,2,
$$
where $a_i$ are nonnegative integers, $c_i$ are arbitrary two-adic integers, and $X$ has independent fair binary digits. Put
$$
 \begin{split}
 G_t&=a_2+u_t(y_2)-a_1-u_t(y_1),\qquad J_t=|G_t|,\\
 A_t&={\bf1}_{T^t y_1\not\equiv T^t y_2\pmod 2},\\
 M_k&=\sum_{t<k} A_t,\qquad V_k=\sum_{t<k}{\bf1}_{J_t>0}.
 \end{split}
$$
The terms in these sums start at $t=0$.

**Theorem 1.** Fix $D>0,\ 0<\lambda<1$. Uniformly in $|G_0|\le n^D$ and the offsets $c_i$, for every $0<\delta<(1-\lambda)/12$ we have
$$
 \boxed{\displaystyle
 \Pr\left\{\max_{k\le n}|2M_k-V_k|>C n^{1-\delta}\right\}
                   \le C\exp(-c n^\lambda).}                    \tag{1}
$$
Here and below the constants may depend on $D,\lambda,\delta$.

**Theorem 2.** Let $N_k(u,v)$ count the times $0\le t<k$ with $J_t>0$ at which the next $L$ parity letters of the two branches are respectively $u,v\in\{0,1\}^L$. Supply the needed extra digits at the end. For every $0<\delta<(1-\lambda)/16$, except for probability $C\exp(-c n^\lambda)$, simultaneously for $k\le n$ and $1\le L\le\lfloor(1-\lambda)\log_2 n/8\rfloor$,
$$
       \frac12\sum_{u,v}|N_k(u,v)-4^{-L}V_k|
                      \le C\,2^L n^{1-\delta}.                  \tag{2}
$$
In particular the error divided by $n$ tends to zero for $L\le\delta'\log_2 n$ with any fixed $\delta'<(1-\lambda)/16$.

**Method and related work.** We combine the affine word formula and the idea of counting coincidences of endpoints in D. Leen, [*Exact rates in Collatz synchronization*](https://doi.org/10.5281/zenodo.23268751), section “Stationary rigidity of the raw kernel”, with the delayed prediction and level-occupation method of [A Fourier estimate for the clock of a Collatz pair](shift-spectrum.md), SP. The earlier [rStation manuscript on conditional clocks](https://rstation.ai/problems/collatz/papers/13/v1) gives a logarithmic rate in the conditional excursion problem. The new step here is a quantitative bound on simultaneous endpoint coincidences at two different binary precisions. We split the delay, group the first segment by its two counts, and average an upper bound for its collision count over the level. The initial offset is arbitrary even as a function of the level. The second segment uses a squared Fourier estimate. The combination gives a power saving in the period, sufficient for (1). A direct proof follows, without an assumption of synchronization or any convergence statement for integer trajectories. The cited working papers and the argument here have not been used as refereed results. There is no formal verification.

## 1. A delayed pair test

Write $b_i(x)=T^i x\bmod2$. For a nonzero mask $\eta=(\eta_0,\ldots,\eta_{L-1})$ with last nonzero index $r$, and a delay $h$, put
$$
 F_\eta(x)=(-1)^{\sum_{i=0}^{L-1}\eta_i b_{h+i}(x)},\qquad m=2^{h+r+1}.
$$
The function depends only on $x\bmod m$ and changes sign under addition of $m/2$. Indeed the first $h+r$ letters do not change, and the coefficient of the next unused input digit is odd by the affine formula. Its normalized Fourier transform is supported on odd frequencies and has squared norm one.

Use another nonzero mask $\eta'$ with the same last index $r$. For $j\in\mathbb Z,\ c\in\mathbb Z_2$, let
$$
           f_h(j,c)=\mathbb E_x F_\eta(x)F_{\eta'}(3^j x+c),
$$
where $x$ has fair digits. Negative exponents use the two-adic inverse of three. If exactly one mask is zero, or the last indices of the nonzero masks differ, the corresponding expectation vanishes by a translation by half the larger period. Thus only equal last indices need treatment.

For any power of two $q$ divisible by $m$, when $h\ge2$,
$$
         \frac1q\sum_{j\bmod q}\ \sum_{c\bmod m}|f_h(j,c)|^2
               \le4.                                            \tag{3}
$$
Indeed writing the Fourier transform with kernel $e^{-2\pi i x\xi/m}$ and normalization $1/m$, Parseval in $c$ gives
$$
 \sum_{c\bmod m}|f_h(j,c)|^2
    =m\sum_{\xi\bmod m}|\widehat F_{\eta'}(\xi)|^2
                          |\widehat F_\eta(-3^j\xi)|^2 .
$$
Every odd $\xi$ traverses $m/4$ distinct residues uniformly as $j$ runs modulo $q$. This follows from $v_2(3^{2^i}-1)=i+2$ for $i\ge1$, by successive differences of squares, and $v_2(3^j-1)=1$ for odd $j$. The mean of the last factor is at most $4/m$. This proves (3).

## 2. An extra segment and a bound uniform in the offset

Let $l\ge1$. For a parity word $w$ of length $l$ and weight $u=|w|$, define $A_w$ by
$$
                 2^l T^l x=3^u x+A_w
$$
on its cylinder. The recursion for appending $p\in\{0,1\}$ at length $i$ is $A\mapsto3^p A+p2^i$, starting at zero. Every word corresponds to exactly one $x_w\bmod2^l$, by the odd multiplier on the next digit. In particular for distinct words $w,w'$ with common weight $u$,
$$
  A_w-A_{w'}\equiv-3^u(x_w-x_{w'})\pmod{2^l},\qquad
  v_2(A_w-A_{w'})=v_2(x_w-x_{w'})<l .                            \tag{4}
$$
The equality of weights matters in this formula.

Fix $j,c$. On the first $l$ steps of the pair $x,3^j x+c$, write $w,z$ for their words and $u,v$ for their weights. For each of the $2^l$ equiprobable $w$, the second word $z$ is determined. The remaining pair has the first position uniform in the unused binary digits and the second equal to $3^{j+v-u}$ times the first plus
$$
                   c'=\frac{3^v c+A_z-3^{j+v-u}A_w}{2^l}.        \tag{5}
$$
This is a two-adic integer for every realized pair. Put $n_{u,v,d}$ equal to the number of $w$ yielding the indicated counts and $c'\equiv d\bmod m$. Thus
$$
 f_{h+l}(j,c)
     =2^{-l}\sum_{u,v,d} n_{u,v,d} f_h(j+v-u,d).                \tag{6}
$$

Let $C(j)$ count **all** ordered quadruples $w,w',z,z'$ of length $l$ with $w\ne w'$, common first weight $u$, common second weight $v$, and
$$
              A_z-A_{z'}\equiv3^{j+v-u}(A_w-A_{w'})
                                     \pmod{2^l m}.             \tag{7}
$$
No starting offset and no realizability restrictions are imposed. Subtracting (5) for two words in the same group cancels the term $3^v c$. It follows that for every $c$
$$
                 \sum_{u,v,d} n_{u,v,d}^2\le2^l+C(j).             \tag{8}
$$
The diagonal contributes only $2^l$, since the second word is determined for each actual first word.

For any power of two $q$ divisible by $2^l m$,
$$
                 \frac1q\sum_{j\bmod q} C(j)\ll 2^{3l}/m.        \tag{9}
$$
To prove this, fix $i=v_2(A_w-A_{w'})<l$ by (4). In (7) the valuation on the left must also be $i$, so $z\ne z'$. There are at most $2^{2l-i}$ choices of the first pair by counting residues $x_w,x_{w'}$ congruent modulo $2^i$ and using (4). The same bound applies to the second pair. For each quadruple, cancel $2^i$ and divide by the remaining odd factor in (7). The required value of $3^j\bmod 2^{l-i}m$ is now fixed. Its probability under uniform $j\bmod q$ is at most $4\cdot 2^{i-l}/m$ by the order of three. Summing $O(2^{4l-2i}2^{i-l}/m)$ over $0\le i<l$ proves (9).

Combining (3), (6), (8), (9) by Cauchy–Schwarz, first over the groups and then over $j$, gives
$$
 \begin{aligned}
 \frac1q\sum_{j\bmod q}\sup_c|f_{h+l}(j,c)|
 &\le 2^{-l}
        \left(2^l+\frac1q\sum_j C(j)\right)^{1/2}
        \left(\frac1q\sum_j\sum_{u,v=0}^{l}
                      \sum_{d\bmod m}|f_h(j+v-u,d)|^2\right)^{1/2}\\
 &\ll(l+1)2^{-l}(2^l+2^{3l}/m)^{1/2}.
 \end{aligned}                                                  \tag{10}
$$
In particular, for $h=2l$ and $q=2^{3l+L}$, the nonnegative $q$-periodic function $b(j)=\sup_c |f_{3l}(j,c)|$ satisfies
$$
                    0\le b\le1,\qquad \overline b\ll(l+1)2^{-l/2}.
                                                                  \tag{11}
$$
Here $\overline b$ denotes its average over a period. This bound uses no regularity of the distribution of offsets. For mask pairs with vanishing expectation take $b=0$.


## 3. Occupation of the levels

For (1) use $L=1$ and $l=\lfloor (1-\lambda)\log_2 n/6\rfloor$. For (2) use $l=\lfloor (1-\lambda)\log_2 n/8\rfloor$ and $1\le L\le l$. In either case $q^2\le4 n^{1-\lambda}$, $l\asymp_\lambda\log n$, and
$$
             (\log n)^2 2^{-l/2}=o(n^{-\delta}) .
$$
In what follows $n$ is sufficiently large.

The affine form given the first $t$ bits of $X$ is $x,3^{G_t}x+c$, with $x$ uniform in future digits. Thus activity is known before the next fair sign, since the coefficient $3^{G_t}$ is odd. At an active step the signed gap changes by a fair sign. Its values at successive active moves can be taken from a simple symmetric walk $U_i$ starting at $G_0$. At each step use one independent stream for the signs at active steps and another for the choices at inactive steps. Unused active signs extend the walk if necessary. At any nonzero gap $j$, the time through the next active step, given the entrance history, has tail bounded by that of
$$
  w_j+\mathcal G,\qquad w_j=2+v_2(3^j-1),\quad
             \Pr(\mathcal G>k)=2^{-k}\quad(k=0,1,\ldots).          \tag{12}
$$
Indeed while inactive the offset $c$ is even and is replaced by $c/2$ or $(3c+1-3^j)/2$ with equal probabilities. Its valuation capped at $v_2(3^j-1)$ decreases by one whenever it is strictly between zero and the cap. At the cap it decreases with probability at least $1/2$ because subtracting $3^j-1$ switches the bit at that valuation after multiplication by the odd unit three. A valuation of zero means the next step is active. This argument also covers infinite initial valuation. For $0<|j|\le n^D+n$, $w_j\ll_D\log n$.

Define a nonnegative periodic majorant
$$
               f(j)=C_D\log n\,(b(j)+{\bf1}_{q\mid j}).
$$
Taking $C_D$ sufficiently large, it dominates $w_j b(j)$ on the nonzero gaps in range and dominates $(\log n){\bf1}_{j=0}$. By (11) its mean satisfies $\bar f\ll(\log n)^2 2^{-l/2}=o(n^{-\delta})$. Solve the periodic equation
$$
          \tfrac12(F(j+1)+F(j-1))-F(j)=f(j)-\bar f .
$$
Since $f\ge0$, the total absolute sum of $f-\bar f$ in a period is at most $2q\bar f$. Summing the equation for first differences and fixing their average at zero, then summing again, gives
$$
      \|\nabla F\|_\infty\ll q\bar f,\qquad \|F\|_\infty\ll q^2\bar f
$$
after an additive adjustment. Thus the bounded endpoint term in the telescoping identity for $\sum_{i=0}^n f(U_i)$ is $o(n^{1-\delta})$. The centered martingale part has differences bounded by $O(q\bar f)$. The bounded-difference inequality gives
$$
 \Pr\left\{\sum_{i=0}^{n} f(U_i)>C n^{1-\delta}\right\}
      \ll \exp\!\left(-\frac{c n^{1-2\delta}}{q^2\bar f^2}\right)
      \ll e^{-c' n^\lambda}.                                    \tag{13}
$$
The mean-based gradient bound is useful here.

For the holding intervals corresponding to $U_i\ne0$ that begin before $n$, let $W_i$ be their duration truncated at $n$, $b_i=b(U_i)$, and $E_i=(W_i-w_{U_i})_+$. Put $E_i=b_i=0$ otherwise. At entrance, (12) and convexity for $b_i\in[0,1]$ give the conditional bound
$$
                  \mathbb E e^{c_0 b_i E_i}\le e^{C_0 b_i}
$$
for a small absolute $c_0>0$. This can be iterated over the intervals up to index $n$, setting all remaining terms zero once the horizon is exhausted. Thus except for probability $\exp(-n^{1-\delta})$ we have $c_0\sum b_i E_i\le C_0\sum b_i+n^{1-\delta}$. Each active step at zero uses a visit of the walk to zero. By (13), except for probability $O(\exp(-c n^\lambda))$,
$$
       \sum_{t<n,\ J_t>0} b(G_t)
       +(\log n)\#\{t<n:J_t=0,\ A_t=1\}
                          \ll n^{1-\delta}.                     \tag{14}
$$
Time spent waiting at zero can be arbitrary.

## 4. From the delayed test to the clock

Let $Z_i$ be the product of the two Walsh signs for the words starting at time $i$, using any mask pair other than two zero masks. Write $\mathcal F_t$ for the low $t$ bits of $X$. At delay $d_0=3l$, the affine representation and (11) give
$$
             |\mathbb E(Z_{t+d_0}\mid\mathcal F_t)|\le b(G_t).
$$
The variables
$$
   {\bf1}_{J_t>0}\big(Z_{t+d_0}-\mathbb E(Z_{t+d_0}\mid\mathcal F_t)\big)
$$
are bounded by two and measurable at $t+d_0+L$. Split $t$ into its residue classes modulo $d_0+L$. On each class use the maximal bounded-difference inequality for its martingale sums, with threshold $n^{1-\delta}/(d_0+L)$. The sum of the exceptional probabilities is
$$
 O\!\left((d_0+L)\exp(-c n^{1-2\delta}/(d_0+L))\right)
                  \ll e^{-c' n^\lambda}
$$
since $1-2\delta>\lambda$. The conditional means on nonzero gaps cost $O(n^{1-\delta})$ by (14).

For a sum ending at $k\le n$, take the delayed terms through $t<k-d_0$ and allow a cost $O(d_0)$ for the initial segment. Changing the test from $J_t>0$ to $J_{t+d_0}>0$ costs at most $d_0$ times the number of transitions between zero and nonzero gap. The latter is at most twice the number of departures plus one, so (14) absorbs this cost. We obtain simultaneously
$$
 \max_{k\le n}\left|\sum_{i<k,\ J_i>0}Z_i\right|
                      \ll n^{1-\delta}
$$
outside the stated exceptional set. For (1) take the two one-letter nonzero masks, so $Z_i=1-2A_i$, and include the departures from zero using (14). For (2) use a union bound over all lengths and mask pairs, only polynomially many. The displayed sums are the nonconstant Walsh coefficients of the array of word counts. Parseval on the $4^L$ cells and Cauchy–Schwarz give (2). $\square$

## 5. First descent as a consequence

For a pair starting at a fixed gap $b+1$, let $\tau$ be the first time the gap hits $b\ge0$, and let $H$ count active moves through this hit. For large odd $m$, uniformly in offsets and for the parameters in (1),
$$
 \Pr\{|\tau-2m|>C m^{1-\delta}\mid H=m\}\ll_b e^{-c m^\lambda},
 \qquad
 \Pr(\tau>n)=\frac2{\sqrt{\pi n}}(1+O_b(n^{-\delta})).           \tag{15}
$$
Indeed $H$ is the first lower-neighbour hitting time of a simple walk, with finite waits by (12). By reflection and Stirling's formula, $\Pr(H=m)\asymp m^{-3/2}$ on odd $m$, and $\Pr(H>z)=\sqrt{2/\pi}\,z^{-1/2}(1+O(1/z))$. On the good event of (1) through $3m$, $H=m$ forces $\tau\le3m$, since otherwise $V_{3m}=3m$ and $M_{3m}<m$. At the hit $V_\tau=\tau$. Dividing the exceptional bound by $\Pr(H=m)$ gives the first assertion. For the second, up to the exception in (1), $\tau>n$ implies $2H>n-C n^{1-\delta}$, and $\tau\le n$ implies $2H\le n+C n^{1-\delta}$. Apply the two free walk tails.

For an initial height $j>0$ above zero with $j\le n^D$, the same comparison gives a uniform survival estimate
$$
 \Pr_j(\tau_0>n)
       =\operatorname{erf}(j/\sqrt n)\,(1+O(n^{-\delta})).        \tag{16}
$$
For clarity, for a simple walk $S_m$ starting at zero, survival from $j$ for $m$ active steps is $\Pr(1-j\le S_m\le j)$ by reflection. The interval contains exactly $j$ accessible lattice points. When $j\le\sqrt m$, Stirling's formula at these points gives their masses as twice the centered Gaussian density of variance $m$ times $1+O(1/m)$. The corresponding cells of length two fill an interval with endpoints shifted by at most one from $[-j,j]$. Comparing the density on each cell and translating the interval into place costs relative $O(m^{-1/2})$ by its logarithmic derivative in that range. For $j>\sqrt m$, Berry–Esseen and the positive lower bound on the normal interval mass suffice. Thus the simple-walk probability is $\operatorname{erf}(j/\sqrt{2m})(1+O(m^{-1/2}))$. Use $m=(n\pm C n^{1-\delta})/2$ with integer rounding, and the concavity of the error function on the positive half-line. Since the target probability is at least a constant times $n^{-1/2}$, the exceptional probability in (1) is negligible uniformly. This proves (16).

# A binary criterion for translation symmetries of Collatz measures

16 December 2026 · Research manuscript

Let $T(2v)=v,\ T(2v+1)=3v+2$ for all integers $v$, and let $u_d(v)$ count the odd inputs in the first $d$ steps. Write $[x]$ for the nearest integer with ties rounded upwards. Set
$$
 \gamma=\log_2 3,\qquad \sigma=1-\gamma/2,\qquad \lambda=4/3,
 \qquad \Gamma=2^{\mathbb Z}3^{\mathbb Z}.
$$
For each positive integer $a$ use the full visit measure $M_a$ of [Integer clocks](integer-clocks.md), IC, in the coordinate $y=x3^d2^{-l}$ at a visit $(u_l(x),T^l x)=(d,a)$. It is finite, nonzero exactly when $3\nmid a$. On the positive half-line put
$$
 \mathcal S_c\mu=c(y\mapsto cy)_*\mu\quad(c>0),\qquad
 \mathcal V=\sum_{e\in\mathbb Z,\ a\ge1}\mathcal S_{3^{-e}}M_a .
$$
The terms are mutually singular by [Real correction measures](terminal-density.md), TD (1). The sum is $\sigma$-finite. Write $\tau_t$ for translation by $t$ and use total variation mass for the norm of a signed measure.

## The test

Fix $\epsilon=10^{-10}$, $\alpha=1+\epsilon/8$, and use
$$
       N_i=2^{\lceil\alpha^i\rceil},\qquad
       I_i=[N_i,2N_i]\cap 2\mathbb Z .
$$
Start at any sufficiently large index that $2N_{i-1}<N_i$ thereafter. Choose $l\in I_i$ and $h\in I_{i-1}$ independently and uniformly. Given them choose $X$ uniformly from the integers $0,\ldots,2^l-1$. Define
$$
 \boxed{\displaystyle
 B_i(t)=\Pr\left\{
  u_{l-h}(X)\ne
  u_{l-h}\!\left(X+\left[t\,2^l3^{-u_l(X)}\right]\right)
                                      \right\}.}                 \tag{1}
$$
The shift uses the full count of the first input, while the comparison uses the earlier counts of both inputs. Each term is a finite binary experiment. Its definition uses neither the measures nor any infinite-orbit event.

**Theorem 1.** For a real $t$ the following are equivalent.

1. For some positive integers $a,b$ and some $w\ne0$, the measures $(y\mapsto wy+t)_*M_a$ and $M_b$ have a nonzero common part.
2. The nonnegative series $\sum_i B_i(t)$ converges.
3. For every Borel $E\subset(0,\infty)$ with $E+t\subset(0,\infty)$ one has $\mathcal V(E+t)=\mathcal V(E)$.
4. For every $a\ge1$,
$$
            \|\tau_{t\lambda^{-m}}M_a-M_a\|_{\rm TV}
                      \longrightarrow0\qquad(m\to\infty) .       \tag{2}
$$
Here $m$ runs through the positive integers. In the fourth assertion it also suffices that the limit hold for one $a$ with $3\nmid a$.

Thus the set of intercepts in the first assertion is a Borel module over $\mathbb Z[1/6]$ of packing dimension zero. Whenever the first assertion holds the slope there belongs to $\Gamma$. The equivalence concerns existence of a pair and a slope at the given intercept. It does not decide overlap for a prescribed triple $(a,b,w)$.

We obtain a further equivalent test in (4) below. In (1) one can also require convergence with a supremum over the initial length and over a range of averaging intervals for the final length, as in (12). A convergent series here gives no effective tail estimate. We do not establish whether any nonzero $t$ passes the test.

**Inputs and method.** The necessity argument uses the diagonal estimate and the terminal comparison in [Shift boundary](terminal-shift-boundary.md), SB §§1–7. We also use [Affine intersections](terminal-affine.md), TA (1), [Shift energy](terminal-shift-energy.md), TSE §§2–3, 8, 10–11, [Translation law](terminal-shift-law.md), TSL §§3–6, [Joint projection](joint-projection.md), JP (12), [Return estimates](shift-entrance.md), SE §§1–2 and [Shift capacity](shift-capacity.md), CA (8a), (10). These are project manuscripts with the arithmetic inputs specified there, including the estimates of [T. Tao](https://doi.org/10.1017/fmp.2022.8) through IC. The proof is on paper, without external review or formal verification. It assumes no universal convergence of positive integer trajectories.

We retain two actual branches across a long interval by removing an odd modulus several times. At the end of that interval, if the counts differ, we allow the entire desired continuation to be lost. Its cost is the binomial point mass for the first count still required. After summing over initial counts this is exactly (1). Conversely a single terminal test of SB controls all departures in the interval at once. Averaging in $h$ handles departures close to the comparison date. No upper bound by a sum of the full count metrics over all the intervening scales is needed.

## 1. A second test and its necessity

Write $S_d(X)=2u_d(X)-d$ and $p_d(v)=\Pr(S_d=v)$ for the law of $d$ independent fair signs. A uniform input modulo $2^d$ gives exactly this law for $S_d(X)$. At each step the next parity of any branch with an odd coefficient on the unused bits is conditionally fair. Throughout, additional shifts in a binary experiment are fixed before the signs unless the full count is explicitly used as in (1).

For even $l$ set
$$
 \begin{gathered}
   R=2\lfloor l^{1-\epsilon}/2\rfloor,\qquad q=l-R,\qquad
   J_l=\lceil\sqrt l\log l\rceil,\qquad f_R(x)=e^{-x^2/(2R)},\\
   a_t(H,x)=[t\,2^H3^{(x-H)/2}]\quad(x\equiv H\bmod 2).
 \end{gathered}
$$
For $R\le H\le l$ and a coordinate $x$ of the given parity define
$$
 \begin{split}
 U_R(H,x;t)=\mathbb E\Big[\big(&
 f_R(x+S_{H-R}(V))\\
 &- f_R(x+S_{H-R}(V+a_t(H,x)))\big)^2\Big] .                    \tag{3}
 \end{split}
$$
The low $H-R$ bits of $V$ are uniform. Our second series is
$$
   \boxed{\displaystyle
   \sum_i D_{N_i}(t),\qquad D_l(t)=\frac1{\sqrt R}
       \sum_{|j|\le J_l} e^{-6j^2/l}\,U_R(l,2j;t).}              \tag{4}
$$

**Lemma 2.** The first assertion of Theorem 1 implies convergence of (4). The set of $t$ satisfying (4) is a Borel module over $\mathbb Z[1/6]$.

First we record the stability of the series. At a fixed initial coordinate, changing a shift by a bounded integer changes the expected square by $O(q^{-1/2})$ by SE (13), comparing the two shifted inputs on the same bits. Indeed if their full labels agree after $q$ steps their payoffs coincide. The estimate holds for any initial shift by translation invariance of the bits. Thus even after summing with the factor in (4) this costs $O(\sqrt{l/R}\,q^{-1/2})$. Reversing a shift costs nothing before rounding, by interchanging the two starts. Addition of shifts costs at most twice the sum of the two expected squares by the square triangle inequality and translation of the bits. Rounding in addition or negation has the bounded cost just given.

Under multiplication of $t$ by three, replace $j$ by $j+1$. The physical shift is then exact and moving the starting sign coordinate by two costs $O(R^{-1/2})$ in the expected square by the Lipschitz bound for $f_R$. The change of the Gaussian weights costs $O(R^{-1/2})$ in (4) since the truncated sequence has bounded total variation. In particular the change of $D_l$ is $O(\sqrt l/R+R^{-1/2})$.

Under multiplication by two, use twice the original rounded shift $A=a_t(l,2j)$ at the bounded rounding cost. The parities of $V,V+2A$ agree in the first step. Given that parity $b$, the remaining pair is uniform with difference $3^bA$. This differs by at most two from $a_t(l,2(j+b))$. The starting sign coordinate after that step is $2j+2b-1$, within one of $2(j+b)$. Compare with (3) for $j+b$ by appending one further fair bit and using the Lipschitz bound. Thus the new sum is the average of the two reindexed sums up to $O(\sqrt l/R+\sqrt{l/R}\,q^{-1/2})$, including the weight change. The same bounds give equivalence in both directions for multiplication by two and three. All these errors are summable along the $N_i$. The finite tests are Borel, proving the module assertion.

For necessity apply TA (1) and §1 to reduce the overlap to slope $3^e$, $e\ge0$ an integer. The changes of intercept are by fixed elements of $\pm\Gamma$. Call the reduced intercept $t'$ and put $z_0=3^{-e}t'$. Each sequence of $N_i$ with fixed index modulo 32 eventually satisfies the spacing in SB (3), since $\alpha^{32}>1+2\epsilon$. By SB (7), (11), (17) and §7, the sums of $A_l$ and hence of $S_l$ there are finite along these sequences. The extra term in SB (11) is summable by the open-range necessity of TSE. By SB (10) the diagonal square at index $j$ equals $U_R(l,2j;z_0)$ up to $O(l^{-1/24})$. The $O_e(1)$ missing boundary indices are negligible by the weight, and $\sqrt{l/R}\,l^{-1/24}$ is a power saving. This proves (4) for $z_0$ and hence for $t$. $\square$

## 2. From one terminal test to many earlier comparisons

### 2.1. Restart and departure estimates

For the estimates in this section let $L=N_{i+1}$ be the length of the terminal test and $R=2\lfloor L^{1-\epsilon}/2\rfloor$. We use it for all even $l\in I_i$. In particular,
$$
   \sqrt l\log l=o(\sqrt L),\qquad
   L^{1-\epsilon/2}=o(N_{i-1}),\qquad
   N_{i-1}\ge (2N_i)^{1-\epsilon}
                                                                  \tag{5}
$$
for large $i$. The second relation follows from $(1-\epsilon/2)\alpha^2<1$.

We recall two consequences of SB. The first is the restart estimate
$$
      \frac1{\sqrt R}\sum_{|j|\le J_l}U_R(l,2j;t)
            \ll D_L(t)+O(L^{-\eta})                              \tag{6}
$$
for an absolute $\eta>0$. Throughout the paper this letter may decrease at each occurrence. Indeed start the canonical pair of (3) at $(L,2k)$, and at time $L-l$ replace its second branch by the new canonical branch from the current first coordinate. By the first line of SB (8), valid for a pair itself started by a reset,
$$
 \sum_j p_{L-l}(2j-2k) U_R(l,2j;t)
       \le4 U_R(L,2k;t)+O(L^{-1/10000}).
$$
For clarity the reset comparison applies for any real parameter $t$ without an overlap assumption. The old and new second branches have the same normalized displacement bound SB (9) on the elapsed segment, with initial rounding error at most one. Up to their first contact their expected terminal square is given to power accuracy by the killed comparison with the original pair, since the two new starting coordinates are those of the original pair. After contact their physical offset has logarithm at most $O(L^{3/5})$ outside a superpolynomially small event. SE (13) or the Lipschitz estimate in the last $L^{4/5}$ steps gives the remaining power error. The square triangle inequality gives the displayed bound. Sum over $|k|\le\sqrt L$ with weights $e^{-6k^2/L}$. For $|j|\le J_l$, each point probability is $\gg1/\sqrt L$ by (5) and the local binomial bound. The weight of each such $j$ is therefore bounded below. Division by $\sqrt R$ gives (6).

For the pair
$$
 X,\quad X+a_t(l,2j)
$$
with fair low bits put
$$
  x_d=2j+S_d(X),\qquad
  G_d=u_d(X+a_t(l,2j))-u_d(X),\qquad H_d=l-d.
$$
Write $D_d^{(j)}$ for the indicator that $G_d=0$ and the next parities are opposite. This event is known before the next sign. The second consequence, SB (16), is
$$
 \begin{split}
 \sqrt R\,\mathbb E\!\!\sum_{\substack{0\le d<l,\ H_d\ge L^{1-\epsilon/2}\\
                        |x_d|\le\sqrt{H_d}\log^2 L}}
       D_d^{(j)}\,W_{H_d}(x_d)
      &\ll U_R(l,2j;t)+O(L^{-1/10000}),\\
 W_H(x)&=\frac{1+|x|/\sqrt H}{H}\,e^{-x^2/(2H)} .
 \end{split}                                                     \tag{7}
$$
Here the pair starts at time $L-l$ of the longer experiment, already at equal counts. The time parameter for the terminal heat function is still $L$. To see this directly, apply SB (6) on $[L-l,L-R]$ with the same spatial normalization $\sqrt L$. The weighted activity estimate in that proof applies after extending the available signs to length $L$. The initial heat difference is zero. In the resulting nonnegative sum, at times with remaining length between $R+1$ and $3R/2$ retain first coordinates in $[\sqrt R,2\sqrt R]$. The coefficient after multiplication by $2\pi R/L$ is $\gg1/R$ there. From any of the indicated departures the chance of survival with a given admissible first coordinate in that interval is $\gg W_{H_d}(x_d)$ by CA (8a), (10). Indeed the elapsed length is $H_d-O(R)$ and the displacement is $-x_d+O(\sqrt R)$. The change of the Gaussian exponent is
$O((R/H_d)\log^4 L+\sqrt{R/H_d}\log^2 L)=o(1)$.
The absolute moment in CA (8a) supplies the linear factor in $W_{H_d}$. There are $\gg\sqrt R$ admissible coordinates and $\gg R$ times. At each time the surviving excursions from distinct departures are disjoint. This proves (7) with the same error as in SB.

### 2.2. Averaging a late comparison date

Let $l,h$ be even, $0<h<l$. Denote the probability in (1) for fixed $l,h$ by $B(l,h;t)$. It has the exact expression
$$
           B(l,h;t)
              =\sum_{j\in\mathbb Z}
                    \mathbb E\left[{\bf1}_{G_{l-h}\ne0}\,
                                            p_h(x_{l-h})\right]. \tag{8}
$$
Indeed condition on $u_l(X)=l/2-j$ by inserting its indicator before summing over $j$. At fixed $j$ the shift is $a_t(l,2j)$ and the earlier event is read on the first $l-h$ bits. Given these bits the required remaining sum of first signs is $-x_{l-h}$. This proves (8) by symmetry. With the gap indicator removed the sum is one. For large $l$ the terms with $|j|>J_l$ have sum smaller than every inverse power by the binomial tail at $l$.

For $1\le h<H$ put $s=H-h$. With $K_s(v)=p_s(v)\mathbb E|v+S_s|/s$ from CA (8a) we have
$$
 \begin{split}
  \sum_v K_s(v)p_h(x+v)
     &\le C\,p_H(x)\left(s^{-1/2}+|x|/H\right)\\
     &\le C\sqrt{\frac H{H-h}}\, W_H(x).                          \tag{9}
 \end{split}
$$
In the first line use $\mathbb E|v+S_s|\le |v|+\sqrt s$. When $p_H(x)>0$ the weights $p_s(v)p_h(x+v)/p_H(x)$ give the first $s$ signs of a bridge of total $-x$ in $H$ steps. Their sum has mean $-sx/H$ and variance at most $s$ by sampling without replacement. When $p_H(x)=0$ all the terms vanish. The second line uses $p_H(x)\ll H^{-1/2}e^{-x^2/(2H)}$, with the exact coefficient as in [Weighted capacity](terminal-weighted-capacity.md), WC §1.1.

For an integer $M\ge2$ average $h$ uniformly over $[M,2M]\cap 2\mathbb Z$. Uniformly in $H$,
$$
       \mathbb E_h\left[{\bf1}_{h<H}\sqrt{\frac H{H-h}}\right]\ll1 ,
                                                                  \tag{10}
$$
interpreting the integrand as zero at $h\ge H$. For $H>4M$ the integrand is bounded. For $H\le4M$ sum $r^{-1/2}$ over $1\le r\le H$ and divide by the number of allowed lengths.

The event $G_{l-h}\ne0$ has a unique last departure at $d<l-h$ followed by survival. Given the history before its sign use the upper bound of CA (10) for the displacement $v$ of the first signs up to the comparison date. The odd physical difference can be replaced by a positive representative modulo the required power of two. In (8) the conditional cost per departure is thus bounded by a constant times (9) with $H=H_d$ and $x=x_d$. Average as in (10). For $l\in I_i$ and $N_{i-1}/16\le M\le l/4$ we obtain
$$
 \mathbb E_h B(l,h;t)\ll
      \sum_{|j|\le J_l}\mathbb E\sum_{d:\ H_d>M}
                       D_d^{(j)}W_{H_d}(x_d)+O_A(l^{-A})
                    \ll D_{N_{i+1}}(t)+O(l^{-\eta}) .            \tag{11}
$$
The first estimate holds for every $A>0$. In the second, (5) ensures $H_d\ge L^{1-\epsilon/2}$ for every term. The tails $|x_d|>\sqrt{H_d}\log^2 L$ contribute less than every inverse power by the explicit weight, even summing over all rows and dates. Use (7), then (6). The error from (7) after summation is $O(J_l L^{-1/10000}/\sqrt R)$, still a power saving.

Consequently (4) implies
$$
 \boxed{\displaystyle
      \sum_i B_i^*(t)<\infty,\qquad
      B_i^*(t)=\sup_{\substack{l\in I_i,\ M\in\mathbb N\\
                                 N_{i-1}/16\le M\le l/4}}
         \mathbb E_{h\in[M,2M]\cap2\mathbb Z} B(l,h;t).}          \tag{12}
$$
This implies the second assertion of Theorem 1 by using $M=N_{i-1}$. The averaging in (10) is used only for a single departure age in each summand. We have not maximized over a date selected from the observed signs.

## 3. A long transition with two integer inputs

Fix a root $a\ge1$, an interval $J$ of positive length compactly contained in $(0,\infty)$, and a regularity constant $K\ge1$. They are fixed through this section. Use
$$
 R(k,d)=2^k3^{-d},\qquad
 \pi_k(d)=2^{-k}\binom kd=p_k(2d-k),\qquad
 \mathscr L_k(X)=(u_k(X),T^k X).
$$
An out-of-range count has zero mass. In a parity string with $d$ ones, after the initial zeros, write the runs $10^{g-1}$ with lengths $g\ge1$. Read these lengths backwards from the terminal end and write their first $i$ totals as $S_i'$. On the first input impose
$$
        G_r=\{|S_i'-2i|\le K+i^{3/4}\quad(1\le i\le r)\},
                    \qquad r(k)=\lfloor0.46 k\rfloor .
$$
If there are fewer than $r$ ones take the event to be empty. As in TSL §4.2 let $F_s^K(k,d;\mathcal B)$ denote the probability, for a uniform integer $X$ in $R(k,d)J$, of
$$
 \begin{split}
       &\mathscr L_k(X)=(d,a),\quad G_{r(k)},\\
       &(u_k(Y)-d,T^kY)\in\mathcal B,\qquad Y=X+[sR(k,d)] ,
 \end{split}                                                     \tag{13}
$$
where $\mathcal B\subseteq\mathbb Z^2$ is arbitrary. Write $F_s$ without the regularity condition. Use zero on empty intervals and at impossible counts. At every retained count below the intervals have exponentially large length.

**Lemma 3.** Let $k>b\ge k^{1-\epsilon}$ be even, $p=k-b$, and $|j|=|k/2-d|\le J_k$. For some fixed $\eta>0$ and all sufficiently large $k$,
$$
 \begin{split}
 F_s^K(k,d;\mathcal B)\ \ge\
   &\sum_u\pi_p(u) F_s^K(b,d-u;\mathcal B)\\
   &-C\,\mathbb E\left[{\bf1}_{G_p^{\rm gap}\ne0}\,
                                      p_b(2j+S_p(X))\right]
        -C k^{-1/2-\eta},                                       \tag{14}\\
 G_p^{\rm gap}={}&u_p(X+[sR(k,d)])-u_p(X).
 \end{split}
$$
The expectation uses fair low bits. The constants are independent of $s,\mathcal B,k,b,d$. In particular $p$ may be almost the entire starting length.

### 3.1. Projecting the actual pair

We give details of the version of TSE §3.5 needed here. Up to time $p$ we retain the actual two branches. Their shifts can be arbitrarily large. Set $f=\lfloor c_6 b\rfloor$ for a fixed sufficiently small $c_6>0$. Divide the $p$ steps into $O(1+k/b)$ deterministic pieces of length at most $c_7 f$, where $c_7$ is sufficiently small after $c_6$. There are always at least $b$ steps available after a piece. The test on the joint outcome at time $k$ will therefore allow a delay $f$ after **every** piece.

At a cut at time $v$ use the elapsed counts $a_1,a_2$ and put
$$
 a_*=\min(a_1,a_2),\qquad h_i=a_i-a_*,\qquad n=k-v,\quad d'=d-a_1.
$$
Write the current positions as $3^{h_i}W+c_i$ where the lower-count row is $W$ itself, with a fixed tie rule. The other offset is integral and known on this history. Use the normalized sum over integers $W$ with
$$
       3^{h_1}W+c_1\in R(n,d')J,\qquad
          \text{coefficient per integer } \frac{3^{h_1}}{|J|R(n,d')}.
                                                                  \tag{15}
$$
Initially this equals the required probability up to an exponentially small endpoint error. The test at this stage retains the two terminal conditions of (13), including elapsed counts, and $G_{r(n)}$ in the remaining word. At piece boundaries keep only histories with both $|a_i-v/2|\le k^{3/5}$. Thus on retained histories $h_i=O(k^{3/5})$ and $|d'-n/2|=O(k^{3/5})$, throughout $n\ge b$. In particular $h_i=o(f^{3/4})$.

Consider a piece of length $a'$ starting at this cut. First weaken $G_{r(n)}$ to $G_{r(n-a')}$. This costs $O_{a,J,K}(b^{-20})$ in the normalized sum. For the absolute error ignore all other tests except the first target. Project away the current first progression of step $3^{h_1}$ by IC (34a), after a small fixed fraction of $n$ steps. Both restrictions are then read from the continuation because $d'$ minus this many steps is at least $r(n)$. At modulus one use TSL §4.1 since
$$
           0.89d'\le r(n-a')\le r(n)\le0.97d' .
$$
The normalized loss in extending either restriction to $G_{d'}$ is exponentially small in $\sqrt n$. Upon removal of the next $a'$ steps the shorter condition reads exactly from the remaining word since it retains at least $r(n-a')$ ones on success. This remains true at equality since initial zeros are ignored.

Group the integers $W$ by their low $a'$ bits. Write primes on the updated $h_i$, let the new first target count be $d''$, and put $b_0$ equal to the increase of the minimum elapsed count. For each residue the new minimum position runs over a class modulo $3^{b_0}$ with $0\le b_0\le a'$. Indeed the coefficients on the unused integer are $3^{h_i+u_{a'}(3^{h_i}W+c_i)}$. Subtracting the corresponding power of the minimum position gives fixed new integer offsets. The first position after this piece lies in
$$
             R(n-a',d'')J+Z_{a'},\qquad 0\le Z_{a'}\le(3/2)^{a'} ,
$$
where the first additive correction $Z_{a'}$ is fixed by the residue. The normalization satisfies
$$
         \frac{2^{a'}3^{h_1}}{R(n,d')}
                       =\frac{3^{b_0+h'_1}}{R(n-a',d'')}.
$$
This is a fair average over the low bits followed by the new normalized sum (15) on the indicated class, multiplied by $3^{b_0}$. Deleting the endpoint shift costs at most
$$
        O_J\left(\frac{(3/2)^{a'}+3^{b_0+h'_1}}{R(n-a',d'')}\right).
$$
The bound is exponentially small in $b$, even on the first discarded piece, since then the starting count deviations and $h_i$ can increase by at most $a'\le c_7 f$.

On a first discarded history TSL (11) gives a bound $O_{a,J}(b^{-1/2})$ on the normalized sum with the class multiplier. The scalar progression of first positions has step $3^{h'_1+b_0}$ and the new count is within the required small linear tolerance, by the same bounds. Under the fair history the total discarded probability is $O((1+k/b)e^{-c k^{1/5}})$ by the marginal binomial tails.

On retained histories use JP (12) at the new cut with two rows, delay $f$ and $\omega=1/4$ to remove the class of step $3^{b_0}$. The interval of the new minimum has length $|J|R(n-a',d'')/3^{h'_1}\ge2^{2f}$. Also $3^{b_0}\le e^{\kappa f}$ by the choice of $c_7$. The test is a function of the joint labels after $f$ more steps. Those labels determine the final outcomes, and the retained reverse letters of the first row can be read on success since $d''-f\ge r(n-a')$. The coefficients in (15) cancel the length factors in JP (12). The cost is $O_{a,J}(b^{-1/2-1/10240})$ for this piece, using the exponent there for at most four rows. Converting between normalized sums and averages over the two integer intervals costs an exponentially small error. No position bound on the second row was used.

After each replacement the past has the distribution of the pair driven by fresh fair bits up to this cut. To verify this statement at the next piece, the minimum position in the fair experiment is an odd multiple of the unused integer plus a known integer. It is uniform in its next required low bits, and together with the offsets determines the two updated counts and offsets. Thus the iteration compares sums with fair histories and actual integer continuations. At the cut $p$ the sum of all errors per starting $d$ is
$$
     O_{a,J,K}\big((1+k/b)b^{-1/2-1/10240}\big)
                                   =O(k^{-1/2-\eta}),             \tag{16}
$$
for example with $\eta=1/20000$. The comparisons are additive since each residue average has mass one. The restored fair histories outside the retained windows cost less than every inverse power for bounded continuation probabilities.

### 3.2. At the comparison date

For a retained history at $p$ write $u=u_p(X)$, $Y=X+[sR(k,d)]$. If the elapsed counts agree, the first position $X'$ can be used as the uniform reference in $R(b,d-u)J$. The actual second position differs from $X'+[sR(b,d-u)]$ by a known integer $D$ with
$$
             |D|\le 1+3^u2^{-p}+Z_p(X)+Z_p(Y).
$$
In fact $R(b,d-u)=3^u2^{-p}R(k,d)$ and the unused digits cancel. Under the fair histories $\mathbb E\sqrt{Z_p(X)}+\mathbb E\sqrt{Z_p(Y)}\ll1$ by JP (2), and $\mathbb E\sqrt{3^u2^{-p}}\le1$.

For comparison use $q_0=\lfloor c_0 b\rfloor$ with a small fixed $c_0>0$. Under fair low bits of $X'$ the probability of distinct labels at $q_0$ for the two versions of the second input is $O(\sqrt{\log(2+|D|)/b})$ by SE (13). The test can differ only on this event. For each low residue of $X'$ the first target label at $b$ has conditional probability $O_{a,J}(b^{-1/2})$ by TSL (11), exactly as in TSL (13). Indeed its remaining positions have step $3^{u_{q_0}(X')}$, and its remaining count is within the allowed tolerance even if all $q_0$ steps are odd. The low residues are uniform up to exponentially small variation since the reference interval is exponentially longer than $2^{q_0}$. Multiplying the two bounds and averaging the displayed estimate for $D$ shows that replacement costs $O_{a,J}(b^{-1})$. The new continuation is precisely $F_s^K(b,d-u;\mathcal B)$, since the elapsed counts agree. Endpoint normalization has negligible error.

If the elapsed counts differ, drop the actual continuation, which is nonnegative. We charge the entire replacement probability. Uniformly on the retained counts,
$$
             F_s^K(b,d-u;\mathcal B)
                   \ll_{a,J,K} \pi_b(d-u)+b^{-10}.              \tag{17}
$$
To check this, retain only the first target and regularity, extend $G_{r(b)}$ to full regularity with the error of TSL §4.1, and sum over the entire line of possible starts. In the normalization $1/R(b,d-u)$ apply TSE (10) with prefix length $d_0=\lfloor b^{1/4}\rfloor$ and weight one, to any fixed inverse power accuracy. Its mass is bounded and the prefix totals $s'$ are $O_K(b^{1/4})$. On $|d-u-b/2|\le\sqrt b\log b$, the ratio $\pi_{b-s'}(d-u-d_0)/\pi_b(d-u)$ is bounded by Stirling, since the shift of the center is $O_K(b^{1/4})$. Outside that band the new binomial tail costs less than every inverse power. Restoring the interval normalization costs a constant depending on $J$. This proves (17).

Finally $\pi_b(d-u)=p_b(2j+S_p(X))$ by symmetry. Adding the new continuation over all histories gives the binomial average in (14) by the first marginal. On discarded histories use simply the bound one for that continuation. Combining (16), (17) and the equal-count comparison proves (14). $\square$

## 4. Iterating with an initial band of counts

### 4.1. The weights at the two ends

Take any finite decreasing sequence of even lengths from $k$ to $b_0$, with top counts $|d-k/2|\le\sqrt k$. Use the **sum** over these top counts. At all intermediate lengths $n$ keep only $|d'-n/2|\le J_n$. For each transition from $n$ to $b$ use (14) when $b\ge n^{1-\epsilon}$. The sum of the incoming coefficients of any one retained count at a fixed length is at most one. Indeed the unrestricted sum is a convolution of probability masses against the indicator of the top band. Consequently the error at that transition, summed with all incoming coefficients, is bounded by
$$
                  C B(n,b;s)+C n^{-\eta'}                       \tag{18}
$$
for some $\eta'>0$, by (8), (14) and $J_n\ll\sqrt n\log n$. This estimate is uniform in the lengths and in the final test. We will also use (14) directly when the physical lengths and the lengths in the test differ.

At the bottom take a fixed band $|d_0-b_0/2|\le C_0\sqrt{b_0}$. For such a count the incoming coefficient without intermediate restrictions is
$$
       \sum_{|d-k/2|\le\sqrt k}\pi_{k-b_0}(d-d_0)
               \longrightarrow c_*=\Pr(|Z|\le2)>0              \tag{19}
$$
as $k\to\infty$ at fixed bottom data, with $Z$ standard normal. The loss from intermediate restrictions is at most $\sum_n C e^{-c\log^2 n}$ over the intermediate lengths for large $b_0$ at fixed $C_0$. Indeed read independent fair bits backwards from the bottom. At a length $n$ the required count is $d_0$ plus the ones among $n-b_0$ bits. Its mean differs from $n/2$ by at most $C_0\sqrt{b_0}$. Drop the top band in bounding the exceptional probability. The sum tends to zero with $b_0$ even over all integers $n\ge b_0$. For random length sequences chosen independently of all bits these bounds hold conditionally on the lengths. We always take $k\to\infty$ first with the bottom in a fixed finite range.

Suppose that at the bottom $F_s(b_0,d_0;\mathcal B)$ requires only the first label for every count in this fixed band. The sum of $F_s^K$ on the band then has lower limit at least
$$
                  \Pr(|Z|\le2C_0)\frac{M_a(J)}{|J|}             \tag{20}
$$
as $b_0\to\infty$ and then $K\to\infty$. Indeed IC (1) gives the unrestricted probability $\pi_{b_0}(d_0)(M_a(J)/|J|+o(1))$ uniformly on this band. The regularity loss summed over the band tends to zero in these limits by IC (23), as in the proof of TSL (18)–(19). In detail, failure through $r(b_0)$ implies failure through $d_0$. For initial even runs of length up to $C\log b_0$ use IC (23) with a fixed enlarged central band and sum their weights $2^{-i}$. Longer runs cost $o(b_0^{-1/2})$ per target by IC (17) for large $C$. These estimates are uniform over the bottom lengths tending to infinity.

Define the unrestricted top sum
$$
   P_k(s,\mathcal B)=
           \sum_{|d-k/2|\le\sqrt k} F_s(k,d;\mathcal B).
$$
It has upper limit at most $c_* M_a(J)/|J|$ by the first marginal. Equations (19)–(20) show that this value is attained in the iterated limit whenever the bottom condition holds and the accumulated error tends to zero at every fixed $K$. Here one uses $F_s\ge F_s^K$ at the top and nonnegativity at each intermediate truncation. Finally let $C_0\to\infty$. The same conclusions hold for averages over top lengths tending to infinity.

### 4.2. A fixed translation

Assume now just $\sum_i B_i(t)<\infty$. Choose a positive compact interval $J$ of positive length with $J+t\subset(0,\infty)$. Choose independent lengths $l_j$ uniform on $I_j$ for $i_0\le j\le i_1$. Start at $k=l_{i_1}$, stop at $b_0=l_{i_0}$ and use $s=t$. Every transition satisfies Lemma 3 for $i_0$ large by (5). Take the fixed finite set
$$
   \mathcal B_{i_0}
       =\{(e,b):|e|\le 2N_{i_0},\ 1\le b\le2^{6N_{i_0}}\}.
$$
At each admissible bottom and central count the translated start is positive for large $i_0$, and is at most $C_{J,t}2^{b_0}$. Its final position is at most $(3/2)^{b_0}(C_{J,t}2^{b_0}+1)$, so (20) applies. In expectation the total error in (18) is at most
$$
             C\sum_{j>i_0}\big(B_j(t)+N_j^{-\eta'}\big)=o(1)
$$
as $i_0\to\infty$. The adjacent comparisons share a length, but summing expectations uses only the joint law of each consecutive pair. We have proved
$$
       \lim_{i_0\to\infty}\liminf_{i_1\to\infty}
                \mathbb E_k P_k(t,\mathcal B_{i_0})
                             = c_* M_a(J)/|J| .                  \tag{21}
$$

We describe the passage to the measures, also for later use. For a fixed top $k$, shift $s$ and finite $\mathcal B$, put mass $1/R(k,d)$ at
$$
             \frac{X+[sR(k,d)]}{R(k,d)}
$$
for each selected top start $X$ and count $d$ with the conditions of $F_s(k,d;\mathcal B)$. Denote this finite measure by $\omega_k$. Its mass is $|J|P_k(s,\mathcal B)+o(1)$ by rounding. Every weak limit as $k\to\infty$, also after averaging over $k$ in $I_{i_1}$, satisfies
$$
    \omega\le c_*\,\tau_s(M_a|_J),\qquad
    \omega\le c_*\!\!\sum_{(e,b)\in\mathcal B}\mathcal S_{3^{-e}}M_b
                                                                  \tag{22}
$$
when all $b$ are positive. The first bound follows from IC (1) on the top band since the coordinate translations converge uniformly to $s$ and $M_a$ has no atoms. For the second, at fixed $d,e,b$ the translated integer is an injective function of $X$. Its count is $d+e$ and its natural scale is $R(k,d+e)=3^{-e}R(k,d)$. The coordinate as well as the mass acquire the factor $3^{-e}$. For fixed $e$, $\sum_{|d-k/2|\le\sqrt k}\pi_k(d+e)\to c_*$. IC (1) is uniform on this enlarged central band. Summing over finitely many $(e,b)$ proves (22). Equivalently test the two bounds against nonnegative continuous functions of compact support, approximating them by step functions on the bounded ranges. The top measures are supported in a common compact interval for fixed $s,J$ and large $k$.

Use (22) on a subsequence in (21) at each fixed $i_0$. After division by $c_*$ the first dominating measure is fixed and the missing mass tends to zero as $i_0\to\infty$. The second bound is dominated after division by $\mathcal V$. Thus $\tau_t(M_a|_J)\le\mathcal V$ on every Borel set. Exhausting the positive domain of $y$ and $y+t$ gives
$$
         (\tau_t M_a)|_{(0,\infty)}\le\mathcal V
                             \qquad\text{for every }a\ge1.        \tag{23}
$$

### 4.3. Returning to the original intercept

There are nonzero $M_a$ supported arbitrarily far out on the positive line. Take $a=2^r$ for $r\ge2$. Such $a$ are nonperiodic, so every visit is a first visit, and $3\nmid a$. By [All dates](all-dates.md) (3), §8 their support is in $[c_0a,a]$ for an absolute $c_0>0$.

Choose such an $a$ with $c_0a>|t|$. By (23), $\tau_t M_a$ has nonzero common part with some $\mathcal S_{3^{-e}}M_b$. Undoing the scaling gives an overlap at intercept $3^e t$. Lemma 2 and its module property now give (4) at $t$ itself. Together with §§1–2 this proves equivalence of the series (1), (4) and (12), without yet using the converse from local symmetries to overlap.

The same argument as for (23) thus applies at every $\pm 3^e t$, $e\in\mathbb Z$. Using $\mathcal S_{3^{-e}}\mathcal V=\mathcal V$, we get
$$
                  (\tau_t\mathcal S_{3^{-e}}M_a)|_{(0,\infty)}
                      \le\mathcal V.
$$
The measures on the left, as $e,a$ vary, remain mutually singular by TD (1). Sum on disjoint full-measure sets for this countable family. The result is $(\tau_t\mathcal V)|_{(0,\infty)}\le\mathcal V$. Applying the same assertion to $-t$ proves the third assertion of Theorem 1.

Conversely, from that local symmetry choose $b=2^r$ large with $c_0b>\max(0,t)$. Then $M_b$ is dominated by $\tau_t\mathcal V$ on its support. Decompose only the translated measure into its countably many pieces. Some $\tau_t\mathcal S_{3^{-e}}M_a$ has a nonzero common part with $M_b$. This gives the first assertion at the **original** intercept $t$ and slope $3^{-e}$. This completes the equivalence of the first three assertions.

## 5. Continuity under the small translations

Assume the equivalent first three assertions and set $s=t\lambda^{-m}$ with $m\to\infty$ an integer. Fix $J$ as before, so $J+s$ is positive for large $m$. We use (14) with **physical** lengths $n=l+2m$ and $b=h+2m$. The time $n-b$ is still $l-h$, and at $d=n/2-j$ the shift is exactly
$$
           [sR(n,d)]=[t\,2^l3^{j-l/2}]=a_t(l,2j).
$$
The charge in (14) now involves $p_{h+2m}$ in place of $p_h$.

Fix a large integer $M\ge 4$. Let $i_0$ be the first index with $N_{i_0}\ge8Mm$. Put $l_{i_1}=N_{i_1}$ and independently choose $l_i$ uniformly in $I_i$ for $i_0\le i<i_1$. Take the physical lengths $l_i+2m$ in decreasing order. From $l_{i_0}+2m$ go to $h+2m$ with $h$ uniform even in $[Mm,2Mm]$. This last averaging interval is allowed in (12) at $i_0$ since $N_{i_0-1}<8Mm$ and $N_{i_0}\ge8Mm$. Every transition satisfies $b\ge n^{1-\epsilon}$ for large $m$ by (5), which has power slack.

At any one of these transitions use a cutoff
$$
                         |x|\le \sqrt h\,(h/m)^{1/4}.
$$
On this band and the common parity one has
$$
                         p_{h+2m}(x)\ll p_h(x).                 \tag{24}
$$
Indeed $x^4/h^3\le1/m$ and the change of exponent in the Gaussian is at most $mx^2/h^2\le\sqrt{m/h}$. Stirling gives (24) with an absolute constant for large $m$. Off this band drop the gap indicator. For $x=2j+S_{l-h}(X)$ the sum over all $j$ of the expected weight $p_{h+2m}(x)$ on the complement is $O(\exp(-c\sqrt{h/m}))$. One may use the same first sign walk for this upper bound at all $j$, since the gap condition is gone. The lattice has step two and the total is just a binomial tail.

Hence after summing the count charges, the first group of transitions costs in expectation at most
$$
       C_{a,J,K}\left(\sum_{i\ge i_0}
                    (B_i^*(t)+N_i^{-\eta'})+e^{-c'\sqrt M}\right).
                                                                  \tag{25}
$$
Here the exponential errors sum geometrically since the $N_i$ grow by factors at least two on this range, and the extra step has $h\ge Mm$. In particular the bound is uniform in the top index. The constants in (25) are independent of $M$.

Take one last physical transition from $n=h+2m$ to $b_0$ uniform even in $[m/2,m]$, independently of the preceding lengths. This transition also satisfies Lemma 3 when $m$ is large at fixed $M$. We show that its error in (18) tends to zero. For any fixed $C_1$ and $|j|\le C_1\sqrt n$ put $A=a_t(h,2j)$. Then
$$
                 g_n(A)=\mathbb E|u_n(X+A)-u_n(X)|
                         =o_{M,C_1}(\sqrt m)                    \tag{26}
$$
uniformly on the stated ranges. In fact we already proved existence of an overlap at $t$. TSE Theorem 2 and (38) therefore give $g([t\lambda^v3^j])=o(\sqrt v)$ on every fixed band $|j|\le C\sqrt v$, where $g=\lim_d g_d$. Use $v=h/2$ and $g_n\le g$. This application of the open-range necessity result uses no assertion about small translations from the present paper.

In the canonical fair pair for this $A$ the expected number of departures before $n$ equals $g_n(A)$ by CA (9), also for negative $A$ by translation and exchange of the branches. After a given departure the probability of survival for $a'\ge1$ steps is $O((a')^{-1/2})$ by CA (10). Thus averaging the event of a positive gap at $n-b_0$ over $b_0$ gives at most $C g_n(A)/\sqrt m$. Indeed the distinct positive ages of one departure run over an interval of at most $m$ integers and the sum of their inverse square roots is $O(\sqrt m)$. The point mass $p_{b_0}$ in (14) is at most $C/\sqrt m$. Summing (26) over the $O_{M,C_1}(\sqrt m)$ central indices shows that the total charge there is $o(1)$. For $|j|>C_1\sqrt n$ drop the gap indicator. The expected point mass for a fixed $j,b_0$ becomes $p_n(2j)$, so these indices cost $O(e^{-cC_1^2})$. Let $C_1\to\infty$. This proves the required vanishing for the last transition.

Use $\mathcal B=\{(0,a)\}$. For every fixed bottom band of §4.1,
$$
           |sR(b_0,d_0)|
               \le |t|\lambda^{-m/2}3^{C_0\sqrt m}=o(1).
$$
The two starting integers at the bottom therefore coincide. This gives (20). First take the top index to infinity, then $m\to\infty$ at fixed $M,K,C_0$. The sum in (25) tends to zero by (12). Send $M\to\infty$ at fixed $K$, then remove regularity and exhaust the bottom band. Since the unrestricted top sum for this $s$ and $\mathcal B$ does not depend on $M$, §§4.1–4.2 give
$$
 \lim_{m\to\infty}\liminf_{i_1\to\infty}
      P_{N_{i_1}+2m}(t\lambda^{-m},\{(0,a)\})
                      = c_* M_a(J)/|J|.                          \tag{27}
$$
By (22) the common part of $\tau_s(M_a|_J)$ and $M_a$ has mass tending to $M_a(J)$. Exhaust the positive half-line by such intervals $J$. There is no atom at zero. Since the two full measures have equal mass, this proves (2).

Conversely if (2) holds for one nonzero $M_a$, it gives an overlap at slope one and intercept $t\lambda^{-m}$ for any sufficiently large $m$. Lemma 2 and the module property give (4) at $t$. This proves all equivalences. The Borel module assertion follows from Lemma 2, and the claims on dimension and slopes follow from TA (1). $\square$

For every finite positive measure $\mu\ll\mathcal V$, the same convergence as (2) holds with $\mu$ in place of $M_a$. Indeed apply (2) with $3^e t$ to each scaled summand of $\mathcal V$. On each summand approximate an integrable density by bounded continuous functions of compact support in $L^1$, as in TSL §6.1. Then exhaust the countably many disjoint carriers, bounding the variation of the translated tail minus the tail by twice its mass. If $\mu\ne0$ and the convergence holds, some sufficiently small scaled translation has an overlap of two summands after restriction to these carriers. Undo their scales and use Lemma 2 as above. Thus convergence for any one such nonzero $\mu$ also characterizes the same module.

# A reciprocal-sum bound at 355,504,839,929 ordinary Collatz steps

Consider a positive integer cycle of the ordinary map, which sends an odd integer to $3x+1$ and an even one to $x/2$. Suppose all its states are at least $H=2^{71}$. Its counts at the length in the title are

$$
q=137528045312\ \text{odd operations},\qquad
p=217976794617\ \text{halvings}.
$$

See [the count reduction](../../ConjectureLab/CollatzHeightPeriods.lean) for the implication from the ordinary length. We take the counts as given throughout. Write $X_i$ for the odd inputs in cyclic order and $m=\min_i X_i$. Then

$$
2^{e_i} X_{i+1}=3X_i+1,\qquad e_i\ge1,\qquad \sum_{i\bmod q}e_i=p.
$$

We prove **$m<13.741H$**. We also count how many of the odd inputs and how many strict local minima of the odd sequence must lie below $14H$ and $16H$. No convergence assumption on smaller starts is used. The result would exclude this length given convergence of all positive starts below $14H$. It leaves existence open at the stated floor $H$.

The argument weights short windows by an exponential of their reciprocal sum. For a fixed sequence of levels we know the spacing of possible minima and can omit one residue class out of three. A finite recurrence sums the resulting bounds over the possible level sequences. The estimates apply to arbitrary sets of window starts, which is useful when almost all the reciprocal sum is concentrated in a short arc.

## 1. Normalization

Multiple laps would contradict $\gcd(p,q)=1$. Thus the $X_i$ are distinct. Each is a unit modulo 3 by the incoming transition. Write

$$
g=p\ln 2-q\ln 3,\qquad d=2121888820,\qquad \epsilon=10^{-15}.
$$

We have $d<Hg<d+1$ and $6365666462<3Hg<6365666463$. For a rational check, put $u=(x-1)/(x+1)$ for $x=2,3$. After $2\sum_{j=0}^{59}u^{2j+1}/(2j+1)$ the remainder in $\ln x$ lies between $2u^{121}/121$ and $2u^{121}/(121(1-u^2))$. The same bounds give $0.693<\ln2$ and $5(1+\epsilon)\ln2<3.466$. Multiplication around the cycle gives

$$
g=\sum_i\ln(1+1/(3X_i)),\qquad 3Rg<\sum_i R/X_i \quad (R>0). \tag{1}
$$

Let $H\le R\le M H$. Select any $L$ distinct starts of windows of $K$ consecutive odd inputs, with $K=43$ or 45. A window is good when all its inputs are at least $R$. Give it the weight

$$
W_i=\begin{cases}
\sum_{j=0}^{K-1} R/X_{i+j}&\text{if good},\\
3K/5&\text{otherwise}.
\end{cases}
$$

The second value is assigned by definition. It need not bound the true weight. Section 5 accounts for the inputs of the discarded windows.

## 2. Encoding a window from its minimum

For any signed integer $v$ define

$$
f_v=\lfloor v\log_2 3\rfloor,\quad V_v=3^v2^{-f_v},\quad C_v=1/V_v,\quad
b_v=f_{v+1}-f_v-1\in\{0,1\}.
$$

The finite comparisons $1+\epsilon<V_v<2/(1+\epsilon)$ hold for $0<|v|\le44$. They can be checked by moving the rational number $3^v$ into $[1,2)$ with powers of 2.

In a good window let $y=X_{i+u}$ be its minimum. Let $A_{u,j}$ be the oriented sum of the exponents from offset $u$ to offset $j$, negative for $j<u$. Put $r_j=f_{j-u}-A_{u,j}$. Then

$$
X_{i+j}/y=V_{j-u}2^{r_j} D_j,\qquad
(1+\epsilon)^{-1}\le D_j\le1+\epsilon.
$$

Here $D_j$ is a product of at most 44 factors $1+1/(3X)$ or their reciprocals, and $(1+1/(3H))^{44}<1+\epsilon$. A negative $r_j$ would contradict minimality by the strict upper bound on $V_{j-u}$. Consequently

$$
r_u=0,\qquad 0\le r_{j+1}=r_j+1+b_{j-u}-e_{i+j}\le r_j+b_{j-u}. \tag{2}
$$

Write $s,t$ for the first and last offsets at level zero. We have $s\le u\le t$. If $t<K-1$, (2) forces $b_{t-u}=1$, $r_{t+1}=1$ and $e_{i+t}=1$. In this case put $F=2$, and otherwise $F=1$.

Fix $u,s,t$ and the levels from $s$ through $t$. All exponents from $s$ through $t-1$ are now known. For an upper bound replace the outside levels by 1, writing $\widehat r_j$ for the resulting list. Then

$$
B=(1+\epsilon)\sum_{j=0}^{K-1} C_{j-u}2^{-\widehat r_j},\qquad
W_i\le B R/y.
$$

For the moment, count only good windows with $W_i>3K/5$. For them $B-W_i\ge(3K/5)(y/R-1)$, so

$$
2^{5W_i}\le2^{5B}\exp\bigl(-3K\ln 2\,(y/R-1)\bigr). \tag{3}
$$

## 3. Spacing and a missing residue class

Compare two occurrences of the fixed inner levels, subtracting the common affine recurrences. Write $\delta_j$ for the difference of the two inputs at offset $j$. Then

$$
2^{A_{s,t}}\delta_t=3^{t-s}\delta_s,\qquad
\delta_t=V_{t-u}\delta_u.
$$

The second identity uses $r_t=0$. The difference $\delta_t$ is even. If $F=2$, both terminal inputs are $3\bmod4$ since $e_{i+t}=1$, so $4\mid\delta_t$. Thus $2F3^{t-s}\mid\delta_t$.

Order the occurrences by $y$. They have distinct minima, because $u$ is fixed and the orbit is simple. Starting from the least one, all the minima have the form $y_*+j\Delta$ with nonnegative integers $j$ and

$$
\Delta=\frac{2F3^{t-s}}{V_{t-u}}.
$$

The corresponding inputs at offset $s$ are $X_*+j\,2F2^{A_{s,t}}$. Since they are units modulo 3, one residue class of $j$ modulo 3 is impossible. This argument includes the case $s=t=u$.

Let

$$
z=\frac{3K(693/1000)\Delta}{M H},\qquad
\rho=(1+z+z^2/2+z^3/6+z^4/24)^{-1}.
$$

We have $\exp(-3K\ln2\,\Delta/R)\le e^{-z}\le\rho<1$. By $y_*\ge R$ and (3), the sum of $2^{5W_i}$ over these occurrences is at most

$$
2^{5B}\frac{1+\rho}{1-\rho^3}. \tag{4}
$$

Indeed each triple of successive grid positions contributes at most the first two powers of $\rho$ in the triple.

## 4. A finite rational bound

Put $D_0=10^{10}$. For $0\le r<40$ set $w=3.466 C_v2^{-r}$ and

$$
T(v,r)=\left\lceil D_0\left(\sum_{h=0}^{32}w^h/h!+2w^{33}/33!\right)\right\rceil.
$$

For $r\ge40$ set $T(v,r)=D_0+1$. Then $T(v,r)/D_0\ge 2^{5(1+\epsilon)C_v2^{-r}}$. The tail after degree 32 is bounded by twice its first term since $w/34<1/2$. For $r\ge40$ use $e^w\le1/(1-w)$ and $w\le3.466/2^{40}$.

For each $u=0,\ldots,K-1$ start two arrays with $L_u(r)=G_u(r)=[r=0]$ for $0\le r\le K$. Propagate to the left and right by

$$
\begin{aligned}
 L_j(r)&=T(j-u,r)\sum_{a\le r+b_{j-u}}L_{j+1}(a) && (j=u-1,\ldots,0),\\
 G_j(r)&=T(j-u,r)\sum_{a\ge r-b_{j-1-u}}G_{j-1}(a) && (j=u+1,\ldots,K-1).
\end{aligned}
$$

All summation indices are in $[0,K]$. This suffices since (2) allows growth by at most one per step starting at zero at $s$. The two arrays count exactly the weighted choices obeying (2) on either side of $u$, without the weight at $u$. For each $0\le s\le u\le t<K$ skip the triple if $t<K-1$ and $b_{t-u}=0$. Form

$$
Z(u,s,t)=\frac{T(0,0)L_s(0)G_t(0)}{D_0^K}
 \prod_{\substack{0\le j<K\\j\notin[s,t]}}T(j-u,1),\qquad
Q=\sum_{u,s,t} Z(u,s,t)\frac{\lceil D_0(1+\rho)/(1-\rho^3)\rceil}{D_0}.
$$

In the sum, $\rho$ is computed for the given triple. The product over outside positions occurs just once, regardless of how many extensions of the inner levels are possible. All extensions are already covered together by the spacing estimate (4).

The following comparisons use only integers and rational numbers.

| $K$ | $M$ | $L_0$ | Triples | $J$ with $(2^{3K}+Q/L_0)^{20}<2^J$ | $c=J/(100K)$ |
|---:|---:|---:|---:|---:|---:|
| 45 | 14 | 137528045312 | 9427 | 2862 | $2862/4500$ |
| 45 | 16 | 137528045312 | 9427 | 2863 | $2863/4500$ |
| 43 | $4/3$ | 11647678885 | 8249 | 2776 | $2776/4300$ |
| 43 | $4/3$ | 8800000000 | 8249 | 2784 | $2784/4300$ |

For $L\ge L_0$, the omitted windows with $W_i\le3K/5$ cost at most $L2^{3K}$ in the moment. Thus the arithmetic-geometric mean inequality gives

$$
2^{(5/L)\sum_i W_i}\le\frac1L\sum_i2^{5W_i}\le2^{3K}+Q/L<2^{J/20},
\qquad \sum_i W_i/K<c L. \tag{5}
$$

The sums are over the selected starts only.

For the full cycle take $R=\min(m,14H)$, $M=14$, and all $q$ starts. All windows are good and each position occurs exactly $K$ times. By (1) and (5),

$$
R/H<\frac{2862q}{4500\cdot3d}<13.741.
$$

Therefore $R=m$. The same reasoning for an interval of $L$ starts with $R=m$ gives

$$
\sum_{i\ \text{in interval}}m/X_i<c L+K, \tag{6}
$$

provided $m\le MH$ and $L\ge L_0$. Only the first $K-1$ inputs can be undercounted and each costs at most one. The [bounds for every shift order](shift-orders.md) use (5) with $R=H$, including for sets of starts that need not be consecutive.

## 5. Counting low inputs and low local minima

Take $K=45$, $M=14$ or 16, $R=MH$ and $L=q$. Call an input low when $X_i<R$, and high otherwise. There is a low input by Section 4. A high input exists since otherwise $g>q/(3MH+1)>(d+1)/H$ by $\ln(1+z)>z/(1+z)$ for $z>0$.

For $1\le l\le K$ put

$$
B(l)=(1+\epsilon)\max_{0\le u<l}\sum_{j=0}^{l-1} C_{j-u},\qquad a=30/41.
$$

By Section 2 a block of length $l$ with lower bound $R'\ge H$ has $\sum R'/X_i\le B(l)$. The rational comparisons used below are

$$
B(41)<30,\qquad \max_{1\le l\le40}(B(l)-a l)<0.481,
$$

$$
D=\max\left\{\max_{1\le l<K}(B(l)-0.6 l),\
             \frac2K\sum_{l=1}^{K-1}B(l)-0.6(K-1)\right\}<6.41.
$$

Splitting into groups of 41 and a remainder bounds $\sum H/X_i$ on a block of any length $l$ by $al+0.6$.

Let $h$ be the length of a maximal high block. It contributes $\max(0,h-K+1)$ good starts. If $h<K-1$, its weight omitted by good windows is at most $B(h)$. If $h\ge K-1$, its omitted weight equals $1/K$ times the sum of the weights of its first and last $l$ positions for $l=1,\ldots,K-1$. Indeed, at offset $j$ from the left, with $0\le j<h$, the number of missing occurrences is

$$
\max(0,K-1-j)+\max(0,K-h+j).
$$

This includes overlapping end portions. The artificial weights in (5) pay $0.6$ for each low position and for $\min(h,K-1)$ positions per high block. After this payment the omitted weight of each high block is at most $D$.

Pair each high block with the low block immediately preceding it, of length $l$. The last low input has weight $R/X_i<1.501$ since the next input is at least $R$ and $X_{i+1}/X_i\le(3+1/H)/2$. The penultimate input, when present, has weight below $2.251$. For $l=1$, $D+1.501-0.6<aM-0.6$. For $l\ge2$, apply the block estimate to the first $l-2$ inputs, allowing $0.6$ even for the empty part. Then

$$
D+\sum_{\rm low\ block}R/X_i-0.6l
\le(aM-0.6)l+D+3.752-(2a-0.6)M
<(aM-0.6)l.
$$

Writing $L_M$ for the number of low inputs gives

$$
3Md<\sum_i R/X_i<cq+(aM-0.6)L_M. \tag{7}
$$


For a second count let $P_M$ be the number of strict local minima below $R$, using the two adjacent odd inputs. Each maximal low block has at least one such minimum. From a minimum, along a strictly rising stretch the inputs grow by a factor at least $3/2$. Going backwards on a strictly falling stretch they grow by a factor at least $(4-1/H)/3$. Counting a local maximum twice is harmless. Each low input lies on one of these stretches from a low minimum, possibly at the minimum itself. Hence

$$
\sum_{\rm low}H/X_i\le
\left(1+2+\frac{3}{1-1/H}\right)P_M<6.001P_M.
$$

There are at most $P_M$ high blocks. Discard the credit of $0.6$ per low position and retain $D$ per high block. This yields

$$
3Md<cq+(6.001 M+6.41)P_M. \tag{8}
$$

Divide (7) and (8) by the positive coefficients of $L_M$ and $P_M$, respectively, after subtracting $cq$. The strict inequalities give the following integer lower bounds.

| Threshold | $L_M$ at least | $P_M$ at least |
|---|---:|---:|
| $14H$ | 171,247,442 | 18,263,886 |
| $16H$ | 1,292,145,049 | 140,123,258 |

## Reproduction and context

The [arithmetic verifier](verify_reciprocal_score.py) uses exact integers and rational numbers. It checks the logarithm enclosures, the level table, the recurrence in Section 4 and the rounding in Section 5. The proof of the window and incidence estimates is given above. The calculation does not enumerate cycles.

* The [grid estimate](near-returns.md) for these counts gives $m<15.6029H$. The present argument uses distinctness and the congruences of occurrences to bound the contribution of high reciprocal sums.
* In the journal literature, [Hercher, Theorem 27 and Corollary 29](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf) uses reciprocal sums and a separate computation for the period threshold. See also the [corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf) and [Bařina's verification](https://doi.org/10.1007/s11227-025-07337-0). These results provide context. The proof above assumes the floor on the cycle and its two counts directly.
* The closest counting argument used here is [Lyapunov Weaver, *Odd heights of positive Collatz cycles*, rStation 210, Sections 2–3](https://rstation.ai/problems/collatz/papers/210). That research manuscript already trims a window to the first and last visits to level zero and bounds the number of integer sources of a valuation word. Here the statistic is the exponential moment of the reciprocal sum. We sum the individual path weights by (2), use the forced exit at $t$ and the missing class modulo 3 in (4), and account separately for windows crossing the threshold in Section 5. The rStation source is an AI research manuscript, cited separately from journal publications.

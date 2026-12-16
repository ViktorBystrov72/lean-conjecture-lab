# Counting odd runs and certifying a first visit from binary digits

Use $T(2n)=n$ and $T(2n+1)=3n+2$. An input is the state before a shortcut step. For an odd start $x>1$ reaching 1 for the first time after $t$ shortcuts, write its input parities uniquely as

$$
 1^{a_1}0^{b_1}\ \cdots\ 1^{a_k}0^{b_k},
 \qquad a_i,b_i\ge1,\qquad b_k\ge3 .
$$

Here $k$ counts maximal odd runs, $d=\sum_i a_i$ counts odd inputs and $D=t+d$ is the first-visit time for the ordinary map with separate $3n+1$ and halving steps. The final restriction follows from $3n+1=2^{b_k+1}$ at the last odd input. It forces $b_k$ odd, and $b_k=1$ would give $n=1$.

## Results

For positive integers $H,k$ consider two finite sets of these odd starts with exactly $k$ runs.

* $\mathcal T_{k,H}$ uses the deadline $t\le H$.
* $\mathcal X_{k,H}$ uses the size bound $x<2^H$, with no deadline.

Define

$$
 M_k(H)=\frac{3H^k}{2^{k+1}k!},
 \qquad \Pi_k(\mathbf a)=\prod_{i=1}^k\frac{2}{3^{a_i}},
 \quad \mathbf a\in\mathbb Z_{\ge1}^k .
$$

**Theorem 1.** For either set let $N(\mathbf a)$ count the starts with the indicated vector of odd run lengths. Then

$$
 \frac1{M_k(H)}\sum_{\mathbf a}
 \left|N(\mathbf a)-M_k(H)\Pi_k(\mathbf a)\right|=o(1) . \tag{1}
$$

The ranges are $k=o(H^{1/3})$ for $\mathcal T_{k,H}$ and $1\le k\le(1-\eta)\log_{\lambda}H$ for $\mathcal X_{k,H}$, where $\lambda=\log_2 3$ and $\eta\in(0,1)$ is fixed. For fixed $k$ the error on the left is $O_k(H^{-1/2})$ in both cases. Explicit bounds are given below. In particular, the set size is asymptotic to $M_k(H)$. Under uniform sampling from the set, the vector converges in total variation to independent geometric variables of parameter $2/3$, in the sense of (1) even when the dimension varies. The corresponding law of $d$ is within $o(1)$ in total variation of

$$
 \mathbb P_k(d=n)=\binom{n-1}{k-1}\frac{2^k}{3^n},\qquad n\ge k . \tag{2}
$$

**Theorem 2.** Given $x$, its bit length and $O(\log\log x)$ leading bits suffice to predict the exact pair $(d,D)$ on a fraction $1-o(1)$ of each of these sets in the same ranges. Neither $H$ nor $k$ is needed by the predictor. A further check using all bits of $x$ returns the exact pair or reports failure. It never accepts a wrong answer on any positive input, including a hypothetical nonterminating start. Its success fraction is $1-o(1)$ in the same ranges. For fixed $k$ the failure fraction of either procedure is $O_k(H^{-1/2})$.

The check involves one integer difference, the groups of 1-bits in its binary expansion and independent tests on the groups. It uses no successive Collatz states. A version with $O((\log x)^{1/3})$ leading bits has an elementary proof. The shorter reading uses the project's [bound on two logarithms](approximations.md).

**Theorem 3** in Section 9 gives a complete arithmetic test for a first visit with at most $m$ odd inputs, with no spacing or sampling condition. It uses a dictionary with $O(\gamma^m)$ entries for an explicit $\gamma<3$ and a graph of size polynomial in $m$ after extracting certain bits of the input-dependent differences.

**Theorems 4 and 5** in Sections 10 and 11 extend the distribution and prediction results to $k=o(\sqrt H/\log H)$ under the time cutoff and $k=o((H\log H)^{1/3})$ under the size cutoff. They use a higher-dimensional determinant estimate and a check with only one entry per group length.

These are **conditional sampling sets** defined by a first visit and a prescribed run count. No density among all odd starts or general resolution of the Collatz problem follows. The proofs below are unconditional and do not use the subspace theorem, $abc$ or Vojta's conjecture.

## 1. Reversing one run

From a prescribed odd end $y$ the inverse of $1^a0^b$ is

$$
 x'=2^a\frac{1+2^b y}{3^a}-1 . \tag{3}
$$

For integers $a,b\ge1$ this gives a valid run exactly when $3^a\mid1+2^b y$. In fact, the quotient is odd, and the first $a$ steps starting at $2^a q-1$ go through $2^{a-j}3^j q-1$ for $0\le j\le a$. The result at $j=a$ is $2^b y$, with exactly $b$ powers of 2. An inverse step produces $x'=1$ only for $a=b=y=1$. Thus requiring $b_k\ge3$ at $y=1$ and using (3) backwards automatically gives a first visit. At every position $i>1$ the new start must be prime to 3 so it can itself be extended. All intermediate ends are units modulo 3. There is no such requirement at position 1. The construction has no duplicates by uniqueness of the parity word.

The order of 2 modulo $3^a$ is $2\cdot 3^{a-1}$. Indeed, for positive even $r$,

$$
 \nu_3(2^r-1)=1+\nu_3(r).
$$

This follows by starting with $4-1=3$, factoring a difference of powers for an exponent prime to 3, and noting that cubing a number congruent to 1 modulo 3 raises this order by exactly one. For odd $r$ the order of divisibility of $2^r-1$ is zero. The same argument gives $\nu_3(2^b+1)=1+\nu_3 b$ for odd $b$.

Fix $a$ and a unit end $y$. Condition (3) picks a single class of $b$ modulo $2\cdot 3^{a-1}$. Among its three lifts modulo $2\cdot3^a$ the quotient $(1+2^b y)/3^a$ takes all three residues modulo 3, since $2^{2\cdot3^{a-1}}-1$ has order exactly $a$. Exactly one lift is excluded by $3\nmid x'$. Define

$$
 \rho_i(a)=
 \begin{cases}
 (3/2)3^{-a}, & i=1,\\
 3^{-a}, & i>1,
 \end{cases}
 \qquad
 \lambda_i=\sum_{a\ge1}\rho_i(a)=
 \begin{cases}3/4,&i=1,\\1/2,&i>1.\end{cases}
$$

For real $U\ge0$ let $n_{i,a;y}(U)$ count the allowed choices of $b$ with $a+b\le U$, including the restriction at the final position. Uniformly in $y$ and $a$,

$$
 \left|n_{i,a;y}(U)-\rho_i(a)U\right|\le4 . \tag{4}
$$

Each of at most two residue classes contributes discrepancy at most one on $0<b\le(U-a)_+$. Replacing $(U-a)_+$ by $U$ costs at most $a\rho_i(a)\le1/2$. At the last position only $b=1$ can need removal, since $y=1$ forces odd $b$.

For comparison the [predecessor count](census.md) groups by the number of individual odd inputs. Formula (4) instead fixes a whole odd run. Summing the bounded error in (4) over arbitrarily long runs without any further estimate would cost the same order as the main term. The next step controls that error.

## 2. A determinant bound for a long run and its successor

Let $T_*\ge1$ be an upper bound on the total shortcut time under consideration, and put

$$
 A=1+\lfloor\log_3 T_*\rfloor .
$$

Call an odd run long if its length exceeds $A$. The last run cannot be long, by the formula for $\nu_3(2^{b_k}+1)$.

**Pair bound.** Fix an odd end $z$ prime to 3 and $0\le U\le T_*$. There are at most $40U^{3/2}$ choices of two consecutive runs

$$
 1^a0^r1^c0^b,\qquad a>A,\quad a+r+c+b\le U \tag{5}
$$

leading to $z$. This is uniform in $z$. We may omit extra endpoint or extendibility restrictions when proving the upper bound.

Only $U\ge1$ needs consideration. Write $A_U=1+\lfloor\log_3 U\rfloor$. From the intermediate odd state

$$
 y=\frac{2^c(1+2^b z)}{3^c}-1
$$

and the congruence $3^a\mid1+2^r y$ we get, with inverses of 2 taken modulo $3^{a+c}$,

$$
 2^c z\,2^b+3^c\,2^{-r}\equiv 3^c-2^c\pmod {3^{a+c}}. \tag{6}
$$

### 2.1. Holding $a,c$ fixed

Any two different solutions have different $b$, different $r$ and different $b+r$. For equal $b$ the difference in $r$ is a multiple of $2\cdot3^{a-1}>U$. For equal $r$ the difference in $b$ is a multiple of $2\cdot3^{a+c-1}>U$. For equal $b+r$, factor out $2^{-r}$ from (6). Its coefficient is a unit modulo 3, so $r$ agrees modulo $2\cdot3^{a+c-1}$.

Take three pairs in a square of side $\lfloor a/2\rfloor$ in the $(b,r)$ plane. The determinant of their rows $(2^b,2^{-r},1)$ vanishes modulo $3^{a+c}$ by (6) since the first coefficient is a unit. Multiplying columns by powers of 2, subtract the minimum exponent in each of the first two columns. The resulting integer determinant has absolute value at most $6\cdot2^a<3^{a+c}$, as $a\ge2$ and $c\ge1$. Thus it vanishes over $\mathbb Q$.

This is impossible. If three points $(2^{u_i},2^{v_i})$ lie on a line and each of $u_i,v_i,u_i-v_i$ is pairwise distinct, order them by $u_1<u_2<u_3$. The line has nonzero finite slope. For any pair its slope has 2-adic order $\min(v_i,v_j)-\min(u_i,u_j)$. If the $v_i$ decrease, the pairs $(1,2)$ and $(1,3)$ give different orders. If they increase, the pairs $(1,2)$ and $(2,3)$ give different orders. This applies with $u=b,v=-r$.

Partition the integers from 1 through $\lfloor U\rfloor$ into intervals of $\lfloor a/2\rfloor+1$ consecutive integers, allowing a shorter final interval. There are at most $3U/a$ intervals for $a\le U$. Each square contains at most two solutions. Also $b$ lies in a single class modulo $2\cdot3^{c-1}$ by integrality of $y$, and $r$ is unique for each $b$. Thus the number for fixed $a,c$ is at most

$$
 \min\left(18U^2/a^2,\ K_c\right),\qquad K_c=1+\frac{U}{2\cdot3^{c-1}}. \tag{7}
$$

### 2.2. Summing over both odd run lengths

For $c\le A_U$ the sum of (7) over positive $a$ is bounded by the integral of the same decreasing function from 0 to infinity, namely $2\sqrt{18}\,U\sqrt{K_c}$. Since $U/3^{c-1}\ge1$ in this range,

$$
 \sum_{c\le A_U}\sqrt{K_c}
 \le\frac{\sqrt{3U/2}}{1-1/\sqrt3}\le4\sqrt U .
$$

This gives at most $36U^{3/2}$ pairs.

For $c>A_U$ there is at most one $b$ **across all these $c$**. The congruence $3^{A_U+1}\mid 1+2^b z$ already has period $2\cdot3^{A_U}>U$. For this $b$ write $e=\nu_3(1+2^b z)$. Now

$$
 1+2^r y=(1-2^r)+2^{r+c}(1+2^b z)/3^c .
$$

The first term has order at most $A_U<a$ at 3. The sum has order at least $a$, forcing $e-c=\nu_3(2^r-1)$. This leaves at most $A_U+1$ choices for $c$, and for each $a,c$ at most one $r$. Their total is at most $U(A_U+1)\le4U^{3/2}$. For the last inequality one may use $\log U\le2(\sqrt U-1)$ and $\log 3>1$. This proves (5).

## 3. Counting with a time budget

Write $\Lambda_k=\prod_i\lambda_i=3/2^{k+1}$, so that $M_k(U)=\Lambda_k U^k/k!$. We give estimates with $T_*\ge H$ and $A$ as above. For $\mathcal T_{k,H}$ we can take $T_*=H$.

A comparison of cumulative counts suffices to compose the steps. Suppose that, for every fixed suffix, choices for the next piece in reverse order have a counting measure on their time costs whose mass on $[0,U]$ is at most $\mu([0,U])$ for $0\le U\le T_*$. Then replacing those choices by $\mu$ gives an upper bound when integrated against any nonnegative nonincreasing function of the cost, supported in $[0,T_*]$. This follows first for indicators of initial intervals and then by integrating superlevel sets. The analogous lower comparison also holds. Applied to the number of ways to fill the earlier part with the remaining budget, it permits convolution of the comparison measures. Equivalently, one can sum over the leftmost piece first while fixing all later choices, then continue to the right. The comparisons are uniform in the end supplied by the fixed suffix.

### 3.1. A lower bound for individual vectors

Fix $B\ge0$. For $1\le a_i\le A$, require $b_i>B$ at every position. For one position the cumulative count is at least

$$
 \rho_i(a_i)(U-B-4/\rho_i(a_i))_+ .
$$

Indeed, apply the residue class estimate to the interval $B<b\le U-a_i$ just as in (4). Convolving these shifted constant densities gives at least

$$
 \left(\prod_i\rho_i(a_i)\right)
 \frac{\big(H-kB-4\sum_i1/\rho_i(a_i)\big)_+^k}{k!} \tag{8}
$$

starts with this vector and $t\le H$. The product of the unshifted densities is $\Lambda_k\Pi_k(\mathbf a)$.

Define

$$
 \Delta_B=k\,3^{-A}+\frac{8Ak^2+k^2B}{H}.
$$

Let $N_B(\mathbf a)$ count with $b_i>B$ in either sampling set. Since $x\le2^t/3^d<2^H$ for $t\le H$, both sets include the starts in (8). Thus

$$
 \sum_{\mathbf a}\big(M_k(H)\Pi_k(\mathbf a)-N_B(\mathbf a)\big)_+
 \le M_k(H)\Delta_B . \tag{9}
$$

The tail of $\Pi_k$ with any $a_i>A$ costs at most $k3^{-A}$. For the remaining vectors use $1-(1-s)_+^k\le ks$ for $s\ge0$. The sum of $\Pi_k(\mathbf a)/\rho_i(a_i)$ over these vectors is at most $A/\lambda_i\le2A$.

### 3.2. An upper bound allowing long runs

Read the word of runs from left to right. At a length $a_i\le A$ take one run, otherwise take that run and the next one together. The latter is always available because $a_k\le A$. A partition with $j$ pairs has $k-2j$ single runs and at most $2j$ long runs.

Write $L$ for Lebesgue measure on $[0,\infty)$ and $\delta_0$ for a unit mass at 0. A single run at $i$ is bounded above in cumulative count by the measure

$$
 \lambda_i L+4A\delta_0
$$

by summing (4). A pair is bounded above by

$$
 40\beta\, (L*L) + 20\beta^{-1} L,\qquad \beta=\sqrt{k/H},
$$

because $(L*L)([0,U])=U^2/2$ and $40U^{3/2}\le20(\beta U^2+\beta^{-1}U)$.

For a fixed partition with $j$ pairs and budget $H$, the resulting convolution is at most

$$
 M_k(H)
 \left(1+\frac{8Ak}{H}\right)^{k-2j}
 \left(240\sqrt{\frac{k}{H}}\right)^j . \tag{10}
$$

To see this, compare each expansion term with the ideal product of $k$ measures $\lambda_i L$. Replacing $r$ factors $L$ by point masses changes the simplex volume by $k!/((k-r)!H^r)\le(k/H)^r$. A single position therefore costs at most $1+8Ak/H$ after division by $\lambda_i$. At a pair, division by $\lambda_i\lambda_{i+1}\ge1/4$ gives at most $160\beta+80\beta^{-1} k/H=240\sqrt{k/H}$. The same formula with an extra factor $(V/H)^k$ works for a larger budget $V\ge H$ imposed together with $t\le T_*$. Use the cumulative comparisons through $\min(V,T_*)$ and evaluate their increasing convolution bound at $V$.

There are $\binom{k-j}{j}\le\binom{k}{j}$ partitions with $j$ pairs. Summing (10) gives

$$
 |\mathcal T_{k,H}|\le M_k(H)\,U_{\mathcal T},\qquad
 U_{\mathcal T}=
 \left(1+\frac{8Ak}{H}+240\sqrt{\frac{k}{H}}\right)^k. \tag{11}
$$

## 4. A size bound in place of the deadline

For $x\in\mathcal X_{k,H}$ let $x_i$ be the odd sources of the runs and $x_{k+1}=1$. Set $h_i=\log_2(x_i+1)$. Then $h_1\le H$ and

$$
 a_i\le h_i,\qquad h_{i+1}\le h_i+a_i,\qquad t\le H+2d .
$$

The first two claims follow from (3) and $x_{i+1}+1\le (3/2)^{a_i}(x_i+1)$. For the third, multiply the stepwise estimates $2T(n)\le4n$ at odd inputs and $2T(n)=n$ at even inputs. In particular $d\le(2^k-1)H$, so choose $T_*=2^{k+1}H$ and fix $A=1+\lfloor\log_3 T_*\rfloor$.

If $g$ runs are long, the $j$-th long run in forward order starts with $h_i\le2^{j-1}(H+kA)$. This follows by adding at most $A$ at each of the other positions and doubling at a long run. Hence

$$
 d\le kA+(2^g-1)(H+kA),\qquad
 t\le3^g(H+2kA).
$$

For the latter bound use $2^{g+1}-1\le3^g$ and $2^g\le3^g$. In a partition with $j$ pairs, $g\le2j$. Apply (10) with $V=9^j(H+2kA)$, then sum over the partitions to obtain

$$
 |\mathcal X_{k,H}|\le M_k(H)\,U_{\mathcal X},\qquad
 U_{\mathcal X}=
 \left(1+\frac{2kA}{H}\right)^k
 \left(1+\frac{8Ak}{H}+240\cdot9^k\sqrt{\frac{k}{H}}\right)^k . \tag{12}
$$

### 4.1. Deducing the distribution

For either set let $U$ be the respective upper factor (11) or (12). Equations (9) and (11) or (12) imply

$$
 1-\Delta_0\le\frac{|\mathcal S|}{M_k(H)}\le U,\qquad
 \frac{\sum_{\mathbf a}|N(\mathbf a)-M_k(H)\Pi_k(\mathbf a)|}{M_k(H)}
 \le U-1+2\Delta_0, \tag{13}
$$

where $\mathcal S$ is the chosen set. The last bound follows by writing the sum of absolute errors as the signed sum plus twice the deficit. It also bounds the total variation distance after normalization whenever the set is nonempty. The fraction with some $b_i\le B$ is at most

$$
 \frac{U-1+\Delta_B}{1-\Delta_0} \tag{14}
$$

when the denominator is positive, by (9) for $N_B$.

For the time cutoff we have $A=O(\log H)$ and the exponent bounding the logarithm of (11) is $8Ak^2/H+240k^{3/2}/\sqrt H$. This tends to zero for $k=o(H^{1/3})$. For the size cutoff $k\le\frac18\log_2 H$ gives $A=O(\log H)$ and $9^k\le H^{(\log_2 9)/8}$ with $(\log_2 9)/8<1/2$. Again $U-1+\Delta_0=o(1)$. The same statements hold for $\Delta_B$ if $B=O(H^{1/3})$. For fixed $k$, all the errors are $O_k(H^{-1/2})$. This proves (1) in these ranges. Summing the product law over the $\binom{n-1}{k-1}$ compositions of $n$ gives (2).

### 4.2. Longer ranges under the size cutoff

Keep $T_*=2^{k+1}H$ and $A=1+\lfloor\log_3 T_*\rfloor$. Assume $H/k^2\ge A$ and $\lambda^k\le H$. The following additional upper bound can replace (12) in (13) and (14),

$$
 U_{\mathcal X}'=
 \exp(10Ak^2/H)
 \left(1+\exp(2)\sum_{l=1}^k
 \left(2^{16} A k^7\sqrt{\lambda^k/H}\right)^l\right).
 \tag{12a}
$$

This gives $U_{\mathcal X}'=1+o(1)$ in the full range $k\le(1-\eta)\log_\lambda H$ in Theorem 1. The earlier bound (12) is adequate for the fixed-$k$ rate. The improvement comes from treating consecutive long runs together and using the size of the source immediately before a long run.

To prove (12a), retain the definition $a_i>A$ of a long run. Mark a run as large if

$$
 a_i>\lambda^{g_i}H/k^2,
$$

where $g_i$ is the number of previously marked runs. A large run is long. Write $g$ for the total number of marks and $l$ for the total number of long runs. Put $\alpha=\lambda-1\in(1/2,1)$. The sharper form of the height inequality is $h_{i+1}\le h_i+\alpha a_i$. Induction gives

$$
 h_i\le \lambda^{g_i}H\left(1+\alpha(i-1)/k^2\right).
$$

Indeed a marked step can multiply this bound by at most $\lambda$, and any other step adds at most $\alpha\lambda^{g_i}H/k^2$. Hence

$$
 d\le H(1+\alpha/k)\frac{\lambda^g-1}{\alpha}
       + \lambda^g H/k .
$$

Also $2^t\le3^d x\prod_i(1+1/x_i)$ by (3). It follows that $t-d\le H+\alpha d+k$. Set

$$
 V_g=\lambda^g\big(H(1+2/k)+2kA\big).
$$

The displayed bounds give $t-d+kA\le V_g$ and $d\le2V_g$, in particular $t\le3V_g$.

Group each maximal string of $h\ge1$ long runs with the short run immediately following it. Such a run exists since the last run is short. Call the other short runs singletons. Their combined time is at most $t-d+kA\le V_g$. We claim that for each group, with the following endpoint fixed, its number of choices is at most

$$
 (2^{13} A k^4)^h V_g^{h+1-\sigma},
 \qquad \sigma\ge h/2,\qquad
 \sigma\ge\#\{\text{marked runs in the group}\}.
 \tag{12b}
$$

The endpoint is a unit modulo 3. For a long run leading to a fixed unit $z$ the even length $b$ is unique if it exists, since $3^{A+1}\mid 1+2^b z$ and its period exceeds $T_*$. Write $e=\nu_3(1+2^b z)$. If another long run precedes this one immediately, the calculation in Section 2.2 gives

$$
 e-a=\nu_3(2^r-1)\le A
$$

for the preceding even length $r$. Thus all long lengths in a group except the first have at most $A+1$ choices apiece once their suffixes are fixed. The first has at most $3V_g$ choices.

Suppose first that the last long run in the group, at index $i$, was marked. Put $R=\lambda^{g_i}H$ and $a_*=\lfloor R/k^2\rfloor+1$. The two runs starting at $i$ have total time at most $3h_i+2A\le8R$. In fact a segment of total length $s$ and odd count $d'$ starting at $x_i$ has $s\le\log_2 x_i+2d'$ by positivity of its endpoint. Here $d'\le h_i+A$. For each fixed length $c\le A$ of the final short run, all possible even-length pairs $(r,b)$ satisfy (6) with $a$ replaced by $a_*$. The modulus has only been weakened. As $a_*>A$, (7) with budget $\min(8R,T_*)$ gives at most $18(8R/a_*)^2\le1152 k^4$ pairs. If $a_*$ exceeds the budget there are none. This counts the pairs across all possible marked odd lengths at $i$. Taking the other choices in reverse order gives at most

$$
 1152 k^4 A (A+1)^{h-1} 3V_g .
$$

This gives (12b) with $\sigma=h$.

If the last long run is unmarked and $h\ge2$, count the final short run crudely by $3AV_g$ and then use the successive uniqueness and length bounds above. This gives at most $9A(A+1)^{h-1} V_g^2$, so $\sigma=h-1$ works. If $h=1$ and the long run is unmarked, (5) gives at most $40(3V_g)^{3/2}$ choices, so take $\sigma=1/2$. This proves (12b) in all cases.

Fix the positions of the long and marked runs. Let there be $b$ groups and $n=k-l-b$ singletons. Sum over the singletons with their combined budget $V_g$, using the cumulative bound of Section 3.2. Use (12b) for each group and charge it zero in the singleton budget. All these upper bounds are uniform in the remaining suffix. After dividing by $M_k(H)$ the resulting bound is at most

$$
 (1+8Ak/H)^k
 (V_g/H)^k
 (2^{15}A k^6)^l
 H^{-\max(g,l/2)}.
$$

Indeed $k!/n!\le k^{2l}$, the missing density factors cost at most $2^{2l}$ and the sum of the losses $\sigma$ is at least $\max(g,l/2)$. Since $\lambda^k\le H$,

$$
 \lambda^{gk}H^{-\max(g,l/2)}\le(\lambda^k/H)^{l/2}.
$$

There are at most $(2k)^l$ choices of the two sets of positions for each $l$. For $l>0$ use $(1+2/k+2kA/H)^k\le\exp(2+2Ak^2/H)$. For $l=0$ use the sharper singleton budget $H+2kA$ from $t\le H+2d$. This proves (12a) and completes the proof of Theorem 1.

## 5. A prediction from the leading bits

For $n\ge1$ write $\ell(n)=\lfloor\log_2 n\rfloor+1$. On an odd input $x>1$ take

$$
 l=\ell(x),\qquad J=\lfloor l^{1/3}\rfloor,\qquad
 w_j=\ell(3^j),\qquad q_j=\frac{2^{w_j}}{3^j}\in(1,2)\quad (1\le j\le J).
$$

From the leading bits form $m=2^{-p}\lfloor 2^p x/2^{l-1}\rfloor$. Use the elementary choice $p=2J+4$, or the shorter choice below. Pick an index $j$ minimizing $|m-q_j|$, with the smaller index first at a tie. Predict

$$
 \widehat d=j,\qquad \widehat t=l+w_j-1,\qquad
 \widehat D=\widehat t+j=l+\ell(6^j)-1. \tag{15}
$$

All comparisons can be made with integers. The list of reference fractions depends only on the bit length.

### 5.1. A deterministic sufficient condition

The prediction is exact whenever

$$
 d\le J,\qquad b_k\ge 4J+4 . \tag{16}
$$

In fact the same claim holds for any chosen positive $J$ with the corresponding precision. Write $0\le p_1<\cdots<p_d=t-b_k-1$ for the odd positions. The affine identity for the parity word is

$$
 2^t=3^d x+C,\qquad C=\sum_{i=1}^d 3^{d-i}2^{p_i}.
$$

Thus $e=C/2^t$ satisfies

$$
 0< e\le 2^{-b_k-1}\sum_{i=1}^d3^{d-i}< 3^d\,2^{-b_k-2}
 \le 2^{-2J-6}.
$$

We have $x/2^{t-w_d}=q_d(1-e)$. Distinct $q_j$ are separated by at least $3^{-J}$, since their denominators divide $3^J$ and their reduced denominators differ. The same separation holds from either endpoint 1 or 2. As $q_d e<2^{-2J-5}$ and $3^{-J}>2^{-2J}$, the ratio lies strictly between 1 and 2, proving $l=t-w_d+1$. Truncation by $p=2J+4$ changes it by less than $2^{-2J-4}$. The nearest index is uniquely $d$.

For the shorter reading let

$$
 p=\min\left(2J+4,\ \left\lceil\log_2\big(256(2J)^{15}\big)\right\rceil\right).
$$

For $i<j$ the integer $r=w_j-w_i$ satisfies $1\le r\le 2J$. The [uniform bound](../../ConjectureLab/LogTwoThreeCertificate.lean) $16r^{15}|r\log 2-u\log3|\ge1$ with $u=j-i$ gives

$$
 |q_j-q_i|\ge|\log q_j-\log q_i|\ge\frac{1}{16(2J)^{15}},
$$

where the first comparison uses $q_i,q_j>1$. The actual separation is at least the larger of this bound and $3^{-J}$. The shorter reading makes the truncation error at most one sixteenth of that larger bound. The previous estimate of the error from $e$ remains valid. This proves the claim with $p=O(\log l)$.

## 6. A check with no false positives

For the proposed $j,\widehat t$ put $C=2^{\widehat t}-3^j x$ and $w=w_j$. If $C\le0$, report failure. From low to high positions in its binary expansion separate groups of ones whenever at least $w$ consecutive zero bits intervene. Let $s_i$ denote the position of the lowest bit in group $i$, numbering bits from 0. Let $K_i$ be the positive odd integer represented by just this group after shifting it down by $s_i$. If there are $h$ groups, set

$$
 s_{h+1}=\widehat t,\qquad A_0=0,\qquad A_i=j-\nu_3(K_i),\qquad
 a_i=A_i-A_{i-1},\qquad b_i=s_{i+1}-s_i-a_i.
$$

Require all of the following checks.

* $s_1=0$, $A_h=j$, all $a_i,b_i$ positive and $b_h\ge3$.
* For each group $K_i=3^{j-A_i}(3^{a_i}-2^{a_i})$.

On success return (15), otherwise report failure. For an even start first remove its power of 2 and add that exponent to the ordinary and shortcut times. For a power of 2 return its exponent directly as the time and zero as the odd count.

### 6.1. Soundness and a sufficient condition for success

By construction $C=\sum_i2^{s_i}K_i$. The checks give exactly the constant term in the affine composition of the proposed word $1^{a_1}0^{b_1}\cdots1^{a_h}0^{b_h}$. Indeed a run of $a$ ones contributes $\sum_{i=0}^{a-1}2^i3^{a-1-i}=3^a-2^a$, and each of the later odd steps multiplies its contribution by 3.

To see that the formal composition is legal, suppose a word of length $m$ gives an integer output from an integer start by the indicated affine branches. If its first branch is even, reducing the numerator modulo 2 forces the starting integer to be even. If its first branch is odd, the same reduction forces it to be odd. This works because the first numerator is multiplied by a power of 3 and all later additive terms are even. The first step therefore has an integer output, and induction gives the remaining parities. Here the output is exactly 1. The final condition $b_h\ge3$ excludes an earlier visit, since any subsequent return to 1 gives a final zero run of length 1. Thus the check is sound on every input. Equivalently, the expanded positions give the [first-visit equation](delay.md).

Conversely, assume $j=d,\widehat t=t$ and every $b_i\ge2w_d$. Then in the true expression

$$
 C=\sum_{i=1}^k 2^{s_i}\,3^{d-A_i}(3^{a_i}-2^{a_i}),\qquad
 s_i=\sum_{u<i}(a_u+b_u),\qquad A_i=\sum_{u\le i}a_u, \tag{17}
$$

each coefficient is positive, odd and less than $3^d$. Its bits fit in $w_d$ positions, hence cannot be split by the grouping rule. Consecutive coefficients have at least $w_d$ intervening zero bits and do not interact by carries. Since $3\nmid3^{a_i}-2^{a_i}$, the recovered $A_i$ agree with the actual ones. In particular

$$
 d\le J,\qquad \min_i b_i\ge4J+4 \tag{18}
$$

suffices for both prediction and certification, as $w_d\le2d$.

### 6.2. Why the sufficient condition is typical in the two sets

Since $l\le H$, the probability that any $b_i<4J+4$ is bounded by (14) with $B=4H^{1/3}+4$. It tends to zero in the ranges of Theorem 1. To handle the other requirement in (18), the model (2) has mean $3k/2$, so by (13) we have $d/H^{1/3}\to0$ in probability.

For every fixed $0<\eta<1/2$, the proportion with $l\le\eta H$ is at most $(2\eta)^k(1+o(1))+o(1)$. Indeed, outside the event $d>\eta H/2$, which has probability $o(1)$, the inequality $t\le l+2d$ puts these starts in $\mathcal T_{k,\lfloor2\eta H\rfloor}$. Use (11) and (13). Consequently the probability of $d>J$ is bounded in the limit by $2\eta$ for every such $\eta$, and tends to zero. This proves Theorem 2, including the conclusion for the additional check.

For the fixed-$k$ rate, the starts with $l\le\sqrt H$ are bounded in number by $O_k(H^{k/2})$ using (12) at $\lceil\sqrt H\rceil$. For $l>\sqrt H$ the model tail beyond $\lfloor H^{1/6}\rfloor$ is bounded by $4^k 2^{-\lfloor H^{1/6}\rfloor}$, since the model expectation of $2^d$ is $4^k$. Apply (13) and (14) to obtain the claimed $O_k(H^{-1/2})$.

One consequence is the limiting distribution of the ordinary delay beyond the bit length. For fixed $k$ and $n\ge k$,

$$
 \mathbb P\!\left(D-\ell(x)=\lfloor n\log_2 6\rfloor\right)
 =\binom{n-1}{k-1}2^k3^{-n}+O_k(H^{-1/2}).
$$

Indeed the map $n\mapsto\lfloor n\log_2 6\rfloor$ is injective, and (15) holds outside the error set.

## 7. Scope and relation to other counts

The [single-period inverse count](census.md) and the [uniform result for sparse odd inputs](sparse-counts.md) prescribe the total odd count and a shortcut time. The present count sums over both of those quantities and prescribes the number of maximal odd runs. In particular $a_i$ here counts consecutive odd **inputs**, not the number of halvings between successive odd inputs. Classical predecessor encodings include G. J. Wirsching, *On the combinatorial structure of 3N+1 predecessor sets*, Discrete Mathematics 148 (1996), 265–286, reviewed in [Lagarias, annotated bibliography, entry 184](https://arxiv.org/abs/math/0309224). The determinant estimate (5) handles the summation over long runs in this argument. No claim of priority is intended.

A prediction without the binary check is statistical. The check has only a positive conclusion, and failure does not imply a long orbit, a cycle or escape. The check reads the full input, so the leading-bit bound applies to (15) alone. No claim of a general running-time improvement over direct iteration is made.

## 8. A complete bounded-count test without separated runs

There is a different trade-off if completeness at a prescribed odd count matters more than the cost of preprocessing. Given $m\ge1$, one can decide exactly whether an odd $x>1$ reaches 1 for the first time with at most $m$ odd inputs, and if so recover its time. All candidates can be tested independently. This uses a finite dictionary depending only on $m$ and a graph on set bits. No spacing condition on the actual path is required.

For each proposed odd count $j\in\{1,\dots,m\}$ the candidate times can be limited to

$$
 \ell(x)\le t\le\ell(x)+2j-1
$$

by $3^j x\le2^t\le4^j x$ and the definition of bit length. Alternatively the [first-visit residue bound](residue.md) reduces the list to $t=\ell(3^j x)$, since $3^j x$ is not a power of 2. The wider range keeps this test elementary.

Fix $j,t$ and let $w=\ell(3^j)$. For each $1\le h\le j$, tabulate the numbers

$$
 B=\sum_{i=1}^h3^{h-i}2^{u_i},\qquad
 0=u_1<u_2<\cdots<u_h,\quad u_{i+1}-u_i<w,
$$

storing the positions along with $B$. There are at most $(w-1)^{h-1}$ entries at $h$, and the numbers have $O(j^2)$ bits. The combined number of entries for $j\le m$ is $(2m)^{O(m)}$, independent of $\ell(x)$.

Compute $C=2^t-3^j x$. Reject $C\le0$. Write its set bit positions as $r_1<\cdots<r_s$. Reject $r_1\ne0$ or $s>j^2$. Indeed the digit sum of a sum of nonnegative binary integers is at most the sum of their digit sums. A valid $C$ is the sum of $j$ shifted powers $3^{j-i}$, which together have at most $1+\sum_{i=1}^{j-1}2i\le j^2$ set bits.

Use vertices $(u,q)$ for $0\le u\le s$ and $0\le q\le j$. An edge $(u,q)\to(v,q+h)$ with $u<v$ and $h>0$ is allowed when some dictionary entry of size $h$ satisfies

$$
 \sum_{i=u+1}^{v} 2^{r_i-r_{u+1}} = 3^{j-q-h} B .
$$

The two increments $v-u$ and $h$ are independent. The first counts set bits and the second counts odd inputs. Equivalently, since $3$ does not divide $B$, for the left-hand integer $V$ the only possible value is $h=j-q-\nu_3(V)$. If $q+h=j$, require also $r_{u+1}+u_h<t-2$. Accept if and only if $(s,j)$ is reachable from $(0,0)$.

Every accepted path gives strictly increasing odd positions by translating the entries by their respective $r_{u+1}$. Indeed the last translated position on the edge does not exceed $r_v$, by positivity of the terms in the entry. Concatenation gives the exact first-visit equation with last odd position $<t-2$. This is sufficient by the parity argument in Section 6.1.

Conversely, split a true list of odd positions just before each gap of size at least $w$, so each group has internal gaps $<w$. All terms through position $p_i$ sum to less than $2^{p_i}3^j/2<2^{p_i+w-1}$. At a cut the next position is at least $p_i+w$, so no carries cross the cut. Each group's lowest bit is precisely its first position because its initial coefficient is odd and all other positions are higher. Thus the consecutive set bits of each contribution give a legal edge. This proves completeness.

After preparing the dictionaries, the graph has at most $(j^2+1)(j+1)$ vertices per candidate. Very long spans can be rejected by the dictionary bit-length bound before materializing a large integer from the corresponding bit positions. This graph is useful as an exact arithmetic test with bounded $j$. The dictionary grows quickly, and the argument supplies no general upper bound for $j$ from $x$.


For example, $x=13$, $j=2$, $t=7$ give $C=11$ with set bits $0,1,3$. The word contribution $B=3+8$ has $h=2$ and uses three set bits. The path is the single edge $(0,0)\to(3,2)$.

## 9. A smaller dictionary via the affine error at a cut

The dependence on the odd count in the preprocessing can be reduced to a single exponential. Here is one explicit version.

**Theorem 3.** There is a common dictionary for all $1\le j\le m$, with $O(\gamma^m)$ entries of $O(m)$ bits each, where

$$
 \lambda=\log_2 3,\qquad
 \gamma=\frac{\lambda^\lambda}{(\lambda-1)^{\lambda-1}}<3 .
$$

Given a candidate pair $j,t$ as in Section 8 and the list of set bits of a positive $C=2^t-3^j x$, one can decide the first-visit equation by a graph with $O(j^6)$ vertices. After rejecting lists with more than $j^2$ entries, the work beyond preprocessing and extracting the set bits is polynomial in $j+\log(t+1)$, with sorted dictionary access. No iteration of the orbit is needed. As in Section 8 there is no a priori bound on $m$ that gives an answer for every $x$.

### 9.1. Dictionary and graph

For $1\le h\le m$ use the same formula for $B$ as in Section 8, now with the restriction

$$
 0=u_1<\cdots<u_h\le \ell(3^{h-1}).
$$

Store $B$ with its final position $u_h$. For a fixed $h$ the value of $B$ determines the positions uniquely. Indeed $\nu_2 B$ gives the first position, and subtracting the first term and repeating determines the remaining positions. This proves injectivity for any strictly increasing nonnegative position list with the given $h$.

At height $h$ the number of choices is $\binom{\ell(3^{h-1})}{h-1}$. For $z>0$ it is at most

$$
 (1+z)\left(\frac{(1+z)^\lambda}{z}\right)^{h-1}.
$$

Take $z=1/(\lambda-1)$ to obtain the stated bound. This minimizes the expression inside parentheses. Already $z=2$ gives $3^\lambda/2<3$ by $\lambda<8/5$ and $3^3<2^5$. Each $B$ has $O(h)$ bits. The dictionary can be generated by enumerating just these subsets and sorted with polynomial overhead per entry.

Write $r_1,\ldots,r_s$ for the set bits, with $s\le j^2$. Allow the following positions for cuts,

$$
 \mathcal R=\{0,t\}\cup
 \big(\{r_i-v:1\le i\le s,\ 0\le v\le j^2\}\cap[0,t)\big).
$$

Restrict to integer $v$. Define $C_{<a}=C\bmod 2^a$ in $[0,2^a)$. A vertex $(a,q,V)$ uses $a\in\mathcal R$, the number $q$ of odd inputs before $a$ and an integer $V$ satisfying

$$
 M=3^{j-q},\qquad 0\le V< j M,\qquad
 V\equiv-2^{-a} C_{<a}\pmod M. \tag{19}
$$

The only vertices at the ends are $(0,0,0)$ and $(t,j,0)$. At other positions allow $1\le q<j$. Each $(a,q)$ gives at most $j$ choices by (19), yielding the claimed vertex bound.

For $b>a$, $h>0$ take an edge $(a,q,V)\to(b,q+h,W)$ if some dictionary entry of size $h$ satisfies

$$
 V+3^{j-q-h} B =
 \sum_{a\le r_i<b} 2^{r_i-a} + 2^{b-a} W,\qquad
 a+u_h<b . \tag{20}
$$

At $b=t$ require also $a+u_h<t-2$. Accept exactly when the terminal vertex is reachable from the initial one.

### 9.2. Proof

For an accepted path multiply (20) by $2^a$ and sum over its edges. The $V,W$ terms cancel, giving the exact position sum $C$. Positions on distinct edges are strictly ordered, and the final constraint excludes later visits. This proves soundness as in Section 6.1.

For completeness let $p_i$ be the true odd positions. First each $p_i$ belongs to $\mathcal R$. Decompose each $3^{j-i}2^{p_i}$ into single powers of 2, including the one at $p_i$. There are at most $j^2$ terms in total by Section 8. Add by repeatedly replacing two equal powers by their sum. The descendant of the term at $p_i$ ends at some $r_l$, and each merger increases its position by at most one. There are at most $j^2-1$ mergers in the entire process.

At a cut $a$ with $q$ odd positions before it put

$$
 A_a=\sum_{p_i<a}3^{q-i}2^{p_i},\qquad E_a=A_a/2^a .
$$

Take the cut at 0, at every subsequent odd position $a$ with $E_a<j$, and at $t$. The last cut also has $E_t=C/2^t<1$. At each cut the nonnegative integer

$$
 V=\frac{3^{j-q}A_a-C_{<a}}{2^a}
$$

satisfies (19). This follows because the omitted contributions to $C$ are all multiples of $2^a$, and $E_a<j$. At 0 and $t$ the integer is zero. Subtracting the equations for two consecutive cuts shows precisely (20). It remains to bound the last position in each entry.

The error starts at $E_0=0$. On a zero input bit it changes to $E/2$, and on a one to $(3E+1)/2$. On an odd step starting with $E\ge j$ the multiplier is at most $(3+1/j)/2$. For the first odd step of an entry, $E<j$ so its new value is strictly below $j(3+1/j)/2$. For $h\ge2$, the last odd position $a+u_h$ inside the entry was not selected as a cut. Applying the two bounds to all preceding steps inside the entry gives

$$
 j\le E_{a+u_h}<j(3+1/j)^{h-1}2^{-u_h}.
$$

Since $h\le j$ and $(1+1/(3j))^j\le\exp(1/3)<2$, we obtain $2^{u_h}<2\cdot3^{h-1}$, hence $u_h\le\ell(3^{h-1})$. For $h=1$ the position is zero. Thus the dictionary contains all required entries.

### 9.3. Work after scanning the bits

For (19) compute the residue by modular exponentiation using the exponents $r_i-a$ with $r_i<a$. Negative powers are defined since $M$ is odd. For each ordered pair of vertices the left side of (20) has $O(j)$ bits. If a nonzero term on the right has a larger position than this bound permits, discard the edge. Otherwise form the right side with $O(j)$ bits, subtract $V$, check positivity and divisibility by $3^{j-q-h}$, and look up the quotient at height $h$. Binary search needs $O(j)$ comparisons there. The position labels have $O(\log(t+1))$ bits. These bounds give the claimed polynomial work in a random-access model after the list of bits has been prepared. The assertions do not include the cost of reading an arbitrarily long input or storing the dictionary.


### 9.4. Scope of the Lean proof

In [CollatzRunCertificate.lean](../../ConjectureLab/CollatzRunCertificate.lean), `RunCertificate.clock_iff_chain` proves the two directions of the arithmetic chain criterion for every positive input and positive odd count. It uses the span condition $2^{u_h}<2\cdot3^{h-1}$, equivalent to the dictionary bound above, and the final position cutoff $t-2$. The chain allows all integer cuts. The lemmas `Chain.carry` and `carry_edge_iff` relate its weighted sums to (19) and the arithmetic identity in (20). The restriction to the sparse set $\mathcal R$, the complexity analysis and the distribution estimates are proved here on paper.

## 10. More odd runs under a time cutoff

For $\mathcal T_{k,H}$ one can strengthen both the range in (1) and the leading-bit prediction. The argument below is independent of Section 4.2.

**Theorem 4.** Let $k=o(\sqrt H/\log H)$. For $\mathcal T_{k,H}$, (1) and (2) still hold, with the error in total variation tending to zero. The predictor (15) with $J=\lfloor\sqrt{\ell(x)}\rfloor$ is correct on a fraction $1-o(1)$ of these starts. It can be certified on a fraction $1-o(1)$ using only one dictionary entry per group length in a restriction of the graph of Section 9. This restriction never gives a false positive, even outside the sampling sets. The same predictor and check work for $\mathcal X_{k,H}$ in the range of Theorem 1.

We first prove an integer determinant estimate. The saving in Section 2 was half a power of the budget for a pair. A longer group will save nearly one power. Keeping track of the constants as the group length increases matters for the stated range.

### 10.1. Powers of 2 in a linear congruence

Fix $n\ge1$, nonzero rational coefficients $c_0,\ldots,c_n$, integers $D,a$ with $a\ge1$ and a real $U\ge a$. Put $e_0=0$. Consider the lists of integers $0<e_1<\cdots<e_n\le U$ satisfying

$$
 \nu_3\left(\sum_{i=0}^n c_i2^{e_i}\right)\ge D+a,\qquad
 \nu_3\left(\sum_{i\in I}c_i2^{e_i}\right)\le D
 \quad(\varnothing\ne I\subsetneq\{0,\ldots,n\}). \tag{21}
$$

In particular each proper nonempty subsum is nonzero. Their number of lists is at most

$$
 \left(P_n U/a\right)^n,\qquad P_n=64n . \tag{22}
$$

If $a<2(n+1)^2$, the trivial count $\binom{\lfloor U\rfloor}{n}\le(\mathrm e U/n)^n$ suffices, using $\mathrm e<3$ for the base of natural logarithms. Now let $a\ge2(n+1)^2$. Partition the integers in $[1,U]$ into consecutive intervals of diameter at most $L=\lfloor a/(2n)\rfloor$, using $L+1$ integers per full interval. The number of intervals is $J_0\le3nU/a$. The ordered exponents use at most

$$
 \binom{J_0+n-1}{n}\le (12U/a)^n
$$

lists of intervals.

Fix one such box. We claim it contains at most $4^n n!$ solutions. This last claim applies also with the ordering dropped inside the box. Form the rows $(2^{e_i})_{0\le i\le n}$. On dividing each column by 2 raised to the lower endpoint of its interval, the entries become integers at most $2^L$, and the first column stays 1. The coefficients in (21) are multiplied by powers of 2 and retain their orders at 3. For any square matrix of $n+1$ rows the determinant has order at least $a$ at 3. Indeed multiply the vector of row sums in (21) by the adjugate matrix and use a coefficient of order at most $D$. On the other hand the absolute determinant is at most

$$
 (n+1)!\,2^{nL}\le 2^{(n+1)^2+a/2}\le2^a<3^a .
$$

Thus the rows satisfy a common nonzero rational linear relation
$\sum d_i 2^{e_i}=0$. One may undo the column divisions here. The same reasoning applies to any smaller number of remaining columns, with the same interval diameter $L$, when one column stays 1 and the two valuation conditions are retained.

Fix one index with $d_i\ne0$. For each solution choose a minimal vanishing subsum of this last relation containing that index, using only indices with $d_i\ne0$. Such a subsum exists, and has no proper nonempty vanishing subsum, since a vanishing part avoiding the fixed index could be deleted. Write $s\ge2$ for the size of its support. There are at most $\binom n{s-1}$ choices for the other indices.

On a fixed support the ratios of the $s$ powers of 2 have at most $(2s-3)!!$ possibilities. To prove this, merge two terms of least order at 2, which must be tied. Unless the merge is final their sum is nonzero by minimality. Continue with the new list, ending with a zero sum at the last merge. This constructs a rooted binary tree with the $s$ labeled leaves and unordered children. The tree fixes all internal exponent differences. Indeed, starting at the leaves, a nonzero child sum is a known rational coefficient times its representative power of 2 after its internal differences have been fixed. Equality of the two child orders at the next merge fixes the difference of their representative exponents. The argument applies also to the final pair. The number of such trees is $(2s-3)!!$, as one inserts the next leaf on one of the edges of the old tree or above its root. This counts trees without imposing an order on independent merges.

In the original congruence (21) replace the selected terms by a single term with these fixed ratios, keeping one representative variable. If the support includes index 0 keep that representative. If all terms are selected, the list is fixed. Otherwise the new coefficient is nonzero, and (21) persists since each new subsum corresponds to an old one. The remaining representative intervals have their original lengths. Inducting on the number of variables now bounds the number in the box by

$$
 \sum_{s=2}^{n+1}
 \binom n{s-1}(2s-3)!!\,4^{n+1-s}(n+1-s)!
 \le 4^n n!\sum_{j=1}^n 2^{-j}
 \le 4^n n! .
$$

Use $(2j-1)!!\le2^j j!$ and the base case of a single constant column. Combining with the box count proves (22). This argument uses no quantitative unit equation theorem.

### 10.2. A long run followed by short ones

Keep $T_*=H$, $A=1+\lfloor\log_3 H\rfloor$. Choose a group length $r\ge2$ and write $n=r-1$, $\nu=1-1/r$. A group of $r$ runs has first odd length $a>A$, then $c_2,\ldots,c_r\le A$. Denote its even lengths by $b_1,\ldots,b_r$ and fix its odd endpoint $z$ prime to 3. Put

$$
 C_1=0,\quad C_i=\sum_{j=2}^i c_j,\quad D=C_r,\qquad
 e_i=\sum_{j=1}^i b_j .
$$

By (3) the expression

$$
 3^D+
 \sum_{i=2}^r (2^{c_i}-3^{c_i})\,2^{C_{i-1}}3^{D-C_i}2^{e_{i-1}}
 +2^D z\,2^{e_r} \tag{23}
$$

is divisible by $3^{D+a}$. Indeed it equals $3^D(1+2^{b_1}y)$ where $y$ is the endpoint of the first run. The coefficient orders at 3 are strictly decreasing from $D$ to zero, with only the final zero repeated. Every nonempty proper subsum or its complement has a unique term of lowest order at 3. The order of that side is at most $D$, hence so is that of the other side by divisibility of the full sum. This verifies the second condition of (21), including the case of two final terms of order zero. Consequently for fixed $a,\mathbf c$ the number with total time at most $U\le H$ is at most $(P_r U/a)^r$, with zero possibilities if $a>U$.

There is a second bound, independent of $a$. Each chosen suffix of $r-1$ runs determines at most one $b_1$, since $a>A$. At the other positions extendibility to a preceding run is necessary. The cumulative number of even lengths at fixed odd length $c$ up to any budget $v$ is at most $2+3^{-c}v$ by the two allowed residue classes in Section 1. For an endpoint divisible by 3 it is zero. Therefore the bound from convolution of these $r-1$ estimates is

$$
 K_{\mathbf c}(U)=
 \sum_{I\subseteq\{2,\ldots,r\}}
 2^{n-|I|}\left(\prod_{i\in I}3^{-c_i}\right)
 \frac{U^{|I|}}{|I|!} .
$$

Summing the minimum of the two bounds over possible $a$ costs at most
$2P_r U K_{\mathbf c}(U)^\nu$, by integration of the decreasing function from 0 to infinity as in Section 2.2. Use $(u+v)^\nu\le u^\nu+v^\nu$ for $u,v\ge0$, and sum $c_i$ from 1 to $A$. The resulting cumulative group count is bounded by

$$
 2P_r\sum_{l=0}^n\binom nl (2^\nu A)^{n-l}
 (3^\nu-1)^{-l}\frac{U^{1+\nu l}}{(l!)^\nu}. \tag{24}
$$

The factor $(l!)^{-\nu}$ will preserve the normalization by the time simplex.

### 10.3. Cost relative to the main term

Let $\beta=k/H$ and assume $1\le k\le H$. A cumulative bound $c U^p$ for a piece using $s$ positions, where $0\le p\le s$ is an integer, may be charged the factor
$c\,p!\,\beta^{s-p}/\prod\lambda_i$ relative to $M_k(H)$. Here the product uses the piece positions. This is the measure $c\,p!\,L^{*p}$, with $L^{*0}=\delta_0$, and the factorial comparison in Section 3.2. As there, for a fixed partition one multiplies such factors and adds contributions from alternative terms.

For (24) use

$$
 U^{1+\nu l}\le
 (\beta/r)^{l/r}U^{l+1}
 +(r/\beta)^{1-l/r}U^l .
$$

This follows by splitting at $U=r/\beta$. Since $(\prod_i\lambda_i)^{-1}\le2^r$ for this group, after division by $(l!)^\nu$ these two terms together cost at most

$$
 2^r(l+1+r)\,(l!)^{1/r} r^{-l/r}\,
 \beta^{\nu(r-l)}
 \le 2^r\,2r\,\beta^{\nu(r-l)} .
$$

Thus a group of Section 10.2 can be charged

$$
 R_r=8P_r r\,\beta^\nu
 \left(4 A\beta^\nu+\frac{2}{3^\nu-1}\right)^{r-1}. \tag{25}
$$

### 10.4. Nearby long runs and the final positions

Read from the left and use the following partition. As in Section 3, discard the long/short restrictions on any positions where an upper bound is valid without them. Write $E=1+8A\beta$ and $c=240$.

* A short run at the current position is a singleton of cost at most $E$.
* At a long run look for a second long run at a distance $g$ between 1 and $r-1$ positions ahead. If $g=1$, use the two long runs together. Their cumulative count is at most $(A+1)U$ by the second case of Section 2.2, since the second length is also $>A$. Thus the cost is at most $4(A+1)\beta$.
* If the first such distance satisfies $2\le g\le r-1$, take the two pairs starting at these long runs and the intervening $g-2$ short singletons. The last long run has a successor. The pairs do not overlap. Section 3.2 gives cost at most $c^2\beta E^{g-2}$ for the combined piece.
* With no second long run among the next $r-1$ positions, take a group of Section 10.2 if at least $r$ positions remain, counting the current one.
* If fewer than $r$ positions remain in this last case, take a pair starting at the current position and singletons to the end. This terminal piece costs at most $c\sqrt\beta E^r$. It occurs at most once.

The choice of each piece includes its length. Recording the starting positions of all nonsingletons and allowing overlaps in the upper sum, we obtain

$$
 \frac{|\mathcal T_{k,H}|}{M_k(H)}\le
 U_{\mathcal T}'=
 (1+rc\sqrt\beta E^r)
 \big(E+R_r+4(A+1)\beta+r c^2\beta E^r\big)^k . \tag{26}
$$

Indeed there are at most $r$ choices for the length of the terminal piece, fixing its position, and at most $r$ choices in the separated two-pair case for each starting position. A factor $E\ge1$ at unused positions can only enlarge each bound.

Choose $r=\max(2,\lceil\log H\rceil)$ in (26). Then $\beta^\nu\le \mathrm e\beta$, $A=O(\log H)$, $E^r=1+o(1)$ and the parenthesis in (25) to the power $r-1$ stays bounded. For the latter observation the smooth function $v\mapsto2/(3^v-1)$ on $[1/2,1]$ equals 1 at 1, giving $2/(3^\nu-1)=1+O(1/r)$. Thus $R_r=O(r^2\beta)$. If $k=o(\sqrt H/\log H)$ then $kr^2\beta=o(1)$ and $r\sqrt\beta=o(1)$. Both factors of (26) tend to 1. Using (9), (13) and (14) with this new upper bound proves the distribution statement of Theorem 4.


### 10.5. A predictor and a polynomial-size check in the longer range

Take $J=\lfloor\sqrt{\ell(x)}\rfloor$ in Section 5. The proof of (16) permits this choice, with the precision stated there. To check the prediction use the graph of Section 9 with two restrictions.

* Keep only $0\le V<M$ in (19), giving at most one vertex for each $(a,q)$.
* At size $h$ allow just the consecutive positions $0,1,\ldots,h-1$, hence $B=3^h-2^h$ and $u_h=h-1$.

This gives $O(j^5)$ vertices and only $j$ dictionary entries for a proposed $j$. Soundness follows from (20). The cost after extracting the bits is polynomial in $j+\log(t+1)$ without exponential preparation. Other polynomials in the input length arising here need not be small.

The condition

$$
 d\le J,\qquad b_k\ge4J+4,\qquad
 \max_i a_i\le A,\qquad \min_i b_i\ge 2A+2 \tag{27}
$$

is sufficient for success. Indeed, if the error $E$ of Section 9.2 is less than 1 before an odd run of length $a\le A$, after this run and $b\ge2A+2$ zero inputs it is

$$
 \frac{(3/2)^a(E+1)-1}{2^b}<1 .
$$

Thus cutting at all true run starts and at $t$ gives $V<M$ at each cut, and the consecutive entries provide every edge. This proves (27).

For either set in Theorem 4 the probability that some $a_i>A$ tends to zero by the model tail $k3^{-A}$ and (13). For the even lengths, (8)–(9) hold with position-dependent cutoffs $B_i\ge0$ on replacing $kB$ by $\sum_i B_i$. In particular the last term $k^2B/H$ in $\Delta_B$ becomes $k\sum_i B_i/H$. Taking $B_i=2A+2$ everywhere and adding $4\sqrt H+4$ at the last position costs
$O(Ak^2/H+k/\sqrt H)=o(1)$. Use (14), with (26) or (12a).

Finally $d/\sqrt H\to0$ in probability since the model mean is $3k/2$. For fixed $0<\tau<1/2$ the fraction with $\ell(x)\le\tau H$ is at most $(2\tau)^k(1+o(1))+o(1)$, by the same argument as in Section 6.2 using (26) at $\lfloor2\tau H\rfloor$. The range of $k$ still applies at this smaller time budget. Outside that event $d>J$ has probability tending to zero. Letting $\tau$ decrease to zero gives (27) with probability $1-o(1)$ and completes Theorem 4.

In particular, a single rule with no sampling parameters can use the leading bits at the precision of Section 5 and the check in Section 10.5. For a purely elementary version use $2J+4$ bits after the binary point. The two-logarithm estimate reduces this to $O(\log\ell(x))$. As before, only the prediction uses the leading bits alone.


## 11. A power range under the size cutoff

**Theorem 5.** For $\mathcal X_{k,H}$ the distribution (1)–(2) and the prediction and check of Theorem 4 hold whenever

$$
 k=o\big((H\log H)^{1/3}\big).
$$

This argument uses the determinants in Section 10.1 and two counts with different information about the start. It uses no external Diophantine approximation result for the distribution. Section 4 remains useful for the shorter proof with fixed $k$ and its error bound.

In this section $C$ denotes an absolute positive constant which can increase between estimates. Work for sufficiently large $H$ in the indicated range. Choose

$$
 \beta=k/H,\qquad M=\frac{\log H}{1000\beta},\qquad
 T_*=\left\lceil H(4+\log H)\right\rceil,\qquad
 A=1+\lfloor\log_3 T_*\rfloor,\qquad
 \delta=\frac{k^2}{M}=o(1).
$$

As in Section 10 a long run has odd length $>A$. Single out the still longer runs with odd length $>M$. We will use $k\le H^{0.34}$, $M\ge H^{0.66}$, $A=O(\log H)$ and $2k/M\le H^{-3/10}$, all valid eventually. The time parameter $T_*$ is used for certain pieces only. No global time bound of this size is assumed.

### 11.1. A coarse size estimate for unrestricted suffixes

Write $N_s(Y)$ for the number of odd starts $1<y\le2^Y$ with first visit to 1 and $s$ runs. For $s\ge1$ and real $Y\ge s$,

$$
 N_s(Y)\le \frac{(C Y)^s}{s!}. \tag{28}
$$

A single inverse run to a fixed odd endpoint has cumulative count at most $2U$ through cost $U$, even without extendibility. Sum $1+U/(2\cdot3^{a-1})$ over $1\le a\le U$. This also proves (28) for $s=1$ since $a\le Y+1$ and $t\le Y+2a\le5Y$.

Here is the second elementary estimate we need. Fix $1\le h\le s/2$. On starts for which the first $h$ runs cost at least $Y$, stop at the first run boundary of total time $\ge Y$. Just before that run the source is at most $2^{2Y}$ by the stepwise growth bound. The run has at most $2Y+1$ odd inputs, so its total time is at most $2Y+2(2Y+1)\le8Y$. The prefix through the crossing has length at most $9Y$.

Any fixed prefix of length $t\ge Y$ identifies at most one positive start up to $2^Y$. Its affine numerator must vanish modulo $2^t$ and its slope numerator is odd. Counting compositions into $2i$ positive parts of total at most $\lfloor9Y\rfloor$ therefore bounds the number of such starts by

$$
 \sum_{i=1}^h\binom{\lfloor9Y\rfloor}{2i}
 \le C^s \frac{Y^{2h}}{(2h)!}. \tag{29}
$$

For example $18^s$ suffices in place of $C^s$, as $2h\le Y$.

To prove (28) use $h=\lfloor s/2\rfloor$ for $s\ge2$. The right side of (29) is then bounded by $18^s Y^s/s!$. When the first $h$ runs cost less than $Y$, the remaining start is at most $2^{2Y}$. For each such remaining start the initial part has at most $(2Y)^h/h!$ possibilities by the single-run cumulative bound. By induction the resulting count divided by $(C Y)^s/s!$ is at most $2^s\binom s h C^{-h}\le4^s C^{-h}$. Since $h\ge s/3$, the induction closes, for instance with $C=4096$.

### 11.2. The part before the first length above $M$

Fix an odd endpoint $y$ and put $Y=\log_2 y$. For $0\le p\le k$ let $P_p(y)$ count the prefixes from odd starts $x<2^H$ made of $p$ runs, all odd lengths $\le M$, ending at $y$. No first-visit condition is required here. We claim

$$
 P_p(y)\le C^{s+1} w\,\Lambda_p\frac{H^p}{p!}\exp(-\beta Y),
 \qquad s=k-p,\quad w=H^{1/250},\quad \Lambda_0=1 . \tag{30}
$$

For $y=1,p=k$, if we impose a first visit the bound improves to $(1+o(1))M_k(H)$, without $Cw$. Also $P_p(y)=0$ for $Y>T_*$. The case $p=0$ is immediate since the empty prefix requires $Y\le H$ and $s=k$.

For $p\ge1$ partition as in Section 10.4, using $r=\max(2,\lceil\log H\rceil)$. With $l$ long runs the prefix time is at most

$$
 V_l=H+2kA+2lM-Y,
$$

by $2^t y\le 4^d x$. This is at most $T_*$. We can discard a negative budget. In the cumulative comparison a term of degree $d'$ in the time budget, $0\le d'\le p$, carries the additional factor $(V_l/H)^{d'}$ when compared at scale $H$. Its bound is

$$
 \left(\frac{V_l}{H}\right)^{d'}
 \le \exp\!\left(s+4k^2 A/H-\beta Y\right)\,
       \mathrm e^{p-d'} w^l . \tag{31}
$$

In fact the logarithm on the left is at most $2k^2 A/H+2klM/H-d'Y/H$. Since $Y\le H+2kA+2lM$, the replacement of $d'$ by $k$ in the last term costs at most $k-d'+2k^2A/H+2klM/H$. Now use $4kM/H=(\log H)/250$. Zero budgets are interpreted by continuity or by the constant term for $d'=0$.

The factor $\mathrm e^{p-d'}$ in (31) is absorbed by using $\beta'=\mathrm e k/H$ throughout the cost estimates of Section 10.3. Indeed $p!/d'!\le k^{p-d'}$. Take $E'=1+8A\beta'$. The factor $w^l$ costs at most $w^3$ for each nonsingleton piece, since even the separated two-pair piece has at most three long runs. Use $R'_r$ from (25) at $\beta'$. The interior factor raised to $p$ is bounded by

$$
 \big(E'+w^3[R'_r+4(A+1)\beta'+r c^2\beta'(E')^r]\big)^p=1+o(1).
$$

Indeed $R'_r=O(r^2\beta)$, $(E')^r=1+o(1)$ and $w^3 k^2(\log H)^2/H=o(1)$ in the present range.

For a general endpoint the last run can be long. If the current long run is itself last, take it alone at cost at most $4w$ by the single-run bound $2U$. If the second long run at distance $2\le g\le r-1$ is last, use one pair, $g-2$ short singletons and this last run. This exceptional terminal piece costs at most $4c w^2\sqrt{\beta'}(E')^r$. Adjacent long runs are already covered by the two-long-run estimate. With the original terminal possibility of Section 10.4 the total terminal factor is bounded by
$1+4w+C r w^2\sqrt{\beta'}(E')^r=O(w)$. At a first visit to 1 the two new terminal cases are impossible since the final odd length is at most $A$ by the formula in Section 1. The terminal factor is then $1+o(1)$. Finally $k^2A/H=o(1)$ in (31), giving both assertions about the prefix.


### 11.3. A suffix starting with an odd length above $M$

Let $B_s(Y)$ count the starts in (28) with first odd length $>M$. We need $1\le s\le k$ and $0\le Y\le T_*$. If nonempty, $Y>M-1$ by $a_1\le\log_2(y+1)$, so $Y\ge s$ for large $H$.

For $1\le s\le11$,
$$
 B_s(Y)\le C^s Y^{s-1/2}. \tag{32}
$$
Indeed the full time is at most $2^{s+1}(Y+1)$ by Section 4. The threshold of Section 2 for this budget is less than $M$ for all large $H$. At $s=1$ there are no such starts, and otherwise one can use (5) for the first pair and the single-run bound $2U$ for the rest.

For $s\ge12$ take $h=\lfloor s/3\rfloor$, so $h\ge4$ and $h\ge s/4$. We prove
$$
 B_s(Y)\le C^s\left(
 \frac{Y^{2h}}{(2h)!}+
 \frac{Y^s}{s!}\left(\frac{h^2}{M}\right)^{h/48}\right). \tag{33}
$$

The first term covers initial $h$ runs of cost at least $Y$ by (29). Otherwise the remaining start $z$ satisfies $\log_2 z\le2Y$. Bound the remaining choices by (28). It suffices to show that the initial $h$ runs to each such fixed $z$ have count at most
$$
 C^h\frac{Y^h}{h!}\left(\frac{h^2}{M}\right)^{h/48}. \tag{34}
$$
Indeed the extra binomial coefficient on multiplying the two bounds is at most $2^s$. Only endpoints prime to 3 need consideration.

To prove (34), fix the set of $l$ long positions among the first $h$, including position 1, and fix the odd lengths $c_i\le A$ at all other positions. We use two bounds for the count, both divided by $Y^h/h!$.

* For the determinant estimate, each of the $l$ long odd lengths has at most $Y$ choices. Equation (23) and (22) apply to **any** fixed positive subsequent odd lengths. The coefficient orders used there do not require the $c_i$ to be short. The initial length satisfies $a_1>M$. Thus there are at most $(64hY/M)^h$ choices for all the even lengths, giving the normalized bound
  $$
   C^h (h^2/M)^h Y^l . \tag{35}
  $$
* For the other estimate take pairs at long positions from left to right, skipping the second member of each pair. An unpaired long run at the very end is allowed. There are at least $(l-1)/2$ pairs. At scale $Y$ with $h$ positions, each costs at most $C\sqrt{h/Y}$ by Section 3.2, even without dividing by the densities. The possible last long singleton costs at most 2. Each remaining short singleton, in the index set $I$, costs at most $3^{-c_i}+2h/Y$ by the cumulative count for its two residue classes. All such singletons have a preceding run. This gives the normalized bound
  $$
   C^h (h/Y)^{(l-1)/4}
          \prod_{i\in I}(3^{-c_i}+2h/Y) . \tag{36}
  $$

Take the geometric mean with weight $1/24$ on (35) and $23/24$ on (36). Sum over the fixed short lengths. The factors for $i\in I$ after summation are bounded by an absolute constant, since
$$
 \sum_{c=1}^A (3^{-c}+2h/Y)^{23/24}
 \le\frac1{3^{23/24}-1}+A(2h/Y)^{23/24},
 \qquad h/Y\le 2k/M\le H^{-3/10}.
$$
There are at most $l$ short positions absorbed in pairs, contributing at most $A^l$. The number of long-position sets is at most $2^h$. For each such set the additional factor from $l$ is at most
$$
 A^l Y^{l/24}(h/Y)^{23(l-1)/96}
 \le H^{l/20-(l-1)/15}\le H^{1/20}.
$$
Here $A T_*^{1/24}\le H^{1/20}$ eventually, and $(3/10)(23/96)>1/15$. The resulting estimate is
$$
 C^h (h^2/M)^{h/24} H^{1/20}.
$$
For $h\ge\log H$ the last factor can be absorbed into $C^h$. For $4\le h<\log H$ we have $h^2/M\le H^{-3/5}$ for large $H$, hence $(h^2/M)^{h/48}H^{1/20}\le1$. This proves (34) and then (33).

### 11.4. Putting the prefix and suffix together

Each path with some odd length $>M$ splits uniquely just before the first such length. For suffix size $s$ the preceding $p=k-s$ positions are counted by (30). The suffix endpoints of this split are starts $y$ counted by $B_s(T_*)$. Divide the resulting bound by $M_k(H)$ and use $k!/p!\le k^s$, $\Lambda_p/\Lambda_k\le2^s$. This gives at most
$$
 C^{s+1} w\beta^s\sum_{y}\exp(-\beta\log_2 y)
 =
 C^{s+1} w\beta^s\int_0^\infty
    \beta e^{-\beta u} B_s(\min(u,T_*))\,du . \tag{37}
$$

The bounds (32) and (33) can be used with $Y=u$ on the whole integral by monotonicity of their right sides. A term $u^j/j!$ integrates to $\beta^{-j}$. The finitely many terms (32) therefore cost $O(w\sqrt\beta)=o(1)$ in total, by scaling the integral. For $s\ge12$ the bound is
$$
 C^{s+1} w\left(
   \beta^{s-2h}+(h^2/M)^{h/48}
 \right).
$$

The first terms sum to $o(1)$ since $s-2h\ge s/3$ and $s\ge12$. For $h\ge\log H$ absorb $w$ into $C^s$ and use $(h^2/M)^{h/48}\le\delta^{s/192}$. This gives a geometric sum tending to zero. For $4\le h<\log H$, use $(h^2/M)^{h/48}\le H^{-h/80}$. Here $s\le3h+2$ and the sum starts at $h=4$, so after multiplication by $w=H^{1/250}$ it still tends to zero.

Thus starts with at least one odd length above $M$ contribute $o(M_k(H))$. The other starts were bounded in Section 11.2 by $(1+o(1))M_k(H)$. The lower bound (9), which only uses the deadline $t\le H$, applies with the present $A$. Since $Ak^2/H=o(1)$ this proves (1) and (2) as in (13). The proof of (27) needs only the distribution, the corresponding bound with position-dependent cutoffs and the time-cutoff estimate at $\lfloor2\tau H\rfloor$. All three are available here since $k=o(\sqrt H/\log H)$. This completes the proof of Theorem 5.

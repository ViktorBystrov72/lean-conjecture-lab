# Adjacent reciprocal sums in a high Collatz cycle

Consider a positive cycle of the ordinary Collatz map with 355,504,839,929 steps and all values at least $H=2^{71}$. Let $m$ be its minimum. Among its odd inputs let $L_M$ count those strictly below $MH$ and let $P_M$ count the strict local minima strictly below $MH$, with neighbours taken in the cyclic **odd** sequence.

We obtain

$$
m<13.733141H
$$

and the following simultaneous lower bounds.

| $M$ | $L_M$ at least | $P_M$ at least |
|---:|---:|---:|
| $13.74$ | 4,796,385 | 591,762 |
| $14$ | 184,887,356 | 22,574,865 |
| $16$ | 1,372,501,965 | 166,568,610 |

All the inputs counted in a row are distinct. We assume the floor on this cycle directly. Neither convergence of smaller starts nor the existence of such a cycle is asserted.

The estimates use the exponential moments in [the reciprocal-sum bound](score.md), with the same tables. Two adjacent windows must have different scores whenever their union lies above the chosen threshold. Accounting for this variation improves the mean estimate. For the count of low inputs we also use the moment at a second scale to control the large scores of blocks of length 43.

## 1. Inputs from the reciprocal-sum bound

By the [ordinary count reduction](../../ConjectureLab/CollatzHeightPeriods.lean), the numbers of odd operations and halvings are

$$
q=137528045312,\qquad p=217976794617.
$$

Write $X_i$ for the odd inputs, with subscripts taken modulo $q$. Their minimum is $m$, since an even input is immediately followed by a smaller value. We have $2^{e_i}X_{i+1}=3X_i+1$ with $e_i\ge1$, $\sum e_i=p$. Coprimality of $p,q$ implies simplicity. Put

$$
g=p\ln2-q\ln3,\quad S=6365666462,\quad
\varepsilon=10^{-15},\quad t=5\ln2,\quad t_0=3.465,\quad t_1=3.466.
$$

From [Sections 1–4 of the reciprocal-sum bound](score.md) we use

$$
S<3Hg<S+1,\quad t_0<t<t_1,\quad
g=\sum_i\ln(1+1/(3X_i)),\quad
\sum_i R/X_i>3Rg.
\tag{1}
$$

Take $H\le R\le16H$, $u_i=R/X_i$, $K=45$. A window is good if all its inputs are at least $R$. Give it score

$$
W_i=\begin{cases}
\sum_{0\le j<K}u_{i+j}&\text{if good},\\
0.6K&\text{otherwise}.
\end{cases}
$$

Let $E$ denote the uniform average over $i\bmod q$. The estimate **before** the mean inequality in Section 4 of that paper gives

$$
E e^{tW_i}<e^{tKc_J},\qquad c_J=J/4500,
\qquad
J=\begin{cases}2862&R\le14H,\\2863&14H<R\le16H.\end{cases}
\tag{2}
$$

Here $tKc_J=(J/20)\ln2$. One further row of the same table will be used in Section 5 below.

## 2. Variation forced by the dyadic gap

Let $G$ be the set of starts for which **both** windows $i,i+1$ are good. Write $\Delta_i=W_{i+1}-W_i$. For $i\in G$,

$$
\Delta_i=u_{i+45}-u_i,\qquad
\frac{u_{i+45}}{u_i}=\frac{2^j}{3^{45}D},
\qquad
1\le D\le(1+1/(3H))^{45}<1+\varepsilon,
$$

where $j=e_i+\cdots+e_{i+44}$. If $j\le71$ the ratio is less than $1599/2000$. If $j\ge72$ it is greater than $799/500$. With $\beta=199/400$ and $\delta=1501/5000$ these alternatives imply

$$
|\Delta_i|\ge\delta u_i+\beta\Delta_i
$$

since $(1+\beta)401/2000\ge\delta$ and $(1-\beta)299/500\ge\delta$. For all other starts $|\Delta_i|\ge\beta\Delta_i$. The signed differences sum to zero, so

$$
E|\Delta_i|\ge\delta E[u_i\mathbf1_G(i)].
\tag{3}
$$

For any cyclic real sequence $W_i$ and any $t>0$,

$$
\log E e^{tW_i}\ge t E W_i+\log\cosh\left(\frac t2 E|\Delta_i|\right).
\tag{4}
$$

Indeed, the two sequences $\max(W_i,W_{i+1})$ and $\min(W_i,W_{i+1})$ have means $E W_i\pm E|\Delta_i|/2$. The average of their two exponential moments equals $E e^{tW_i}$. Apply Jensen's inequality to each sequence separately. A stronger form with $E\log\cosh(t\Delta_i/2)$ follows by taking logarithms of the pair averages and using concavity of the logarithm.

For rational comparisons define

$$
x(y)=\frac{0.3t_0}2\max(y,0),\qquad
F(y)=\frac{x(y)^2/2-x(y)^4/12}{45t_1}.
$$

For $x\ge0$ one has $\tanh x\le x$, hence $(\tanh x)'=1-\tanh^2 x\ge 1-x^2$. Two integrations yield $\log\cosh x\ge x^2/2-x^4/12$. For $y\le1$ we have $0\le x(y)<1$ and $0\le F'(y)\le1/300$ by direct differentiation. In particular $F$ is nondecreasing on this whole half-line. Since $0.3\le\delta$, (2)–(4) imply

$$
\boxed{\qquad \frac{E W_i}{45}+F(y)<c_J\quad
\text{whenever }y\le E[u_i\mathbf1_G(i)].\qquad}
\tag{5}
$$

The latter average is at most one even when some $u_i$ exceed one.

Suppose $m\ge M_*H$, $M_*=13733141/10^6$, and take $R=M_*H$. All windows are good. Every input receives weight one in $E W_i/45=E u_i$, and (1) gives $E u_i>z=M_*S/q$. But $z+F(z)>2862/4500$ by rational comparison. This proves the stated strict bound for $m$.

### A linear version for the formal proof

For real $x,y$, the tangent bounds $e^w\ge v(1+w-\ln v)$ with $v=4/3$ at the larger argument and $v=2/3$ at the smaller one give

$$
e^x+e^y\ge x+y+\frac{|x-y|}{3}+2-2C,\qquad
C=\frac53\ln2-\ln3.
$$

Apply this with $x=t(W_i-45c_J)$ and $y=t(W_{i+1}-45c_J)$, then average. In the all-good case, (2)–(3) imply

$$
t\bigl((45+\delta/6)E u_i-45c_J\bigr)\le C.
\tag{6}
$$

For $R=M_*H$, (6) already contradicts the weaker lower bound $3Hg\ge3(23902553858-2\cdot10890332519)$ and the nine-place logarithm bounds used in the formal proof. In particular this argument requires no bound on a hyperbolic function.

## 3. Crossing the threshold

Take $M=13.74,14$ or $16$, $R=MH$, $L=L_M$ and $P=P_M$. Call an input low for $X_i<R$ and high otherwise. Some input is low by Section 2. If all were low, then

$$
g>\frac{q}{3R+1}>\frac{2121888821}{H}
$$

by $\ln(1+a)>a/(1+a)$ for $a>0$, contrary to (1). Thus there are $B\ge1$ maximal low blocks and the same number of maximal high blocks.

Write $U=\sum_{\rm low}u_i$. The two estimates needed for (5) are

$$
\frac1{45}\sum_i W_i>MS-U+0.6 L-6.41B,\qquad
\sum_{i\in G}u_i>MS-U-34B.
\tag{7}
$$

For the first, [Section 5 of the reciprocal-sum bound](score.md) estimates the omitted weights at the two ends of a high block. After the artificial payment of $0.6$ for each of the $\min(h,44)$ nongood starts in a high block of length $h$, the net loss from the block is less than $6.41$. Each low start receives $0.6$. For the second estimate in (7), the high starts outside $G$ are exactly the last $\min(h,45)$ slots in each high block. Their weight is at most $45\cdot30/41+0.6<34$, by the length-41 block estimate there with the common lower bound $R$. In both cases use (1) for the full sum.

## 4. Counting strict low minima

Every low input is either a strict low minimum or belongs to a monotone stretch from one to an adjacent maximum. For a nonextremal low input one can follow its descending side to such a minimum without ever leaving the low set. A low maximum can be covered from either side. Counting it twice in an upper bound with positive weights is harmless. In particular $B\le P$.

Starting at a minimum, each step forward on a rising stretch multiplies the input by at least $3/2$. Each step backwards on a falling stretch multiplies it by at least $(4-1/H)/3$, because the corresponding forward exponent is at least two. The inequalities

$$
(3/2)^7>16,\qquad ((4-1/H)/3)^{10}>16
$$

allow at most six further low inputs on the first side and nine on the second. The list of reciprocal upper bounds in units of $M$ therefore has sum

$$
1+\sum_{i=1}^6(2/3)^i+\sum_{i=1}^9(3/(4-1/H))^i<5.6.
$$

All 16 entries of the list, after multiplication by $M$ and subtraction of $0.6$, are still positive, including the two final entries for $M=13.74$. Missing slots can therefore be filled with these upper bounds even after subtracting the credit for a low start. Consequently

$$
U\le5.6MP,\qquad U-0.6L\le(5.6M-9.6)P.
$$

Substituting in (7) and then in (5) yields

$$
\frac{MS-aP}{q}+F\left(\frac{MS-bP}{q}\right)<c_J,\qquad
a=5.6M-3.19,\quad b=5.6M+34.
\tag{8}
$$

The left side decreases in $P\ge0$, since $MS/q<1$. For $M=13.74,14,16$ the strict reverse inequality holds at $P=591761,22574864,166568609$, respectively. Increasing each excluded integer by one gives the stated lower bounds.

## 5. The moment at the base scale

For a window of 43 inputs write

$$
V_i=\sum_{j=0}^{42} H/X_{i+j}.
$$

Here every window is good at scale $H$. We use the row $K'=43$, scale cap $4H/3$, $L_0=8800000000$, $J'=2784$ of [Section 4 of the reciprocal-sum bound](score.md). In that argument $Q$ bounds the **sum** of $e^{tV_i}$ over $V_i>0.6\cdot43$ on the full cycle. This bound is obtained before the addition of $L2^{3K'}$ for lower scores and before division by $L$. In particular the row implies

$$
\sum_{i:\,V_i>0.6\cdot43} e^{tV_i}\le Q<L_0\,2^{139.2}.
$$

Choose an integer $j\ge149$ and put $c=j/215$, so $e^{43tc}=2^j$. The inequality $v_+\le e^{tv}/(et)$, used just on positive excesses, gives

$$
\sum_i (V_i-43c)_+<
\frac{L_0\cdot1.15}{9.4\cdot 2^{j-139}}.
\tag{9}
$$

Here $2^{0.2}<1.15$ and $et>9.4$ follow by raising to the fifth power and by the terms through $1/6!$ in $e$, respectively.

## 6. Decompositions of a low block

For $|d|\le42$ and $1\le h\le42$ put

$$
\begin{aligned}
C_d&=2^{\lfloor d\log_2 3\rfloor}/3^d,\\
B_h&=(1+\varepsilon)\max_{0\le v<h}\sum_{i=0}^{h-1}C_{i-v},\\
R_h&=(1+\varepsilon)\max_{0\le v<h}
\sum_{i=0}^{h-1}\min\{M C_{i-v},(3/2)^{h-i}\}.
\end{aligned}
$$

Put $B_0=R_0=0$. By the minimum encoding in [Section 2 of the reciprocal-sum bound](score.md), on any $h$ consecutive inputs starting at $k$ one has $H/X_{k+i}\le(1+\varepsilon)C_{i-v}$, where $v$ is the position of their minimum. Thus $\sum_{i<h}H/X_{k+i}\le B_h$. If also $X_{k+h}\ge R$, then

$$
\frac{R}{X_{k+i}}\le\frac{X_{k+h}}{X_{k+i}}\le(3/2)^{h-i}(1+\varepsilon),
$$

so $\sum_{i<h}u_{k+i}\le R_h$.

For a low block of length $\ell\ge43$, write $w=\ell\bmod43$. For each $a=0,\ldots,42$ let $r$ be the least nonnegative residue of $w-a\bmod43$ and set

$$
D_{w,a}=M\min\{B_a-ca,c(43-a)\}+R_r-cMr.
\tag{10}
$$

Cut the block into a prefix of length $a$, full pieces of length 43, and a suffix of length $r$. The difference $\ell-a-r$ is a nonnegative multiple of 43. Charge $cM$ per slot as a baseline.

* For each full piece starting at $k$, add at most $M(V_k-43c)_+$.
* For the suffix add $R_r-cMr$ since the next input is high.
* For a nonempty prefix use either the deterministic bound $MB_a$ or the 43-window ending at the last prefix position, padded on the left. The padded window is allowed to cross any block boundary. In the second case the total prefix weight is at most $43cM+M(V_k-43c)_+$, where $k$ is the start of that window. Choose according to the smaller deterministic term in (10). For $a=0$ use zero.

Thus the low block costs at most $cM\ell+D_{w,a}$ plus the actual excess payments for the windows used.

For each fixed $w$ choose the $s$ distinct offsets $a$ with the smallest $D_{w,a}$, breaking ties arbitrarily. Average the $s$ bounds for this block. Every used 43-window ends **inside** the block, with last position congruent to $a-1$ modulo 43 relative to the first slot of the low block. These positions are distinct within each decomposition and disjoint between chosen offsets. They are also disjoint between different low blocks, even when the padded windows overlap. Hence an excess in (9) is charged at most once before division by $s$.

Use the following parameters.

| $M$ | $J$ | $j$ | $s$ | excluded $L$ |
|---:|---:|---:|---:|---:|
| $13.74$ | 2862 | 151 | 14 | 4,796,384 |
| $14$ | 2862 | 150 | 2 | 184,887,355 |
| $16$ | 2863 | 149 | 5 | 1,372,501,964 |

For each row, the two finite comparisons are

$$
\max_{1\le h\le42}(R_h-cMh)\le-6.51,\qquad
\max_{0\le w<43}\frac1s\sum_{\text{chosen }a}D_{w,a}\le-6.51.
\tag{11}
$$

The first comparison handles short low blocks directly. The second handles all the remaining lengths by their residues. Summing and using (9) now gives

$$
U\le cML-6.51B+MT,\qquad
T=\frac{L_0\cdot1.15}{9.4\,s\,2^{j-139}}.
\tag{12}
$$

## 7. Lower bounds on the number of low inputs

Define

$$
z=\frac{MS-(cM-0.6)L-MT}{q},\qquad
y=\frac{MS-cML-MT}{q}.
$$

By (7) and (12),

$$
E W_i/45>z+0.10 B/q,\qquad E[u_i\mathbf1_G(i)]>y-27.49 B/q.
$$

Since $y\le MS/q<1$, the loss in $F$ in passing from $y$ to $y-27.49 B/q$ is at most $(27.49/300)B/q<0.10 B/q$. Thus (5) requires

$$
z+F(y)<c_J.
\tag{13}
$$

The left side decreases in $L\ge0$, and it exceeds $c_J$ at the excluded integer in each row of the table. The next integer gives the claimed lower bound.

## 8. Verification and scope

The [original verifier](verify_reciprocal_score.py) checks the inputs from Sections 1–5 of the reciprocal-sum bound, including the upper estimates for the exponential moments. The [additional verifier](verify_adjacent_scores.py) uses exact rational arithmetic for the dyadic gap, the rational lower estimate in Section 2, the geometric sums, (11) and the strict comparisons in (8) and (13). Both use the Python standard library. Run without optimization so that assertions are enabled.

The Lean proof has three parts.

* [AdjacentTangent](../../ConjectureLab/CollatzAdjacentTangent.lean) proves the linear penalty for arbitrary periodic sequences.
* [AdjacentStep](../../ConjectureLab/CollatzAdjacentStep.lean) proves the dyadic gap and its application to the 45-window sum. The weaker local error bound $1+45\cdot10^{-15}$ suffices here.
* [AdjacentFloor](../../ConjectureLab/CollatzAdjacentFloor.lean) proves that any cycle at the proposed floor violates a specified exponential-moment bound. The theorem `High.adjacent_floor` deduces the minimum bound from the explicit hypothesis `Adjacent.MomentBound`. That hypothesis is precisely the required upper estimate for good windows at $R=M_*H$ on a simple periodic odd orbit. It follows on paper from (2) since the proof of that estimate uses only the recurrence, the floor, simplicity and the incoming transition at each input. The formal proof includes the count reduction and the charge calculation. The upper moment table and the two population estimates remain outside this Lean argument.

The source for the reciprocal-sum method and the comparison with [Hercher's Theorem 27 and Corollary 29](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf) and the research manuscript [Lyapunov Weaver, rStation 210, Sections 2–3](https://rstation.ai/problems/collatz/papers/210) is detailed in [the underlying argument](score.md). The latter manuscript supplies a related count of trimmed windows. The present estimates additionally use the variation between neighbouring windows and the common excess budget for starts at several offsets.

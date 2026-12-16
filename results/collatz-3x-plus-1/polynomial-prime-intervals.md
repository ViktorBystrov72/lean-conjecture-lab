# Polynomially many scales with additional finite places

This note extends [Polynomially many scales for varying rational systems of linear forms](polynomial-intervals.md), referred to as **PI**. The forms, weights and even the dimension may change at every scale. We allow any common finite list of primes. The normalization uses a sum of squares over the finite places. In particular one can charge a smaller cost to a prime at which almost all weights are equal. This situation arises for primes dividing the ends of a path of the shortcut $3x+1$ map.

The argument is unconditional and uses the same published results of Evertse and Ferretti (EF) as PI. Both notes are research manuscripts pending independent review. We count indices across **all** the permitted systems at once. This does not bound the largest exceptional index.

## 1. Statement

Use natural logarithms unless a base is shown. Fix $n\ge2$, $0<\lambda\le1$, a finite set of primes $\mathcal P$, and integers $1\le j_p\le n$ for $p\in\mathcal P$. Put
$$
 \begin{gathered}
 S=\mathcal P\cup\{\infty\},\quad b=|S|,\quad
 L=\sum_{p\in\mathcal P}\log p,\qquad
 J=1+\frac1n\sum_{p\in\mathcal P}j_p .
 \end{gathered}
$$
In particular $1\le J\le b\le nJ$. Let $2\le n_0\le n$. At $v\in S$ let $L_{iv}$ be the rows of an invertible rational $n_0$ by $n_0$ matrix $A_v$ and take real weights $c_{iv}$ with
$$
       \sum_i c_{iv}=0,\qquad \operatorname{range}_i(c_{i\infty})\le1,
        \qquad \sum_{p\in\mathcal P}\frac1{j_p}\sum_i c_{ip}^2\le1.
                                                                  \tag{1}
$$
At all other places take the coordinate forms with zero weights. We use $|p|_p=1/p$.

For example, suppose the weights are centered and the sum of all the local ranges is at most one. At $p\in\mathcal P$ suppose all but at most $j_p$ of the weights have one common value. This value and the exceptional indices can depend on the instance. Then (1) follows by estimating the sum of squares around the common value, which costs at most $j_p$ times the square of the local range. If all entries can be exceptional, use any one entry as the comparison value. The theorem also applies when the sum of the local ranges is much larger than one.

Let $h^*(A)$ be the natural logarithm of the maximum of the least positive common denominator of $A$ and the absolute entries after clearing this denominator. Put
$$
 H=1+L+\sum_{v\in S}h^*(A_v),\qquad
 H_Q(x)=\prod_v\max_i\big(|L_{iv}(x)|_v Q^{-c_{iv}}\big).
$$
For a rational subspace $U$ use $w(U)=\sum_v\min_I\sum_{i\in I}c_{iv}$, where the rows indexed by $I$ restrict to a basis on $U$, and $w(0)=0$. The distinguished proper subspace $T$ is the one maximizing $w(T)/(n_0-\dim T)$, of smallest dimension in case of ties. See [EF, (2.21)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=10) for uniqueness and rationality. For this definition and the EF height bound, divide all weights by $\max(1,\sum_v\max_i c_{iv})$ to meet their normalization. This leaves $T$ unchanged. We retain the weights (1) throughout our height estimates.

**Theorem 1.** Set
$$
 \begin{aligned}
 g&=\lambda/(32 n^3),\qquad E_0=\lceil4096/g\rceil,\qquad
 F=16bn,\quad E=FE_0,\\
 m&=\left\lceil 2^{18} E_0^2 J\lceil\log_2(128b)\rceil\right\rceil,\qquad
 U=\lceil\log_2(2mnE)\rceil,\qquad P=4096mU .
 \end{aligned}                                                    \tag{2}
$$
There are at most $P$ distinct indices $\lfloor\log_2\log Q\rfloor$ among all $Q>1$ and all instances above admitting a rational vector $x$ with
$$
        \log Q\ge 2^P H,\qquad x\notin T,\qquad
                         H_Q(x)\le Q^{-\lambda}.                \tag{3}
$$
In particular
$$
            P\ll n^6\lambda^{-2} J\log(2b)\log(2bn/\lambda).    \tag{4}
$$
If $H\le H_*$, at most $P+1+\log_2 H_*$ further indices are needed to count from $\log Q=1$.

Here $T$ belongs to the particular instance, before taking the union in (3). In the application with rows drawn from the coordinates and their sum, a point with no nonempty vanishing subsum of coordinates is outside $T$ for any such system by [EF, Lemma 15.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=55). One may use any subset of the common list for each instance by including the omitted places with coordinate forms and zero weights. If one changes the common list itself, the union requires another argument or another count.

## 2. The local construction

We use PI, §§2–3, with the following modifications and estimates. We refer to equations of that note by the prefix PI. In each instance write $t=\log Q$, $\delta=\lambda/4$.

### 2.1. Quotient and minima

Use the quotient by $T$ of PI, §2.1. Its dimension is $d=n_0-\dim T$. The centered weights on the quotient come from subsets of the old weights by subtracting the new local means. This cannot increase either the range at infinity or the sum of squares at any finite place. Thus (1) persists. In detail, at $v$ take a minimizing basis $I_v$ on $T$ and eliminate its rows from the remaining rows by restriction to $T$. Each pivot used has weight at most that of the row being changed, by exchange. Greedy selection on a subspace $W\supseteq T$ is therefore unchanged before recentering. In the changed list all pivots are needed and the other rows vanish on $T$. The recentered weight on $W/T$ is
$$
        w(W)-w(T)+\frac{\dim W-\dim T}{d}w(T)\le0 .
$$
The projection $y$ of $x$ to this quotient is nonzero by (3).

For the quotient frames $A'_v$ put $H'=1+L+\sum_{v\in S}h^*(A'_v)$. The same estimates as in PI (5) now give
$$
      H'\le b2^{20n} H,\qquad
                  H'_Q(y)\le \exp(b2^{20n} H)H_Q(x).
$$
Indeed [EF, Proposition 17.5](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=67) gives $\log H_2(T)\le 4^n(H+\tfrac12\log n)$ independently of $b$. Each pivot elimination costs at most the single-place bound in PI, §2.1, by Cramer's rule. Sum it over $b$ places. Outside $S$ the projection costs at most the absolute pivot Plücker entry of $T$ in primitive coordinates. The total contribution of the centering to the upper bound is nonpositive, since it is $-tw(T)/d$. In particular
$$
         H'\le 2^{-P/2}t,\qquad H'_Q(y)\le e^{-2\delta t},       \tag{5}
$$
by (2)–(3) and $b\le nJ\le nm$. For $d=1$ the product formula would give $H'_Q(y)\ge e^{-H'}$, so $d\ge2$. Below we drop primes on the quotient forms and weights.

Use the lattice of rational $z$ with $|L_{iv}(z)|_v\le e^{c_{iv}t}$ at finite places, and real norm $\max_i e^{-c_{i\infty}t}|L_{i\infty}(z)|$. Rescale $y$ rationally so its weighted maximum at each $p\in\mathcal P$ lies in $(1/p,1]$ and elsewhere at finite places is one. This costs at most $e^L$ in the real norm, relative to its twisted height. Consequently the first minimum $\lambda_1$ is at most $e^{-\delta t}$. The analogue of PI (7) for the successive minima $\lambda_i$ with $C_0=20n^3 H'$ is
$$
       \left|\sum_i\log\lambda_i\right|\le C_0,\qquad
                    |\log\lambda_i|\le bn t+C_0 .
$$
Indeed the rounding in the covolume formula costs at most $dL$ in its logarithm. The logarithm of each absolute determinant is bounded in modulus by $d h^*(A_v)+\log(d!)$, and $b\le 2H'$ since $L\ge(b-1)\log 2$. These bounds and Minkowski's second theorem on the real cube give the first estimate. The inverse matrix bounds and the coordinate trial vectors in PI, §2.2, have the same costs, with rounding at most $L$ in the trial vectors. By (1), $\alpha_p=\operatorname{range}_i(c_{ip})\le\sqrt{2j_p}\le n$, hence the weight cost in each estimate for the extreme minima is at most $bn t$.

Choose the largest gap $\Delta=\ell_{k+1}-\ell_k$ for $\ell_i=t^{-1}\log\lambda_i$ and put $\theta=\max(1,\ell_d-\ell_1)\le F$. Since $\ell_1\le-\delta$ and $\ell_d\ge0$ we have
$$
    \Delta\ge\delta\theta/d,\qquad
                     \sum_{i\le k}\log\lambda_i\le-\delta t/(3n).
$$
The second inequality is PI (8), by comparing the means on the two sides. The space $W$ of the first $k$ independent minimum vectors satisfies
$$
                       \log H_2(W)\ge\frac{\delta t}{20nb}.       \tag{6}
$$
Indeed write their wedge as $a\omega$ with $\omega$ primitive integral. Integrality outside $S$ gives $\prod_{v\in S}|a|_v\ge1$. At $v\in S$ a minimum-weight nonzero minor on $\omega$ has local absolute value at least $\exp(-\log H_2(W)-4n^2 H')$, by clearing denominators as in PI, §2.2. The product of those absolute values on $a\omega$ is at most $k!\exp(tw(W))\prod_{i\le k}\lambda_i$. Since $w(W)\le0$, this gives
$$
 b\log H_2(W)\ge\delta t/(3n)-4bn^2 H'-\log(k!),
$$
which implies (6) by (2) and (5).


### 2.2. Statistics of the minor products

Put $p'=d-k$, writing $p'$ for the column count to distinguish it from a prime. Carry out the real pivot elimination and integer rounding of PI, §2.3. They only use that the finite lattices are closed under integral combinations. In particular PI (10) holds, with $B_v=A_v,\ \beta_{iv}=c_{iv}$ at finite places, and the real frame in pivot order with $\beta_{i\infty}=c_{\pi(i),\infty}+\ell_i$. Use minor weights
$$
     b_{Iv}=\sum_{i\in I}\beta_{iv}
                -\Delta{\bf1}_{\{v=\infty,\ I=\{k+1,\ldots,d\}\}}
          \qquad(|I|=p').
$$
For products of $r$ maximal minors of a $d$ by $p'$ matrix in the variables $B_v X$, take the bases of PI, §3, adapted to the distinguished minor at infinity. Let $Z_v$ be the sum of the $r$ minor weights in a uniform basis member divided by $r\theta$, and let $\mu_v=\mathbb E Z_v$. The normalization by $\theta$ accounts for possibly large gaps of the logarithmic minima. For all sufficiently large $r\ge d$,
$$
 \begin{split}
       \sum_v\mu_v&\le -g(n/d)^3,\qquad
                   \sum_v\sup |Z_v|\le nF,\\
       |Z_v-\mu_v|&\le10n^2,\qquad
                    \operatorname{Var} Z_\infty\le64,\qquad
       \operatorname{Var} Z_p\le \frac{2}{d}\sum_i c_{ip}^2.     \tag{7}
 \end{split}
$$
All sums over places here are over $S$. To see the first inequality, the sum of the means without the subtraction is at most $C_0/(t\theta)$. By PI (12) the subtraction saves at least
$$
    \frac{\Delta}{2\theta(dp'+1)}
      \ge\frac{\delta}{2d(dp'+1)}\ge\frac{\lambda}{16d^3}.
$$
Use $C_0/t\le g$ and (2). At infinity $|\beta_{i\infty}|/\theta\le3$ by the bound on $\sum_i\ell_i$ and the definition of $\theta$, and $\Delta/\theta\le1$. Hence the absolute bound $5n$ and variance bound $64$ follow as in PI (14). At a finite prime $|Z_p|\le n\alpha_p/\theta\le n^2$ by centering. For the variance use PI (13), the exact identity
$$
  \operatorname{Var} Z_p=
       \frac{p'(d-p')(r+d)}{\theta^2 r d(d^2-1)}
                       \sum_i(c_{ip}-\bar c_p)^2.
$$
The factor preceding the sum is at most $2/d$. This proves (7).

## 3. Simultaneous representations

Suppose there are $m$ instances of (3) with successive $t$-ratios at least $\omega=4m^2 EF$. Add a block subscript $h$ to the preceding data. Choose a sufficiently large real $A$ and $r_h=\lceil A/(t_h\theta_h)\rceil$ such that (7) holds in every block and
$$
 \begin{gathered}
    A\le r_ht_h\theta_h\le (1+1/(nE))A,\quad r_h/r_{h+1}\ge2m^2 E,\\
    R=\sum_h r_h\le D=\sum_h r_h H'_h\le2m A\,2^{-P/2}.          \tag{8}
 \end{gathered}
$$
The degree ratios follow from $1\le\theta_h\le F$. This choice is made after fixing the instances. The Hilbert polynomial limit in PI (12) needs no effective threshold here. Put $u_h=n/d_h$, $D_1=\sum_h u_h^3\ge m$. The dimension $V$ of the tensor product space of those minor products is at most $2^{nR}$.

### 3.1. Total deviation across the places

At each place take its product basis, so the $Z_{hv}$ are independent over $h$ in a uniform member of that basis. Put
$$
     x_0=\log(128b),\quad V_v=\sum_h\operatorname{Var} Z_{hv},
          \qquad T_v=2\sqrt{x_0 V_v}+20n^2 x_0.
$$
Require good basis members to satisfy
$$
                       \sum_h Z_{hv}\le\sum_h\mu_{hv}+T_v.       \tag{9}
$$
The fraction failing (9) at any one $v$ is at most $1/(128b)$. Indeed if $V_v>0$, use $z=\min(\sqrt{x_0/V_v},1/(10n^2))$. With $X=Z_{hv}-\mu_{hv}$ we have $|zX|\le1$ and $e^{zX}\le1+zX+(zX)^2$, so $\mathbb E e^{zX}\le\exp(z^2\operatorname{Var} Z_{hv})$. Multiplication and the exponential Markov bound give an upper probability $\exp(z^2 V_v-zT_v)\le e^{-x_0}$. When $V_v=0$ the assertion is immediate.

The important point is that the deviations have small **sum**, even when very different primes matter in different instances. By (7) and Cauchy–Schwarz,
$$
 \begin{aligned}
  \sum_{p\in\mathcal P}\sqrt{V_p}
     &\le\sum_p\sqrt{2j_p/n}\sqrt{\sum_h u_h j_p^{-1}\sum_i c_{ihp}^2}\\
     &\le\sqrt{(2/n)\sum_p j_p}
                   \sqrt{\sum_h u_h\sum_p j_p^{-1}\sum_i c_{ihp}^2}
       \le\sqrt{2J D_1}.
 \end{aligned}
$$
At infinity $\sqrt{V_\infty}\le8\sqrt m$. Thus
$$
       \sum_{v\in S}T_v\le20\sqrt{x_0 J D_1}+20n^2 b x_0
                          \le D_1/E_0.                          \tag{10}
$$
For the last step use $D_1\ge m\ge2^{18} E_0^2 J x_0$, $b\le nJ$ and $E_0\ge n^3$.

### 3.2. One polynomial over all places

Use independent lists of coefficients of the good members at the $b$ places. There are at least $(b-1/128)V$ and at most $bV$ entries. Equating their polynomial expressions requires at most $(b-1)V$ rational equations by extracting $V$ suitably chosen ordinary coefficients as in PI, §4.1. Clearing denominators gives an integral system with entries bounded by
$$
                            C=\exp(12 n^3 D).
$$
Indeed a minor has coefficient absolute sum at most $p'_h!(d_h e^{H'_h})^{p'_h}$ after clearing its frame denominator to power $p'_h$. For all the additional denominator factors at all places, $\sum_v h^*(B_{hv})\le H'_h$ is enough. The same bound $C$ works for the absolute coefficient sum of a single product with these denominators cleared.

Take $L_0=\lceil(8b V C)^{4b}\rceil$. The lists in $\{0,\ldots,L_0\}$ have at most $(1+2bVCL_0)^{(b-1)V}$ images. This is strictly less than the number of lists, since
$$
 1+2bVCL_0\le L_0^{1+1/(4b)},\qquad
                     (b-1)(1+1/(4b))<b-1/128 .
$$
The difference of two lists with the same image gives a nonzero polynomial $\Phi$ represented in good members at every place. Nonvanishing uses independence in each separate basis. The argument also works for $b=1$ with no equations. We have
$$
              \log L_0\le64bn^3D,\qquad
              \log H_2(\Phi)\le100bn^3D .                       \tag{11}
$$
Indeed $b\le 2H'_h\le 2D$, $\log V\le nR$ and $R\le D$. Clearing one representation of $\Phi$ gives the same bound $100bn^3D$ for the logarithm of its absolute coefficient sum.


## 4. Nonvanishing and the product formula

We give the changes to PI, §§5–7, recording the dependence on $b$.

### 4.1. Nonvanishing

Use $T_0=4nE$ and $B_0=1+\log(4nE)$. In PI, §5.1, fixing the first $p'_h-1$ columns to suitable grid values after a divided derivative costs at most $m/E$ in the sum of the normalized block orders. It leaves a nonzero polynomial $\Psi$ in the last columns, homogeneous of degrees $r_h$. The hyperplane in block $h$ is spanned by $W_h$ and the fixed columns, with unused coordinates added to reach common ambient dimension $n$. Its height bound in PI (20), by (6), now gives
$$
     \log H_2(\text{hyperplane in block }h)
                        \ge\delta t_h/(20 n^2 b).
$$
By (11) the polynomial satisfies $\log H_2(\Psi)\le200 b n^3 B_0 D$, since taking the derivatives and specializing costs at most $2^{nR} T_0^{nR}$ in the coefficient sum. Thus the analogue of PI (22) holds. In detail the logarithm on the left there is at least $\delta A/(20 n^2 b F)$ since $r_h t_h\ge A/F$, and on the right at most $201 b n^4 B_0 D(3m^2 E)^m$. The required numerical margin follows from (8) and
$$
    10^6 n^6 b^2 F B_0 m (3m^2E)^m 2^{-P/2}<\min(\delta,g).     \tag{12}
$$
Indeed $\log_2(3m^2 E)\le2U$, $B_0\le2U$, $1/\delta,1/g\le E$, $b\le nm$, $F\le E$ and $\log_2(10^6 n^6 b^2 F B_0 m E)\le24U$. Use $P=4096mU$.

Now [EF, Proposition 12.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=40) applies with $\epsilon=1/E$ and $N=n$ by (8) and (12), using grids in rational bases. As in PI, §§5.2–5.3, it costs at most $2m/E$ in normalized orders. Subtracting combinations of the fixed columns from the last columns preserves the nonvanishing of some derivative of the same block orders, by invariance of $\Phi$ under determinant-one column operations. The final grid selection, in the rounded rational bases from PI, §2.3, costs at most $m/E$ more.

We obtain matrices $X_h$ with columns integral combinations of those bases with coefficients in $\{0,\ldots,T_0-1\}$, the last column using only the first $k_h$ vectors. A divided derivative in the original variables satisfies
$$
             a=\Phi_{\mathbf i}(X_1,\ldots,X_m)\ne0,\qquad
                    \sum_h |\mathbf i_h|/r_h\le4m/E.             \tag{13}
$$

### 4.2. Evaluation

For the estimate PI (24) on increments of degree $u$ in one minor of block $h$, use the following bound on the absolute coefficient sum at infinity or the maximum coefficient norm at a finite prime,
$$
     \exp(16n^3 B_0 H'_h)\,
            \exp((b_{Ihv}+\xi_{hv}u)t_h),\qquad
      \xi_{h\infty}=7\theta_h,\quad \xi_{hp}=\alpha_{hp}.
$$
At infinity use $|\beta_{ih\infty}|\le3\theta_h$ and the possible loss of the special subtraction $\Delta_h\le\theta_h$. At a finite place the entries of $B_{hp}X_h$ in row $i$ have norm at most $\exp(c_{ihp}t_h)$. Replacing one by an entry of the increment loses at most $\alpha_{hp}t_h$ in this exponent because the weights are centered. The estimate on coefficients of the increment is included in the first factor. Hence $\sum_v\xi_{hv}/\theta_h\le7+bn\le F$ for each $h$.

At each place use any good basis member contributing to (13). The choices need not agree across places. By (7)–(10),
$$
 \begin{split}
     \sum_{v\in S}\sum_h r_ht_h\theta_h Z_{hv}
       &\le A\left(-gD_1+\frac{D_1+m}{E_0}\right),\\
     \sum_{v\in S}\sum_h \xi_{hv}t_h|\mathbf i_h|
       &\le8m A/E_0 .
 \end{split}
$$
For the first bound, replacing $r_ht_h\theta_h$ by $A$ costs at most $A nF/(nE)=A/E_0$ per block after summing the local suprema in (7). The second uses $r_ht_h\theta_h\le2A$ and the same fixed derivative orders across places even if their allocations among the minors differ.

The total logarithmic coefficient cost at the $b$ places is at most $200 b n^3 B_0 D$. The minor factors cost at most $16 b n^3 B_0 D$. At infinity include $(n+1)^R$ possible allocations, $V\le2^{nR}$ products and $L_0$ from (11). At finite places use the ultrametric inequality and integrality of the lists. Outside $S$ all the $X_h$ have integral entries. Clear the representation at infinity by $\prod_h\operatorname{den}(B_{h\infty})^{p'_h r_h}$, of logarithm at most $nD$, to see that $\sum_{v\notin S}\log|a|_v\le nD$. Here $\operatorname{den}$ denotes the least positive common denominator. Divided derivatives preserve integrality after this clearing.

Thus by the product formula on $a\in\mathbb Q^\times$,
$$
        0\le -gD_1 A+(D_1+9m)A/E_0+201 b n^3 B_0 D<0
$$
using $D_1\ge m$, (2), (8) and (12). This excludes $m$ such instances.

### 4.3. Counting

Split the occupied indices $\lfloor\log_2 t\rfloor$ by residue class modulo $2+\lceil\log_2(4m^2 EF)\rceil$. Within one class any successive pair of representatives has $t$-ratio greater than $\omega$. Thus at most $(m-1)(2+\lceil\log_2(4m^2 EF)\rceil)\le P$ indices occur. The estimates (4) and the count for the initial range follow from (2). This proves Theorem 1.

## References

* [PI, Polynomially many scales for varying rational systems of linear forms](polynomial-intervals.md). The factors from the number of places and the exceptional local weights are proved in this note.
* J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), Annals of Mathematics **177** (2013), 513–590. We use (2.21), Proposition 12.1, Lemma 15.3 and Proposition 17.5.

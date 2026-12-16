# Binary sparsity at the start and odd runs along a Collatz path

We prove an effective inequality at **every** input size. It allows signed binary expansions, short blocks of digits, a common integer multiplier and an additive error. The arithmetic inputs are the published bounds of Yu and Matveev for logarithmic forms. No subspace theorem or Vojta inequality is used.

Let $T(2z)=z$ and $T(2z+1)=3z+2$. Start at an odd positive integer $x$ and take any segment with input word
$$
       1^{a_1}0^{b_1}\cdots1^{a_k}0^{b_k},
                \qquad k\ge1,\quad a_i,b_i\ge1 ,
$$
ending at an odd positive integer $y$. Set $d=\sum_i a_i$, $B=\sum_i b_i$, $t=d+B$. The shortcut time is $t$ and the ordinary elapsed time is $t+d$. The end can be the first visit to $1$, but repeats are allowed. Write $\gamma=\log_2 3$. Use $\ln$ for natural logarithms and $\log$ for binary logarithms.

Here are two special cases.

* If $x+1$ is a sum of $s$ signed powers of two, then
  $$
          B\le (1+\log s)\,[C\ln(3d)]^{s+2k-2}.                 \tag{1}
  $$
  There is no dependence on the sizes of the binary exponents. This holds at arbitrary odd ends.
* If $y=1$, the stronger bound for total time is
  $$
      t\le (1+\log s)\,[C\ln(3t)]^{s-1+\lceil(2k-1)/3\rceil}.     \tag{2}
  $$
  In particular, writing $\operatorname{wt}_2(x)$ for the binary digit sum, on every first visit from an odd $x>1$,
  $$
         \operatorname{wt}_2(x)+\tfrac23 k
                   \ge(1-o(1))\frac{\ln t}{\ln\ln t}.            \tag{3}
  $$
  The same holds with the minimum signed binary weight of $x+1$ in place of $\operatorname{wt}_2(x)$. All thresholds are effective.

For fixed $s,k$ this gives a computable upper bound for every such first-visit time, hence a finite search. For instance an unbounded sequence of first visits from $x=2^u+2^v-1$ must have $k\ge(3/2-o(1))\ln t/\ln\ln t$. The binary exponents $u,v\ge1$ can vary independently. The argument extends the case of a single initial term in [the smooth-shift bounds](smooth-shift-runs.md).

## 1. A common multiplier and an error

Suppose
$$
          x+1=A\sum_{j=1}^s c_j2^{p_j}+D,\quad
          A\in\mathbb Z_{>0},\quad p_j\in\mathbb Z_{\ge0},\quad
                    c_j\in\mathbb Z\setminus\{0\},\quad D\in\mathbb Z .
                                                                    \tag{4}
$$
Set $\iota=\mathbf1_{\{D=0\}}$. Let $S$ be any finite set of odd primes containing $3$ and let $u$ be the part of $A$ outside $S\cup\{2\}$ including multiplicities. Put
$$
 \begin{split}
   \Sigma&=\sum_j|c_j|,\qquad
   W_0=1+\log\Sigma+\log u+\log(1+|D|),\qquad W=W_0+\log y,\\
   M&=C^{|S|}\prod_{p\in S}\ln p,\qquad
   \Psi(v)=1+\max(0,\ln v)\quad(v>0).
 \end{split}
$$
Throughout, $C$ can be taken as one sufficiently large effective absolute constant.

**Theorem 1.** For $1\le i\le k$ let $B_i=\sum_{j\le i} b_j$. For every $V\ge W_0$,
$$
      B_i\le V\,[M\Psi((d+\log A)/V)]^{s+2i-1-\iota}.             \tag{5}
$$
For the whole segment we have
$$
 \boxed{\quad
      t\le W\,[M\Psi(t/W)]^r,\qquad
                 r=s-1+\left\lceil\frac{2k-\iota}{3}\right\rceil .
      \quad}                                                       \tag{6}
$$
Consequently
$$
                       W\ge t[4Mr\ln(4Mr)]^{-r}.                 \tag{7}
$$

The exponent in (6) comes from a forward calculation with the odd runs and the successive binary positions of the input, and a backward calculation advancing through the leading terms of the input and the terminal runs. Each extra incoming term costs at most one extra factor on either side. Cancellations of whole prefixes are possible. The fact used to control them is that no such cancellation can cut a zero run in its interior.

### 1.1. The logarithmic estimates

For clarity we give the precise special cases used. Let $\Pi=\prod_{i=1}^n \alpha_i^{m_i}\ne1$ with $\alpha_i\in\mathbb Q^\times$, $m_i\in\mathbb Z\setminus\{0\}$, $m_n=1$ and $n\ge2$. For the absolute logarithmic height $h(a/b)=\ln\max(|a|,|b|)$ in lowest terms take $H_i\ge\max(1,h(\alpha_i))$. Suppose $Y\ge3$ and $|m_i|H_i\le Y$ for $i<n$. Then for $H=H_n$,
$$
     \max\{-\ln|\Pi-1|,\ \nu_2(\Pi-1)\}
          \le C_1^n\left(\prod_{i<n}H_i\right)H\Psi(Y/H).         \tag{8}
$$
For the real estimate a negative product is harmless. Remove zero exponents and insert $1^1$ before the last base if needed. We may combine powers of the same prime.

These are the weighted versions of Matveev's and Yu's bounds as stated by Y. Bugeaud, [*On the digital representation of integers with bounded prime factors*, Theorems 2.2 and 2.3](https://arxiv.org/pdf/1609.07926#page=4). For the deduction see [the weighted estimates, (28)–(30)](smooth-shift-runs.md#71-weighted-logarithmic-forms). Briefly, write $Q=\prod_{i<n} H_i$. If $H>Y$ or $QH>Y/2$, the height bound for $\Pi-1$ suffices. Otherwise in the real bound the weighted parameter is at most $Y/H$. In the estimate at two use the parameter $B=Y$, $B_n=1$, $\delta=QH/Y\le1/2$ there. The second term $\delta B/B_n$ is $QH$, and the first term costs $QH$ times $O(n^2+\ln(Y/H))$ before the prefactor. The valuation condition on the last exponent holds since it is one. This gives (8) with an absolute exponential base. We use that $V\Psi(Y/V)$ is nondecreasing in $V>0$, and that multiplying $Y$ by any fixed positive constant changes $\Psi(Y/V)$ by a bounded factor.

## 2. The positions in a prefix

Let $x_1=x,\ x_{k+1}=y$ and let $x_i$ be the odd source of run $i$. Define
$$
    A_i=\sum_{j\le i}a_j,\quad S_i=A_i+B_i,\quad
       A_0=B_0=S_0=0,\quad L_i=S_{i-1}+a_i .
$$
The scalar $A$ in (4) has no subscript. Successive odd steps satisfy $2(Tz+1)=3(z+1)$. Hence
$$
     3^{a_i}(x_i+1)=2^{a_i}(1+2^{b_i}x_{i+1}),\qquad
                      3\nmid x_{i+1}.
$$
Iteration gives the identity
$$
   3^d(x+1)-\sum_{i=1}^k2^{L_i}3^{d-A_i}
             +\sum_{i=1}^{k-1}2^{S_i}3^{d-A_i}=2^t y.            \tag{9}
$$
Call the $2k-1$ terms displayed in the two sums ordinary terms, with signs as in (9), at positions $L_i$ and $S_i$ respectively. Two properties will be used.

* Ordinary positions increase strictly. Between any two the increase of the corresponding index $A_i$ is nonnegative and is at most the difference of their positions.
* At every integer cut $L_i<v\le S_i$, the sum on the left of (9) of terms of position strictly below $v$, after expanding $x+1$ as in (4), is nonzero. In fact the ordinary term at $L_i$ has strictly smallest order at three, namely $d-A_i$. Earlier ordinary terms have strictly larger orders, and every input term has order at least $d$.

First absorb any power of two in $A$ into all $p_j$, so that the scalar is odd. This only decreases the parameter in (5). The incoming terms are at the resulting positions $p_j$ with coefficients $3^d A c_j$ and, for $D\ne0$, position zero with coefficient $3^d D$. Positions are labels for explicit powers of two. We do not require odd coefficients.

### 2.1. A bound across one gap

Fix $i$ and consider only positions $<S_i$, followed by a sentinel at $S_i$. For every pair of consecutive distinct positions $P<P'$ in this list, the prefix through $P$ is divisible by $2^{P'}$ by (9). At any position at which this prefix is zero, discard it for all subsequent gaps. Thus when a prefix is nonzero it is enough to sum from the first position $P_0$ after the latest such discard, or from the first position overall.

Suppose this prefix is nonzero. Let $A_h$ be the last ordinary index in the portion from $P_0$ to $P$, or $A_0=0$ if there is no ordinary term. After dividing by $2^{P_0}3^{d-A_h}$ the sum has the form
$$
                 3^{A_h} A C_0+E,\qquad
                 C_0=\sum_{P_0\le p_j\le P} c_j2^{p_j-P_0}.
$$
Here $E$ includes the ordinary terms with signs and, if the term $D$ is present in this portion, also $3^{A_h}D$. Its presence implies $P_0=0$. With $l=P-P_0$ we have
$$
        |C_0|\le\Sigma\,2^l,\qquad
        |E|\le (3+|D|)3^l.                                      \tag{10}
$$
For an ordinary term at position $p$ the remaining exponent at three is at most $P-p$, by the first property following (9). Bound the ordinary contribution by $\sum_{j=0}^l2^j3^{l-j}<3^{l+1}$. When $P_0=0$ we also have $A_h\le P$.

If $C_0 E\ne0$, apply (8) to
$$
                         \Pi=-3^{A_h} A C_0/E.
$$
It is different from one. The bases before the last are primes in $S$ with weighted exponents $O(d+\log A)$, and the last base is $-u C_0/E$, of height $O(V+l)$. The order of $E$ at two is $O(V+l)$ as well. Hence, increasing the absolute base in $M$,
$$
       V+P'-P_0\le M\Psi((d+\log A)/V)(V+P-P_0).                 \tag{11}
$$
Indeed the left exponent $P'-P_0$ is at most the order at two of $3^{A_h} A C_0+E$. If one of $C_0,E$ vanishes we have the stronger bound $P'-P_0\le C_2(V+l)$ directly from (10) and oddness of $A$. In particular, if the first position of this portion contains just one term, that first gap costs at most $C_3 V$, with no logarithmic factor.


### 2.2. Counting the gaps

There are at most
$$
                       N_i=s+2i-\iota
$$
terms before the sentinel, counted **with** multiplicities. This counts $2i-1$ ordinary terms, at most $s$ terms from the binary expansion and possibly the term $D$.

Partition the gaps whose prefix sums are nonzero into maximal consecutive strings. For a string of $e$ gaps use the position at its beginning as $P_0$ throughout. If that position contains a single term, the first gap costs $O(V)$ by Section 2.1 and $e-1\le N_i-1$ gaps remain. If it contains at least two terms, $e\le N_i-1$ by the multiplicity count. In either case iteration of (11) bounds the total length of the string by
$$
                 C_4 V[M\Psi((d+\log A)/V)]^{N_i-1}.
$$
Every interval $[L_j,S_j)$ for $1\le j\le i$ is covered by these strings. Indeed, each gap in that interval has nonzero prefix sum by the second property following (9). There are at most $N_i$ strings and $N_i\ge2$. Increasing the absolute base in $M$ absorbs $C_4N_i$, proving (5). No assumption on cancellations among the input terms is needed.

## 3. A reverse estimate for the leading terms

Let $A_{\rm odd}=A/2^{\nu_2 A}$ refer to the original multiplier and put
$$
             Y=d+\log A_{\rm odd},\qquad
             V_* = 1+\log\Sigma+\log u+\log y.
$$
For $0\le i\le k$ and every $V\ge V_*$ we claim
$$
 \min\left\{\log\frac{x}{1+|D|},\
                      \min_{1\le h\le i+1}\log x_h\right\}
   \le 2V[M\Psi(Y/V)]^{s-1+k-i}.                                  \tag{12}
$$
In particular the case $i=0$ bounds the accuracy of approximation independently of the height of the error. The parameter in the logarithmic factor counts odd steps and the size of the odd multiplier. Very long powers of two in (4) do not have to enter it.

### 3.1. Normalization

If $|D|\ge x/2$ the first entry of the minimum is at most one. Otherwise, with the convention of absorbing the power of two into the positions, we have $A=A_{\rm odd}$ and
$$
                 Z=(x+1-D)/A\in\mathbb Z_{>0},\qquad AZ\le3x.
$$
Let $p=\lfloor\log Z\rfloor$. If there are terms at positions $\ge p$, combine all of them into one at $p$. The new coefficient has modulus at most $2+\Sigma$, by subtracting the terms below $p$ from $Z$ and dividing by $2^p$. Merge equal positions and remove zero terms and zero subsums until none remain. Relabel the resulting list as
$$
  Z=\sum_{j=1}^{s'} c'_j2^{p_j},\quad
   p_1>\cdots>p_{s'}\ge0,\quad 1\le s'\le s,\quad
   \sum_j|c'_j|\le2+2\Sigma,\quad A2^{p_1}\le3x .
$$
In particular every leading sum $z_m=A\sum_{j\le m}c'_j2^{p_j}$ is nonzero.

### 3.2. Comparing one run boundary and one leading sum

Start at $l=k,\ m=1$. At any stage set
$$
                       U=V+p_1-p_m+\log x_{l+1}.
$$
Initially $U\le2V$. While $l>i$ use
$$
                     \Pi=\frac{3^{A_l} z_m}{2^{S_l} x_{l+1}} .
$$
It differs from one since $A_l\ge1$ and $3\nmid x_{l+1}$. We have
$$
                     -\log|1-\Pi|\le M\Psi(Y/V)U.                \tag{13}
$$
Indeed the case $|1-\Pi|\ge1/2$ is immediate. Otherwise $1/2<\Pi<3/2$. Write $J_m=\sum_{j\le m} c'_j2^{p_j-p_m}$. The bases are $2$, the primes of $S$, and $uJ_m/x_{l+1}$ with exponent one. This last base has height $O(U)$. The odd prime exponents times their logarithms are $O(Y)$, and
$$
      |p_m-S_l|
          \le 1+\gamma A_l+\log A+\log |J_m|+\log x_{l+1}
          \ll Y+U
$$
by taking real logarithms. Hence (8) with height parameter a fixed multiple of $U$ gives (13), since $\Psi((Y+U)/U)\ll\Psi(Y/V)$.

By multiplying the step formulas over the first $l$ pairs of runs,
$$
               \frac{2^{S_l}x_{l+1}}{3^{A_l}}
                   =x\prod_v\left(1+\frac1{3v}\right),
$$
where $v$ ranges over their odd inputs with repetitions. The reciprocal of this product of factors differs from one by at most $\sum_v1/(3v)$. Consecutive odd inputs in run $j$ grow by a factor at least $3/2$, so that run contributes at most $1/x_j$. Consequently
$$
       |1-\Pi|\le\frac{1+|D|}{x}
            +\frac{A(2+2\Sigma)2^{p_{m+1}}}{x}
            +\sum_{j=1}^l\frac1{x_j}.                            \tag{14}
$$
Omit the middle term when $m=s'$.

### 3.3. Moving backwards

At least one of the at most $k+2$ terms of (14) is at least $|1-\Pi|/(k+2)$. Since $k\le d\le Y$ and $V\ge1$, we have $\log(k+2)\ll V\Psi(Y/V)$. With $F=M\Psi(Y/V)$, (13) gives one of the following alternatives.

1. We have $\log(x/(1+|D|))\ll F U$. Stop.
2. We have $p_1-p_{m+1}\ll F U$, using $A2^{p_1}\le3x$ and $\log(2+2\Sigma)\ll V$. Increase $m$ by one.
3. Some $j\le l$ has $\log x_j\ll F U$. Replace $l$ by $j-1$.

After either update $U_{\rm new}\ll F U$. On reaching $l\le i$ the second entry in (12) is bounded by $U$. Every call takes place with $l>i$. There are at most $s'-1$ increases in $m$ and at most $k-i$ other calls including any final stop without an update. Starting with $U\le 2V$ and enlarging the absolute base gives (12), also when no calls are made.


## 4. Joining the two estimates

The run formulas imply
$$
 \begin{split}
 x_j&=(2/3)^{a_j}(1+2^{b_j}x_{j+1})-1<2^{b_j}x_{j+1},\\
 a_j&\le \log(x_j+1),\qquad
 x_{j+1}+1\le (3/2)^{a_j}(x_j+1)\le (x_j+1)^\gamma .
 \end{split}
$$
Here $2^{a_j}\mid x_j+1$ since the odd run is followed by an even input. In particular
$$
   \log x\le B_i+\log x_h\quad(1\le h\le i+1),\qquad
   d\le\frac{\gamma^k-1}{\gamma-1}\log(x+1).
$$
Using $2^ty\le4^dx$ and $\gamma-1>1/2$ gives
$$
                         t\le4\gamma^k\log(x+1).                 \tag{15}
$$

Take $V=W$ in (5) and (12). In (5) we can use $A_{\rm odd}$ by the initial absorption of the power of two. The first entry of (12) recovers $\log x$ with an extra cost at most $W$. For the second entry add $B_i$, which is zero for $i=0$. Thus
$$
     \log(x+1)\ll W[M\Psi(Y/W)]^{s-1+\max(2i-\iota,k-i)} .
$$
The minimum of $\max(2i-\iota,k-i)$ over $0\le i\le k$ is $\lceil(2k-\iota)/3\rceil$. Indeed a target integer $e\ge0$ is feasible precisely if $k-e\le(e+\iota)/2$, taking $i=\max(0,k-e)$. Since $r\ge1$ and $k\le2r$, the factor in (15) and absolute constants can be absorbed into $M^r$. We have proved the additional bound
$$
                    t\le W[M\Psi((d+\log A_{\rm odd})/W)]^r.     \tag{16}
$$
If $|D|<x/2$ then $A_{\rm odd}\le3x$ and $x\le2^t y$, giving $Y\ll t+W$ and $\Psi(Y/W)\ll\Psi(t/W)$. If $|D|\ge x/2$, use (15) directly with $\log(x+1)\ll W$. This proves (6).

To invert (6), put $X=t/W$. If $X\ge1$, then $Z=X^{1/r}$ satisfies $Z\le Mr(1+\ln Z)$. The function $Z/(1+\ln Z)$ is increasing for $Z\ge1$ and at $4Mr\ln(4Mr)$ it is at least $Mr$. Hence $Z\le4Mr\ln(4Mr)$. For $X<1$ the conclusion (7) is immediate.

## 5. Consequences for sparse inputs

Taking $A=1,\ D=0,\ c_j=\pm1,\ S=\{3\}$ gives (1) by (5). For $y=1$, (16) gives (2) even with $\ln(3d)$ in place of $\ln(3t)$. More generally, if $S$ is fixed and $W\le t^{1-\delta}$ for any fixed $0<\delta\le1$, (6) implies
$$
              s-1+\left\lceil\frac{2k-\iota}{3}\right\rceil
               \ge(\delta-o(1))\frac{\ln t}{\ln\ln t} .
$$
Indeed $\ln(M\Psi(t/W))\le \ln\ln t+O_S(1)$ for large $t$. For $y=1$ and a signed expansion of $x+1$, either $s\ge\ln t$ or $\ln W=o(\ln t)$, giving the leading coefficient one in (3). An odd $x$ has $\operatorname{wt}_2(x+1)\le\operatorname{wt}_2(x)$, since adding one removes at least one trailing one. If $x$ has $j$ maximal runs of ones in its own binary expansion, each run is a difference of two powers of two. The low end of the last run gives $-1$ and cancels the shift $+1$. Thus one can also use $s\le2j-1$. In particular bounded binary run count in the start forces $k\ge(3/2-o(1))\ln t/\ln\ln t$ at first visits.

For fixed $k,s,S$ and bounded $\Sigma,u,|D|,y$, (7) bounds $t$ effectively, and $x\le2^t y$ then bounds the start. This argument allows arbitrary sizes of the exponents of primes in $S\cup\{2\}$ in the multiplier and arbitrary binary positions in the expansion. It is an exclusion for paths with the displayed structure. No bound on the number of parity runs for a general start, or on the time to reach 1 from a general start, is assumed.

## References

* Y. Bugeaud, [*On the digital representation of integers with bounded prime factors*](https://arxiv.org/abs/1609.07926), Theorems 2.2 and 2.3.
* E. M. Matveev, [*An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II*](https://doi.org/10.1070/IM2000v064n06ABEH000314).
* K. Yu, [*$p$-adic logarithmic forms and group varieties III*](https://doi.org/10.1515/forum.2007.009).
* [Prime factors and repeated parity words in a first visit to 1](smooth-shift-runs.md), Sections 5 and 7.

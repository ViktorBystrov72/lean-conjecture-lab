# Prime factors and repeated parity words in a first visit to 1

This note uses the published estimates for linear forms in logarithms of Yu and Matveev. All its bounds are unconditional and effective. For a first visit to 1 with a fixed number of odd runs, the part of the shifted start $x+1$ outside any fixed set of primes has logarithm at least a positive multiple of the total time, up to an additive constant. Prime factors here are counted with multiplicities. A second version allows repeated words whose lengths grow.

Use $T(2n)=n$ and $T(2n+1)=3n+2$. Suppose the input parities in $t\ge1$ shortcut steps from an integer $x>0$ have a description

$$
 w_1^{n_1}\cdots w_K^{n_K},\qquad
 1\le p_i=|w_i|\le L,\quad n_i\ge1.
$$

The exponents are positive integers. We assume $1\le L\le t$, as one can use the actual maximum word length. The description need not be minimal. Each copy of $w_i$ with $j_i$ ones has the affine formula $2^{p_i}T^{p_i}X=3^{j_i}X+c_i$ on its parity class. Define the rational shifts

$$
 \beta_i=\frac{c_i}{3^{j_i}-2^{p_i}} .
$$

In particular the one-letter words $1$ and $0$ have shifts $1$ and $0$, respectively.

## Results

Choose $\beta$ either an integer with $|\beta|\le 3^L$ or the first shift $\beta_1$. Require $x+\beta\ne0$. Let $S$ be any finite set of odd primes containing 3. Define

$$
 s=|S|,\qquad
 u=\prod_{\substack{p\notin S\\p>2}}p^{\max(0,\nu_p(x+\beta))},
 \qquad
 \iota=\mathbf 1_{\{\beta=\beta_1\}},\qquad
 P_\beta=\begin{cases}1&\beta\in\mathbb Z,\\p_1&\beta\notin\mathbb Z.\end{cases}
$$

Thus $u$ is the part of the numerator outside $S\cup\{2\}$, with multiplicities. It may have arbitrary prime factors. With one effectively computable absolute constant $C>1$ put

$$
 D_S(y)= C^s\left(\prod_{p\in S}\log p\right)\log(3y),\qquad y\ge1.
$$

**Theorem 1 (arbitrary endpoint).** Assume that for each block the first copy changes its source. Then

$$
 t\le \nu_2(x+\beta)
 +(L+\log u)\,D_S(1+L+\log x)^{K-\iota}. \tag{1}
$$

If $K=\iota=1$ one can omit the second term. In particular, for fixed $L,S$ and $u=1$, for any fixed $\epsilon>0$ the following conclusion holds uniformly for

$$
 K\le(1-\epsilon)\frac{\log\log x}{\log\log\log x}
$$

as $x\to\infty$. The segment either contains a return within a word length or satisfies $t\le\log_2 x+o(\log x)$ effectively. For $\beta=0$ and odd $x$ this improves to $t=o(\log x)$ in the absence of such a return. The unrestricted fixed-$K,L$ estimate from [the subspace theorem](sparse-blocks.md) has no prime restriction but does not give an effective constant by that argument.

**Theorem 2 (first visit).** If $x>1$ is odd and the visit to 1 at time $t$ is the first, then

$$
 \begin{aligned}
 D&=D_S(t),\qquad r_i=\max(1,K-i-\iota)\quad (i=1,2),\\
 t&\le P_\beta\min\left\{(L+\log u)D^{r_1},
                 (L+\log u)D^{r_2}+L^2 D\right\}.
 \end{aligned} \tag{2}
$$

In particular for any fixed $S$ and any fixed $0<\delta\le1$, if $\beta$ is an integer as above, $u=1$ and $L\le t^{1-\delta}$, every description of the indicated kind has

$$
 K\ge(\delta-o(1))\frac{\log t}{\log\log t}.
$$

This holds separately for $x$, $x-1$ and $x+1$ supported on $S\cup\{2\}$. The same estimate holds if $L+\log u\le t^{1-\delta}$. For fixed $L,S,K$ and a fixed upper bound on $u$, there are effectively only finitely many such first visits. All statements are about paths that reach 1.

**Theorem 3 (odd runs).** For a first visit from an odd $x>1$ with $k$ maximal odd runs, write $a=\nu_2(x+1)$ and $q=(x+1)/2^a$. Then

$$
 t\le (1+\log u)\,D_S(t)^{r(k)},\qquad
 r(k)=\left\lceil\frac{2k-1}{3}\right\rceil,\qquad u=\prod_{\substack{p>2\\p\notin S}}p^{\nu_p(q)}. \tag{3}
$$

For fixed $S,k$ the weighted logarithmic estimates in Section 7 strengthen (3) to $\log u\ge c_{S,k}t-1$ with $c_{S,k}>0$ computable. When $S$ is fixed and $u=1$ one must have $k\ge(3/2-o(1))\log t/\log\log t$. For fixed $k$ one also gets, as $t\to\infty$,

$$
 \log\operatorname{rad}(3q)\ge
 \left(\frac1{r(k)}-o(1)\right)
 \frac{\log t\,\log\log t}{\log\log\log t},
 \qquad
 P^+(x+1)\ge
 \left(\frac1{r(k)}-o(1)\right)
 \frac{\log t\,\log\log t}{\log\log\log t}, \tag{4}
$$

where $P^+$ denotes the greatest prime divisor. The bounds in (3) and (4) have different uses. The former retains prime multiplicities in $u$, while in the latter the set $S$ is allowed to vary.

Section 5 gives a stronger version for **every** integer $1\le z\le 2x$ close to $x$. For instance, the same lower bound on $k$ with coefficient $3/2$ holds when $x$ or $x-1$ is supported on $S\cup\{2\}$. Even when the distance to such an integer is as large as $x^{1-\delta}$, for fixed $\delta>0$, the argument gives coefficient 1. It estimates the distance by comparing both ends of the word to $z$.

## 1. Logarithmic estimates and height conventions

We use Y. Bugeaud and H. Kaneko, [*On the digital representation of smooth numbers*](https://doi.org/10.1017/S0305004117000640), [Theorem 2.1, equations (2.1)–(2.2), p. 4 of the preprint](https://arxiv.org/pdf/1704.00432#page=4). These are rational forms of the estimates of [E. M. Matveev](https://doi.org/10.1070/IM2000v064n06ABEH000314) and [K. Yu](https://doi.org/10.1515/forum.2007.009), respectively. Bugeaud and Kaneko apply the estimates repeatedly to digits of smooth numbers. Here the sparse terms come from the **input parities** of a shortcut segment. They can have signs and changing powers of 3 in their denominators.

Write $h(r)=\log\max(|a|,|b|)$ for $r=a/b$ in lowest terms, $h(0)=0$. Then $h(rs)\le h(r)+h(s)$, $h(r+s)\le h(r)+h(s)+\log2$ and $h(1/r)=h(r)$ for $r\ne0$. Here and below the constants in $O(\ )$ are effective and absolute unless a dependence is marked.

For nonzero rationals $\alpha_i$, integer exponents $b_i$, $n\ge2$, $B_0=\max(3,|b_1|,\ldots,|b_n|)$ and $\Pi=\prod_{i=1}^n\alpha_i^{b_i}\ne1$, the cited estimates imply

$$
 \max\{-\log|\Pi-1|,\ \nu_2(\Pi-1),\ \nu_3(\Pi-1)\}
 \le C_0^n\log B_0\prod_{i=1}^n\max(1,h(\alpha_i)). \tag{5}
$$

Indeed the factors polynomial in $n$ in those estimates can be bounded by an absolute constant to the power $n$, and the only places needed here are $2,3,\infty$. For a negative product the real bound is immediate. In the applications at a finite prime we can require the bases to be units at that prime, removing equal prime powers beforehand. Trivial factors may be inserted. In applications with the primes in $S$, at most a fixed number of other bases will be used. Constants raised to $s+O(1)$ are absorbed by increasing $C^s$ since $s\ge1$.

## 2. The expansion at all cuts

Write

$$
 \ell_i=p_i n_i,\quad m_i=j_i n_i,\quad
 s_h=\sum_{i\le h}\ell_i,\quad d_h=\sum_{i\le h}m_i,\quad
 s_0=d_0=0,\qquad x_h=T^{s_h}x .
$$

The symbol $s$ without an index denotes $|S|$. The shifts have odd denominators and heights at most $L\log3$. Indeed $c_i$ is a sum of the terms $3^{j_i-r}2^{v_r}$ over the ordered one-positions $0\le v_1<\cdots<v_{j_i}<p_i$. Using $v_r\le p_i-j_i+r-1$ gives $c_i\le 2^{p_i-j_i}(3^{j_i}-2^{j_i})\le3^{p_i}$. Every denominator is also prime to 3, since $j_i=0$ gives $\beta_i=0$ and $j_i>0$ gives $3\nmid 3^{j_i}-2^{p_i}$.

A single copy of a block fixes its source exactly when $x_{i-1}+\beta_i=0$. Otherwise its repetitions give

$$
 2^{\ell_i}(x_i+\beta_i)=3^{m_i}(x_{i-1}+\beta_i)\ne0 . \tag{6}
$$

For the first visit hypothesis the nonvanishing is automatic. For Theorem 1 it is an assumption. Put $\beta_0=\beta$, $X=x+\beta$ and

$$
 Z_h=\frac{2^{s_h}}{3^{d_h}}(x_h+\beta_h)
     = X+\sum_{i=1}^h(\beta_i-\beta_{i-1})\frac{2^{s_{i-1}}}{3^{d_{i-1}}}.
 \tag{7}
$$

The sum telescopes by (6), including $Z_0=X$. Every $Z_h\ne0$ and $\nu_2 Z_h\ge s_h$. We allow exact cancellation of the sum added to $X$. Let $j$ be the **last** index in $0,\ldots,K$ with $Z_j=X$. Then

$$
 j\ge\iota,\qquad s_j\le e:=\nu_2 X\le\log_2 x+O(L). \tag{8}
$$

The upper bound on $e$ uses the size of the numerator of $X$. If $j=K$ the segment already satisfies $t\le e$.

For $h\ge j$ write $v_h=s_h-s_j$, $w_h=d_h-d_j$, $X_* =3^{d_j}2^{-s_j}X$. For $h>j$ the nonzero difference

$$
 A_h=\sum_{i=j+1}^h(\beta_i-\beta_{i-1})2^{v_{i-1}}3^{-w_{i-1}}
$$

satisfies

$$
 X_*+A_h=2^{v_h}3^{-w_h}(x_h+\beta_h)\ne0,\qquad
 h(A_h)\ll L+v_{h-1}. \tag{9}
$$

In the height estimate, first give the coefficients a common denominator by multiplying the reduced denominators of $\beta_j,\ldots,\beta_h$. The sum of the lengths of all the intervening words is at most $v_{h-1}$, because $p_i\le\ell_i$. The two end shifts contribute $O(L)$ to the logarithm of that denominator. The extra factor $3^{w_{h-1}}$ suffices for all powers of 3. The absolute size of the sum is at most $(h-j)2\cdot3^L 2^{v_{h-1}}$, with $h-j\le1+v_{h-1}$. This proves the bound, which has no factor $L$ multiplying $v_{h-1}$.

## 3. Forward cuts via the prime 2

For any $h>j$ we have

$$
 v_h\le \nu_2(X_*+A_h).
$$

If the orders of $X_*$ and $A_h$ differ, the right side is at most $\nu_2 A_h\ll L+v_{h-1}$. Otherwise write

$$
 X_*= 2^{e-s_j}\rho\prod_{p\in S}p^{b_p},\qquad
 \rho=\frac{\pm u}{\operatorname{den}(X)},\qquad
 h(\rho)\le\log u+L\log3 ,
$$

where $\operatorname{den}(X)$ denotes the positive reduced denominator of $X$. The nonnegative exponents $b_p$ are at most $O(1+L+\log x)$ by (8). The order of $A_h$ is $e-s_j$, so $A_h/2^{e-s_j}$ is an odd unit of height at most $h(A_h)$. Apply (5) at 2 to

$$
 \Pi=-X_*/A_h
 =\frac{-\rho}{A_h/2^{e-s_j}}\prod_{p\in S}p^{b_p}\ne1 .
$$

The quotient preceding the product is a **single** base with exponent 1. This keeps its height additive in $L,\log u,v_{h-1}$. Including the cost of $\nu_2 A_h$ gives

$$
 v_h \le C_1^s \left(\prod_{p\in S}\log p\right)
 \log(3(1+L+\log x))\,(L+\log u+v_{h-1}). \tag{10}
$$

Enlarge the absolute base of the exponential in $s$ to absorb the additional 1 when estimating $L+\log u+v_h$. Iteration from $v_j=0$ proves (1) by (8). For the stated asymptotic, with $L,S$ fixed the logarithm of the factor $D_S(1+L+\log x)$ is $\log\log\log x+O_{S,L}(1)$. Thus its $K$th power is $o(\log x)$ in the indicated range.

## 4. Saving the last two cuts

In this section $x_K=1$ at a first visit. In particular $x<2^t$ by the affine formula, so the logarithmic factor in (10) is $O(\log(3t))$. We show that only the cuts through $K-2$ need the iteration in (10).

### 4.1. Odd steps in the last two blocks

The final block in (6) gives

$$
 m_K\le\nu_3(1+\beta_K)\ll L,
$$

since the shifts have denominators prime to 3 and $1+\beta_K\ne0$. For $K\ge2$ use (6) on the preceding block:

$$
 m_{K-1}\le\nu_3(x_{K-1}+\beta_{K-1}),\qquad
 x_{K-1}+\beta_{K-1}
 =2^{\ell_K}3^{-m_K}(1+\beta_K)+\beta_{K-1}-\beta_K .
$$

If the difference of shifts vanishes or the two summands have different orders at 3, the right-hand order is $O(L)$. In the equal-order case the rational number

$$
 \alpha=-\frac{3^{-m_K}(1+\beta_K)}{\beta_{K-1}-\beta_K}
$$

is a unit at 3 and has height $O(L)$. We have $\alpha 2^{\ell_K}\ne1$ by (6) for the preceding block. Applying (5) to these two bases and accounting for the order of the shift difference gives

$$
 m_{K-1}+m_K\ll L\log(3t). \tag{11}
$$

### 4.2. The final real estimate

Suppose $j<K$ and put $b=\max(j,K-2)$, so that $v_b=0$ if $b=j$. At an index $h>j$ take

$$
 \Pi=\frac{3^{w_h}X_*}{2^{v_h}(x_h+\beta_h)}\ne1,\qquad
 |1-\Pi|=\frac{3^{w_h}|A_h|}{2^{v_h}|x_h+\beta_h|}.
$$

The bases are 2, the primes of $S$, and the single quotient $\rho/(x_h+\beta_h)$. The exponents are $O(t)$ by (8) and $L\le t$. Thus (5) gives, with $D_0$ of the form $D_S(t)$ for some initial absolute base,

$$
 v_h\log2\le w_h\log3+\log|A_h|
       +D_0\big(L+\log u+h(x_h+\beta_h)\big). \tag{12}
$$

Here $h(\cdot)$ denotes rational height, while a bare $h$ is a cut index. In particular $\log|A_h|\le v_{h-1}\log2+O(L+\log(3t))$. If the last difference of shifts in $A_h$ is zero, the same upper bound uses $v_{h-2}$ instead, since $A_h\ne0$ ensures an earlier summand.

For $h=K$, $h(x_K+\beta_K)\ll L$ and $w_K\le v_{K-1}+O(L)$. We conclude

$$
 v_K\ll v_{K-1}+D_0(L+\log u). \tag{13}
$$

Combining with (10) through $K-1$ gives the first bound for the part $t-s_j$ in (2). We next prove

$$
 v_K\ll v_b+D_0(L^2+\log u). \tag{14}
$$

If $K-1=j$, (13) suffices. Otherwise $b=K-2$ and by (11),
$w_K\le v_b+O(L\log(3t))$. There are three cases.

* If $j_{K-1}>0$, then $\ell_{K-1}\le Lm_{K-1}\ll L^2\log(3t)$. Hence (13) proves (14).
* If $j_{K-1}=j_K=0$, then $\beta_{K-1}=\beta_K=0$. Use (12) at $K$ with the improved bound on $A_K$ using $v_b$.
* If $j_{K-1}=0$ and $j_K>0$, then $\ell_K\le Lm_K\ll L^2$. Thus $x_{K-1}\le2^{\ell_K}$ by the affine formula. Apply (12) at $K-1$, where $w_{K-1}=w_b\le v_b$ and $h(x_{K-1}+\beta_{K-1})\ll L^2$. This yields (14) on adding $\ell_K$.

This explains the extra $L^2D$ in the second estimate. Iterating (10) through $b$ now gives

$$
 t-s_j\ll \min\{(L+\log u)D_0^{r_1},\
       (L+\log u)D_0^{r_2}+L^2D_0\}, \tag{15}
$$

with an enlarged absolute base in $D_0$. Indeed $j\ge\iota$ and $b-j=\max(0,K-2-j)$. If $j=K$ the left side is zero and no real estimate is needed.


### 4.3. The initial part

For a first visit, $d=d_K$ satisfies

$$
 d\log_2 3\le t-\log_2 x\le t-s_j+O(L) \tag{16}
$$

by the positive affine formula and (8). It remains to bound $s_j$ in terms of $d$.

For $\beta=0$ we have $s_j=0$ since $x$ is odd. For a nonzero integer $\beta$, $x$ and $-\beta$ have identical first $s_j$ input parities since $x\equiv-\beta\bmod2^{s_j}$. This uses only the fact that one step on congruent integers reduces the power of 2 in the congruence by at most one. No nonzero integer can reach zero, as its only integer preimage is zero. At each odd step from a nonzero integer $z$ one has $|3z+1|\le4|z|$. Hence

$$
 2^{s_j}\le 2^{s_j}|T^{s_j}(-\beta)|\le4^d|\beta|,
 \qquad s_j\le 2d+O(L).
$$

If $\beta$ is not integral, it is the first shift. The rational number $-\beta_1$ has odd denominator and has the periodic parity sequence $w_1^\infty$. Indeed the affine formula for a prescribed word of length $p$ has $2$-integral output exactly on the corresponding residue class modulo $2^p$ among rationals with odd denominator. The congruence $3^j z+c\equiv0\bmod 2^p$ first forces the initial bit by reduction modulo 2, and one divides out the first step and inducts. Applying this to the fixed point of the affine formula gives the assertion. The congruence in (8) makes the first $s_j$ parities of $x$ agree with this periodic sequence. Its first bit is 1, so $d\ge\lfloor s_j/p_1\rfloor$.

In all cases $s_j\ll P_\beta(d+L)$. Combining (15)–(16) and enlarging the absolute base of $D_S$ proves (2). Taking $L=1$ and the individual bits of the successive maximal runs as words gives the exponent $\max(1,2k-3)$ in place of $r(k)$ in (3). A better exponent for many runs follows by going in both directions.

## 5. Meeting the forward and backward estimates

For this section write the parity word as

$$
 1^{a_1}0^{b_1}\cdots 1^{a_k}0^{b_k},\qquad a_i,b_i\ge1 .
$$

Use $y_i$ for the odd sources, $y_1=x$, $y_{k+1}=1$. In the notation of Section 2, $K=2k$, $L=1$, $x_{2i}=y_{i+1}$, $s_{2i}=\sum_{l\le i}(a_l+b_l)$ and $d_{2i}=\sum_{l\le i}a_l$. Let $B_i=\sum_{l\le i}b_l$, $B_0=0$, and $\gamma=\log_2 3$.

For every $i$,

$$
 3^{a_i}\frac{y_i+1}{2^{a_i}}=1+2^{b_i}y_{i+1},\qquad
 3\nmid y_{i+1},\qquad y_i<2^{b_i}y_{i+1}.
$$

Moreover $a_i\le\log_2(y_i+1)$ and $y_{i+1}+1\le (3/2)^{a_i}(y_i+1)\le (y_i+1)^\gamma$. Thus $d\le(\gamma^k-1)\log_2(x+1)/(\gamma-1)$. Using $2^t\le4^d x$ and $\gamma-1>1/2$ gives

$$
 \log x\le B_i\log2+\log y_h\quad(1\le h\le i+1),\qquad
 t\le4\gamma^k\log_2(x+1). \tag{17}
$$

Fix an integer $1\le z\le2x$, set $\beta=z-x$, $\Delta=\max(1,|\beta|)$ and take $u$ to be the part of $z$ outside $S\cup\{2\}$. No size restriction such as $|\beta|\le3$ will be needed. With $D=D_S(t)$ and an enlarged absolute base, we prove for each $0\le i\le k$ that

$$
 \log x\le
 \log\Delta+(1+\log u)D^{k-i}
 +\begin{cases}
 0,&i=0,\\
 (1+\log u+\log\Delta)D^{2i-\mathbf 1_{\{\beta=1\}}},&i\ge1 .
 \end{cases} \tag{18}
$$

In particular $\log(x/\Delta)\le(1+\log u)D^k$. For fixed $k,S$ and $u=1$ this excludes the entire interval $|x-z|\le x\exp(-2D^k)$ once $\log x>2D^k$. This applies also to centers $z$ with a large power of 2, which need not be odd.

### 5.1. From the end towards smaller indices

For $1\le l\le k$ let

$$
 \Pi_l=\frac{3^{d_{2l}}z}{2^{s_{2l}}y_{l+1}} .
$$

It differs from 1 by the order at 3, since $d_{2l}\ge1$ and $3\nmid y_{l+1}$. Apply (5) at infinity, using the bases 2, the primes in $S$, and the single rational base $u/y_{l+1}$. All exponents are $O(t)$ since $z\le2x<2^{t+1}$. Thus

$$
 -\log|1-\Pi_l|\le D_0(1+\log u+\log y_{l+1}). \tag{19}
$$

On the other hand $2^{s_{2l}}y_{l+1}/3^{d_{2l}}$ is $x$ times the product of $1+1/(3v)$ over the odd inputs $v$ through run $l$. The reciprocal of the product lies between 0 and 1 and differs from 1 by at most the sum of the $1/(3v)$. The odd inputs in run $h$ grow by a factor of at least $3/2$ on consecutive steps, so this sum is at most $1/y_h$ for that run. Consequently

$$
 |1-\Pi_l|\le\Delta/x+\sum_{h=1}^l 1/y_h .
$$

At least one of the $l+1$ terms is at least $|1-\Pi_l|/(l+1)$. Absorb $\log(l+1)\le\log(3t)$ into (19). Thus **either** $\log(x/\Delta)$ **or** some $\log y_h$ with $h\le l$ is at most $D_0(1+\log u+\log y_{l+1})$ for a larger absolute base.

Start at $y_{k+1}=1$. If the first alternative occurs, stop. Otherwise use the selected smaller index as the new endpoint. Stop also on first reaching any $y_h$ with $h\le i+1$. There are at most $k-i$ applications. By enlarging the absolute base to absorb the geometric sum, we obtain

$$
 \log(x/\Delta)\le(1+\log u)D^{k-i}\quad\text{or}\quad
 \log y_h\le(1+\log u)D^{k-i}\quad\text{for some }h\le i+1 . \tag{20}
$$

For $i=k$ the second alternative already holds at the initial endpoint. For $i=0$ this proves (18).

### 5.2. From the beginning through $i$ zero runs

Assume $1\le i\le k$ and use the cuts of Section 2 only through $2i$. Now $X=z$ and the shifts at the successive blocks are $1,0,1,0,\ldots$. As before let $j$ be the last index up to $2i$ with $Z_j=X$. A positive even $j=2l$ is impossible since it would imply $3^{d_{2l}}z=2^{s_{2l}}y_{l+1}$. If $\beta=1$ then $j=1$, since $s_1=\nu_2 z$ and $s_j\le\nu_2 z$.

For general $\beta$ the proof of (10) gives

$$
 s_{2i}-s_j\le (1+\log u+\log\Delta)\,D_0^{2i-j}. \tag{21}
$$

Indeed $z\le2x$ bounds all exponents by $O(t)$ and the only change in (9) is a possible initial shift of height $\log\Delta$ when $j=0$. In case $j>0$ the subsequent shifts are just 1 and 0.

If $j=0$ no earlier zero steps have to be charged. If $j=2r-1$, then $T^{s_j}(-\beta)=-1$. To see this, the two starts $x$ and $-\beta$ are congruent modulo $2^{s_j}$. They have the same input parities up to that time. Their final values differ by $3^{d_j}z/2^{s_j}=x_j+1$ by (7). This requires $\beta>0$. In the negative integer trajectory the first $r-1$ odd runs cannot start at $-1$, a fixed point incompatible with an ensuing zero. At a negative odd start $-Y\ne-1$ a run has length at most $\log_2(Y-1)$, since $2^{a_l}\mid 1-Y$. In an odd step the absolute value grows by at most a factor of $3/2$ and each zero step halves it. Thus successive absolute starts are at most the preceding ones raised to $\gamma$, and

$$
 B_{r-1}\log2\le \log\beta+\log(3/2)\sum_{l<r} a_l
 \le\gamma^{r-1}\log\beta .
$$

For $\beta=1$ there are no such earlier zero runs. For $\beta\ne1$ we can absorb the bound into $(1+\log u+\log\Delta)D^{2i}$ by enlarging the absolute base. In all cases (21) yields

$$
 B_i\log2\le (1+\log u+\log\Delta)\,D^{2i-\mathbf 1_{\{\beta=1\}}}.
$$

Together with (17) and (20) this proves (18).

### 5.3. Choosing the meeting point

For $\beta=1$ choose an integer $1\le i\le k$ minimizing $\max(2i-1,k-i)$. The minimum is $\lceil(2k-1)/3\rceil$, as follows by requiring $k-r\le i\le(r+1)/2$. Combining (17) and (18) proves (3) since $4\gamma^k$ and the fixed numerical factors can be absorbed into the base raised to $r(k)$, with $k\le 2r(k)$.

For any other $\beta$ use the minimum $\lceil 2k/3\rceil$ of $\max(2i,k-i)$. We obtain

$$
 t\le (1+\log u+\log\Delta)\,D^{\lceil2k/3\rceil}. \tag{22}
$$

This gives the same leading lower bound on $k$ as in Theorem 3 when $u,\Delta,S$ are bounded. If only $\Delta\le x^{1-\delta}$ with fixed $\delta>0$ and $u,S$ bounded, the $i=0$ case of (18) gives $\delta\log x\le(1+\log u)D^k$. Combining with (17) and taking logarithms gives $k\ge(1-o(1))\log t/\log\log t$.

## 6. Consequences with growing parameters

For fixed $S$, $\log D_S(t)=\log\log t+O_S(1)$. If $P_\beta=1$ and $L+\log u\le t^{1-\delta}$, the first bound in (2) therefore implies
$\delta\log t\le\max(1,K-1-\iota)(\log\log t+O_S(1))$. This gives the lower bound on $K$ in Theorem 2. For fixed $L,S,K,u$ the right side of (2) is a bounded constant times a fixed power of $\log(3t)$, giving an effective upper bound on $t$. By $x<2^t$ this gives an effective finite search.

To prove (4) take $S$ to be the prime divisors of $3q$, so $u=1$. Put $R=\log\operatorname{rad}(3q)=\sum_{p\in S}\log p$. By (3) and the arithmetic–geometric mean inequality,

$$
 \frac{\log t}{r(k)}
 \le \log\log(3t)+s\log C+s\log(R/s). \tag{23}
$$

For fixed $k$ this first forces $R\to\infty$. The bound $R\ge\log(s!)$ implies
$s\le(1+o(1))R/\log R$, for example by integration of $\log z$ and inversion of $s\log s-s$. The function $z\log(CR/z)$ is increasing up to that bound for large $R$. Consequently

$$
 (1/r(k)-o(1))\log t
 \le (1+o(1))\,R\frac{\log\log R}{\log R}.
$$

The function on the right without the error is eventually increasing. Substitution of $R=c\,\log t\,\log\log t/\log\log\log t$ gives $(c+o(1))\log t$. This proves the first bound in (4). With $P=P^+(3q)$ we have $R\le\sum_{p\le P}\log p=(1+o(1))P$ by the prime number theorem. Since $P\to\infty$ we eventually have $P=P^+(x+1)$, proving the second bound. One may use [Dusart's explicit estimates for the Chebyshev function](https://doi.org/10.1007/s11139-016-9839-4) for effectiveness in this last asymptotic.

The first-visit condition enters through the small final height in Section 4 and nonvanishing in (6). This approach does not bound the first-visit time for arbitrary starts without information about a parity description or the arithmetic of a shift. A different [conditional result on simple prime divisors](run-prime-support.md) gives a linear lower bound for the sum of the logarithms of primes appearing exactly once, using the effective truncated Vojta statement for each fixed number of runs.


## 7. A linear lower bound for the part outside a fixed set of primes

The size of the last base in a logarithmic form can be used in the **denominator** of its logarithmic factor. Put
$$
 M=M_S=C^s\prod_{p\in S}\log p,\qquad
 \Psi(v)=1+\log^+ v,\quad \log^+ v=\max(0,\log v)\quad(v>0)
$$
with a sufficiently large effective absolute $C$. Constants in this section can all be accommodated by one such choice.

**Theorem 4.** The following weighted estimates hold.

1. In Theorem 1 put $Y=1+L+\log x$ and $W=L+\log u$. Then
   $$
   t\le\nu_2(x+\beta)+W[M\Psi(Y/W)]^{K-\iota}. \tag{24}
   $$
   If $K=\iota=1$ one can omit the second term.
2. In Theorem 2 put $W=L+\log u$ and $r=r_1$. Then
   $$
   t\le P_\beta W[M\Psi(t/W)]^r. \tag{25}
   $$
3. With the odd runs and any integer $1\le z\le2x$ of Section 5, let $u$ be the part of $z$ outside $S\cup\{2\}$ and $\Delta=\max(1,|z-x|)$. Then
   $$
   \begin{aligned}
   \log(x/\Delta)&\le W_0[M\Psi(t/W_0)]^k,\qquad W_0=1+\log u,\\
   t&\le W[M\Psi(t/W)]^r,\qquad W=W_0+\log\Delta,\qquad
   r=\left\lceil\frac{2k-\mathbf 1_{\{z=x+1\}}}{3}\right\rceil .
   \end{aligned} \tag{26}
   $$

In (25) for integer $\beta$, and in the second line of (26), we obtain
$$
 W\ge c(S,r)t,\qquad c(S,r)=(4Mr\log(4Mr))^{-r}. \tag{27}
$$

In particular, at fixed $K,S$ for integer $\beta$ the first-visit bound forces $L+\log u\gg_{K,S}t$. If $u=1$, even words of length $o(t)$ cannot give such a description with bounded $K$. For $z=x+1$ formula (27) yields
$$
 \sum_{p\notin S\cup\{2\}}\nu_p(x+1)\log p\ge c(S,r(k))t-1.
$$
The same argument gives a linear bound on $\log u+\log\Delta$ with the indicated exponent $r$ for every $z$, including $x$ and $x-1$. For an arbitrary endpoint, at fixed $K,S$ with $L+\log u=o(\log x)$, (24) gives $t\le\nu_2(x+\beta)+o(\log x)$. This follows from $\Psi(v)^K/v\to0$ as $v\to\infty$.

### 7.1. Weighted logarithmic forms

We use Y. Bugeaud, [*On the digital representation of integers with bounded prime factors*, Theorems 2.2 and 2.3, pp. 4–5](https://arxiv.org/pdf/1609.07926#page=4), for the versions of Matveev's and Yu's results with an adjustable parameter. We record the deduction because the factors depending on the number of primes matter when this number varies.

For $\Pi=\prod_{i=1}^n\alpha_i^{b_i}\ne1$, take nonzero rational bases, nonzero integer exponents and $n\ge2$. Remove zero exponents and insert a trivial factor $1^1$ before the last base if needed in our applications. Let $H_i\ge\max(1,h(\alpha_i))$, $Q=\prod_{i<n}H_i$, $H=H_n$. Suppose $Y\ge3$ and $|b_i|H_i\le Y$ for all $i$. We have
$$
 -\log|\Pi-1|\le C_2^n Q H\Psi(Y/H). \tag{28}
$$
For $p=2,3$ and $\nu_p b_n\le\min_i\nu_p b_i$ one also has
$$
 \nu_p(\Pi-1)\le C_2^n Q H\Psi(Y/H). \tag{29}
$$
If there is just one base and the extra factor $1^1$ would violate the order condition, the assertion at $p$ is used here only when $\nu_p b_n=0$.

For (28), a negative product is immediate. Otherwise replace the bases by their absolute values. In Theorem 2.2 the parameter is
$\max(1,\max_i|b_i|H_i/H)\le\max(1,Y/H)$ upon taking $\log A_i=H_i$. This gives (28). For (29) the case $QH>Y/2$ follows from
$$
 \nu_p(\Pi-1)\log p\le h(\Pi-1)\le nY+\log2.
$$
Otherwise use Theorem 2.3 with $B=Y$, $B_n=|b_n|\le Y/H$, $\delta=QH/Y\le1/2$. Its second term $\delta B/B_n$ is at most $QH$. The first term is $QH\log T$ with
$$
 T=2 B_n\delta^{-1}\exp((n+1)(6n+5))p^{n+1}Q
   =2 B_n(Y/H)\exp((n+1)(6n+5))p^{n+1}.
$$
Hence $\log T\ll n^2+\log(Y/H)$. Absorbing the polynomial factors into $C_2^n$ proves (29).

We will also allow $H>Y$ for a last base of exponent 1, keeping the other hypotheses. In that case both bounds follow from $h(\Pi-1)\le(n-1)Y+H+\log2$ and the elementary estimate $-\log|r|\le h(r)$ for a nonzero rational. For any fixed $a\ge1$ replacing $Y$ by $aY$ costs at most $1+\log a$ in $\Psi$. The function $H\mapsto H\Psi(Y/H)$ is nondecreasing on $H>0$. In particular, for $H\ge1$ and $Y\ge1$,
$$
 \log(1+Y)\le H\Psi(Y/H). \tag{30}
$$

### 7.2. Applying the weights at each cut

For (10) use (29) with $p=2$. The last base is the displayed quotient with exponent 1. For each of the primes $p\in S$, the exponent satisfies
$$
 b_p\log p\ll 1+L+\log x.
$$
Indeed the part from $X$ divides its numerator, and the extra contribution $d_j\log3$ is bounded by (8). Use $Y$ as in (24) times an absolute constant, and choose $H$ to be an absolute constant times $W+v_{h-1}$. If $H$ exceeds the chosen $Y$, use the observation following (29). The unequal-order case in Section 3 and the cost of $\nu_2 A_h$ still satisfy this bound. With a sufficiently large $M$ it follows that
$$
 W+v_h\le M(W+v_{h-1})\Psi(Y/W).
$$
Here $\Psi(Y/H)\le\Psi(Y/W)$ for $H\ge W$. Iterating gives (24).

For a first visit one may take $Y$ to be an absolute multiple of $t$ since $x<2^t$ and $L\le t$. At $h=K$ in (12) the exponents weighted by the heights of the bases 2 and $p\in S$ are $O(t)$. The last quotient has height $O(W)$ and exponent 1. By (28), the term $D_0(L+\log u+h(x_K+\beta_K))$ may be replaced by $O(MW\Psi(t/W))$. Formula (30) absorbs the remaining $\log(3t)$ cost. Thus (13) becomes
$$
 v_K\ll v_{K-1}+MW\Psi(t/W).
$$
Use the weighted forward cuts up to $K-1$ and the proof of Section 4.3 without any change in the estimate for the initial part. This proves (25) upon increasing $C$, since $r\ge1$.

For the first line of (26) apply (28) in (19) with last base $u/y_{l+1}$ and $H=W_0+\log y_{l+1}$. The remaining bases have weighted exponents $O(t)$ since $1\le z\le2x<2^{t+1}$. The cost $\log(l+1)$ is covered by (30). Thus one can use $M\Psi(t/W_0)$ in place of $D$ in the argument through (20), and take $i=0$.

To prove the second line one may use the larger height parameter $H=W+\log y_{l+1}$ from the start. This gives (20) with $W$ replacing $1+\log u$ and $M\Psi(t/W)$ replacing $D$. In (21) the last base has height $O(W+v_{h-1})$ and exponent 1, so apply the weighted forward estimate with this $W$. The earlier zero lengths, if any, are bounded just as in Section 5.2. The optimization in Section 5.3 is unchanged. In particular the factor $4\gamma^k$ is absorbed by increasing $C$ since $k\le2r$. This proves (26).

Finally, for $X=t/W\ge1$ satisfying $X\le[M(1+\log X)]^r$, put $Z=X^{1/r}$. Then
$Z\le Mr(1+\log Z)$ and $Z\le4Mr\log(4Mr)$, by monotonicity of $Z/(1+\log Z)$ on $[1,\infty)$ and substitution of the latter bound. The case $X<1$ is immediate. This proves (27).

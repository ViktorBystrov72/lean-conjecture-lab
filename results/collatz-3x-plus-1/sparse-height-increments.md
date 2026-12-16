# Height increments in short descriptions of Collatz parity words

Let $T(2z)=z$, $T(2z+1)=3z+2$ and $h(z)=\log_2(z+1)$ for positive integers $z$. A segment of length $t$ from $x$ has input word given by the parities of $x,Tx,\ldots,T^{t-1}x$. A block is $w^a$ with $a\ge1$ and $1\le |w|\le L$. Consider covers by concatenation of at most $K$ blocks, with $K,L\ge1$. Require the first copy of each block to change its source. It suffices that no two equal states at distance at most $L$ occur in the segment, including its endpoint.

The [interval argument for repeated words](sparse-time-scales.md) counts exceptional length scales across all starts and then groups consecutive blocks. This note sharpens the leading constant by tracking the **actual change of height** in a group. The proportion of even inputs in a group controls both its height gain and the precision needed at each place in the interval theorem. The same argument makes a [separation bound for near returns](sparse-separation.md) effective. A [Lean guide](sparse-height-roots.md) specifies the exact external input and the proved implications.

## Statements

Write
$$
 A=\log_2(7/4),\qquad
 F(m)=2^{113}m(m+1)^{18}2^{8m}.
$$

**Theorem 1.** Every such segment and every integer $m\ge1$ satisfy
$$
 \log_2\left(1+\frac{t}{h(x)+L}\right)
 \le 37+2\log_2 m+\left\lceil\frac{K}{m}\right\rceil A+F(m). \tag{1}
$$
In particular, uniformly in $x,L,t$ as $K\to\infty$,
$$
 \log_2\left(1+\frac{t}{h(x)+L}\right)
 \le \left(8A+o(1)\right)\frac{K}{\log_2 K},
 \qquad 8A<\frac{13}{2}. \tag{2}
$$
Equivalently, as $R=t/(h(x)+L)\to\infty$,
$$
 K\ge \left(\frac{1}{8A}-o(1)\right)\log_2 R\,\log_2\log_2 R. \tag{3}
$$

**Theorem 2.** Let $y=T^t x$, let $u$ count the odd inputs of this segment and let $r\ge0$, $p=t+r\ge1$, $X=2^r x$. Suppose that the true segment has no repeat at distance at most $L$, or that $x>2\cdot3^L$. If either conclusion in
$$
 \operatorname{sgn}(y-X)=\operatorname{sgn}(3^u-2^p),
 \qquad |y-X|>\frac{X}{32p^{15}} \tag{4}
$$
fails, then for every $m\ge1$,
$$
 \log_2\left(1+\frac{p}{L+5+16\log_2 p}\right)
 \le 39+2\log_2 m+
 \left(\left\lceil\frac{K}{m}\right\rceil+1\right)A+F(m). \tag{5}
$$
Here $K$ bounds the number of blocks of the true segment only. With the hypotheses of this theorem the first-copy condition can be dropped. The proof also treats the case of a short repeat directly.

**More general descriptions.** For a true segment of length $b$ from $z$ to $w$ with $j$ odd inputs, call the segment translated at level $L$ if there are integers $d,a,c$ with
$$
 1\le d\le3^L,\qquad |a|\le3^L,\qquad d-3^L\le c\le3^L,\qquad
 2^b(dw+c)=3^j(dz+a)\ne0.
$$
An ordinary block whose first copy moves its source has this property. Both (1) and the implication from failure of (4) to (5) hold for any concatenation of at most $K$ such translated segments. In this formulation no extra restriction on short repeats is needed. For symmetric bounds $1\le d\le3^L$, $|a|,|c|\le3^L$, level $L+1$ suffices. The one-sided lower bound on $c$ is convenient for adjoining a short suffix. Section 4 gives the details for partial copies and predictors.

**Finite-argument bounds.** Let $U=\log_2(1+R)$ with $R$ equal to the ratio in (1) or (5), under the respective hypotheses. Put $[v]_+=\max(0,v)$. For every integer $n\ge1$ such that $2^n\le\max(K,U)$ we have
$$
 \big[n-65-21\lceil\log_2 n\rceil\big]_+\,U\le8AK. \tag{5a}
$$
When $2^n\le U$ the coefficient $21$ can be replaced by $20$. The estimates can be used with no information about the last exceptional scale.

In particular (3) holds with $R=p/(L+5+16\log_2 p)$ for any sequence violating (4) for which $R\to\infty$. For fixed $L$ the coefficient of $\log_2 p\,\log_2\log_2 p$ is at least $1/(8A)-o(1)$ for laps of least period $p$ and for the true portions of [record returns](markers.md). The same coefficient follows from (1) for prefixes of an escaping orbit with fixed start. All these asymptotic statements have effective thresholds. They leave the existence of other positive cycles and escaping orbits open.

## 1. A bound on the number of scales with large height gain

Put
$$
 \gamma=\log_2 3,\qquad \rho=\gamma-1,\qquad \varepsilon=2^{-11}.
$$
An odd step increases $h$ by exactly $\rho$. An even step from $2z\ge2$ decreases it by at least $\rho$ since $(z+1)/(2z+1)\le2/3$. Thus if $f$ is the proportion of even inputs,
$$
 h(T^t x)-h(x)\le \rho(1-2f)t.
$$
We use $4/7<\rho<10/17$ from $3^7>2^{11}$ and $3^{17}<2^{27}$.

**Lemma 3.** For fixed $K$ there are at most
$$
 D_*(K)=2^{101}(K+1)^{18}2^{8K} \tag{6}
$$
distinct integers $\lfloor\log_2 t\rfloor$ realized by the segments of Theorem 1 subject to
$$
 t\ge2^{25}K^2 L,\qquad
 h(T^t x)-h(x)+\varepsilon t>\tfrac34 h(x). \tag{7}
$$
The source, the words and $L$ may vary. The bound controls the number of scales even though the proof does not locate the last one.

### 1.1. Published interval theorem

We use J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*, Annals of Mathematics **177** (2013), 513–590](https://doi.org/10.4007/annals.2013.177.2.4), [Theorem 1.2 and (1.3), (1.5)–(1.7)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=2), [Lemma 15.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=55). We record the specialization used below. All unmarked logarithms are natural.

Take $n\ge2$, $S=\{\infty,2,3\}$ and rational vectors $v\in\mathbb Q^n$. Use the coordinate forms at infinity and 3, and at 2 replace the first coordinate form by the sum of all coordinates. Each system is independent. Use $|p|_p=1/p$ and the ordinary real absolute value at infinity. For fixed real numbers $c_{iw}$ satisfying
$$
 \sum_i c_{iw}=0\quad(w\in S),\qquad
 \sum_{w\in S}\max_i c_{iw}\le1,
$$
let
$$
 H_Q(v)=
 \prod_{w\in S}\max_{1\le i\le n}
   \left(|L_{iw}(v)|_w Q^{-c_{iw}}\right)
 \prod_{w\notin S}\max_i |v_i|_w.
$$
The positive parameter $Q\ge1$ can be chosen independently of the ordinary height. For any fixed $0<\lambda\le1$, the values of $Q$ for which some $v$ with **no nonempty vanishing subsum** satisfies $H_Q(v)\le Q^{-\lambda}$ lie in the union of $[1,n^{1/\lambda})$ and at most
$$
 M=10^5\,4^n n^{10}\lambda^{-2}\log(6n/\lambda)
$$
further intervals $[Q_j,Q_j^\omega)$, where $\omega=\lambda^{-1}\log(6n)$. Indeed the proper exceptional subspace in Theorem 1.2 is defined by $n-\dim T\ge1$ nonempty zero subsums by (1.7) and Lemma 15.3, so the indicated point lies outside it.

We always take $Q=2^{8R}$, $\lambda=1/(8192n)$, where $R$ is a positive integer scale parameter. For fixed forms and weights the number of possible $\lfloor\log_2 R\rfloor$ is at most
$$
 2+\log_2\left(1+\frac{\log_2 n}{8\lambda}\right)
   +M(2+\log_2\omega)
 \le 2^{76}4^n n^{16}. \tag{8}
$$
In fact the first interval gives $R<(\log_2 n)/(8\lambda)$. Each further interval for $Q$ gives a multiplicative interval for $R$ of ratio $\omega$, meeting at most $2+\log_2\omega$ scales. For the numerical bound, $\log b\le b$ gives $M\le2^{59}4^n n^{14}$ and $2+\log_2\omega\le2^{16}n^2$. The initial two terms sum to at most $2^{11}n^2$.

### 1.2. Telescoping and the possible loss of the start

Let the cover have $q\le K$ blocks, with step counts $\ell_i$, odd counts $m_i$, cumulative counts $s_h=\sum_{i\le h}\ell_i$, $d_h'=\sum_{i\le h}m_i$ and endpoints $x_h=T^{s_h}x$. Put $s_0=d_0'=0$. If one copy of block $i$ has length $b$ and $j$ odd inputs at positions $0\le e_1<\cdots<e_j<b$, its affine formula is
$$
 2^b T^b z=3^j z+c,\qquad
 c=\sum_{k=1}^j3^{j-k}2^{e_k}\le 2^{b-j}(3^j-2^j)\le3^b .
$$
This follows by composing the steps and using $e_k\le b-j+k-1$. Set $D=3^j-2^b\ne0$, $d_i=|D|$ and $a_i=c_i=\operatorname{sgn}(D)c$. We have $d_i,|a_i|\le3^L$ and $d_i-3^L\le c_i\le3^L$. For $D<0$ the last lower bound follows from $c+2^b\le3^b$, also a consequence of the displayed intercept bound. Put $\beta_i^-=a_i/d_i$ and $\beta_i^+=c_i/d_i$. Repetition gives
$$
 2^{\ell_i}(x_i+\beta_i^+)=3^{m_i}(x_{i-1}+\beta_i^-)\ne0. \tag{9}
$$
The excluded zero would say that one copy returns to its source. For general translated segments (9) is part of the hypothesis, with possibly different shifts. Clearing $d_i$ and using coprimality gives $2^{\ell_i}\mid d_i x_{i-1}+a_i$. Consequently
$$
 2^{\ell_i}\le3^L(x_{i-1}+1),\qquad \ell_i\le h(x_{i-1})+2L. \tag{10}
$$

Take $M_0=\prod_i d_i$ and $\beta_0^+=0$. For every $1\le h\le q$, (9) telescopes to
$$
 M_0 3^{d_h'}x+
 \sum_{i=1}^h M_0(\beta_i^--\beta_{i-1}^+)
        2^{s_{i-1}}3^{d_h'-d_{i-1}'}
 =2^{s_h}M_0(x_h+\beta_h^+)\ne0, \tag{11}
$$
where $d_i'$ denotes the cumulative odd count. Every term is an integer and the right side is divisible by $2^{s_h}$. We have $M_0\le3^{KL}$ and $|M_0(\beta_i^--\beta_{i-1}^+)|\le2\cdot3^{(K+1)L}\le2^{5KL}$.

Choose $0\le h\le q$ maximizing $s_h-\varepsilon th/K$. Comparing with $q$ gives $s_h\ge(1-\varepsilon)t>0$. Comparing with $j-1$ for $1\le j\le h$ gives $s_h-s_{j-1}\ge\varepsilon t(h-j+1)/K$. In (11) for this prefix remove zero terms and then vanishing nonempty subsums until none remains. Keep the original order. The remaining sum is still nonzero.

* If the initial term $M_0 3^{d_h'}x$ survives, set $R=t$ and keep this list.
* Otherwise let $j\ge1$ be the first surviving correction, $r=h-j+1$, $R=s_h-s_{j-1}$. The choice of $h$ ensures $R\ge\varepsilon tr/K$. Divide the list by $2^{s_{j-1}}$. All entries remain integers.

Write the resulting list as $z_i=C_i2^{p_i}3^{u_i}$, $1\le i\le n\le K+1$. In both cases
$$
 p_1=0,\qquad
 0\le u_i-u_{i+1}\le p_{i+1}-p_i,\qquad p_n\le R,\qquad
 \varepsilon t/K\le R\le t. \tag{12}
$$
Indeed successive differences of the $p_i$ count all steps between retained boundaries and the corresponding drops of the $u_i$ count odd steps there. The start and the first correction can represent the same boundary. In the first case $2^{s_h}$ divides the sum, and in the second $2^R$ divides it. The coefficient bounds are
$$
 \log_2|C_i|\le \frac{\varepsilon R}{n}
 +\mathbf 1_{\{i=1,\ \mathrm{start\ retained}\}}\log_2 x. \tag{13}
$$
For the second case use $n\le r$, so $\varepsilon R/n\ge\varepsilon^2 t/K\ge8KL$ by (7). In the first case $n\le K+1\le 2K$ gives the same bound. The case $n=1$ is impossible. With the start retained, (7) implies $\log_2 x/t<\tfrac43(\rho+\varepsilon)<1-2\varepsilon$, so the single coefficient is smaller in absolute value than $2^{(1-\varepsilon)t}$. Without the start it is smaller than $2^R$. In either case $p_1=0$ contradicts divisibility.

### 1.3. Two grids of different precision

Use the nondecreasing lists
$$
 E_i=\frac{p_i-u_1+u_i}{R},\qquad
 O_i=\frac{u_1-u_i}{R}.
$$
They start at zero, and $E_n+O_n\le1$ by (12). These are the fractions of even and odd steps since the first retained boundary. In the case $R=t$ with the start retained we have $E_n\le f$ and $O_n\le1-f$, even when the chosen prefix is shorter than $t$.

First assume the start is retained. By (7),
$$
 \begin{aligned}
 1-\frac{\log_2 x}{t}
 &> \left(1+\frac{4\rho}{3}\right) f+
    \left(1-\frac{4\rho}{3}\right)(1-f)-\frac{4\varepsilon}{3}\\
 &> \frac74 f+\frac{2\gamma}{15}(1-f)
       +\frac1{255}-\frac{4\varepsilon}{3}.
 \end{aligned} \tag{14}
$$
For the second line, $1+4\rho/3-7/4>1/84$ and $1-4\rho/3-2\gamma/15>1/255$ by the bounds on $\rho$.

Choose $j=\min(4095,\lfloor4096f\rfloor)$ and set
$$
 F_e=(j+1)/4096,\qquad F_o=(4096-j)/4096.
$$
Both numbers are positive, $F_e\ge f$ and $F_o\ge1-f$, with total excess $1/4096$. Put
$$
 a=\frac{7F_e}{4},\qquad b=\frac{2F_o}{15},\qquad
 \eta=a+\gamma b+5\varepsilon.
$$
Then $\log_2 x\le(1-\eta)R$ because the cost of rounding in (14) is at most $7/(4\cdot4096)<\varepsilon$ and $1/255>8\varepsilon$. Thus $\eta<1$ for any profile actually used. Put $d=1-\varepsilon$, $c=1-\eta$.

If the start was lost, use $a=b=3/8$, $d=1-\varepsilon$ and $c=0$. No height estimate is needed on that suffix. In both cases,
$$
 \log_2|C_i|\le R\left(\frac{\varepsilon}{n}+c\mathbf1_{\{i=1\}}\right),
 \qquad \left|\sum_i z_i\right|_2\le 2^{-dR}. \tag{15}
$$

Round $E_i$ down to a multiple $A_i$ of $a/n$, and $O_i$ down to a multiple $B_i$ of $b/n$. The rational vector $v_i=z_i/3^{u_1}$ has the same zero subsums as the original list. It is integral outside 3, and division by $3^{u_1}$ leaves the 2-adic estimate unchanged. The following are upper bounds on $R^{-1}\log_2 |L_{iw}(v)|_w$ for the forms of Section 1.1,
$$
 \begin{aligned}
 l_{i,\infty}&=A_i-\rho B_i+\frac{a+\varepsilon}{n}
                       +c\mathbf1_{\{i=1\}},\\
 l_{i,3}&=\gamma(B_i+b/n),\\
 l_{1,2}&=-d,\qquad l_{i,2}=-A_i-B_i\quad(i>1).
 \end{aligned} \tag{16}
$$
Indeed $v_i=C_i2^{R(E_i+O_i)}3^{-RO_i}$, so its exponent at infinity apart from the coefficient is $E_i-\rho O_i$. At 3 the denominator contributes $\gamma O_i$ to the normalized logarithm. At 2 the first form uses (15). Since $A_1=B_1=0$, summing gives
$$
 \sum_{i,w} l_{iw}=a+\gamma b+\varepsilon+c-d\le-2\varepsilon.
$$
For the retained start the sum is $-3\varepsilon$. For the lost start use $(1+\gamma)3/8+2\varepsilon-1<39/40+2\varepsilon-1<-2\varepsilon$. The ranges of the three lists in (16) are at most $3,2,1$ since $A_i+B_i\le1$, $0\le c,d\le1$.

For each $w$ let $\bar l_w=n^{-1}\sum_i l_{iw}$. Set $c_{iw}=(l_{iw}-\bar l_w)/8$. The weights sum to zero at each place and the sum of their maxima is at most $6/8$. We obtain
$$
 H_Q(v)\le 2^{R\sum_w\bar l_w}\le 2^{-2\varepsilon R/n}
       = Q^{-1/(8192n)},\qquad Q=2^{8R}.
$$
Every weight is fixed once the case, $n$, the rounded profile and the two rounded lists are fixed. The coefficients $C_i$, the actual length and $L$ can vary within that system.

### 1.4. Counting the grids

With the start retained, the two rounded lists in grid units are nondecreasing integer lists with respective maxima at most $4n/7$ and $15n/2$. Counting combinations with repetition gives at most
$$
 \binom{n+\lfloor4n/7\rfloor}{n}
 \binom{n+\lfloor15n/2\rfloor}{n}
$$
choices. For $s>0$, the binomial theorem at the weights $1/(1+s)$ and $s/(1+s)$ gives
$$
 \binom{n+\lfloor sn\rfloor}{n}
 \le \big((1+s)(1+1/s)^s\big)^n.
$$
Including the factor $4^n$ from (8), the bound is less than $2^{8n}$, since
$$
 4\cdot\frac{11}7\left(\frac{11}4\right)^{4/7}
     \cdot\frac{17}2\left(\frac{17}{15}\right)^{15/2}<256. \tag{17}
$$
For instance, $(11/4)^4<58<(9/5)^7$ gives the first binomial factor less than $20/7$ before taking the $n$th power. Also $\log(1+s)\le s-s^2/(2(1+s))$ by integration. Hence $(17/15)^{15/2}\le e^{16/17}<(11/4)(17/18)<13/5$, using $e<11/4$ and $e^{1/17}>18/17$. The resulting product is at most $4(20/7)(17/2)(13/5)<256$.

With the start lost, both lists start at zero and use the same mesh $3/(8n)$. Since $E_n+O_n\le1$, one list has maximum at most $1/2$. Fix which one. Their maxima in grid units are bounded by $4n/3$ and $8n/3$ respectively. There are at most
$$
 \binom{n+\lfloor4n/3\rfloor}{n}\binom{n+\lfloor8n/3\rfloor}{n}
 \le2^{6n}
$$
choices by bounding each binomial coefficient by two to the power of its top argument. Including $4^n$ again gives at most $2^{8n}$.

There are at most $4096$ pairs $(F_e,F_o)$ and two further cases with the start lost, at most $2^{13}$ choices in all. For any dyadic scale of $R$, (12) permits at most $2+\log_2(K/\varepsilon)\le16K$ scales of $t$. Using (8) and $2\le n\le K+1$ gives at most
$$
 16K\cdot K\cdot 2^{13}\cdot 2^{76}
       (K+1)^{16}2^{8(K+1)}
 \le D_*(K).
$$
This proves Lemma 3. $\square$

## 2. From a count of scales to the length bound

Partition the cover into successive groups of $m$ blocks, possibly with a shorter last group. At time $s$ put
$$
 V_s=h(T^s x)+2^{25}m^2 L+\varepsilon s.
$$
This quantity may decrease. By (10) a single block starting at $s$ has length at most $V_s$. Since $\rho+\varepsilon<3/4$, each block multiplies $V$ by at most 2, so each group multiplies it by at most $2^m$.

For a group of length $l$ starting at $s$, call the change large if $V_{s+l}-V_s>3V_s/4$. Then
$$
 l>V_s,\qquad
 h(T^{s+l}x)-h(T^s x)+\varepsilon l>\tfrac34 h(T^s x).
$$
Lemma 3 applies to the group itself with $K=m$. In particular there are at most $D_*(m)$ possible dyadic scales of $l$. If the $j$th large group with length in $[a,2a)$ starts at $s$, then $s\ge(j-1)a$ and $2a>l>\varepsilon s$. Thus $j\le2/\varepsilon=4096$. This argument uses elapsed time and is valid even when the height drops between groups.

Every other group multiplies $V$ by at most $7/4$. Therefore
$$
 \frac{V_t}{V_0}
 \le P:=2^{\lceil K/m\rceil A+4096mD_*(m)} .
$$
We have $\varepsilon t\le V_t$ and $V_0\le2^{25}m^2(h(x)+L)$. Since $P\ge1$,
$$
 1+\frac{t}{h(x)+L}\le 2^{37}m^2 P.
$$
This proves (1). $\square$

### 2.1. The finite-argument estimate

For either (1) or (5) we have, for every $m\ge1$,
$$
 U\le39+2\log_2 m+(\lceil K/m\rceil+1)A+F(m).
$$
Since $39+2\log_2m+2A\le43m\le F(m)$,
$$
 8mU\le8AK+16m F(m). \tag{17a}
$$
Take positive integers $n,s$ with $2^n\le sU$, and set
$$
 c=\lceil\log_2 n\rceil,\quad d=\lceil\log_2 s\rceil,\quad
 b=57+20c+d.
$$
If $n\le b+8$, the estimate $[n-b-8]_+ U\le 8AK$ is immediate. Otherwise take $m=\lfloor(n-b)/8\rfloor$. Then $8(m+1)\le n$ and
$$
 \begin{aligned}
 s\cdot16m F(m)
 &=2^{57}s(8m)^2(8(m+1))^{18}2^{8m}\\
 &\le2^{57+d+20c+8m}\le2^n\le sU.
 \end{aligned}
$$
Thus $(8m-1)U\le8AK$, and $8m-1\ge n-b-8$. With $s=1$ we obtain the sharper inverse estimate. If $2^n\le K$ and $K<nU$, use $s=n$. If $nU\le K$, (5a) follows directly from $8A>1$. This proves (5a).

Taking $n=\lfloor\log_2 K\rfloor$ gives (2). Since $(7/4)^{16}<2^{13}$, we have $8A<13/2$. Taking $n=\lfloor\log_2 U\rfloor$ gives (3) directly, with $U\sim\log_2 R$ as $R\to\infty$. The dependence on $x,L$ is confined to $R$.

For a relative-error version, let $\theta>0$ and
$$
 N_\theta=\lceil128^2/\theta^2\rceil .
$$
If $2^{N_\theta}\le v\le\max(K,U)$, then
$$
 (1-\theta)(\log_2 v)\, U\le8AK. \tag{17b}
$$
Indeed, for $n=\lfloor\log_2 v\rfloor$ use $\lceil\log_2 n\rceil^2\le4n$ and
$(66+21\lceil\log_2 n\rceil)^2\le128^2 n$ to get $66+21\lceil\log_2 n\rceil\le\theta n$. Now use (5a).

## 3. A cut at a small vertex

For Theorem 2 take the [uniform estimate for two logarithms](approximations.md), with its [integer and real proof](../../ConjectureLab/LogTwoThreeCertificate.lean),
$$
 |g|\ge\frac1{16p^{15}},\qquad g=p\log 2-u\log 3.
$$
Let $z$ be the minimum of the true vertices from $x$ through $y$, inclusive. The step product gives
$$
 \log(y/X)=-g+E,\qquad
 0\le E=\sum_{a\ \mathrm{odd\ input}}\log(1+1/(3a))\le\frac{u}{3z}. \tag{18}
$$
If $g<0$, then $y/X\ge1+1/(16p^{15})$, so (4) holds. If $g>0$ and (4) fails, $y/X\ge1-1/(32p^{15})$. Thus $X<2y$ and
$$
 \frac{u}{3z}\ge E\ge\frac1{16p^{15}}-\frac1{32p^{15}-1}>
 \frac1{48p^{15}},
$$
using $\log(1-a)\ge-a/(1-a)$ for $0\le a<1$. Hence $z<16p^{16}$ and $h(z)\le5+16\log_2 p$.

A repeat at distance $b\le L$ would make $y$ periodic with that period. Its affine equation $(2^b-3^j)y=c$ has a nonzero coefficient and $0\le c\le3^b$, so $y\le3^L$. This contradicts $x>2\cdot3^L$ and $X<2y$. Thus the hypotheses of Theorem 2 and failure of (4) ensure there is no short repeat.

**Moving the cut to a boundary.** Suppose $z$ occurs $s$ steps into a translated segment of length $b$ starting at $a$. By $a\le2^s z$ and (10),
$$
 2^{b-s}\le3^L(z+1).
$$
Move the cut forward to the end $w$ of that segment. If $z$ already occurs at a boundary, take $w=z$. The change costs no extra segments. Since $\rho<2/3$,
$$
 h(w)\le h(z)+\tfrac23\big(h(z)+2L\big)\le2(h(z)+L).
$$
The same estimate is valid for a prescribed small point other than the minimum.

Read the part from $w$ to $y$ first, followed by the part from $x$ to $w$. Group separately on the two parts. This gives at most $\lceil K/m\rceil+1$ groups. Use the same elapsed true time $s$ in $V_s$ throughout, with height evaluated at the current vertex. At the join, $x\le X<2y$ gives $h(x)\le h(y)+1$, so the join multiplies $V$ by at most 2. The count of large changes in Section 2 is still valid across both parts since it only uses elapsed time.

Put $B=2^{25}m^2$ and $P=(7/4)^{\lceil K/m\rceil+1}2^{F(m)}$. Starting from $w$ gives
$$
 t\le2048\cdot2P\,(h(w)+BL)
 \le2048\cdot2P(B+2)(h(z)+L).
$$
Since $2048\cdot2P(B-2)\ge1$, it follows that $1+t/(h(z)+L)\le2^{38}m^2 P$. We also have $r\le1+h(z)+t$ by $2^r x<2y$ and the growth bound from $z$ to $y$. Hence
$$
 1+\frac{p}{h(z)+L}\le2\left(1+\frac{t}{h(z)+L}\right).
$$
Replacing $h(z)$ by its upper bound proves (5). $\square$

### 3.1. Explicit constants for polynomial separation

For integers $D,L\ge1$ put
$$
 m=2D,\quad J_m=42+2\lceil\log_2 m\rceil+F(m),\qquad
 C_0(L,D)=\big((L+21)2^{J_m}\big)^{2D}.
$$
Under the assumptions of Theorem 2, $p^D>C_0(L,D)2^K$ implies both conclusions of (4). Indeed if (4) fails, the right side of (5) is at most $J_m-1+K/(2D)$ by $A<1$. With $j=\lfloor\log_2 p\rfloor$ we have $(j+1)^2\le4\cdot2^j$, by induction from $j=2$ and the two smaller cases. Hence $L+5+16\log_2 p\le (L+21)(j+1)\le 2(L+21)\sqrt p$. Consequently $\sqrt p\le (L+21)2^{J_m+K/(2D)}$, as required.

For **arbitrary** positive $x$ with a cover by at most $K$ blocks, put $C(L,D)=\max(C_0(L,D),(2\cdot3^L)^D)$. Then
$$
 p^D>C(L,D)2^K,\qquad |y-X|\le\frac{X}{32p^{15}}
 \quad\Longrightarrow\quad
 y=X,\qquad T^b x=x\text{ for some }1\le b\le L. \tag{19}
$$
Indeed (4) fails, so there must be a short repeat. Its endpoint bound gives $X<2y\le2\cdot3^L<p$, forcing equality by integrality. The endpoint $y$ has period at most $L$, and $T^r y=x$. This proves (19). The constants here are very large. Their effectivity follows from the interval count and does not require a bound for the largest exceptional interval.

### 3.2. Cycles and record returns

For a least period $p>L$ take $t=p$ and $r=0$. There is no short repeat and $y=X$, so (5) applies. A record return has $y>2^r x$ and $3^u<2^p$, hence also violates (4). In both cases (18) even gives $z\le16p^{16}/3$, since $g>0$ and $y\ge X$.

For completeness, a [record return](markers.md) in this notation has $x,y$ odd, $3y+1<2^r(3x+1)$ in addition to $2^r x<y$, and $2^p/3^u$ smaller than every $2^q/3^d>1$ with $0<q<p$ and $d\ge0$. Its endpoint satisfies $\lfloor y/2^r\rfloor=x$, with $r\ge3$. Close the true segment by these $r$ binary deletions. For each step $a\to b$ of this walk we have $3^e(a+1)\le2(b+1)$ where $e=1$ on a true odd step and zero otherwise. Two equal true vertices would yield two arcs of lengths $q,p-q$ with $0<q<p$ and odd counts $d,u-d$. Multiplication along the arcs gives $3^d<2^q$ and $3^{u-d}\le2^{p-q}$, contradicting $2^p/3^u<2^q/3^d$. Thus all true vertices are distinct, as needed.

For fixed $L$ we have $\log_2(p/(L+5+16\log_2 p))\sim\log_2 p$, so (5) gives the claimed lower bound on $K$. The argument can use a growing $L$ whenever $p/(L+5+16\log_2 p)\to\infty$.

### 3.3. An explicit threshold in terms of the actual length

Here is a version covering both the length normalization and the one extra piece in the prediction estimates below. Suppose
$$
 U=\log_2(1+p/w),\qquad 1\le w\le C\log_2 p,\qquad K\le j+1,
$$
and that the estimate preceding (17a) holds for $U,K$. Given $\kappa<1/(8A)$ put
$$
 \theta=\min\big(1/2,(1-8A\kappa)/4\big),\qquad
 P_0(C,\kappa)=2^{2^{N_\theta+1}+\lceil4C/\theta^2\rceil}.
$$
Then
$$
 p\ge P_0(C,\kappa)\quad\Longrightarrow\quad
 \kappa\log_2 p\,\log_2\log_2 p\le j.
$$
To prove this put $z=\log_2 p$, so $z\ge2^{N_\theta+1}$ and $\theta^2 z\ge4C$. The bound $(\log_2 w)^2\le4w$ for $w\ge1$ follows from the dyadic argument in Section 3.1. Thus $\log_2 w\le\theta z$ and $U\ge(1-\theta)z\ge2^{N_\theta}$. Since $\theta\log_2 z\ge8$, we have $\log_2 U\ge\log_2 z-1\ge(1-\theta)\log_2 z$. Apply (17b) at $v=U$ to get
$$
 (1-\theta)^3 z\log_2 z\le8AK.
$$
Finally $(1-\theta)^3\ge1-3\theta\ge8A\kappa+\theta$, while $\theta z\log_2 z\ge8>8A$. This absorbs the possible extra piece. For (5) one can use $C=L+21$. For (1) at fixed source use $C=h(x)+L$.

## 4. Partial copies, short ends, prediction and first visits

### 4.1. Periodic pieces with a partial final copy

Let the input word have period $b\le L$ on an interval of length $t$, with no need for $b$ to divide $t$. If $t<b$, use the short-word construction in Section 4.2. Otherwise write $t=s+b$, $w=T^b x$, $z=T^s x$, $y=T^t x$. Assume $w\ne x$. The first $s$ parities from $x$ agree with those from $w$. If $v$ counts their odd inputs, the affine identity gives
$$
 2^s(y-z)=3^v(w-x).
$$
The first and last $b$ inputs each contain the same number $j$ of ones, since the first $s$ and last $s$ have the same count. Let $D=3^j-2^b$, and let $c_1,c_2$ be the affine intercepts of the first and last $b$ inputs. Then
$$
 Dx+c_1=2^b(w-x),\qquad Dy+c_2=3^j(y-z),\qquad
 2^t(Dy+c_2)=3^{v+j}(Dx+c_1)\ne0.
$$
Multiplying by the sign of $D$ gives a translated segment at level $b$, by the same intercept bounds as in Section 1.2. Thus the bounds apply to periodic pieces with a **partial final copy**, at the original $L$ and $K$. In particular the greedy periodic cover in [the jump construction](periodic-jumps.md) can be used directly.

### 4.2. Adjoining short words

Suppose the segment is translated at level $L$ using $d,a,c$. Let a word of $s$ extra true steps have intercept $f$, with $j$ odd steps. Prepending this word replaces the three integers by
$$
 (3^j d,\ df+2^s a,\ 3^j c).
$$
Appending it instead gives
$$
 (2^s d,\ 2^s a,\ 3^j c-df).
$$
These identities follow by substitution in the defining equality for a translated segment. In the first case the translated input is multiplied by $2^s$, in the second case also by $2^s$, so it stays nonzero. The new level is at most $L+s$. For prepending, use $f+2^s\le3^s$. For appending the lower bound on the new output shift follows from
$$
 3^j c-df\ge3^s(d-3^L)-df\ge2^s d-3^{L+s}.
$$
The other inequalities follow from the same intercept estimate and $3^j\le3^s$. An empty segment at a positive input is translated at level zero with $d=1,a=c=0$. Thus any short word of length $s$ is translated at level $s$.

A block $u w^a v$ with $|u|,|v|\le S$, $1\le |w|\le L$, $a\ge0$ can therefore be used at level $L+2S$ if the first copy of $w$, whenever present, changes its own source. Taking $S=L$ costs only $3L$. A cut of such a description uses the general boundary argument in Section 3.

### 4.3. Predictors and clocks

A deterministic predictor with at most $L$ states guesses a parity from its state and updates using the actual parity. Along a stretch of correct guesses it iterates one map. The output is a transient of length $i$ followed by a periodic word of period $b$ with $i+b\le L$, allowing a partial last copy. Provided there is no true repeat at distance at most $L$, this gives a translated segment of level $L$, by Sections 4.1 and 4.2. A stretch ending during its transient is a short word.

Cut just before each wrong guess. Each resulting piece except the first has at most one initial error followed by a stretch of correct guesses. Consequently $E$ errors give at most $E+1$ translated segments at level $L+1$. At fixed lag $L$, count errors at indices $i\ge L$ where the bit differs from the bit at $i-L$. Cutting just before each such index gives periodic pieces of period $L$ throughout, since only comparisons internal to a piece matter. Thus $E+1$ segments at level $L$ suffice. The lower bound of Section 3.3 applies to $E$ itself in both cases, with the corresponding level in $C$. The state transition function and initial state can be chosen separately for each word.

At a first visit to 1, all true vertices are distinct. For ordinary elapsed time $t+d$ with $d$ odd shortcut inputs, the inequality $d\le t$ adds at most one bit to (1). A successful certificate in the [periodic jump algorithm](periodic-jumps.md) uses one periodic piece per transition, except for a possible extra terminal zero. Appending that zero increases the level to $L+1$ without changing the transition count. Thus the same rate holds for the actual number of transitions and the ordinary elapsed time. The formal implication includes the first-visit conclusion for that time. No uniform small transition count is assumed.

For an odd $x>1$, the input word leading to a first visit starts with an odd input and ends with the even input 2. If there are $k$ maximal runs of ones, (1) applies with $L=1$ and $K=2k$. The [positive expansion for runs](sparse-positive-runs.md) gives a sharper bound for this description.

## 5. A common odd denominator

The leading constant also holds for positive rational orbits with a common odd denominator $q_0$. Write their numerators as positive integers $Z$, so the even update is $Z/2$ and the odd update is $(3Z+q_0)/2$. Count parities of the numerators. Put
$$
 H(Z)=\log_2(Z+q_0),\qquad W=L+\log_2 q_0 .
$$
For ordinary blocks whose first copy changes its source, one has
$$
 \log_2\left(1+\frac{t}{H(Z_0)+L}\right)
 \le 53+2\log_2 m+\left\lceil\frac K m\right\rceil A+2F(m). \tag{20}
$$
In particular the analogue of (2) has the same leading constant uniformly in $q_0$. For a least-period rational cycle of period $p>L$ with a $K$-block cover, one can put $p/(L+\log_2 q_0+5+16\log_2 p)$ in place of $t/(H(Z_0)+L)$ and replace $K$ by $K+3$ in (20). To see this, cut at a minimum $Z_{\min}$. A cut inside a block gives at most two strings of full copies and two parts of single copies. Nonempty partial copies have length at most $L$ and cannot return to their source because the period is least. In (18) the summands for the cycle become $\log(1+q_0/(3a))$, so $Z_{\min}\le16q_0p^{16}/3$.

**Proof of (20).** The odd increment of $H$ is still $\rho$. An even step never increases $H$, but the drop need only be at least $\rho$ when $Z\ge2q_0$. We account for smaller even inputs explicitly. The two shifts in (9) are now multiplied by $q_0$, so the single-block length is at most $H(Z)+2L$, and the corrections in (11) have coefficient cost at most $5KL+\log_2 q_0$.

Use the conditions in (7) with $H$ and the stronger threshold $t\ge2^{40}K^2 W$. If every even input below $2q_0$ occurs with at most $\varepsilon t/2$ steps remaining, the height gain is at most
$$
 \rho(1-2f)t+\rho\varepsilon t/2.
$$
In (14) this costs an additional $2\rho\varepsilon/3$. The bound with $\eta=a+\gamma b+5\varepsilon$ survives since $1/255>8\varepsilon$, the rounding cost is below $\varepsilon$ and $4/3+2\rho/3<2$.

Otherwise take an even input $Z<2q_0$ with more than $\varepsilon t/2$ steps remaining. Move forward to the next block boundary, staying put if already at one. This takes at most $6W$ steps. Indeed at most $L$ steps reach the next copy boundary, with height at most $\log_2 q_0+2+L$. All remaining full copies in that block together take at most $\log_2 q_0+2+3L$ steps by (9), since a nonzero shifted source stays nonzero after any number of copies. The resulting boundary has height at most $9W$, and its suffix has length $t'\ge\varepsilon t/4$.

In the first case put $t'=t$. In either case perform the deletion argument of Section 1.2 on the chosen segment of length $t'$. Now
$$
 \frac{\varepsilon^2 t}{4K}\le R\le t,\qquad
 \frac{\varepsilon R}{n}\ge \frac{\varepsilon^2 t'}{K}
 \ge 32 K W.
$$
This covers all coefficient costs, including the whole starting numerator in the second case. Thus whenever the start is lost **or** the second case occurs we can use $a=b=3/8$, $c=0$, $d=1-\varepsilon$. The sum of the exponents is at most $39/40+2\varepsilon-1<-2\varepsilon$. Even when the first term survives in the second case its coefficient is too small to allow $n=1$. In the first case with the start retained we use the original grids from (14). The systems counted in Section 1.4 still suffice, with $d=1-\varepsilon$ used throughout. A scale of $R$ permits at most $2+\log_2(4K/\varepsilon^2)\le32K$ scales of $t$, giving $2D_*(K)$ in place of (6).

Apply Section 2 to $H(Z_s)+2^{40}m^2W+\varepsilon s$. Its initial value is at most $2^{41}m^2(H(Z_0)+L)$. The bound of 4096 large changes per scale is unchanged, proving (20). $\square$

## Scope

This is a mathematical derivation from the published interval theorem and, for Theorem 2, the stated two-logarithm bound. No conjectural height estimate is used.

[The Lean aggregate](../../ConjectureLab/CollatzSparseHeight.lean) and its imports prove the integer results from the [rational interval theorem as an explicit hypothesis](../../ConjectureLab/CollatzSparseHeightSource.lean). This includes the pointwise bounds, the finite-argument rates, the first-visit and prediction applications, the threshold in terms of actual length, and polynomial separation. The [Lean guide](sparse-height-roots.md) records individual declarations. Section 5 on rational orbits is a paper proof. The external interval theorem is a premise.

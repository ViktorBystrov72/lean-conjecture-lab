# Effective growth of the number of repeated parity words

Let $T(2z)=z$, $T(2z+1)=3z+2$. A segment of $t$ shortcut steps from $x\ge1$ has input word consisting of the parities of $x,Tx,\ldots,T^{t-1}x$. Cover the word by at most $K$ blocks
$$
 w_1^{n_1}\cdots w_q^{n_q},\qquad
 1\le q\le K,\quad 1\le |w_i|\le L,\quad n_i\ge1 .
$$
Assume the first copy of each block changes its source. This holds in particular if the segment, including its endpoint, has no repeated state at distance at most $L$. Put $h(x)=\log_2(x+1)$. All estimates below are unconditional and effective. Logarithms marked $\log_2$ are binary, and $\log$ alone denotes the natural logarithm.

## Results

**Theorem 1 (number of exceptional scales).** For $0<\delta\le1$ consider the set of all integers $j\ge0$ such that some segment as above satisfies
$$
 2^j\le t<2^{j+1},\qquad \log_2 x\le(1-\delta)t,\qquad
 \delta t\ge128K^2 L . \tag{1}
$$
The start, the endpoint, the covering words and even $L$ may vary. The cardinality of this set is at most
$$
 D(K,\delta)=2^{65}(K+1)^{18}\delta^{-7}(2^{12}/\delta^2)^K. \tag{2}
$$
One may include the segments with $L=1$ regardless of the last condition in (1). The bound does not give the largest exceptional $j$.

**Theorem 2 (all segments).** For every integer $m\ge1$,
$$
 \log_2\left(1+\frac{t}{h(x)+L}\right)
 \le 9+2\log_2 m+\left\lceil\frac K m\right\rceil\log_2(7/3)
       +2^{80}m(m+1)^{18}2^{16m}. \tag{3}
$$
Consequently, uniformly as $K\to\infty$,
$$
 \log_2\left(1+\frac{t}{h(x)+L}\right)
 \le \big(16\log_2(7/3)+o(1)\big)\frac K{\log_2 K}. \tag{4}
$$
The coefficient is less than 20. Equivalently, if $R=t/(h(x)+L)\to\infty$,
$$
 K\ge \left(\frac{1}{16\log_2(7/3)}-o(1)\right)
                 \log_2 R\,\log_2\log_2 R . \tag{5}
$$

**Corollary 3.** For fixed $L$, the following words of length parameter $p$ require at least
$$
 \left(\frac{1}{16\log_2(7/3)}-o(1)\right)
          \log_2 p\,\log_2\log_2 p \tag{6}
$$
blocks, with effective thresholds.

* A prefix of length $p$ of any escaping positive trajectory, with its start fixed.
* One lap of a positive cycle of least shortcut period $p$, starting anywhere.
* The true shortcut segment of a [record return](markers.md), where $p$ includes the binary deletions.

Thus a hypothetical cycle with a prescribed bound on the number of blocks has an effective upper bound of size $2^{O(K/\log(2K))}$ on its period for fixed $L$. These bounds do not exclude all nontrivial cycles or escape. For $L=1$, an odd first visit with $k$ maximal runs of ones has $K=2k$ blocks, so (3) gives a subexponential-in-$k$ multiple of the input bit length as an effective time bound.

The proof uses the **interval** theorem of Evertse and Ferretti. For coordinate forms and their sum the exceptional space is described by zero subsums. Two monotone lists of exponents allow a number of discretizations exponential in $K$ at fixed $\delta$. A long path can use each exceptional scale for at most two large increases of its accumulated length. This is how an upper bound on the *number* of scales yields the pointwise bound (3) without knowing their locations.

The earlier [repeated-word estimate](sparse-blocks.md) gives $t\le(1+\varepsilon)\log_2 x+O_{K,L,\varepsilon}(1)$ with no numerical threshold from that proof. The present method gives no effective constant in this sharp inequality for an individual segment. Its effective conclusions include the growth assertions (2) of that note and now the rates (4)–(6). It does not require a conjectural height estimate or the December 2026 manuscripts.

## 1. An interval bound for sums of signed integers

We use J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*, Annals of Mathematics **177** (2013), 513–590](https://doi.org/10.4007/annals.2013.177.2.4), [Theorem 1.2 and (1.7), p. 516](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4), also [arXiv:1008.2340, pp. 4–5](https://arxiv.org/pdf/1008.2340#page=5).

For clarity, here is the exact input used. Let $n\ge2$, $S=\{2,3,\infty\}$, $0<\lambda\le1$. At each $v\in S$ take $n$ independent forms $L_{iv}$ among $X_1,\ldots,X_n,X_1+\cdots+X_n$. Take real $c_{iv}$ with
$$
 \sum_i c_{iv}=0\quad(v\in S),\qquad
 \sum_{v\in S}\max_i c_{iv}\le1 .
$$
For $Q\ge1$ put
$$
 H_Q(\mathbf z)=\prod_{v\in S}\max_i |L_{iv}(\mathbf z)|_v Q^{-c_{iv}}
 \ \prod_{v\notin S}\max_i|z_i|_v ,
$$
where the maximum at $v\in S$ is over the full product $|L_{iv}(\mathbf z)|_v Q^{-c_{iv}}$, and $|p|_p=p^{-1}$. There are at most
$$
 M_n(\lambda)=10^5\,4^n n^{10}\lambda^{-2}\log(6n/\lambda)
$$
intervals $[Q_i,Q_i^\omega)$, $\omega=\lambda^{-1}\log(6n)$, such that if a rational vector $\mathbf z$ with **no nonempty vanishing subsum of its coordinates** satisfies $H_Q(\mathbf z)\le Q^{-\lambda}$, then $Q<n^{1/\lambda}$ or $Q$ belongs to one of those intervals. Indeed (1.7) of the cited paper, proved there in Lemma 15.3, puts its proper exceptional subspace inside the union of zero-subsum hyperplanes. The interval endpoints are not supplied by the theorem. Here $Q$ will be chosen from the length itself.

### 1.1. A lemma with monotone exponents

Let $0<\eta\le1$. Consider positive integers $R$ admitting $n$ nonzero signed integers
$$
 z_i=C_i2^{p_i}3^{u_i},\qquad
 0=p_1\le p_2\le\cdots\le p_n\le R,\qquad
 R\ge u_1\ge u_2\ge\cdots\ge u_n\ge0 ,
$$
where the exponents are integers. Require
$$
 \begin{aligned}
 &\text{no nonempty subsum vanishes},\qquad
   2^R\mid z_1+\cdots+z_n,\\
 &\log_2|C_i|\le R\big(\sigma+(1-\eta)\mathbf 1_{\{i=1\}}\big),
 \qquad C_i\in\mathbb Z,\qquad \sigma=\eta/(4n).
 \end{aligned} \tag{7}
$$

**Lemma 4.** The case $n=1$ is impossible. For $n\ge2$ the number of indices $\lfloor\log_2 R\rfloor$ is at most
$$
 N_n(\eta)=
 \binom{n+\lfloor4n/\eta\rfloor}{n}
 \binom{n+\lfloor8n/\eta\rfloor}{n}
 \left(
 2+\log_2\left(1+\frac{\log_2 n}{8\lambda}\right)
 + M_n(\lambda)(2+\log_2\omega)\right),
 \qquad \lambda=\eta/(32n). \tag{8}
$$

**Proof.** For $n=1$, $2^R$ would divide $C_1$ though $0<|C_1|<2^R$. For the rest put $\gamma=\log_2 3$. Round $p_i/R$ and $\gamma u_i/R$ down to multiples $P_i$ and $U_i$ of $\sigma$, respectively. These lists are monotone, so the number of choices is bounded by the product of the two binomial coefficients in (8), by counting combinations with repetition. We use $\gamma<2$ here.

At infinity and 3 take the coordinate forms. At 2 replace the first coordinate by $X_1+\cdots+X_n$. Define the following upper bounds $a_{iv}$ on $R^{-1}\log_2 |L_{iv}(\mathbf z)|_v$:
$$
 \begin{aligned}
 a_{i,\infty}&=P_i+U_i+3\sigma+(1-\eta)\mathbf 1_{\{i=1\}},\\
 a_{i,3}&=-U_i,\qquad
 a_{1,2}=-1,\qquad a_{i,2}=-P_i\quad(i>1).
 \end{aligned}
$$
The first line pays for two roundings and the coefficient in (7). At 2 the first bound uses the divisibility of the sum. Since $P_1=0$,
$$
 \sum_{v\in S}\sum_i a_{iv}=3n\sigma-\eta=-\eta/4 .
$$
With $\bar a_v=n^{-1}\sum_i a_{iv}$, take $Q=2^{8R}$ and $c_{iv}=(a_{iv}-\bar a_v)/8$. The sums of the $c_{iv}$ at each place vanish. The ranges of the three lists of $a_{iv}$ at $\infty,2,3$ are bounded respectively by $4,1,2$, so $\sum_v\max_i c_{iv}\le7/8$. Outside $S$ the vector is integral. Consequently
$$
 H_Q(\mathbf z)\le 2^{R\sum_v\bar a_v}=2^{-\eta R/(4n)}=Q^{-\lambda}.
$$
The interval theorem applies. Its initial range gives $R<(\log_2 n)/(8\lambda)$, while each of the other intervals gives $R$ in a multiplicative interval of ratio $\omega$. Such an interval meets at most $2+\log_2\omega$ dyadic scales. This proves (8). $\square$

The coefficient lists $C_i$ may vary arbitrarily within (7). In particular no enumeration of the words of a given length is necessary.


## 2. Applying the interval lemma to parity blocks

For $w_i$ of length $p_i$ with $j_i$ ones, its single-copy affine formula is $2^{p_i}T^{p_i}z=3^{j_i}z+c_i$ on the prescribed parity class. If the one-positions are $0\le e_1<\cdots<e_{j_i}<p_i$, then
$$
 0\le c_i=\sum_{l=1}^{j_i}3^{j_i-l}2^{e_l}\le3^{p_i}.
$$
The upper bound follows by using $e_l\le p_i-j_i+l-1$. Put
$$
 \beta_i=\frac{c_i}{3^{j_i}-2^{p_i}},\qquad \beta_0=0 .
$$
These shifts have odd reduced denominators and numerator and denominator at most $3^L$ in absolute value. When $j_i=0$ the shift is 0. Write $\ell_i=p_i n_i$, $m_i=j_i n_i$, $s_h=\sum_{i\le h}\ell_i$, $d_h=\sum_{i\le h}m_i$, $s_0=d_0=0$ and $x_h=T^{s_h}x$. Repetition gives
$$
 2^{\ell_i}(x_i+\beta_i)=3^{m_i}(x_{i-1}+\beta_i)\ne0 . \tag{9}
$$
The nonvanishing follows since the first copy changes its source. This assumption is also the only one needed to derive the elementary bound
$$
 \ell_i\le h(x_{i-1})+2L . \tag{10}
$$
Indeed $2^{\ell_i}$ divides the nonzero numerator of $x_{i-1}+\beta_i$ by (9), and its absolute value is at most $3^L(x_{i-1}+1)$.

Let $M$ be the product of the reduced positive denominators of all the shifts. For each $1\le h\le q$, telescope (9) to obtain
$$
 M3^{d_h}x+
 \sum_{i=1}^h M(\beta_i-\beta_{i-1})2^{s_{i-1}}3^{d_h-d_{i-1}}
 =M2^{s_h}(x_h+\beta_h)\ne0 . \tag{11}
$$
Every displayed term is an integer and the right side is divisible by $2^{s_h}$. We have
$$
 M\le 3^{KL},\qquad |M(\beta_i-\beta_{i-1})|\le 2\cdot3^{(K+1)L}\le2^{5KL}.
$$

### 2.1. What if the start disappears in a zero subsum?

Choose $h$ maximizing $s_h-\delta th/(4K)$ for $0\le h\le q$. Comparison with $q$ gives $s_h\ge(1-\delta/4)t>0$. In the left side of (11) at this $h$ remove zero terms and then any vanishing nonempty subsums until no such subsum remains. The surviving list has the same nonzero sum. Keep the order of the terms, referring to the start term as index 0.

If term 0 survives, set $R=s_h$ and $\eta=3\delta/4$. Since
$$
 R-\log_2 x\ge (3\delta/4)t\ge \eta R ,
$$
the first coefficient $Mx$ has the permitted extra factor in (7). With $n\le K+1$ surviving terms the common remaining coefficient cost fits because
$$
 \frac{\eta R}{4n}\ \ge\ \frac{9\delta t}{64(K+1)}
 \ \ge\ 5KL
$$
by (1). Thus (11) gives an instance of Lemma 4. The first exponent at 2 is zero. The subsequent exponents at 2 are nondecreasing, and those at 3 are nonincreasing.

Otherwise let $j\ge1$ be the first remaining index, and set
$$
 r=h-j+1,\qquad R=s_h-s_{j-1}.
$$
Comparison with $j-1$ in the choice of $h$ gives $R\ge\delta t r/(4K)$. Divide the entire surviving list by $2^{s_{j-1}}$. It still consists of integers and its sum is now divisible by $2^R$. Its exponents at 2 start at zero and increase, and those at 3 are nonincreasing with largest value $d_h-d_{j-1}\le R$. Here $n\le r$, and we may use $\eta=1$ since
$$
 \frac{R}{4n}\ge \frac{\delta t}{16K}\ge 5KL .
$$
This again gives Lemma 4, now without any cost for $x$. In either case
$$
 \delta t/(4K)\le R\le t . \tag{12}
$$

If $L=1$, take $h=q$ directly. Then $M=1$ and the shifts are 0 and 1. Nonzero correction terms in (11) have distinct orders $s_{i-1}<s_h$ at 2. A nonempty list of them alone could not sum to a multiple of $2^{s_h}$. Thus term 0 must survive the deletion of vanishing subsums. There is no extra coefficient cost and one may use $R=t$ and even $\eta=\delta$ without the last condition of (1).

### 2.2. Counting the scales

For either case in (12), a given dyadic scale of $R$ leads to at most $2+\log_2(4K/\delta)$ scales of $t$. Using (8), and using that its bound increases as $\eta$ decreases, gives the upper bound
$$
 2(2+\log_2(4K/\delta))\sum_{n=2}^{K+1}N_n(3\delta/4). \tag{13}
$$
For $L=1$ choose the same $\eta=3\delta/4$ in the start-retained case. This already includes $L=1$ without the size restriction. We record the simplification to (2) to make the exponential dependence on the block count explicit.

For $\eta=3\delta/4$, the two binomial coefficients in (8) have product at most
$$
 ((5e/\eta)(9e/\eta))^n\le(2^{10}/\delta^2)^n,
$$
by $\binom{a}{n}\le(ea/n)^n$ and $e<3$. Since $\lambda^{-1}\le64n/\delta$ and $\log u\le u$ for $u>0$,
$$
 M_n(\lambda)\le2^{38}4^n n^{14}\delta^{-3},
 \qquad
 2+\log_2\omega\le2^{10} n^2/\delta .
$$
The initial two terms in the parentheses in (8) sum to at most $2^5 n^2/\delta$. Thus
$$
 N_n(3\delta/4)\le2^{49} n^{16}\delta^{-4}(2^{12}/\delta^2)^n .
$$
The multiplier of the sum in (13) is at most $16K/\delta$. Bounding the $K$ terms by the last of these upper bounds gives at most $2^{65}(K+1)^{18}\delta^{-7}(2^{12}/\delta^2)^K$. This proves Theorem 1. The argument uses no bound on the positions of the intervals in the theorem of Evertse and Ferretti.

## 3. A pointwise bound by charging large increases to distinct scales

Fix $m\ge1$. Divide the cover from the left into successive groups of $m$ blocks, allowing a shorter last group. If $s$ is the total length before a group, write
$$
 W_s=h(x)+512m^2 L+s .
$$
The source $z=T^s x$ obeys $h(z)\le h(x)+s$ because one shortcut at most doubles the state. For a group of total length $l$, applying (10) to its successive blocks gives
$$
 W_{s+l}\le 2^m W_s. \tag{14}
$$
Indeed at each block the added length is at most the current $W$.

Call an increase large when $l>(4/3)W_s$. Then
$$
 \log_2 z<(3/4)l,\qquad l/4\ge128m^2 L.
$$
Theorem 1 applies with $\delta=1/4$, $K=m$, **to the group itself**. Thus its length belongs to one of at most $D(m,1/4)$ dyadic scales, a bound uniform in its location and source. If $l_1,l_2,l_3$ are lengths of successive large increases, then $l_2>(4/3)l_1$ and $l_3>(4/3)(l_1+l_2)>2l_1$. Hence at most two large increases occur on each scale. This observation does not require the scales to be known.

All other groups multiply $W$ by at most $7/3$. With (14),
$$
 \log_2\frac{W_t}{W_0}\le
 \left\lceil\frac K m\right\rceil\log_2(7/3)+2mD(m,1/4).
$$
Now $D(m,1/4)=2^{79}(m+1)^{18}2^{16m}$ and $W_0\le512m^2(h(x)+L)$. This proves (3).

There is an equivalent way to count the large increases. If $E$ is the finite set of exceptional indices, let $P(W)$ count the thresholds $2^j$ and $2^{j+1}$ with $j\in E$ that are at most $W$, retaining multiplicity. For a large increase $l$ of index $j$, one has $W<l<2^{j+1}$. If $W<2^j$, then $W+l$ passes the lower threshold. Otherwise $W+l\ge 2^{j+1}$. Thus $P$ increases by at least one and is always at most $2|E|$.

The Lean companion `CollatzSparseTimeScales.lean` proves this argument for `Sparse.Blocks` with the no-short-repeat hypothesis and an explicit finite-set input `Exceptional`. For $x+1\le 2^H$, $B\ge512m^2 L$, $K\le mg$ and $|E|\le D$, its conclusion is the integral inequality $3^g(H+B+t)\le 7^g(H+B)2^{2mD}$. It does not formalize the analytic proof of Theorem 1.

For $K\ge4$ take
$$
 m=\max\left(1,\left\lfloor
   \frac{\log_2 K-22\log_2\log_2 K}{16}\right\rfloor\right).
$$
As $K\to\infty$, $m\sim(\log_2 K)/16$ and $m(m+1)^{18}2^{16m}=O(K/(\log_2 K)^3)$. This proves (4). Its leading coefficient is less than 20 since $(7/3)^4<2^5$. For (5) first note $K\to\infty$ when $R\to\infty$ by (3). Then (4) implies $K\gg\log_2 R$, hence $\log_2 K\ge\log_2\log_2 R-O(1)$. Substituting in (4) proves (5). All the asymptotics follow from the displayed bounds with effective constants.


## 4. Cycles, record returns and changes of starting point

We spell out the passage to a small starting vertex, because a separate use of (4) on each side of a cut with the full budget $K$ would lose in the leading coefficient.

An escaping trajectory repeats no state, so (5) applies to its prefixes. A cycle of least period $p>L$ has no repeats within any $L$ successive steps. Its minimum $z$ satisfies $z\le16p^{16}$. Indeed if the number of odd inputs is $d$ and $g=p\log2-d\log3$, the cycle product gives
$$
 0<3g\le d/z,\qquad 16p^{15}g\ge1
$$
by the [uniform estimate for two logarithms](approximations.md). Rotate the lap to start at $z$. A cut through one block replaces that block by at most four. Each of the two pieces is a power of a cyclic rotation of its word followed by a fragment, with empty parts omitted. Thus at most $K+3$ blocks suffice. Applying (5) with $h(z)\le 5+16\log_2 p$ gives (6).

For a [record return](markers.md) let $x$ be the original source of the true segment, let $y$ be its end, and let $l$ be the number of final bit deletions. The properties needed here are
$$
 y>2^l x,\qquad t+l=p,\qquad
 z:=\min_{0\le i\le t}T^i x\le6p^{16},
$$
and the distinctness of the true vertices. They are proved in the sections on record simplicity and the search bound of that note. Cut the true segment at $z$ and read the part from $z$ to $y$ first, then the part from $x$ to $z$. There are at most $K+3$ blocks after the cut. Group them by $m$ separately on the two pieces, giving at most $\lceil(K+3)/m\rceil+1$ groups. Continue to use $W_s=h(z)+512m^2 L+s$, with $s$ the total true time read so far. When passing from $y$ to $x$, the height decreases. Thus the estimates for large increases and their multiplicity per scale still hold across both parts together.

Since $l<\log_2 y\le h(z)+t$, we have $p\le h(z)+2t$. This yields the explicit bound
$$
 \log_2\left(1+\frac p{h(z)+L}\right)
 \le 10+2\log_2m+
  \left(\left\lceil\frac{K+3}m\right\rceil+1\right)\log_2(7/3)
  +2^{80}m(m+1)^{18}2^{16m}. \tag{15}
$$
It works for the cycles as well when $p>L$. Use $h(z)\le 5+16\log_2 p$ to get an inequality with just $p,K,L,m$ on the right and left. This proves Corollary 3.

The argument also permits growing $L$. In the last two settings one can use
$$
 R'=\frac{p}{L+5+16\log_2 p}
$$
in place of $R$ in (5), provided $R'\to\infty$. A fixed $K,L$ gives an effective finite search for possible periods by (15), since the left side with $h(z)$ replaced by $5+16\log_2 p$ tends effectively to infinity. The function $p/(L+5+16\log_2 p)$ is increasing for $p\ge4$. For fixed $L$ its logarithm is asymptotic to $\log p$, giving the period bound quoted after (6).

## 5. A single periodic middle with short ends

In this section allow a block to have the form
$$
 u w^n v,\qquad |u|,|v|\le L,\quad 1\le |w|\le L,\quad n\ge0 , \tag{16}
$$
with positive total length. When $n>0$ assume the first copy of $w$ changes its own source. For these blocks Theorems 1 and 2 above hold with $6L$ in place of $L$ in the length hypotheses and bounds. We make no claim here about omitting the last hypothesis of (1) when the new $L$ is 1. The leading coefficient in (4) and (5) is unchanged.

For a word $u$ write $j_u$ for its odd count and $c_u$ for its affine constant as in Section 2, taking both to be zero for an empty word. Let $\beta$ be the shift of $w$ if $n>0$ and set $\beta=0$ otherwise. At the input and output of the whole block put
$$
 \beta^-=\frac{c_u+2^{|u|}\beta}{3^{j_u}},\qquad
 \beta^+=\frac{3^{j_v}\beta-c_v}{2^{|v|}}.
$$
For block length $\ell$, odd count $d$ and source and end $z,z'$ we get
$$
 2^\ell(z'+\beta^+)=3^d(z+\beta^-)\ne0 . \tag{17}
$$
This follows by inserting the two short affine formulas before and after the repeated middle. With $n=0$ the intermediate value is positive, so there is no nonvanishing condition needed.

Each of the two shifts has numerator and denominator bounded by $2\cdot 3^{2L}\le3^{3L}$ in absolute value. Even denominators are allowed. Multiplying (17) by their product shows that $2^\ell$ divides a nonzero integer of absolute value at most $3^{6L}(z+1)$. Thus (10) holds with $6L$ in place of $L$. In (11) replace each coefficient $\beta_i-\beta_{i-1}$ by $\beta_i^- -\beta_{i-1}^+$, with $\beta_0^+=0$, and the final shift by $\beta_h^+$. Use the product of **all** reduced shift denominators for $M$, at most $3^{6KL}$. This ensures integrality of each term including $M(x_h+\beta_h^+)$, and the coefficient bound of Section 2 with $6L$ in place of $L$. No other part of the proof changes.

A cut through one block of (16) costs at most one additional block. A cut inside a copy $w=ab$ gives $u w^j a$ and $b w^{n-j-1}v$. A cut inside a short end leaves one short piece and the rest of the block. Omit empty parts. The rotation and two-piece proofs above therefore work with $K+1$ instead of $K+3$. The hypotheses hold at a cut if there is no true repeat at distance at most $L$.

### 5.1. Prediction mistakes

Consider a deterministic predictor with at most $L$ states. In each state it guesses the next input parity and then updates the state using the actual parity. The initial state and machine may depend on the word. Let $E$ be its number of wrong guesses.

On any stretch of correct guesses the state follows one fixed map on the state space. The generated output has an initial part of length less than $L$, followed by a periodic part of period at most $L$. Truncate at the end of the correct stretch and append the next error if there is one. This gives one block (16), since the incomplete final period has length strictly less than $L$ and can absorb the one extra bit. If the stretch ends before the periodic part begins, just take a short word. This also covers a stretch with no correct guesses before an error. The final correct stretch needs at most one more block.

Hence $K\le E+1$ in (16). For each of the three settings of Corollary 3, with fixed $L$,
$$
 E\ge \left(\frac{1}{16\log_2(7/3)}-o(1)\right)
        \log_2 p\,\log_2\log_2 p .
$$
The same leading coefficient works for the number of mismatches at any fixed lag $L$. After the first $L$ bits, predict by copying the bit $L$ places earlier. A correct stretch is periodic from its beginning with period $L$, and the next mismatch is absorbed into its last short fragment. The first $L$ bits cost at most one extra block. This proof of the lag assertion avoids counting the states needed to store the last $L$ bits.

These lower bounds are sublinear. In particular they give no positive lower bound on the error frequency of a predictor.

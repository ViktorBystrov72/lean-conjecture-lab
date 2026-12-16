# How the order of a shift limits agreement on a Collatz lap

Let $v$ be the length-$p$ binary word of a least-period positive cycle on the shortcut clock. A letter records the parity of the input to
$T(2z)=z$, $T(2z+1)=3z+2$. For $0<h<p$ put
$$
 s=s(h)=\#\{i\bmod p:v_i\ne v_{i+h}\},\qquad
 r=\frac{p}{\gcd(p,h)},\qquad \gamma=\log_2 3 .
$$
Thus $r$ is the order of the shift. Write $\rho=\gamma-1$ and $C_*=8\log_2(7/4)$, using [the height-increment estimate](sparse-height-increments.md). The [basic time-scale estimate](sparse-time-scales.md) alone gives the same conclusions with $C_*=16\log_2(7/3)$.

**Theorem 1.** Uniformly in the shift as $p\to\infty$,
$$
 s(h)\ \ge\ (1-o(1))\log_2 p
 \min\left\{\frac r{\log_2\gamma},\
             \frac{\log_2\log_2 p}{C_*}\right\}.                     \tag{1}
$$
In particular all shifts satisfy
$$
 s(h)\ge 2\log_\gamma p-O(\log\log p).
$$
If the order tends to infinity, then $s(h)/\log p$ tends to infinity. Orders at least $\log_2\log_2 p$ give the same leading lower bound as the fixed-lag result, even when both $h$ and $p-h$ are comparable to $p$. The constants and thresholds are effective.

The same conclusions hold on a [record return](markers.md). In this version $v$ records the true parities followed by a zero for each of the final binary deletions. A deleted odd input receives a zero by convention. On an escaping trajectory such records occur with unbounded $p$. Consequently, failure of these inequalities at every sufficiently late record along a proposed escape would rule it out.

**Theorem 2.** For either type of lap, all but $o(p)$ of its shifts satisfy
$$
 s(h)\ \ge\ \frac{\sqrt p}{\sqrt{\log p}\,\log\log p} .             \tag{2}
$$
Here and below $\log$ without a subscript is natural. A finite bound on the number of exceptions at any threshold is given in (19). This statement depends only on an elementary rotation estimate and the uniform bound for two logarithms. It does not use the Subspace Theorem.

Both theorems also hold for the ordinary binary word, with period and shift order taken on that clock, by §6. The odd-step **exponent** word is a separate object. See [short lags of exponent words](odd-lag-growth.md) for results on that clock. These inequalities do not exclude every nontrivial cycle or escape.

## 1. Two kinds of lap and an exact height comparison

It is useful to include positive rational cycles. Clear their common odd denominator $Q$ and use distinct positive integers $Z_i$ satisfying
$$
 2Z_{i+1}=3^{v_i}Z_i+Qv_i,\qquad v_i=Z_i\bmod 2 .
$$
The ordinary integer case has $Q=1$. A least-period cycle of rationals of odd denominator has a common reduced denominator because one step cannot introduce an odd prime in the denominator and each state returns to itself. Distinctness is required only around a single lap. The argument also applies to a common odd multiple of this denominator.

For the other kind of lap put $Q=1$. Take a record pair $(p,u)$ and a return with $k$ true steps from $x$ to $y$, followed by $\ell$ binary deletions, with
$$
 k+\ell=p,\qquad 2^\ell x<y,\qquad
 3y+1<2^\ell(3x+1).
$$
Put $Z_i=T^i x$ for $0\le i\le k$ and $Z_{k+j}=\lfloor y/2^j\rfloor$ for $0\le j\le\ell$. The latter formula ends at $x$. The record condition says that $2^p/3^u>1$ is less than every $2^a/3^b>1$ for $0<a<p$, $b\ge0$. The lap is simple. Indeed every arrow satisfies $3^{v_i}(Z_i+1)\le 2(Z_{i+1}+1)$. At a repeated state both complementary proper arcs would have ratios $2^a/3^b>1$, whose product is the record ratio, a contradiction.

In both settings $u=\sum_i v_i$, $D=2^p-3^u>0$. For the genuine cycle positivity of $D$ follows by multiplying its updates, since there is an odd input. The word is primitive. On a true cycle a shorter word period would make two distinct states fixed points of the same full affine lap, impossible since $D>0$. For a record, $\gcd(p,u)=1$ by taking the shorter pair in any putative common multiple. In particular $s$ is positive and even.

Use heights and initial bounds
$$
 H_i=\log_2(Z_i+Q),\qquad Y=\min_i H_i,\qquad
 B=\log_2 Q+5+16\log_2 p .
$$
Then $Y\le B$. In fact, writing $m_0=\min_i Z_i$ and $g=p\log 2-u\log 3$, we have
$$
 (16p^{15})^{-1}\le g\le uQ/(3m_0).
$$
The first inequality is the [uniform bound for two logarithms](approximations.md). For the second use the product of $1+Q/(3Z_i)$ on the odd inputs. On a record this product is $2^k y/(3^u x)>2^p/3^u$.

Two bounds will be used throughout:
$$
 H_{i+a}\le H_i+\rho a\quad(a\ge0),\qquad
 |H_{i+h}-H_i|\le b,\qquad b=\gamma s/2+1 .                     \tag{3}
$$
The first follows from $Z_{i+1}+Q\le(3/2)(Z_i+Q)$. We prove the second in ways that also cover large rational denominators.

For a true cycle put $U_i=4Z_i+Q$ and $S_i(j)=\sum_{a=0}^{j-1}v_{i+a}$. Both update rules give $2U_{i+1}=3^{v_i}(U_i+Q)$. Thus
$$
 D(4Z_i+Q)= Q\sum_{j=0}^{p-1} 2^j3^{u-S_i(j)} .               \tag{4}
$$
Every position has a positive coefficient. Since $v_{i+h}-v_i$ has exactly $s/2$ occurrences of each sign, the difference $S_{i+h}(j)-S_i(j)$ has absolute value at most $s/2$. Comparing term by term in (4) gives $U_{i+h}\le3^{s/2}U_i$ and the reverse comparison. Adding $3Q$ to both sides of each comparison proves (3), even with $b=\gamma s/2$.

On a record write
$$
 H_{i+1}-H_i=\gamma v_i-1+e_i .
$$
Here $e_i\ge0$ even at a deletion, since $2(\lfloor Z_i/2\rfloor+1)\ge Z_i+1$. The sum of the $e_i$ is $p-\gamma u<1$ by comparison with the shorter pair $(1,0)$. The counts $S_i(h)$ have mean $hu/p$ and consecutive differences $v_{i+h}-v_i$, so their range has length at most $s/2$. The difference between $\sum_{a<h} e_{i+a}$ and its mean is at most one. Summing the displayed increments proves (3).

## 2. Several low starting points

Rotate the lap to have $H_0=Y$. Let
$$
 G_n=1+\gamma+\cdots+\gamma^{n-1}=\frac{\gamma^n-1}{\gamma-1},
 \qquad B_J=Y+1+Jb .
$$
For $2\le J\le r$ define
$$
 D_J=\min_{1\le a<J}\|ah\|_p,\qquad
 \|z\|_p=\min_{n\in\mathbb Z}|z-np|.
$$
This distance is positive. The starts $0,h,\ldots,(J-1)h$ on the circle admit $J$ disjoint forward windows of length $D_J$. By (3) their heights and those of their partners one shift further are at most $B_J-1$.

**Lemma 3.** On either type of lap,
$$
 D_J\le B_J G_{\lfloor s/J\rfloor+5}.
 \qquad\text{In particular}\qquad
 p\le r B_r G_{\lfloor s/r\rfloor+5}.                         \tag{5}
$$
On a true cycle both occurrences of $+5$ may be replaced by $+1$.

**Proof.** There is a window containing at most $m=\lfloor s/J\rfloor$ mismatches against shift $h$. Compare the two copies from its start. Split just after every mismatch and at every change between true steps and deletions of either copy. This gives at most $m+5$ nonempty pieces, since a window has length at most $p$ and each copy has at most two changes. On a true cycle there are at most $m+1$ pieces.

If a copy is deleting on a piece of length $l$, its starting integer is at least $2^l$, since its final integer is positive. Otherwise both copies are true and agree on the first $l-1$ input parities. Subtraction of the affine updates shows that $2^{l-1}$ divides their starting difference, which is nonzero by simplicity. Thus if $a$ steps preceded this piece, $l\le B_J+\rho a$ in either case. Each piece replaces $a$ by at most $B_J+\gamma a$. Iteration gives (5), since $D_r=p/r$. $\square$

For example (5) already implies the following rational denominator bound for every order:
$$
 \log_2 Q\ge
 \frac{p}{r G_{\lfloor s/r\rfloor+1}}
 -6-16\log_2 p-r\gamma s/2 .                                  \tag{6}
$$
Here we used the stronger $b$ for true cycles. In particular, if the order and mismatch count are bounded, the denominator grows at least exponentially in $p$.

## 3. Reading a short lag on a window

The following bound uses a *local* mismatch count. It will be essential to use many windows when going from $h$ to a multiple of $h$.

For an integer $s\ge0$ put $K=s+4$ and
$$
 \begin{aligned}
 P_s&=\min_{1\le m\le K}
  2^{40}m^2(7/4)^{1+\lceil K/m\rceil}
     2^{\,2^{125}m(m+1)^{18}2^{8m}},\\
 F_s&=4(K+2)P_s .
 \end{aligned}                                                   \tag{7}
$$
All minima over $m$ in this note use integers. From the choice
$m=\max(1,\lfloor(\log_2K-22\log_2\log_2 K)/8\rfloor)$ one has
$$
 \log_2 F_s\le(C_*+o(1))\,s/\log_2 s.                            \tag{8}
$$

**Lemma 4.** Let $1\le d<p$. Suppose there are at most $s$ indices in a forward window of length $t\le p$ at which $v_i\ne v_{i+d}$. Write $H$ for the height at the start of the window. Then
$$
 t\le F_s(H+L'),\qquad L'=6d+2\lceil\log_2 Q\rceil.             \tag{9}
$$

**Proof.** A window has at most two true portions and at most two portions of deletions, including those at its ends. On each true portion take the first $d$ letters or the entire portion if shorter. From then on copy the letter $d$ positions earlier. A stretch of correct guesses has period $d$ and is a power of a length-$d$ word followed by a fragment of length less than $d$. Append the next error, if any, to the fragment. Thus the true portions together have at most $K$ nonempty blocks of type
$$
 u w^a v,\qquad |u|,|v|\le d,\quad 1\le |w|\le d,\quad a\ge0.
$$
For each portion an initial short block and the last correct stretch cost at most two blocks beyond the number of errors. Errors at positions with the earlier letter in that portion are counted by the hypothesis. Any subwindow admits the same bound with the same budget. A full copy of $w$ always moves its source since $d<p$ and the lap is simple.

Here are the details of the height input, including the dependence on $Q$. We refer to the formulas in [Height increments, §§1–2 and 4](sparse-height-increments.md). On a true portion multiply both rational shifts $\beta^-,\beta^+$ of each extended block there by $Q$. Equation (9) there becomes
$$
 2^l(Z'+Q\beta^+)=3^j(Z+Q\beta^-)\ne0                          \tag{10}
$$
for length $l$ and odd count $j$. This follows by clearing the common denominator in the affine formulas. Each unscaled shift has numerator and denominator bounded by $3^{3d}$. Multiplying (10) by the product of the two reduced denominators shows that $2^l$ divides a nonzero integer bounded in absolute value by $3^{6d}(Z+Q)$. In particular
$$
 l\le \log_2(Z+Q)+2L'.                                         \tag{11}
$$
In a group of at most $m$ blocks the product of all shift denominators is at most $3^{6md}\le3^{mL'}$. Each scaled shift has absolute value at most $Q3^{3d}\le3^{L'}$. Thus the integer coefficients of the telescoped sum, except for the source factor, have absolute values at most $2\cdot3^{(m+1)L'}\le 2^{5mL'}$. The validity of its prefixes, the absence of a zero right-hand side, and the estimates on exponent differences in (11)–(13) of that note are unchanged. The logarithm of the first source is at most its height $\log_2(Z+Q)$. In particular the exceptional-scale proof applies when
$$
 \Delta H\le \rho(1-2f)l                                      \tag{12}
$$
on each true group, where $f$ is its fraction of even inputs. The proof counts profiles of exponents, so allowing $Q$ to vary within these bounds does not multiply the number of systems of weights.

For a record $Q=1$, and (12) holds on true portions. Use
$V=H_i+2^{25}m^2L'+2^{-11}a$ after $a$ steps of the window. Group separately on the at most two true portions. The number of groups is at most $1+\lceil K/m\rceil$. A portion of deletions has length at most its entering height and the height cannot increase on it. It therefore multiplies $V$ by at most two. With the same elapsed time throughout, each exceptional scale still occurs at most $4096$ times, by the elapsed-time argument in §2 of the cited note. Hence
$$
 2^{-11}t\le V_{\rm end}\le 4(H+2^{25}m^2 L')
 (7/4)^{1+\lceil K/m\rceil}2^{\,2^{125}m(m+1)^{18}2^{8m}} .
$$
This implies (9).

On a rational cycle one cannot assume (12) at every step. A small even numerator $Z<2Q$ can lose less than $\rho$ in height. Stop first at a maximum height $H_*$ of the window, including its endpoints. Retain the part leading to this maximum after the last source $Z<2Q$ preceding it, or the whole prefix if there is no such source. Its entering height is at most $H+3$, since a step from $Z<2Q$ gives $Z'+Q<(9/2)Q$. An odd step adds exactly $\rho$, and an even step from $Z\ge2Q$ gives
$$
 \frac{Z+Q}{Z/2+Q}\ge\frac32 .
$$
Thus (12) holds on this retained subwindow. Apply the height-increment bound (1) of that note with $L'$ and at most $K$ blocks, as justified by (10)–(12). The maximum is at most the entering height plus the retained length, so
$$
 H_*\le P_s(H+L').
$$
Indeed $H+3+L'\le 2(H+L')$ and the cited bound uses $2^{37}m^2$ before its two exponential factors. An empty subwindow satisfies this directly. Finally use (11) on the original window, obtaining $t\le K(H_*+2L')$. This proves (9). $\square$

The same lemma can be used independently of the height-increment refinement. In (7) replace $7/4,125,8m$ by $7/3,80,16m$, respectively, and in (8) use $C_*=16\log_2(7/3)$. Equations (10)–(11) give exactly the block estimates of [Time scales, §§2, 3 and 5](sparse-time-scales.md) with $L'$ and height $\log_2(Z+Q)$. Use its nondecreasing quantity $H+512m^2L'+a$ after $a$ steps, and allow a factor two for each of at most two portions of deletions. There is no need for (12) in this version.

## 4. From a short multiple back to the original shift

Suppose $r>s+1$ and take $J=s+1$. By (5) there are integers $1\le a<J$, $c$ with
$$
 d=|ah-cp|=D_J\le B_J G_5 .
$$
We have $\gcd(a,c)=1$, since a common factor would give a smaller positive distance at a smaller index. If $d\ge p/(4J)$, then $p\le4J B_J G_5$ already. Otherwise the circular distances among $0,h,\ldots,(a-1)h$ are at least $p/a-d$. In fact for $0<b<a$ the distance of $bcp/a$ from $p\mathbb Z$ is at least $p/a$, and $|bh-bcp/a|=bd/a<d$.

Take $a$ disjoint forward windows of length $t=\lfloor p/(2a)\rfloor$ at these starts. Since $p>4J$ in this case, $t\ge p/(4a)$. Hamming distance satisfies
$$
 s(d)=s(ah)\le a\,s(h)
$$
by the triangle inequality and invariance under translation, with shifts read modulo $p$. Thus some window contains at most $s$ mismatches against $d$. This cancels the factor $a$ in the global upper bound. Its initial height is at most $B_J$ by (3). Apply (9) and use $\lceil\log_2 Q\rceil\le B_J$. In both cases we have proved
$$
 p\le 4(s+1)(3+6G_5) F_s B_{s+1}\qquad(r>s+1).                 \tag{13}
$$
For arbitrary $Q$, (5) and (13) are finite restrictions on $p$. In particular, in (13) one can substitute $B_{s+1}\le\log_2 Q+6+16\log_2 p+(s+1)b$ and solve for $\log_2 Q$.

To see (1), take $Q=1$. One may assume $s\le\log_2 p\,\log_2\log_2 p$ for large $p$, since larger values already suffice. If $r\le s+1$ then (5) gives
$$
 \log_2 p\le (s/r)\log_2\gamma+O(\log\log p).                  \tag{14}
$$
If $r>s+1$, then (13) and (8) give
$$
 \log_2 p\le(C_*+o(1))s/\log_2 s+O(\log\log p).
$$
Here $s$ must tend to infinity by (13), and $s\gg\log p$ follows, so $\log_2 s\ge\log_2\log_2 p-O(1)$. This proves (1) in both cases. Since $r\ge2$, (14) and the stronger growth in the second case give the stated additive-error estimate for all shifts.

For any fixed $s$ the two bounds also give exponential growth of the rational denominator for **every order**. For $r\le s+1$ use (6), and for $r>s+1$ use (13). In (13) the reciprocal of the coefficient of $p$ in the resulting lower bound for $\log_2 Q$ grows at most like $2^{(C_*+o(1))s/\log_2s}$ as $s\to\infty$.

## 5. Counting shifts with few mismatches

We now prove Theorem 2 by a separate argument. The estimate through a continued fraction has precedents on both clocks, discussed below. For completeness we use an elementary version and count the shifts at which it can be weak.

Let $b_0=\gcd(p,h)$, $r=p/b_0$, and write the reduced rational $h/p=[0;a_1,\ldots,a_n]$ with $a_n\ge2$. Put $A(h)=\sum_i a_i$. Define the periodic sequence
$$
 W_i=S_0(i)-iu/p\quad(0\le i\le p)
$$
and let $\operatorname{osc} W=\max W-\min W$. Then
$$
 \operatorname{osc} W\le s A(h)+b_0-1 .                        \tag{15}
$$

Indeed $f_i=W_{i+h}-W_i$ has mean zero and total variation $\sum_i|f_{i+1}-f_i|=s$ since $f_{i+1}-f_i=v_{i+h}-v_i$. Make $f_i$ into a step function $f$ on $[i/p,(i+1)/p)$ on the circle, of mean zero and variation $s$. For any proper convergent $c/q$ of $h/p$ with next denominator $q'$,
$$
 |h/p-c/q|\le1/(qq').
$$
The sum of $f$ on $q$ consecutive points of rotation by $h/p$ has absolute value at most $s$. To see this, compare these points with the grid obtained by rotating from the same initial point by $c/q$. The perturbations all have the same weak sign and are less than $1/q'\le1/q$. From each grid point take the interval of length $1/q$ in this common direction, including its starting point and omitting the other endpoint. There is a sample in each interval. Its difference from the interval average is at most the variation there. The intervals partition the circle and the variations sum to at most $s$. This proves the bound, including the possible initial convergent $0/1$.

A walk of $j<r$ rotation steps splits greedily into at most $A(h)$ such blocks. For denominators $q_i$, with $q_0=1$, $q_n=r$ and $q_{-1}=0$, use $q_i$ in decreasing order of $i$. A remainder below $q_{i+1}=a_{i+1}q_i+q_{i-1}$ needs at most $a_{i+1}$ copies of $q_i$, including when $q_0=q_1=1$. Telescoping gives
$|W_{i+jh}-W_i|\le sA(h)$. Any other position can be reached by such a walk followed by at most $b_0-1$ ordinary steps, each changing $W$ by at most one. This proves (15).

In both settings
$$
 H_{\max}\le B+1+\gamma\,\operatorname{osc} W.                  \tag{16}
$$
For a true cycle, (4) and $S_i(j)\ge ju/p-\operatorname{osc} W$ bound $4Z_i+Q$ by $Q p(2^p/D)3^{\operatorname{osc} W}$, since $2^j3^{u-ju/p}\le2^p$. Also $2^p/D=1+(e^g-1)^{-1}\le 1+16p^{15}$. For a record, sum the increments of $H$ from a minimum to any position, use $\gamma u/p-1<0$ and $\sum e_i<1$.

Divide a lap after each mismatch and at the at most four changes between true steps and deletions of either copy. As in Lemma 3, every piece has length at most $H_{\max}+1$. Hence
$$
 p\le (s+4)\big(B+2+\gamma(sA(h)+b_0)\big).                   \tag{17}
$$
For a true cycle one may use $s$ in place of $s+4$ here.

### 5.1. Counting the large digits

For any integer $n_0\ge1$ one has
$$
 \sum_{h=1}^{p-1}\#\{i:a_i(h)\ge n_0\}
 \le \frac{4p(1+\log p)}{n_0}.                                 \tag{18}
$$
Indeed a digit $a_{i+1}\ge n_0$ gives a preceding denominator $q_i=q<p$ with
$$
 0<\|qh\|_p\le \frac{p}{n_0 q}.
$$
The upper bound follows from the convergent estimate, and the lower bound from $q<r$. A denominator occurs at most twice. For fixed $q$, multiplication by $q$ modulo $p$ has image the multiples of $d_0=\gcd(q,p)$, with each value attained $d_0$ times. The number of possible $h$ is thus at most $2d_0\lfloor p/(n_0 q d_0)\rfloor\le2p/(n_0 q)$. Summing over $1\le q<p$ proves (18).

For any real $S\ge2$ with $p>2(S+4)(B+2)$ put
$$
 U=\frac{p}{4\gamma S(S+4)},\qquad T=\lceil U\rceil.
$$
Let $\tau(p)$ denote the number of positive divisors of $p$. We claim the explicit bound
$$
 \#\{0<h<p:s(h)\le S\}
 \le 4\gamma(S+4)\tau(p)
      +16\gamma S(S+4)(1+\log p)(1+\log T).                    \tag{19}
$$
By (17), $s\le S$ forces $b_0\ge p/(4\gamma(S+4))$ or $A(h)\ge U$. The number of shifts in the first case is at most the first term, by summing $p/b_0$ over possible divisors. In the second case $\sum_i\min(a_i,T)\ge U$. Sum (18) for $1\le n_0\le T$ and divide by $U$ to get the second term.

For (2), take $Q=1$ and $S=\sqrt p/(\sqrt{\log p}\log\log p)$. Then $T\asymp\log p\,(\log\log p)^2$. The first term of (19) is $o(p)$ even using just $\tau(p)\le2\sqrt p$. The second is $O(p/\log\log p)$. The same reasoning gives (2) for rational cycles whenever $\log Q=o(\sqrt{p\log p}\log\log p)$. For any fixed positive $\epsilon$, (19) also bounds the proportion of shifts with $s\le\epsilon\sqrt{p/(\log p\log\log p)}$ by $O(\epsilon^2)+o(1)$ as $p\to\infty$ for $Q=1$.

## 6. Ordinary parity words

Expand each true odd step to $10$, with intermediate state $3Z_i+Q$, and leave each other letter as $0$. The resulting length is $N=p+u$. On a record keep the same convention of marking each binary deletion by $0$. All the expanded vertices are distinct. Two inserted vertices are different by injectivity of the odd branch. If an inserted vertex were an original vertex, its evenness would make their next vertices equal on the original lap. The inserted vertex points to the successor of its original odd source, so simplicity of the original lap would identify an even vertex with that odd source. The ordinary word is primitive as well. A shorter ordinary period on a true cycle again contradicts the affine full lap, and $\gcd(N,u)=\gcd(p,u)=1$ on a record.

Take $0<h<N$ and use $s,r,D_J$ for the expanded word with modulus $N$. The statements (1) and (2) hold with $p$ replaced throughout by $N$. Here are the adjustments, including the effect of cutting through a pair.

Denote the expanded states by $z_i$ and the letters by $v_i$ in this section. Take $\widehat H_i=\log_2(z_i+c_iQ)$ with $c_i=2$ at an inserted vertex and $c_i=1$ elsewhere. The two steps of a pair add $\gamma$ and $-1$ respectively to this height. Thus the minimum $Y$ is unchanged and the growth in $a$ steps is at most $\rho a/2+\gamma$, allowing a final unpaired one. On a record,
$$
 \widehat H_{i+1}-\widehat H_i=(\gamma+1)v_i-1+e_i,
 \qquad e_i\ge0,\qquad \sum e_i=p-\gamma u<1 .
$$
On a true cycle the two ordinary branches give
$$
 2^{1-v_i}(5z_{i+1}+Q)=3^{v_i}(5z_i+2Q),
 \qquad
 D(5z_i+Q)=Q\sum_{j=0}^{N-1}2^{j-S_i(j)}3^{u-S_i(j)} ,
$$
with the same $D=2^p-3^u$. Comparing terms gives a ratio at most $6^{s/2}$, also after adding $4Q$ to both compared quantities. Since $\widehat H_i$ differs from $\log_2(z_i+Q)$ by an amount in $[0,1]$, both types of lap satisfy
$$
 |\widehat H_{i+h}-\widehat H_i|\le b^\circ=(\gamma+1)s/2+1.
$$

In the windows of Lemma 3, among $l-1$ matching true ordinary letters there are at least $\lfloor(l-1)/2\rfloor$ even steps. Thus $2^{\lfloor(l-1)/2\rfloor}$ divides the nonzero input difference. If $a$ steps preceded this piece, its length is at most $2(Y+Jb^\circ+\gamma+1)+\rho a$. This also bounds a piece containing only deletions in one copy. Thus (5) holds with $N$ and $B_J^\circ=2(Y+Jb^\circ+\gamma+1)$.

In §4 the short multiple has $d<N/(4J)$ with $J=s+1\ge3$, so $2d<p$. Take the window of length $t=\lfloor N/(2a)\rfloor$ with at most $s$ errors at lag $d$. Discard an initial orphan inserted zero and a final orphan one if present. The remaining window is tiled by $10$ and $0$, with at least $(t-2)/2$ shortcut letters after compression. Its initial height is at most the original $\widehat H$ since discarding an inserted zero decreases this height.

To see the compressed cover, on every true portion first keep at most $d$ ordinary letters separately. Then split after every failed prediction at lag $d$. On a correct stretch the ordinary letters have period $d$. During compression a one produces a one, a zero immediately after a one produces nothing, and any other zero produces a zero. Except possibly at the first position these outputs, including possible blanks, are $d$-periodic because they depend on two consecutive ordinary letters. Deleting blanks in a periodic sequence gives repetitions of a word of length at most $d$ followed by a short fragment, or an empty output. The first position and the next error can be included in ends of length at most $2d$. This reasoning applies across the chosen cuts because compression uses the actual predecessor. There are at most $s+4$ extended blocks on the true portions and at most two portions of deletions. The proof of (9) needed only such a cover, also available on any trimmed subwindow, and the absence of repeats at the period of a full copy. In the maximum-height argument one can cut the final block at the chosen vertex, keeping a prefix of the periodic middle followed by its last partial copy. If a cut is made at both ends, at most two extra blocks suffice by splitting at those two locations. Hence $(t-2)/2\le F_{s+2}(\widehat H+12d+2\lceil\log_2 Q\rceil)$ using the entering height of the ordinary window. These fixed factors and the two extra blocks leave (8) unchanged to leading order. The argument of §4 now proves (1) on the ordinary clock.

Finally in §5 form $W_i=S_0(i)-iu/N$ on the ordinary circle. Equation (15) applies verbatim with modulus $N$, and the last two displayed height identities give (16) with $\gamma$ replaced by $\gamma+1$ and $B=\log_2 Q+5+16\log_2 N$. For the true cycle use $2^{j-S_i(j)}3^{u-S_i(j)}\le 2^p 6^{\operatorname{osc} W}$, $2^p/D\le 1+16p^{15}$ and $z_i+c_iQ\le 2(5z_i+Q)$. The piece bound uses $2(\max\widehat H_i+1)$ instead of $H_{\max}+1$. This only changes the absolute constants in (17)–(19), giving (2) on this clock as well.

## Sources and comparisons

* The uniform two-logarithm estimate is given in [Two logarithms with a uniform constant](approximations.md). Another published input with sufficient strength for the asymptotics is J. C. Lagarias, [*Ternary expansions of powers of 2*, Lemma 2.2(1)](https://arxiv.org/pdf/math/0512006#page=10), Journal of the London Mathematical Society **79** (2009), 562–588.
* The time-scale input for (1) uses J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*, Theorem 1.2 and (1.7)](https://doi.org/10.4007/annals.2013.177.2.4), Annals of Mathematics **177** (2013), 513–590. See [the basic deduction](sparse-time-scales.md) and [the refinement](sparse-height-increments.md).
* [Aperiodicity, §5](aperiodicity.md) bounds all shortcut shifts by a single pass starting at a minimum. In (5) we use several low starting points. When some multiple of $h$ gives a short lag, the disjoint windows in §4 recover the cost of using that multiple.
* Earlier online work includes the Armstrong project [finite Denjoy–Koksma estimate](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/denjoy-koksma-height-bound/README.md) and [inverse continued fractions](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/four-mismatch-inverse-continued-fraction-bound/README.md), and rStation manuscripts [216](https://rstation.ai/problems/collatz/papers/216) and [218](https://rstation.ai/problems/collatz/papers/218) on the shortcut clock. In particular 218, Lemma 3.3, gives a closely related discrepancy bound with a sharper residue-class term, and Theorem 1 there bounds denominators when $r\ge s+1$. In (6) there is no such order restriction. The estimate (19) counts shifts at a fixed modulus using the large digits directly. These online sources have a different review status from the two journal articles above.

# A positive expansion for runs in a Collatz parity word

Consider the shortcut map $T(2z)=z$, $T(2z+1)=3z+2$ on positive integers. The word of a segment from $x$ to $y=T^t x$ records the parities of its $t$ inputs. Let $k$ count maximal nonempty runs of ones. Write the word as a concatenation of $N$ pairs
$$
  1^{b_i}0^{a_i}\qquad(1\le i\le N)
$$
where the first group of ones and the last group of zeros may be empty. For a nonempty word take $N=k$ if $x$ is odd and $N=k+1$ otherwise. The empty word uses $N=0$. We allow any upper bound $K\ge N$.

The [clock and search applications](sparse-run-search.md) give an integer bound on all arithmetic operands, a bounded decoder for the exact ordinary time and a finite cycle search. The [Lean entry points](sparse-positive-roots.md) expose the published interval theorem as an explicit hypothesis.

A direct [height-increment bound](sparse-height-increments.md) would charge one block for each constant stretch. Combining two consecutive stretches in a positive expansion improves the leading constant per run from $16\log_2(7/4)$ to $\log_2(440)\log_2(7/4)$. The expansion works across repeated states, including repeated traversals of a cycle.

## Results

Put
$$
 h(x)=\log_2(x+1),\quad A=\log_2(7/4),\quad
 \beta=\log_2(440),\qquad G(m)=2^{100}m^{18}440^m.
$$

**Theorem.** For every integer $m\ge1$,
$$
 U_f=\log_2\left(1+\frac{t}{h(x)}\right)
 \le 12+\lceil K/m\rceil A+G(m). \tag{1}
$$
Let $o$ be the number of ones, let $r\ge0$ be an integer, and set $p=t+r\ge1$, $X=2^r x$. If either conclusion in
$$
 \operatorname{sgn}(y-X)=\operatorname{sgn}(3^o-2^p),\qquad
 |y-X|>\frac{X}{32p^{15}} \tag{2}
$$
fails, then
$$
 U_r=\log_2\left(1+\frac{p}{5+16\log_2 p}\right)
 \le 15+(\lceil K/m\rceil+1)A+G(m). \tag{3}
$$
There is no short-return restriction on (1) or (3).

For either applicable left-hand side $U$ and any integer $n\ge1$ with $2^n\le\max(K,U)$,
$$
 [n-57-20\lceil\log_2 n\rceil]_+\,U\le\beta AK, \tag{4}
$$
where $[v]_+=\max(0,v)$. Under $2^n\le U$ one can use $19$ in place of $20$. Thus uniformly as $K\to\infty$,
$$
 U\le(\beta A+o(1))K/\log_2 K.
$$
Conversely, as $U\to\infty$,
$$
 k\ge\big((\beta A)^{-1}-o(1)\big)U\log_2 U.
$$
For a closed walk rotate to a minimum. Its first input is odd, its last input even, and the pair count is the cyclic number of runs. As shown in [Proposition 3](sparse-run-search.md#4-length-and-minimum-of-a-closed-walk), one can then use the right side of (1) in (3).

This gives the coefficient $(\beta A)^{-1}$ for $\log_2 p\,\log_2\log_2 p$ along closed walks and [record returns](markers.md) as $p\to\infty$. For closed walks take $r=0$, and for record returns use $y>2^r x$ and $3^o<2^p$. The same coefficient holds for $\log_2 t\,\log_2\log_2 t$ along arbitrarily long prefixes from one fixed source.

For a shortcut first visit to 1, the ordinary elapsed time is $t+o\le2t$. Replacing $t$ by this time in (1) costs at most one additional bit. If the source is odd and greater than 1, $K=k$ suffices. These upper bounds on length given a count of runs do not bound the number of runs before the first visit.

## 1. The interval input

We use J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), *Annals of Mathematics* **177** (2013), 513–590, [Theorem 1.2 and equations (1.3), (1.5)–(1.7)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=2), [Lemma 15.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=55). We recall the consequence proved in [Section 1.1 of the height-increment argument](sparse-height-increments.md#11-published-interval-theorem).

Use $q\ge2$ coordinates, indexed from zero. At $\infty$ and $3$ take the coordinate forms. At $2$ replace the initial coordinate by the sum of the coordinates. Given three lists $l_{iw}$ of real numbers, one per place, suppose
$$
 \sum_{i,w} l_{iw}\le-1/1024,\qquad
 \sum_w(\max_i l_{iw}-\min_i l_{iw})\le8.
$$
The positive integers $t$ for which some positive rational vector $v$ integral outside $3$ satisfies
$$
 \log_2|L_{iw}(v)|_w\le t\,l_{iw}
$$
give at most $2^{76}4^q q^{16}$ different values of $\lfloor\log_2 t\rfloor$. Indeed, put $Q=2^{8t}$ and $c_{iw}=(l_{iw}-\bar l_w)/8$, where $\bar l_w$ is the row average at $w$. These weights have sum zero at each place and their maxima sum to at most one. The twisted height is at most $2^{-t/(1024q)}=Q^{-1/(8192q)}$. Positivity excludes every nonempty zero subsum and hence the proper exceptional subspace. This argument bounds the number of dyadic indices without computing their locations.

## 2. Positive coordinates

For the next two sections take $q\ge1$ pairs of total length $t>0$, with $a_i>0$ for $i<q$. Write $x_i$ for the state after pair $i$, with $x_0=x$, and put
$$
 o_i=\sum_{j=1}^i b_j,\qquad e_i=\sum_{j=1}^i a_j,
 \qquad o=o_q,\quad e=e_q,\quad t=e+o.
$$
The identity
$$
 2^{a_i+b_i}x_i+2^{b_i}=3^{b_i}(x_{i-1}+1) \tag{5}
$$
follows by multiplying the odd-step identity $2(Tz+1)=3(z+1)$ and then dividing the state by $2^{a_i}$. In particular $2^{b_i}\mid x_{i-1}+1$.

Set
$$
 z_0=(x+1)3^o,\qquad
 z_i=(2^{a_i}-1)2^{o_i+e_{i-1}}3^{o-o_i}
       \quad(1\le i<q).
$$
All $q$ coordinates are positive integers. Telescoping (5) gives
$$
 \sum_{i=0}^{q-1}z_i=2^{o+e_{q-1}}(2^{a_q}x_q+1). \tag{6}
$$
Indeed after incorporating $z_i$ for $i>0$ the term involving $x_i$ becomes $2^{o_i+e_i}(x_i+1)3^{o-o_i}$, ready for the next application of (5). At the last pair there is no final correction. This is why the power of 2 on the right uses $e_{q-1}$.

## 3. The two grids and the shifted index

Put $\gamma=\log_2 3$, $\rho=\gamma-1$, $\varepsilon=2^{-11}$. An odd input increases $h$ by $\rho$, and an even input decreases it by at least $\rho$. Thus
$$
 h(y)-h(x)\le\rho(o-e).
$$
Suppose
$$
 h(y)+\varepsilon t>\tfrac74 h(x). \tag{7}
$$
This requires $q\ge2$. For a single pair, (5) gives $o\le h(x)$, so the increment on the left relative to $h(x)$ is at most $(\rho+\varepsilon)o<3h(x)/4$.

With $f=e/t$ take $j=\min(4095,\lfloor4096f\rfloor)$ and put
$$
 F_e=(j+1)/4096,\quad F_o=(4096-j)/4096,\quad
 a=3F_e/4,\quad b=2F_o/15,\quad
 c=1-7F_e/4-\gamma b-5\varepsilon .
$$
We have $F_e\ge f$, $F_o\ge1-f$ and $h(x)<tc$. For the last assertion, (7) gives
$$
 1-h(x)/t>
 (1+4\rho/3)f+(1-4\rho/3)(1-f)-4\varepsilon/3.
$$
Subtracting $7/4$ and $2\gamma/15$ from the respective coefficients leaves at least $1/256$ in each case, by $4/7<\rho<10/17$ from $3^7>2^{11}$ and $3^{17}<2^{27}$. The loss from replacing the shares by $F_e,F_o$ is at most $7/(4\cdot4096)<\varepsilon$. Since $1/256=8\varepsilon$, this proves the assertion.

Round $e_i/t$ and $o_i/t$ down to multiples $A_i$ of $a/q$ and $B_i$ of $b/q$, respectively, for $0\le i<q$. In particular $A_0=B_0=0$. For the rational vector $v_i=z_i/3^o$ take
$$
 \begin{aligned}
 l_{i,\infty}&=A_i-\rho B_i+a/q+c\,\mathbf1_{\{i=0\}},\\
 l_{i,3}&=\gamma(B_i+b/q),\\
 l_{0,2}&=-(1-F_e)-A_{q-1},\\
 l_{i,2}&=-A_{i-1}-B_i\qquad (1\le i<q).
 \end{aligned} \tag{8}
$$
At infinity, for $i>0$ use $2^{a_i}-1\le2^{a_i}$, so the exponent after dividing by $3^o$ is bounded by $e_i-\rho o_i$. At $3$ the denominator contributes at most $\gamma o_i$ to the logarithm. At $2$ the numerator of $v_i$ is divisible by $2^{e_{i-1}+o_i}$ when $i>0$. The sum row uses (6) and $o\ge t(1-F_e)$. Hence the local bounds in Section 1 hold.

The **cyclic shift of the even count** in the last two lines of (8) gives exact cancellation,
$$
 \sum_{i,w}l_{iw}=a+\gamma b+c+F_e-1=-5\varepsilon.
$$
The ranges are at most $3,2,1$, since $A_i+B_i\le1$, $0<c<1$ and $A_{q-1}\le F_e$. The cost of the last zero run has been absorbed without an additional coordinate. Only $j$, $q$ and the two rounded lists determine the weights.

In grid units the lists are nondecreasing integers bounded by $4q/3$ and $15q/2$. Therefore the number of choices is at most
$$
 \binom{q+\lfloor4q/3\rfloor}{q}
 \binom{q+\lfloor15q/2\rfloor}{q}\le(5\cdot22)^q.
$$
For each binomial use the binomial theorem at weights $1/(1+s),s/(1+s)$ with $s=4/3,15/2$ respectively. The two bounds follow from
$$
 (7/3)^3(7/4)^4<5^3,\qquad
 (17/2)^2(17/15)^{15}<22^2.
$$
Section 1, the $4096$ choices of $j$, and a sum over $2\le q\le m$ give at most
$$
 D(m)=2^{88}m^{17}440^m \tag{9}
$$
possible dyadic indices for lengths satisfying (7) with at most $m$ pairs.

## 4. Grouping and the minimum

Partition the pairs successively into groups of at most $m$, taking $m$ whenever possible. Use
$$
 V_s=h(T^s x)+\varepsilon s.
$$
There is no additive reserve in this potential. A single pair starting at $s$ has increment at most
$$
 (\rho+\varepsilon)b_i-(\rho-\varepsilon)a_i
 \le(\rho+\varepsilon)h(x_{i-1})<3V_s/4,
$$
so it multiplies $V$ by at most 2. If a group of length $l$ multiplies $V$ by more than $7/4$, its segment satisfies (7) with its own initial state, and $l>V_s$ since the increment is at most $(\rho+\varepsilon)l$. In particular $l>\varepsilon s$. In a dyadic interval $[d,2d)$ the $j$th such group starts at $s\ge(j-1)d$, so $j\le4096$. By (9) the total multiplicative cost of these groups is at most
$$
 2^{4096mD(m)}=2^{G(m)}.
$$
All other groups cost at most $7/4$ each. Thus $t\le2048h(x)\,2^{\lceil K/m\rceil A+G(m)}$, proving (1).

For failure of (2), the [two-logarithm estimate](approximations.md) and the [minimum argument](sparse-height-increments.md#3-a-cut-at-a-small-vertex) give
$$
 X<2y,\qquad z=\min_{0\le s\le t}T^s x<16p^{16},\qquad
 r\le1+h(z)+t .
$$
The minimum occurs at a pair boundary because the steps of a pair first increase and then decrease. Cut at this boundary, read the segment from $z$ to $y$, then the segment from $x$ to $z$. Group the two parts separately. The group count is at most $\lceil K/m\rceil+1$. Keep the elapsed time variable $s$ running through the join. Since $h(x)\le1+h(y)\le2h(y)$, the join costs a factor of at most 2. The dyadic counting argument remains valid with this single clock. Consequently, with $P=2^{(\lceil K/m\rceil+1)A+G(m)}$,
$$
 t\le4096P h(z),\qquad p\le2(h(z)+t),\qquad
 1+\frac p{h(z)}\le3+8192P\le2^{15}P.
$$
Using $h(z)\le5+16\log_2 p$ proves (3).

## 5. A finite bound retaining the base 440

Let $U$ denote either applicable left-hand side. Since $A<1$ and $G(m)\ge17$,
$$
 \beta mU\le\beta AK+2\beta mG(m)\qquad(m\ge1).
$$
Choose positive integers $n,s$ with $2^n\le sU$, and set $c=\lceil\log_2 n\rceil$, $d=\lceil\log_2 s\rceil$, $b=47+19c+d$. If $n>b+10$ take $m=\lfloor(n-b)/\beta\rfloor$, which is positive since $8<\beta<9$. Then $\beta m\le n\le2^c$ and $m\le2^c/8$, so
$$
 s\cdot2\beta mG(m)\le 2^{47+d+19c}440^m\le2^n\le sU.
$$
It follows that $(\beta m-1)U\le\beta AK$. Since $\beta m-1>n-b-10$, this gives $[n-b-10]_+ U\le\beta AK$, trivially true also when $n\le b+10$. Take $s=1$ for the sharper inverse bound. If $2^n\le K$ and $K\le nU$ take $s=n$. In the remaining case $nU<K$ use $\beta A>1$. This proves (4) and the stated asymptotics by taking $n=\lfloor\log_2 K\rfloor$ or $n=\lfloor\log_2 U\rfloor$.

The proof uses the published interval theorem and the stated two-logarithm bound. It neither locates the exceptional intervals nor excludes cycles of unbounded run count.

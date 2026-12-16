# Long parity segments with unrestricted tails and short lags in the odd-step word

Let $T(2z)=z$ and $T(2z+1)=3z+2$. A true segment of length $t$ has input word given by the parities of $x,Tx,\ldots,T^{t-1}x$. It is **simple** if all these positive integers and the endpoint are distinct. Write
$$
 H(x)=\log_2(x+1),\qquad \gamma=\log_2 3,\qquad \rho=\gamma-1.
$$

The main point is that one can permit a long, otherwise unrestricted word after each repeated pattern, subject only to a count of its ones. This allows passage to the exponents between odd inputs without any upper bound on individual exponents. The estimates are unconditional and effective. Here $\log$ with no subscript denotes the natural logarithm.

## Results

Let $K,L\ge1$ be integers. Allow at most $K$ nonempty blocks of the following form in a concatenation covering the true word,
$$
 w^n v,\qquad 1\le |w|\le L,\quad n\ge0,\qquad
             \#_1(v)\le |v|/2+L.                                \tag{1}
$$
The tail $v$ may be empty. In particular a word with at least as many zeros as ones counts as one block, regardless of its length or its internal ordering.

**Theorem 1.** For every simple segment with such a cover and every positive integer $m$,
$$
 \log_2\left(1+\frac{t}{H(x)+L}\right)
 \le 35+2\log_2m+\left\lceil\frac K m\right\rceil\log_2(21/13)
           +2^{95}m^{19}2^{30m}.                               \tag{2}
$$
Uniformly as $K\to\infty$ the right side can be made at most $(C+o(1))K/\log_2 K$, where
$$
 C=30\log_2(21/13)<21 .                                        \tag{3}
$$
Consequently for $R=t/(H(x)+L)\to\infty$,
$$
 K\ge(1/C-o(1))\log_2 R\,\log_2\log_2 R .                       \tag{4}
$$

Let $X_i$ be successive odd states on a trajectory and use the exponent word $e_i$ defined by
$$
 2^{e_i}X_{i+1}=3X_i+1,\qquad e_i\ge1.
$$
One letter contributes $e_i$ shortcuts and exactly one odd input. The letter expands to $10^{e_i-1}$ on the shortcut clock.

**Theorem 2.** For $q$ successive complete letters whose full shortcut segment is simple, let $s$ count the failures of copying the letter $d$ places earlier, $1\le d<q$. Thus $s=\#\{d\le i<q:e_i\ne e_{i-d}\}$. Equation (2) holds with $K=s+2$, $L=2d$, $x=X_0$ and $t=\sum_{i=0}^{q-1}e_i$.

For a cycle of least odd period $q$, let $s_e(h)$ be the number of cyclic mismatches against any nonzero rotation $h$, and put $d=\min(h,q-h)$, $0<h<q$. If $q/d\to\infty$, then
$$
 s_e(h)\ \ge\ (1/C-o(1))\,\log_2(q/d)\,\log_2\log_2(q/d).        \tag{5}
$$
In particular if $d\le q^{1-\theta}$ for any fixed $0<\theta<1$, the right side can be taken as $(\theta/C-o(1))\log_2 q\,\log_2\log_2 q$. This also gives a restriction for long prefixes of escaping trajectories for which $X_0$ is fixed. All these bounds allow arbitrarily large individual $e_i$.

In (5) the small-lag hypothesis matters. We do not prove that the least cyclic mismatch count of the exponent word tends to infinity. The [order-sensitive estimates for the binary word](shift-order-growth.md) concern a different clock.

## 1. A coefficient budget in the interval theorem

We use the published theorem of J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), Annals of Mathematics **177** (2013), 513–590, [Theorem 1.2 and (1.7)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4). The precise specialization is recalled in [Time scales, §1](sparse-time-scales.md). We give the variation needed here. It bounds the **sum** of coefficient costs, with no separate smallness requirement on an interior coefficient.

**Lemma 3.** Suppose $R$ is a positive integer and there are $n$ nonzero signed integers
$$
 z_i=C_i 2^{p_i}3^{u_i},\qquad
 0=p_1\le\cdots\le p_n\le R,\qquad R\ge u_1\ge\cdots\ge u_n\ge0
$$
with integer exponents and coefficients, such that no nonempty subsum vanishes and
$$
 2^R\mid\sum_i z_i,\qquad \sum_i\log_2|C_i|\le \tfrac{31}{32}R . \tag{6}
$$
For $n=1$ this is impossible. For fixed $n\ge2$, the number of distinct indices $\lfloor\log_2 R\rfloor$ is at most
$$
 2^{76} n^{16} 2^{30n}.                                        \tag{7}
$$
The coefficients may vary. There is no assertion that the largest index is effectively bounded.

**Proof.** A single coefficient would be divisible by $2^R$ and have smaller absolute value. For $n\ge2$ take $\sigma=1/(128n)$. Round $p_i/R,\gamma u_i/R,\log_2|C_i|/R$ down to multiples $P_i,U_i,A_i$ of $\sigma$. At infinity and 3 take the coordinate forms. At 2 replace the first coordinate by the sum of all coordinates. The following are upper bounds for $R^{-1}\log_2 |L_{iw}(z)|_w$ at the three places, using $|p|_p=1/p$:
$$
 l_{i,\infty}=P_i+U_i+A_i+3\sigma,\qquad
 l_{i,3}=-U_i,\qquad l_{1,2}=-1,\qquad
 l_{i,2}=-P_i\quad(i>1).
$$
Since $P_1=0$, their sum over $i,w$ is at most $31/32+3/128-1=-1/128$. Their respective ranges at infinity, 3 and 2 are at most $4,2,1$. Set $\bar l_w=n^{-1}\sum_i l_{iw}$, $c_{iw}=(l_{iw}-\bar l_w)/8$ and $Q=2^{8R}$. Then the $c_{iw}$ have sum zero at each place and $\sum_w\max_i c_{iw}\le7/8$. Integrality outside these places gives
$$
 H_Q(z)=
 \prod_{w\in\{\infty,2,3\}}\max_i\left(|L_{iw}(z)|_w Q^{-c_{iw}}\right)
 \prod_{w\notin\{\infty,2,3\}}\max_i |z_i|_w
 \le 2^{R\sum_w\bar l_w}\le Q^{-\lambda},\qquad \lambda=1/(8192n).
$$
The exceptional space in the cited theorem lies in zero-subsum hyperplanes by (1.7) there, so our vector is outside it. For fixed weights the allowed $Q$ lie below $n^{1/\lambda}$ or in at most
$M=10^5\,4^n n^{10}\lambda^{-2}\log(6n/\lambda)$ intervals of the form $[Q_j,Q_j^\omega)$, where $\omega=\lambda^{-1}\log(6n)$. Thus at most
$$
 2+\log_2\left(1+\frac{\log_2 n}{8\lambda}\right)
   +M(2+\log_2\omega)\le 2^{76}4^n n^{16}
$$
dyadic indices occur. For the inequality use $\log a\le a$, giving $M\le2^{59}4^n n^{14}$ and $2+\log_2\omega\le 2^{16}n^2$. The initial two terms sum to at most $2^{11}n^2$.

The first two rounded lists are monotone with respective maxima in grid units at most $128n,256n$. The third is unordered but has **sum** in grid units at most $128n$ by (6). The number of triples is at most
$$
 \binom{129n}{n}^2\binom{257n}{n}\le2^{28n}.
$$
For the first two lists count combinations with repetition. For the third count nonnegative integer tuples with bounded sum. The last estimate uses $\binom{an}n\le(ea)^n$, $e<3$. This proves (7). $\square$

## 2. Time scales of large increases

Set $\varepsilon=2^{-10}$. For a simple segment of length $t$ call the following two conditions the hypotheses of this section:
$$
 t\ge 2^{24}K^2 L,\qquad
 H(T^t x)-H(x)+\varepsilon t>\tfrac8{13}H(x).                  \tag{8}
$$

**Lemma 4.** Among all segments satisfying (1) and (8), with $K$ fixed but $x,L$ allowed to vary, at most
$$
 D(K)=2^{80}K^{18}2^{30K}                                      \tag{9}
$$
distinct indices $\lfloor\log_2 t\rfloor$ occur.

### 2.1. How much the tails cost

A simple segment of $t\ge1$ steps with $d$ odd inputs satisfies
$$
 H(T^t x)-H(x)\le\gamma d-t+2+\log_2 t.                         \tag{10}
$$
Indeed $T^t x/x=3^d2^{-t}\prod_{z\ \mathrm{odd}}(1+1/(3z))$. The extra binary logarithm is at most $(1+\log t)/(3\log 2)$ by distinctness of the positive inputs. Replacing $\log_2 z$ by $H(z)$ costs at most one further bit. Independently each step raises $H$ by at most $\rho$.

Write $G$ for the combined length of the repeated parts $w^n$ in the cover, and $B$ for that of the tails, so $G+B=t$. By (1), $d\le G+B/2+KL$. Use $\gamma<27/17$, which follows from $3^{17}<2^{27}$. Thus
$$
 H(T^t x)-H(x)\le\tfrac{10}{17}G-\tfrac7{34}B+\gamma KL+2+\log_2 t .
$$
Under (8) this gives
$$
 \begin{aligned}
 t-\tfrac{22}{17}B-H(x)
 &>\tfrac{3}{68}G+\tfrac{11}{272}B
       -\tfrac{13}{8}(\gamma KL+2+\log_2 t+\varepsilon t)\\
 &>\left(\tfrac1{32}+\tfrac1{512}\right)t.                     \tag{11}
 \end{aligned}
$$
For the last line $\gamma KL+2+\log_2 t\le t/2^{16}$ by $t\ge2^{24}K^2L$, using the decrease of $(\log_2 t)/t$ there. The surplus in (11) pays both for the size of the affine coefficients and for selecting a prefix at a comparable scale.

### 2.2. One term per boundary

Number the blocks $i=1,\ldots,q$ with $q\le K$. Let $g_i=|w_i^{n_i}|$, $b_i=|v_i|$, and let $r_i$ be the odd count of $v_i$. Denote by
$$
 T_i=\sum_{j<i}(g_j+b_j)+g_i,\qquad
 B_i=\sum_{j<i} b_j,\qquad d_i=\#\{\text{odd inputs before }T_i\}
$$
the time, accumulated tail length and odd count at the **end of the repeated part** of block $i$. Put $Z_i=T^{T_i}x$. When $n_i=0$ this is the starting point of the block. Use $T_0=B_0=0$.

For a parity word of length $b$ with $r$ ones at positions $0\le f_1<\cdots<f_r<b$, its affine step has the form
$$
 2^b z'=3^r z+c,\qquad
 c=\sum_{a=1}^r 3^{r-a}2^{f_a}
 \le 2^{b-r}(3^r-2^r)\le2^{b+\rho r}.                          \tag{12}
$$
Use $f_a\le b-r+a-1$. For $w_i$ write $\beta_i=c/(3^r-2^b)$ using its own data in (12) if $n_i>0$, and put $\beta_i=0$ otherwise. The reduced numerator and denominator have absolute value at most $3^L$. The repeated part with $a_i$ ones satisfies
$$
 2^{g_i}(Z_i+\beta_i)=3^{a_i}(z_i+\beta_i)\ne0
$$
at its actual input $z_i$. Indeed a vanishing translate would give a return on the first copy. If $n_i=0$ this identity is trivial. In particular
$$
 g_i\le H(z_i)+2L,                                               \tag{13}
$$
since $2^{g_i}$ divides the nonzero numerator obtained by clearing the reduced denominator of $z_i+\beta_i$.

Write $c_i$ for the affine coefficient of the tail $v_i$ and set
$$
 A_i=c_i+2^{b_i}\beta_{i+1}-3^{r_i}\beta_i\qquad(i<q).
$$
Multiplying the tail and the next repeated part and telescoping yields, for every $1\le h\le q$,
$$
 M3^{d_h}(x+\beta_1)
  +\sum_{i=1}^{h-1} M A_i\,2^{T_i}3^{d_h-d_i-r_i}
 =M2^{T_h}(Z_h+\beta_h)\ne0,                                  \tag{14}
$$
where $M$ is the product of the reduced positive denominators of the $\beta_i$. For example the tail alone gives
$2^{b_i}(z_{i+1}+\beta_{i+1})=3^{r_i}(Z_i+\beta_i)+A_i$, which proves (14) by induction. Each term is integral, with the right side divisible by $2^{T_h}$.

Since $M\le3^{KL}$, the nonzero coefficients satisfy
$$
 \log_2|M(x+\beta_1)|\le H(x)+6KL,\qquad
 \log_2|M A_i|\le\tfrac{22}{17} b_i+6KL.                       \tag{15}
$$
For the second bound use $3^{r_i}\le2^{b_i+\rho r_i}$, (12), and
$b_i+\rho r_i\le(22/17)b_i+(10/17)L$. More explicitly,
$M|A_i|\le3^{KL+L+1}2^{b_i+\rho r_i}$, and
$\gamma(KL+L+1)+(10/17)L\le6KL$.

### 2.3. Choosing a prefix before removing zero subsums

Choose $h$ maximizing
$$
 P_j=\tfrac{31}{32}T_j-\tfrac{22}{17}B_j-\frac{jt}{512K}
 \qquad(0\le j\le q).
$$
By (11), $P_q>H(x)$, since omitting the final tail in $T_q,B_q$ only increases the first two terms relative to $(31/32)t-(22/17)B$. Hence $P_h>H(x)$ and $h\ge1$.

In the left side of (14) remove zero terms and repeatedly remove vanishing nonempty subsums until none remains. At least one term survives. Retain the original order and refer to the initial term as index 0. Let $i$ be the first surviving index, $n$ the number of survivors and $R=T_h-T_i$. We have $n\le h-i$. The inequalities $P_h\ge P_i$ and $P_h>H(x)$ give
$$
 \tfrac{22}{17}(B_h-B_i)+H(x)\mathbf1_{\{i=0\}}
        +\frac{(h-i)t}{512K}\le\tfrac{31}{32}R.                 \tag{16}
$$
In particular $R\ge t/(512K)$. Divide the survivors by $2^{T_i}$. The exponents at 2 now start at zero and are nondecreasing. The exponents at 3 are nonincreasing and lie in $[0,R]$, since they count odd inputs remaining after the corresponding tails, or all odd inputs up to $T_h$ for the start. The sum is divisible by $2^R$.

The surviving coefficients in (15) have total logarithmic cost at most
$$
 \tfrac{22}{17}(B_h-B_i)+H(x)\mathbf1_{\{i=0\}}+6nKL
 \le\tfrac{31}{32}R
$$
by $6nKL\le(h-i)t/(512K)$ and (16). This gives exactly Lemma 3, whether or not the initial term survived. In particular an entire large tail may be charged to a single interior coefficient.

For each dyadic scale of $R$, at most $2+\log_2(512K)\le 16K$ scales of $t$ are possible. Sum (7) over $2\le n\le K$ and multiply by $16K$. This proves (9). $\square$

## 3. Turning the scale count into a bound on time

For any tail of length $b\ge1$ with initial state $z$, (10) gives
$$
 b/5\le H(z)+2L+2+\log_2 b,
$$
using $\gamma<8/5$ and the fact that the final height is nonnegative. Also $\log_2 b\le b/10+4$, since $16\cdot2^{b/10}\ge16(b/10)\log 2>b$. Hence $b\le80(H(z)+L)$, valid for $b=0$ as well. Together with (13) and the one-step height bound, a whole block (1) has length at most $256(H(z_i)+L)$.

For a positive integer $m$ group the cover from the left in batches of $m$ blocks, with a possibly smaller final batch. At elapsed time $a$ put
$$
 V_a=H(T^a x)+2^{24}m^2 L+\varepsilon a .
$$
A block multiplies $V$ by at most $2^9$. Indeed its length is at most $256V_a$ at its start and $V$ increases by at most $\rho+\varepsilon<8/13$ per step. A group therefore multiplies $V$ by at most $2^{9m}$.

For a group of length $l$ starting at $a$, call the increase large if $V_{a+l}-V_a>(8/13)V_a$. Then $l>V_a$ and (8) holds on this group with $K=m$. By Lemma 4 there are at most $D(m)$ dyadic scales of lengths of such groups over all possible inputs and locations. If the $j$th large increase of length in $[u,2u)$ starts at $a$, then $a\ge(j-1)u$ and $2u>l>V_a\ge\varepsilon a$. It follows that $j\le2/\varepsilon=2048$. No monotonicity of $V$ is needed.

Every other group multiplies $V$ by at most $21/13$. Hence
$$
 \varepsilon t\le V_t\le V_0(21/13)^{\lceil K/m\rceil}
       2^{\,9m\cdot2048 D(m)}.
$$
Since $V_0\le2^{24}m^2(H(x)+L)$ and $9\cdot2048\cdot2^{80}\le2^{95}$, this proves (2). For $K\ge4$ take
$$
 m=\max\left(1,\left\lfloor
 \frac{\log_2K-22\log_2\log_2 K}{30}\right\rfloor\right).
$$
Then $m\sim(\log_2 K)/30$ and $m^{19}2^{30m}=O(K/(\log_2 K)^3)$ as $K\to\infty$. This gives (3), using $(21/13)^5<11$ and $11^2<2^7$. If $R\to\infty$ then $K\to\infty$ by (2), and (3) gives $K\gg\log_2 R$. Now $\log_2 K\ge\log_2\log_2 R-O(1)$, proving (4). $\square$

## 4. The word of exponents

### 4.1. A predictor with memory of the last $d$ letters

Use the first $d$ letters as a single tail in (1). Cut the rest just after each failed comparison, leaving a possible final stretch of correct guesses. Each resulting portion is a word of period $d$ truncated at some position, followed by at most one arbitrary letter. In particular it is a sequence of full copies of a $d$-letter word, followed by at most $d$ further letters. This is valid also when no full copy fits.

Take $L=2d$. Let $b$ be the shortcut length of one complete $d$-letter word when such a copy is present. If $b\le2d$, the full copies expand to the repeated part in (1), and the remaining at most $d$ odd letters expand to a tail having at most $d$ ones. If $b>2d$, the full copies together have fewer than half their binary positions equal to one. They and the remaining letters together form **one** tail in (1), with no repeated part. A portion shorter than $d$ letters is treated as just a tail. This proves the first assertion of Theorem 2. In particular a large letter does not require a large binary pattern budget.

For a cycle take the first $q-1$ odd departures from a smallest odd state $X_0$. Their shortcut segment is simple. A repeated even state would also force a shorter odd period by moving forward to an odd state. The number of failed comparisons is at most $s_e(h)$, since the cyclic counts at $d$ and $-d$ agree. For $q\ge3$ the lag $d\le q/2$ is within the retained length, allowing just the initial tail if necessary.

Let $p$ be the full shortcut period. The bounds $2^{e_i} X_{i+1}\le4X_i$ show $p\le2q$. A minimum on the shortcut cycle is odd, since an even state decreases. The [uniform two-logarithm estimate](approximations.md) and the cycle product yield
$$
 \frac1{16p^{15}}\le p\log2-q\log3
       =\sum_i\log(1+1/(3X_i))\le q/(3X_0).
$$
Hence $H(X_0)\le 5+16\log_2p\le21+16\log_2 q$. Since $t\ge q-1$, we can use
$$
 R_0=\frac{q-1}{21+16\log_2 q+2d}
$$
in (4). When $q/d\to\infty$, $\log R_0\sim\log(q/d)$. For $d\ge\log_2 q$ the two logarithms differ by $O(1)$, and otherwise both are asymptotic to $\log q$. This proves (5). For a fixed start on an escaping orbit use its fixed height directly. $\square$

The same proof works for a deterministic predictor with at most $L_0$ states outputting positive integer letters. After each observation it updates the state using the actual letter. During any correct stretch the state follows a fixed function of the state. Thus the guessed word consists of a transient of length less than $L_0$, a period of length at most $L_0$ repeated several times, and an incomplete last copy. Use the initial transient separately. After each sequence of full copies merge its incomplete final copy, the next error if any, and the following transient into one tail. That tail has at most $2L_0$ letters. For a repeated word of $a\le L_0$ letters with binary length $b>2L_0$, include the full copies in the same tail as above. Thus (2) holds with $K=E+2$ and $L=2L_0$ for $E$ wrong guesses. In particular no bound on the guessed integers appears.

### 4.2. The number of rotations of small distance

For integer $K\ge1$ define
$$
 F(K)=\min_{1\le m\le K}
   2^{35}m^2(21/13)^{\lceil K/m\rceil}2^{\,2^{95}m^{19}2^{30m}} .
$$
For any integer $S\ge1$ put $A=F(2S+2)$ and include the identity rotation in
$N(S)=\#\{0\le h<q:s_e(h)\le S\}$. Then
$$
 N(S)\le512 A(1+\log_2 A)
       \le 2^{(2C+o(1))S/\log_2 S}\qquad(S\to\infty),          \tag{17}
$$
uniformly in the cycle. The first bound is also valid for the trivial odd period $q=1$.

Indeed if $N=N(S)\ge2$ then two selected rotations have positive circular separation $d\le q/N$. By the triangle inequality the mismatch count at $d$ is at most $2S$. For $q\ge3$, the preceding construction with budget $2S+2$ gives
$$
 q-1\le A(21+16\log_2 q+2q/N).
$$
If $N>8A$, this implies $q\le2A(22+16\log_2 q)$. Using $\log_2 q\le2\sqrt q$ first gives $\sqrt q\le108 A$, then $\log_2 q\le14+2\log_2 A$. Substitution gives (17). The cases $N\le8A$ and $q\le2$ are immediate. For the asymptotic part use (3).

Equivalently, the $j$th smallest mismatch count among the $q$ rotations is at least
$$
 (1/(2C)-o(1))\log_2 j\,\log_2\log_2 j\qquad(j\to\infty).
$$
For instance, all but at most $q^\theta$ rotations, $0<\theta<1$ fixed, have at least $(\theta/(2C)-o(1))\log_2 q\,\log_2\log_2 q$ mismatches. Removing just the identity from the count does not affect this conclusion.

## 5. Exact clocks on words with short periods of exponents

Here is an algorithmic consequence that does not require a height inequality. Fix a maximum period $d\ge1$ in **letters**, and allow at most $k$ pieces, each a finite prefix of the infinite repetition of a word of at most $d$ positive integers. There is no upper bound on the integers in the period. The following algorithm decides whether the first visit of an odd $x$ to 1 exists and has such a cover. On acceptance it gives the exact shortcut and ordinary times. For an even start first strip the initial power of two, adding its exponent to both times.

The idea is the [maximal periodic prefix algorithm](periodic-jumps.md) applied directly to the returns to odd inputs. The endpoint of a complete exponent must be odd. This contributes a one-bit correction in (18) below.

At a current odd state $z>1$ read at most the first $d$ letters by exact valuations $e=\nu_2(3z+1)$ and the odd return $(3z+1)/2^e$. If this reaches 1 within $d$ letters, that final nonempty portion is one piece. Otherwise, for each $a=1,\ldots,d$ use the actual first $a$ letters as the period. Write $B_0=0$ and $B_j=\sum_{i<j} e_i$ on this prefix, $b=B_a$ and
$$
 c=\sum_{i=0}^{a-1}3^{a-1-i}2^{B_i},\qquad
 D(z)=(3^a-2^b)z+c,\qquad \nu=\nu_2 D(z).
$$
If $D(z)=0$, then the known period returns to $z$ and the cycle through this state misses 1. Otherwise set
$$
 n=\left\lfloor\frac{\nu-1}{b}\right\rfloor,\qquad
 j=\max\{0\le i<a:B_i\le \nu-1-nb\}.                           \tag{18}
$$
The number of matching letters is exactly $na+j$. A period of length $a$ with any different letters would fail before completing its first copy. Thus taking a maximum over the $d$ tested lengths finds a longest admissible prefix, without enumerating a dictionary of unbounded letters.

To prove (18), the binary period $10^{e_0-1}\cdots10^{e_{a-1}-1}$ has affine data $(b,a,c)$. Its fixed point $-c/(3^a-2^b)$ has odd denominator. The number of matching binary bits is exactly $\nu$. Indeed any input with odd denominator on which the formal affine composition has odd-denominator output must follow those bits, by successive reduction modulo 2 beginning with the numerator of the first branch. Two such inputs following the same branch have their difference multiplied by $1/2$ or $3/2$, reducing its 2-adic valuation by one. Thus the fixed point follows the periodic word forever, and the first differing bit is the one with index $\nu$ starting at zero. To confirm $i$ exponents, the next odd bit at their ending position must also match. This requires their total binary length to be **strictly less** than $\nu$. In particular $\nu\ge b+1$ since the first $a$ exponents were obtained from the actual trajectory. This proves (18).

The endpoint after the $n$ complete copies and then the $j$ further letters is computed by
$$
 y=\frac{3^{an}(D(z)/2^{bn})-c}{3^a-2^b},\qquad
 z'=\frac{3^j y+\sum_{i=0}^{j-1}3^{j-1-i}2^{B_i}}{2^{B_j}} .
$$
The first identity follows by iterating $2^b D(T^b z)=3^aD(z)$ on full copies. Keep $nb+B_j$ shortcuts and $na+j$ odd steps unless the endpoint is 1. For $z'=1$, truncate just after the **last letter different from 2**. Such a letter exists since $z>1$. A letter 2 ending at 1 would have started at 1, while every subsequent letter from 1 is 2. This proves that the truncation gives the first visit. The last non-2 letter is in the final $a$ letters of the matched word, by periodicity. If $z'>1$ the segment could not have visited 1 earlier.

This truncation can be necessary. Take any $e=2+18j$ with $j\ge1$ and put
$$
 X=(2^e-1)/3,\qquad Y=(4X-1)/3,\qquad Z=(2^eY-1)/3 .
$$
Since $2^{18}\equiv1\bmod 27$, we have $X\equiv1\bmod9$ and $Y\equiv1\bmod3$. Thus $X,Y,Z$ are odd integers greater than 1. From $Z$ the first three letters are $e,2,e$, ending at 1. At period bound $d=2$ the prediction $e,2,e,2$ agrees for exactly four letters if continued, since the next true letter from 1 is again 2. Truncation leaves one piece with $2e+2$ shortcuts and three odd steps.

Every contiguous portion of a periodic word is periodic with the same period after rotating the pattern. Hence choosing a longest admissible prefix minimizes the piece count, by deleting that prefix from any cover and retaining at most one cut piece and the later pieces. If the infinite match extends beyond the desired visit, truncation is itself an admissible final piece. Use zero pieces for $x=1$. Stop after $k$ pieces. Failure then rules out a first visit with this cover.

There are at most $kd$ ordinary odd-return samples and $kd$ evaluations of $D(z)$, plus powering and prefix arithmetic. Whole repeated periods are skipped. At the current state, $2^b\le4^a z$ and $|D(z)|\le 2^b z+3^a z+2^{b+\rho a}$, so the binary exponents used in a jump have size $O(\log_2(z+1)+d)$ as integers, including $nb<\nu$.

For $k\ge1$ the bit lengths of arithmetic operands are bounded, on acceptance or rejection, by
$$
 O\big((H(x)+d)F(k)+\log_2(k+1)\big).                          \tag{19}
$$
Indeed the odd states sampled or reached after powering lie on a prefix covered by at most $k$ pieces of exponents. The last lookahead, if needed, costs one piece of length at most $d$ within that budget. On each jump at least $d$ letters match if the first visit did not already occur in the lookahead. Up to the first occurrence of a largest odd state of this prefix there is no repeated odd state, since a repeat forces the remaining orbit to cycle through earlier states. There cannot be an earlier repeated even state either, since both copies would reach the same next odd state. The resulting simple segment has a cover of type (1) with $K=k$, $L=2d$ by §4.1, one block per piece. By (2) its length is at most $(H(x)+2d)F(k)$. Single-step height growth and the preceding bound on $b,\nu$ now prove (19), including the clocks accumulated over at most $k$ jumps. Counting the prefix sums and partial-copy searches by any direct polynomial-time method, this gives a bit cost polynomial in $d,H(x)$ and $2^{O(k/\log(2k))}$.

A word with at most $s$ copying errors at lag $d$ can alternatively be processed in at most $s+1$ stretches of correct predictions after its first $d$ letters. Use the previous $d$ letters as the candidate period. If its sum is greater than $2d+\lfloor\log_2 z\rfloor$, no full copy fits at $z$, so sample up to the first error or visit. Otherwise compute $D(z)$ as above. A valuation $\nu\le b$ means the first copy fails, and the same direct check suffices. For a positive number of matching copies use (18) and the endpoint formula, then take one actual mismatching letter unless a visit has been found. If $D(z)=0$ the predicted period returns to $z$. Thus the exact clocks, together with the error budget test, require only $O((s+1)d)$ odd-return samples, even for unbounded exponents.

## Precedents and scope

* [Time scales](sparse-time-scales.md) supplies the interval specialization. [Height increments](sparse-height-increments.md) tracks actual height change in a group. The new coefficient budget (6), the split at the end of each repeated part in (14), and the prefix choice (16) allow the unrestricted tails in (1).
* The Armstrong research project [asks for growth of the minimum mismatch count on the exponent word](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/questions/rotation-distance-growth.md). Its [short-rotation result](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/short-rotation-mismatch-growth/README.md), Corollaries 2 and 5, obtains logarithmic growth for polynomially short rotations and a sparsity estimate under a stated two-logarithm input. The argument above obtains the additional $\log\log$ factor using the interval theorem. The Armstrong notebook is a versioned research source with a separate review process.
* The standard binary-residue encoding is treated by D. J. Bernstein and J. C. Lagarias, [*The 3x+1 conjugacy map*](https://doi.org/10.4153/CJM-1996-060-X), Canadian Journal of Mathematics **48** (1996), 1154–1169. The transference to full exponent letters in §5 uses integrality of the endpoint and the next odd bit.

# A forced equal-clock merger among six consecutive Collatz inputs

16 December 2026 · Deterministic note

Use $T(2x)=x,\ T(2x+1)=3x+2$, and $u_t(x)=\sum_{0\le i<t}(T^ix\bmod2)$. Two finite labels agree at date $t$ if the two counts and the two current values are equal. Such a merger is permanent. Indeed, for $a,b\ge0$,
$$
 T^{a+b}x=T^b(T^ax),\qquad u_{a+b}(x)=u_a(x)+u_b(T^ax).
$$
In particular every subsequent position, every subsequent input parity and all cumulative counts agree. The elapsed number of ordinary Collatz steps at that date is $t+u_t$ on either branch.

**Theorem.** For every integer $x\ge8$, among $x,x+1,\ldots,x+5$ two inputs at distance at most **two** have a permanent merger at a common shortcut date $t\le 2+\lfloor\log_2(x+3)\rfloor$. Neither has reached 1 before $t$. Consequently their first odd counts, shortcut times and ordinary times to 1 agree if they ever reach 1. If one never reaches 1, the other also never reaches 1. This argument requires no decision about convergence.

## 1. Three consecutive counts

The central finite assertion is as follows. Suppose at one date three positions with counts $A,A+1,A+2$, respectively, are
$$
                    Y,\quad 3Y+2,\quad 9Y+8                 \tag{1}
$$
where $Y$ is an integer at least 4. Then two of the three branches will merge. Before their merger all three stay at least 2.

If $Y$ is odd, all three are odd. After one step the new counts are $A+1,A+2,A+3$ and the positions again have form (1), with $Y'=T(Y)$. This follows from the identity $T(3Y+2)=3T(Y)+2$ at odd $Y$, used twice. The number of consecutive odd steps at the start of $Y$ is exactly
$$
                         r=v_2(Y+1).
$$
For a direct induction use $Y=2^r(2d+1)-1$, $d\ge0$. At step $i$, $0\le i\le r$, the first value is $Y_i=3^i2^{r-i}(2d+1)-1$, odd for $i<r$, even for $i=r$. It is at least $Y$. This is the only unbounded part of the construction. One can also induct directly on $r$, since $T(Y)+1=3(Y+1)/2$ at odd $Y$.

At the first even date put $Y_r=2z$, $z\ge2$. The three positions after one more step are
$$
                        z,\quad 3z+1,\quad 9z+4,              \tag{2}
$$
and the counts are $A+r,A+r+1,A+r+2$. If $z$ is odd, the first two merge at the next step, with equal value $(3z+1)/2$ and count $A+r+1$. If $z$ is even, then $3z+1$ is odd, so the last two merge with equal value $(9z+4)/2$ and count $A+r+2$. All inputs to these steps are at least 2. Thus the merger occurs exactly $r+2$ steps after (1) in this construction. The proof of finite agreement alone holds for every $Y\ge0$, without the lower bound concerning visits to 1.

## 2. Finding the configuration

We include the sharper threshold, distance and clock bounds from the companion Lean argument. For every $k\ge0$ we have
$$
 \begin{array}{c|ccc}
 y&4k&4k+2&4k+3\\ \hline
 T^2 y&k&3k+2&9k+8\\
 u_2(y)&0&1&2
 \end{array}                                                     \tag{3}
$$
by two applications of the two branches of $T$.

We need two more identities.

* At date three the values at $8k+4,8k+5$ both equal $3k+2$ and the counts both equal 1. The two paths are
$$
 \begin{split}
  8k+4&\mapsto4k+2\mapsto2k+1\mapsto3k+2,\\
  8k+5&\mapsto12k+8\mapsto6k+4\mapsto3k+2 .
 \end{split}                                                     \tag{4}
$$
* The following row supplies another instance of (1). We have
$$
 \begin{array}{c|ccc}
 y&8k+5&8k+6&8k+7\\ \hline
 T^3 y&3k+2&9k+8&27k+26\\
 u_3(y)&1&2&3
 \end{array}                                                     \tag{5}
$$
which is (1) with $Y=3k+2$.

For $8\le x\le12$ use the pair $12,13$ in (4). For $x\equiv1\bmod 8$ use (4) with $x=8k+1$. These paths have no earlier 1 and merge in three steps.

For $x\ge13,\ x\bmod4\ne1$ let $4k$ be the first multiple of four at least $x$. Then $x\le4k\le x+2$ and $k\ge4$. If $k$ is odd use the first two inputs of this aligned block in (4). If $k$ is even, (3) and §1 give a merger at date four since $r=0$. Here $z=k/2$ in (2). The eligible pairs of (3) have input distances two and one.

Finally, if $x=8k+5\ge13$, use (5). The first three dates present no earlier visit to 1 by halving through date two and the displayed outputs at date three. Here $Y+1=3(k+1)$ and $x+3=8(k+1)$. Hence the merger is at
$$
  5+v_2(k+1)\le 5+\lfloor\log_2(k+1)\rfloor
                     =2+\lfloor\log_2(x+3)\rfloor .
$$
All other cases meet the same upper bound. The common suffix and the identities preceding the theorem give the claims for any continuation after the merger. $\square$

### 2.1. Sharp examples

The threshold cannot be decreased. The shortcut first times to 1 at $7,\ldots,12$ are $11,3,13,5,10,7$. For the distance, at $23,\ldots,28$ they are $11,8,16,8,>13,13$, so there is no adjacent pair with equal first time. These small witnesses follow from the chains
$$
 \begin{array}{rl}
 9&\to14\to7\to11\to17\to26\to13\to20\to10\to5\to8\to4\to2\to1,\\
 24&\to12\to6\to3\to5,\qquad 28\to14,\\
 23&\to35\to53\to80\to40\to20,\\
 25&\to38\to19\to29\to44\to22\to11,\\
 27&\to41\to62\to31\to47\to71\to107\to161 .
 \end{array}
$$
In the last line $161>2^6$, so even six further steps cannot reach 1. No assertion about the path after that is needed.

### 2.2. Exact date of the first equal label

For $x\ge8$ let $\mu(x)$ be the first date at which any two finite labels in the six-input interval agree. The refined classification of the companion argument is
$$
 \mu(x)=
 \begin{cases}
  3,&x\bmod 8\in\{0,1,2,3,4\},\\
  4,&x\bmod 8\in\{6,7\}\ \text{or}\ x\equiv5\bmod16,\\
  v_2(x+3)+2,&x\equiv13\bmod16.
 \end{cases}                                                    \tag{6}
$$
In each case the first merger can be witnessed before either member has reached 1. The classification concerns equality of count and position together. A coarser observation could have an earlier equality.

For the first two dates no pair is equal. Indeed at date two the entries of the form $(u_2,T^2-3^{u_2}k)$ for inputs $4k+i$ are $(0,0),(1,1),(1,2),(2,8)$ in that order. At date three the analogous list for $8k+i$ is
$$
 \begin{array}{c|rrrrrrrr}
 i&0&1&2&3&4&5&6&7\\ \hline
 u_3&0&2&1&2&1&1&2&3\\
 T^3-3^{u_3}k&0&2&1&4&2&2&8&26 .
 \end{array}
$$
For any fixed count $u$, the second coordinate lies in $[0,3^u)$, so different quotient blocks cannot give equal labels. The unique coincidence in the table is (4). This gives the first line of (6) and excludes all earlier coincidences in the last two lines. For residues $6,7\bmod8$ the next multiple of eight starts a set (3) with even $k$. For $x\equiv5\bmod16$ use $4k=x+3$ in (3), where $k\equiv2\bmod4$. Then $z=k/2$ is odd, so just the two starts $4k,4k+2$ are needed. They merge at date four. When $x=21$ or larger this construction has $k\ge6$, as required.

For the remaining residue write $x+3=2^n C$, $n\ge4$, $C$ odd. For $i=-3,-2,-1,0,1,2$ the first $n$ parities of $2^n C+i$ agree with those of $i$ under the integer extension of $T$. At date $n$ their counts are
$$
        n-2,\quad n-1,\quad n,\quad0,\quad
                          \lceil n/2\rceil,\quad\lfloor n/2\rfloor .
$$
Indeed $-3\mapsto-4\mapsto-2\mapsto-1$, and $-1,0$ are fixed while $1,2$ alternate. At count $a_i$ the position is $3^{a_i}C+T^n i$. At date $n+1$ encode the label $(a,Y)$ by $(a,2Y+1-3^a C)$. The first four encoded labels are
$$
              (n-2,0),\ (n-1,0),\ (n,0),\ (1,2).
$$
For $n=2m$ the last two are $(m,2),(m+1,8)$, and for $n=2m+1$ they are $(m+2,8),(m,2)$. All six are distinct for $m\ge2$. Permanence excludes any earlier merger. Formula (5) and §1 supply a merger at $n+2$ because $v_2(k+1)=n-3$ for $x=8k+5$. This proves (6) and establishes sharpness of the clock bound at every $x=2^n-3$, $n\ge4$.

Under natural density the masses at dates $3,4,5$ are respectively $5/8,5/16,0$. At every $t\ge6$ the mass is $2^{1-t}$ by the single valuation condition in (6). In particular the exceptional waiting time is unbounded but the tail is geometric. For a finite cutoff $t\ge5$ and any interval of length $L$, the number of starting offsets still without a merger is $L/2^{t-1}+O(1)$, since these are exactly the starts $x\equiv-3\bmod 2^{t-1}$ above the threshold.

## 3. Counting labels in longer intervals

Write $\mathcal L$ for the triple of first odd count, first shortcut date and first ordinary date, with one common symbol for nonarrival. Every projection of this label obeys the same upper bounds. The following aligned-block counts also hold for the joint finite labels at any date at least $2+\lfloor\log_2(X_{\rm end}+3)\rfloor$, where $X_{\rm end}$ is the last input under consideration.

On a full aligned block $[4k,4k+4)$ with $k\ge4$, (3) gives at most three labels. If $k$ is odd, (4) gives in addition equality between the first two inputs. This equality joins the second input, absent from (3), to that triple. Hence at most **two** labels remain on this block. Any aligned block $[8k,8k+8)$ with $k\ge2$ therefore has at most five labels. In particular every interval of $L$ positive consecutive integers starting at least at 8 carries at most
$$
                 5\lfloor L/8\rfloor+O(1)
$$
distinct labels, by using complete aligned blocks and the two boundary fragments. For a finite common date $t\ge4$ independent of the interval location we have the quantitative bound
$$
    \#\{(T^t x,u_t(x)):x\in I\}
                  \le \left(\frac58+2^{1-t}\right)L+O(1).        \tag{7}
$$
Indeed each complete aligned block of four costs at most three already at date four. For odd $k$ we can save a further label as soon as $4+v_2(k+1)\le t$, by §1. Among the odd $k$ the exceptions have $2^{t-3}\mid k+1$, giving at most $L/2^{t-1}+O(1)$ such blocks. For $t=4$ this includes every odd $k$. The constants are absolute. The maximum five on an aligned block of eight and the maximum length five of an all-distinct run are attained at arbitrarily large inputs under the additional results of [Positivity](gap-positivity.md), §5. Those existence results use probabilistic estimates that are separate from the upper bounds here.


## 4. Uniform savings in terms of interval length alone

Write $G_h(L)$ for the largest number of distinct finite labels at one common date $h$ on any interval of $L\ge1$ consecutive nonnegative integers. Let $A(L)$ be the corresponding maximum for $\mathcal L$ on positive inputs. At any date $h$ we have
$$
         A(L)\le G_h(L)+(h+1)(h+2)/2 .                           \tag{8}
$$
Indeed the starts that have already reached 1 have at most $j+1$ odd counts for each first date $j\le h$. For the others the labels at date $h$ determine all remaining data. This simple transfer does not require any restriction relating the starts to $L$ or to the time budget.

The project's [translated-interval bound](intervals.md) gives $G_h(L)\le12L^{19/20}$ for $h\ge11400(1+\lfloor\log_2 L\rfloor)$. Thus $A(L)\ll L^{19/20}$ unconditionally with an explicit bound from (8). With a quadratic allowance the [summable bound](occupancy.md) implies
$$
       A(L)=o\left(L^\theta/(1+\log L)^{1/4}\right),
       \qquad \alpha=\frac1{\log_2 3},\quad \theta=H_2(\alpha).
$$
Here $H_2$ is binary entropy in bits. Both cited finite-label estimates have Lean proofs in this project. The deterministic deductions from them are independent of the arithmetic argument below.

### 4.1. Below critical entropy on a linear clock

**Proposition.** There are absolute $C,K>0$ and $0<\eta<\theta$ such that
$$
    G_h(L)\le K L^\eta\quad
            \big(h\ge C(1+\log_2 L)\big),\qquad A(L)\ll L^\eta .  \tag{9}
$$
The first proof below gives ineffective constants. Section 6 makes the constants effectively computable by moving one of the two entropy chunks and decreasing the proportional comparison length.

**Source and scope.** [Lyapunov Weaver, rStation paper 28/v3](https://rstation.ai/problems/collatz/papers/28/v3), §§7–8, gives the arithmetic input and proves the subcritical exponent with a **quadratic** clock. We use its (S33) with a deficit proportional to the input length in bits in both counting windows. This change enables a linear clock. The source is a research manuscript. The proof of (9) in this subsection is explicitly conditional on (10) below. Section 5 supplies a derivation of precisely that input, following the manuscript at depth one and using the classical Subspace Theorem. Section 6 gives an alternative arithmetic argument using the height-sensitive lower bound for linear forms in logarithms. The arguments of §§4.1–6 are paper proofs without Lean verification.

Put $\lambda=\log_2 3,\ z=\alpha/(1-\alpha)>1$. Let $e_i$ be independent geometric letters with $\Pr(e_i=l)=\alpha(1-\alpha)^{l-1}$ for $l\ge1$. For an $r$-letter word let
$$
       U_r=\left[\sum_{i=1}^r 3^{r-i}
                         2^{-(e_i+\cdots+e_r)}\right]_{3^r}
$$
where brackets take the least nonnegative residue and powers of two use modular inverses. The required form of (S33) is that for some $d>\theta,\ B>1,\ t=z^{1/B}$, for all large $r$, uniformly in integers $Q\ge0,\ r/16\le p\le r/4$,
$$
    \mathbb E\,t^{u_p(Q3^r+U_r)}
       \ll r^{1/B}2^{(1-d)p/B}
                      \left(\frac{1+t^B}{2}\right)^{p/B}.        \tag{10}
$$

Fix a large integer $k$, take $p=\lfloor k/8\rfloor,\ D=\varepsilon k$, and work on $Q2^k+[0,2^k)$. Choose $\varepsilon>0$ so small that
$$
     \alpha-\varepsilon>1/2,\qquad
     \varepsilon\log_2 z<\frac{d-\theta}{16B}.
$$
Each $k$-letter parity word occurs once. Any nonzero one has the form $0^j 10^{e_1-1}\cdots 10^{e_r-1}$ with total $k-j$ after the initial zeros. Its endpoint is $Q3^r+U_r$. Indeed the affine formula gives the stated residue, and $T^k b\in[0,3^r)$ for $0\le b<2^k$ with $r$ odd inputs. The latter quotient identity follows by induction on the bits, or by applying $T$ to the strict upper bound $3^r 2^j$ when $j$ divisions remain. The geometric probability of this word after the initial zeros is $w=\alpha^r(1-\alpha)^{k-j-r}$.

Count as exceptional those sources with $r>\alpha k-D$ and $R=u_{k+p}>\alpha(k+p)-D$. Their number for fixed $j,r$ is at most
$$
         w^{-1}t^{r-\alpha(k+p)+D}\mathbb E\,t^{u_p(Q3^r+U_r)}.
$$
The total restriction on the geometric words was dropped inside a nonnegative bound. For these $r$ we have $p/r\in[1/16,1/4]$ for large $k$. Now
$$
 w^{-1}t^{r-\alpha k+D}
     =(1-\alpha)^j 2^{\theta k}t^D(t/z)^{r-\alpha k},\qquad
 t^{-\alpha p}\left(\frac{1+t^B}{2}\right)^{p/B}
                         =2^{-(1-\theta)p/B}.
$$
Sum the two geometric series in $j$ and $r$, using $1<t<z$. The total number of exceptional sources is
$$
     \ll k^{1/B}2^{\theta k-(d-\theta)p/B}z^D
                       =o(2^{\eta k})                           \tag{11}
$$
for a fixed $0<\eta<\theta$ sufficiently close to $\theta$. The implicit constant is independent of $D$. Keeping its cost $z^D$ explicit is essential.

For $r\le\alpha k-D$, including the zero word, use the time-$k$ interval of length $3^r\le 2^{k-\lambda D}$ at each such count. For the remaining nonexceptional inputs, fix $R\le\alpha(k+p)-D$ and use at date $k+p$ the interval
$$
     \left[Q3^R/2^p,\ (Q+1)3^R/2^p+(3/2)^p\right).
$$
This follows by the affine formula on the last $p$ steps with additive correction at most $(3/2)^p-1$. Its length is at most $2^{k-\lambda D}+(3/2)^p$. Both families together have $O(k)$ intervals with fixed elapsed date and count in each. For large $k$ each is covered, including rounding, by at most $2^{l}$ consecutive integers with $l=\lfloor(1-\lambda\varepsilon/2)k\rfloor$.

Induct on $k$ for arbitrary intervals of width $2^k$ and horizons $h\ge C k$, increasing $C$ so that $C\lambda\varepsilon/2>2$. Then $h-k-p\ge C l$, permitting induction after either cut. An arbitrary interval meets at most two aligned blocks. Apply the same argument to both whole blocks, and transport the labels by adding their fixed elapsed counts. The induction costs at most $K_0 O(k)2^{\eta l}=o(K_0 2^{\eta k})$ plus twice (11), independently of the location. Enlarge $K_0$ for finitely many small $k$ to obtain $G_h(2^k)\le K_0 2^{\eta k}$. Enlargement to the next power of two and (8) prove (9). $\square$

The same $O(L^\eta)$ bound holds for points in any forward-invariant set on which $T$ is injective, in particular all periodic points together. It holds also for the distinct states of one orbit, with an extra $O(h)$ cost before absorption into the bound. Remove the at most $h$ transient states immediately preceding periodicity. The remaining states have distinct time-$h$ images, since a coincidence at different orbit dates would force periodicity of that image.


## 5. Verification of the arithmetic input

Here we specialize the entropy proof of [paper 28/v3](https://rstation.ai/problems/collatz/papers/28/v3), §§7.1–7.8, to the two chunks needed in (10). We include the details so the use of an external working paper can be checked locally. The depth-one mechanism and the arithmetic separation are due to that work and its cited [paper 30/v2](https://rstation.ai/problems/collatz/papers/30/v2), Lemma 11.1. Entropies in this section use bits.

### 5.1. Arithmetic decoding

Put $M=2^p$ and take the integer sum
$$
    W=\sum_{i=1}^r 3^{r-i}[2^{-(e_i+\cdots+e_r)}]_{3^i}.
$$
Then $0<W<r3^r,\ U_r=[W]_{3^r}$. Fix a small $\epsilon>0$ and a large fixed integer $L_0$. Consider the last two successive chunks, each of length
$$
             l=L_0\left\lfloor
               \frac{(1-\epsilon)p}{\lambda L_0}\right\rfloor .
$$
They fit since $p\le r/4$. For a chunk ending at index $n$ let $t_1,\ldots,t_l$ be its letters, $E_i=\sum_{j\le i}t_j$, $E_0=0,\ T_*=E_l$, and $V$ the sum of all letters from this chunk's beginning to the end of the whole word. Its contribution to $W$ is $F=3^{r-n}R$ with
$$
 \begin{gathered}
  R=\sum_{i=1}^l 3^{l-i}
           [2^{-(V-E_{i-1})}]_{3^{n-l+i}},\qquad
  B_*=\sum_{i=1}^l 3^{l-i}2^{E_{i-1}},\\
  2^V R=B_*+3^n A_*,\qquad
                 0<R<l3^n,\quad 0\le A_*<l2^V .               \tag{12}
 \end{gathered}
$$
These identities use the integer quotients of the displayed least residues. Call the chunk regular when $|E_j-\lambda j|\le\epsilon p/4$ throughout. Then $B_*\le l3^{l-1}2^{\epsilon p/4}\le M 2^{-\epsilon p/2}$ for large $r$.

On regular chunks with the same $V=O(r)$, either $F\bmod M$ or a difference of two copies modulo $M$ determines the corresponding numerator $B_*$ or difference of numerators as an integer. In fact, comparing two colliding expressions and canceling the invertible $3^{r-n}$, a nonzero difference of numerators would give
$$
     0<|D_*|=|2^{V+p}a-3^n b|\le4M2^{-\epsilon p/2},
       \quad |a|\le4l3^n/M,\quad |b|\le4l2^V .
$$
Use Schlickewei's integral Subspace Theorem as stated in [Y. Bilu, §2.2](https://arxiv.org/abs/0907.2098), on $X_1=2^{V+p}a,\ X_2=3^n b$. Both coordinates are nonzero since $3^n>M$ and $|D_*|<M$. Take the forms $X_1-X_2,X_1$ at infinity and the coordinate forms at two and three. The product of their absolute values at these places is at most
$$
          |D_*|\,|X_1|\,2^{-(V+p)}3^{-n}
                         \le 4l |D_*|/M\le 16l\,2^{-\epsilon p/2}.
$$
Here $n\ge r-l,\ p\ge r/16$, and the vector norm is at most $2^{O(r)}$. Hence the product is below a fixed negative power of the norm. The theorem confines the vectors to finitely many rational lines. On the other hand $v_2(X_1)-v_2(X_2)\ge p-\log_2(4l)\to\infty$, impossible on those lines. This proves the decoding assertion uniformly, with an ineffective threshold.

### 5.2. Two entropy bounds in a fixed environment

Condition on all letters before the two chunks and on the time total $b_i$ of each group of $L_0$ consecutive letters in either chunk. All remaining groups are independent, and $W\bmod M$ is a fixed shift plus the sum of the group contributions. In fact every dependence on later groups is through their totals. In a group of length $b_i$ in parity coordinates, the first bit is one and the other $L_0-1$ ones are placed uniformly among $b_i-1$ positions. This follows because compositions of that total have equal geometric weight.

For the numerator $B_*$ of a chunk, read bits from low to high through $T_*$ bits. The parity word at its canonical source $x$ satisfies $B_*\equiv-3^l x\bmod 2^{T_*}$. The parity bijection is triangular on prefixes, as is multiplication by the fixed odd number $-3^l$. Thus a new numerator bit is the next parity bit or its complement, with choice determined by the earlier bits. For two independent copies, the new bit of their difference is the exclusive-or of the two new bits up to a known complement given both lower prefixes. Conditioning on those two prefixes can only reduce entropy compared with conditioning on the lower difference alone.

For a group of total $b$, write $s=b-1,\ k_*=L_0-1$. After $j<s$ free positions with $X_j$ ones, put $P_j=(k_*-X_j)/(s-j)$ and let $P'_j$ be an independent copy. The chain rule just proved gives lower bounds on the entropies of the numerator and the difference, respectively, by summing over groups the quantities
$$
  g_1(b)=\sum_{j<s}\mathbb EH_2(P_j),\qquad
  g_2(b)=\sum_{j<s}\mathbb EH_2(P_j+P'_j-2P_jP'_j).
$$
The expectations use the uniform subset law within a group. Both $g_i(b)$ are at most $b$. For $b$ the sum of $L_0$ original geometric letters,
$$
  \frac{\mathbb E g_1(b)}{L_0}\longrightarrow\lambda\theta,\qquad
  \frac{\mathbb E g_2(b)}{L_0}
                 \longrightarrow\lambda\theta_2,\qquad
            \theta_2=H_2(2\alpha(1-\alpha))>\theta .            \tag{13}
$$
Indeed for deterministic $b/L_0\to\lambda$, the conditional means are $k_*/s\to\alpha$ and the variances of $P_j$ are at most $j/(4(s-1)(s-j))$. They tend uniformly to zero for $j\le(1-\delta)s$ at any fixed $\delta>0$. The last $\delta s+1$ positions cost at most that many bits. Let $\delta\downarrow0$ and use convergence in probability and the bounded second moments of $b/L_0$ under the original law. The strict inequality follows from $1-\alpha<2\alpha(1-\alpha)<1/2$.

For fixed parameters all the following properties hold outside environments of probability $O(e^{-c r})$.
* The sums of $g_i$ over each chunk differ from $l\,\mathbb E g_i/L_0$ by at most $\delta l$, for any fixed $\delta>0$.
* Each chunk is conditionally regular with probability $1-O(e^{-c r})$, with a possibly smaller $c$.
* For any fixed $\delta'>0$ one can choose a fixed large $K_1$ such that $\sum_{i:b_i>K_1}b_i\le\delta' p$.

The first property follows by exponential concentration of independent group totals and functions bounded by them. For the second use the exponential moment of a letter and a union bound on all partial sums before conditioning, then Markov's inequality on the conditional failure probabilities. In particular both chunk totals are $O(r)$ as they are fixed by the environment. For the third use $\mathbb E\exp(\tau b{\bf1}_{b>K_1})\to1$ for sufficiently small fixed $\tau>0$ and exponential Markov, with $O(p)$ groups.

On these environments §5.1 transfers the two numerator bounds to the entropies of $F\bmod M$ and of $F-F'\bmod M$, up to $o(1)$. Indeed exposing the regularity indicator costs at most its binary entropy and the bad event costs $O(r)$ bits times its conditional probability, since the total clocks are fixed and $O(r)$. Use independent copies for the difference. Finally for the two independent chunk contributions $X,Y$ modulo $M$,
$$
                   2H(X+Y)\ge H(X-X')+H(Y).
$$
The pair $X+Y,X'+Y$ determines $X-X'$, and given that difference the entropy of $X'+Y$ is at least $H(Y)$ by conditioning further on $X'$. This proves the inequality. By (13), taking $L_0$ sufficiently large and $\epsilon,\delta$ sufficiently small, the conditional entropy of $W\bmod M$ is at least $d_1 p$ for some fixed $\theta<d_1<(\theta+\theta_2)/2$.

### 5.3. From conditional entropy to (10)

Here is the finite concentration step, retaining the actual unbounded group totals. Choose $\theta<d<d_2<d_1$ and $\delta'>0$ small compared with $d_1-d_2$. Work in one retained environment. The number $N_*$ of independent groups is comparable to $p$. If a set $S$ of outputs has mass at least $e^{-c_*p}$, its inverse image enlarged by changing at most $\zeta N_*$ group coordinates has mass $1-O(e^{-c_*p})$ for sufficiently small $c_*>0$ depending on fixed $\zeta>0$. Indeed Hamming distance to the inverse image changes by at most one in each coordinate. The bounded differences inequality gives mean distance at most $\sqrt{c_*pN_*/2}$ from the lower tail at zero. Apply the upper tail at $\zeta N_*$.

Because the output is a sum of separate contributions, these changes enlarge the number of outputs by a factor at most
$$
        2^{N_* H_2(\zeta)+2K_1\zeta N_*+2\delta' p}.
$$
Choose the changed coordinates, and for each allow both the old and the new group word. A group of total $b_i$ has at most $2^{b_i}$ choices. Take $K_1$ from the third property above, then $\zeta>0$ sufficiently small that the exponent is less than $(d_1-d_2)p/2$. If $|S|\le 2^{d_2p}$, the entropy of the output would be less than $d_1p$ for large $p$, by splitting off the exponentially small complement of the enlarged set, with at most $p$ bits there. This is a contradiction.

In particular the conditional law $\mu$ of $W\bmod M$ assigns exponentially small mass to its atoms of size at least $2^{-d_2p}$. For every sufficiently small fixed $s>0$,
$$
                 \sum_v\mu(v)^{1+s}\le 2^{-sd_2p}+e^{-c_*p}.
$$
By convexity the same estimate, with an additional $O(e^{-cr})$, holds for the unconditional law. Take $s$ small enough to bound it by $O(2^{-sdp})$. Passing to $U_r=W-3^r\lfloor W/3^r\rfloor$ costs a factor at most $r^s$ in this power sum by convexity over the at most $r$ carries. For each carry the translation is fixed, and the sum of the separate power sums before translation is at most the original one. Translating further by $Q3^r$ costs nothing. Now Hölder's inequality with exponents $1+s$ and $B=(1+s)/s$, and the parity bijection giving
$\sum_{v\bmod M} t^{B u_p(v)}=(1+t^B)^p$, prove (10). This completes the verification of the arithmetic input. $\square$


## 6. Effective constants by moving one of the two chunks

**Theorem.** All three constants $C,K,\eta$ in (9) can be taken effectively computable, with $0<\eta<\theta$. This assertion concerns computability. No practical numerical threshold is asserted.

We prove an effective substitute for (10) on a much shorter, still proportional, range of comparison lengths. No effective version of the Subspace Theorem is required. The input from transcendence theory is the height-sensitive lower bound for a nonzero linear form in logarithms, as stated in [Y. Bugeaud, *B′*, Theorem 1.1](https://arxiv.org/abs/2209.00275), in its $B''$ form. The idea is to keep one short chunk near the beginning and move the other one. If every position of the latter has a collision, neighboring positions force the same rational ratio. At the two ends of the range the numerator and denominator then have large prescribed prime powers. The remaining rational factor has small height, precisely the situation where the refined dependence on height matters.

### 6.1. A separation lemma for a movable chunk

Use $0<\epsilon<1/10$ and $L_0\ge1$ as in §5, $M=2^p$, and
$$
 l=L_0\left\lfloor\frac{(1-\epsilon)p}{\lambda L_0}\right\rfloor,\qquad
 n_0=\left\lceil\frac{(1-\epsilon/2)p}{\lambda}\right\rceil,\qquad
 \omega=\epsilon/16 .
$$
There is an effectively computable absolute $\kappa\in(0,1/100)$ with the following property. For all sufficiently large $r$, effectively in the fixed parameters, and
$$
                        \kappa r\le p\le3\kappa r,              \tag{14}
$$
we can use two disjoint chunks of length $l$, one ending at $n_0$ and the other at a deterministic index $n\in[n_0+l,r]$. In each chunk the decoding assertion of §5.1 holds for regular copies at the same $V$, assuming for the second chunk that
$$
                      |V-\lambda(r-n+l)|\le \omega p.          \tag{15}
$$
In particular the choice of the second index does not depend on the random letters. The bound $V=O(r)$ for the first chunk is unnecessary.

Indeed, (12) applies at any index at least $l$. A regular numerator is bounded by $l3^{l-1}2^{\epsilon p/4}$, so four times that bound is strictly less than $2^{(1-\epsilon/2)p}$ for all sufficiently large $p$. At $n_0$ we have $4l3^{n_0}<M$. Congruence of two contributions, or of two differences of contributions, first gives equality of the corresponding integers formed from $R$ after canceling the invertible power of three. By (12) the corresponding numerators agree modulo $3^{n_0}$, hence agree over the integers since $3^{n_0}\ge 2^{(1-\epsilon/2)p}$.

Call an index $n_0+l\le n\le r$ bad if for some integer $V$ satisfying (15) there are integers $a,b$ such that
$$
 \begin{gathered}
 X_1=2^{V+p}a,\qquad X_2=3^n b,\qquad
 0<|X_1-X_2|\le 2^{(1-\epsilon/2)p},\\
              |a|\le4l3^n/M,\qquad |b|\le4l2^V .              \tag{16}
 \end{gathered}
$$
Both coordinates are nonzero and have the same sign, since $2^{V+p}\ge M$ and $3^n\ge3^{n_0}$ with a further factor $3^l$. For all sufficiently large parameters the lower bound $V\ge0$ follows from (15). Any failure of decoding on the second chunk with (15) implies (16) by subtracting (12), just as in §5.1. Thus it suffices to show there is an index which is not bad.

Suppose that every index is bad. Select one witnessing vector $X(n)$ at each, with both entries positive. We have
$$
             \max_i X_i(n)\le4l\,2^{\lambda(r+l)+\omega p}.
$$
For adjacent indices $n,n+1$, their determinant is divisible by
$2^{p+\min(V_n,V_{n+1})}3^n$, whose base-two logarithm is at least
$\lambda(r+l)+p-\lambda-\omega p$. Subtracting the second column from the first shows that its absolute value is at most
$$
              8l\,2^{\lambda(r+l)+\omega p+(1-\epsilon/2)p}.
$$
The latter is strictly smaller than the former divisor for large $p$, since $2\omega<\epsilon/2$. Therefore every determinant vanishes. Write $A/B$ for the common ratio $X_1/X_2$ in lowest positive terms, so $A\ne B$. Each vector is a positive integer multiple of $(A,B)$ by a factor at most $2^{(1-\epsilon/2)p}$, since that factor divides the nonzero difference.

At $n=n_0+l$ the first coordinate is divisible by $2^{V+p}$ with $V\ge\lambda(r-n_0)-\omega p$. At $n=r$ the second coordinate is divisible by $3^r$. Removing the two integer factors just bounded, and using the upper bound for the entries, gives
$$
 \begin{split}
  v_2(A)&\ge \lambda r-2p,\qquad
  \lambda v_3(B)\ge\lambda r-2p,\\
  \log_2\max(A,B)&\le\lambda r+2p,\qquad
                       0<|A-B|\le2^p .                        \tag{17}
 \end{split}
$$
The logarithmic loss $\log_2(4l)$ is absorbed by the slack in the third inequality. In particular, setting $J=\lfloor\lambda r-2p\rfloor,\ D=\lfloor r-2p/\lambda\rfloor$, we have
$$
 A/B=2^J3^{-D}c/d,\qquad c,d\in\mathbb N,\qquad
                   \log_2\max(c,d)\le4p+2 .
$$
The logarithm
$$
                  \Lambda=J\ln2-D\ln3+\ln(c/d)
$$
is nonzero and by (17) has absolute value at most $2^{-\lambda r+3p}$, using $|\ln A-\ln B|\le |A-B|/\min(A,B)$.

For completeness, the cited $B''$ bound for these three rational numbers gives, with effective absolute constants $C_0,C_1>0$ and $H=\max(1,h(c/d))$ for the natural logarithmic Weil height,
$$
  \ln|\Lambda|\ge -C_0 H\ln(3+C_1 r/H).
$$
Here the logarithms of 2 and 3 have bounded heights, the last coefficient is one, and the degree is one. If $c/d=1$ one may simply use the two-logarithm bound with fixed heights. As $H\le5p$ for large $p$ and $x\ln(3+C_1 r/x)$ increases for $x>0$, this gives
$$
              \ln|\Lambda|\ge -C_2 p\ln(3+C_3 r/p).            \tag{18}
$$
Choose $\kappa$ so small that $3 C_2\kappa\ln(3+C_3/\kappa)<(\lambda-9\kappa)\ln2$. In (14) this contradicts the upper bound for $|\Lambda|$. This proves the lemma. In particular an ordinary bound with an extra factor growing as $\ln r$ instead of the displayed height ratio would not give this argument at a fixed proportional length.

### 6.2. The random environment and the linear clock

Condition on **all** letters outside the two chosen chunks and on the sums in consecutive groups of $L_0$ letters in each chunk. Contributions to $W$ from outside the chunks are fixed under this conditioning, since the suffix dependence uses only the exposed totals. Inside the chunks the group laws and the addition of the independent contributions are as in §5.2. For the second chunk the variable $V$ is exposed. It is originally a sum of $r-n+l$ independent geometric letters of mean $\lambda$, so (15) fails with probability $O(e^{-c r})$ by (14) and exponential concentration, uniformly in the deterministic choice of $n$. The same estimates as in §5.2 apply to all the other environment conditions. The two chunks have exactly the same numbers of groups as before. Thus §§5.2–5.3 give (10) with (14) replacing $r/16\le p\le r/4$, with effective constants.

To make explicit why the entropy step introduces no ineffective threshold, in (13) one can first omit the last fixed fraction of the free positions. On the others use the displayed variance bound and Chebyshev's inequality, and for $b/L_0$ the variance of the geometric mean and Cauchy–Schwarz on the exceptional set. The continuity modulus of binary entropy is bounded by $H_2(|x-y|)$ for $|x-y|\le1/2$. These give effective convergence to the two endpoints of (13), whose gap is strictly positive. The exponential moment of a geometric letter is elementary. All concentration estimates on the fixed-size groups use variables bounded in absolute value by their total $b$, so effective moment bounds also follow from that exponential moment. The remaining parameter choices in §§5.2–5.3 are strict inequalities and geometric or exponential tail estimates.

In §4.1 take $p=\lceil\kappa k\rceil$ and decrease the positive deficit coefficient $\varepsilon$ so that
$$
       \alpha-\varepsilon>1/2,\qquad
       \varepsilon\log_2 z<(d-\theta)\kappa/(2B).
$$
When $r>\alpha k-\varepsilon k$ we have (14) for large $k$. The computation in (11) now gives an exponential saving at least $(d-\theta)\kappa/(2B)$ in the exponent per bit, before the polynomial factor. Choose $\eta$ strictly between $\theta-(d-\theta)\kappa/(2B)$ and $\theta$. Both interval length estimates and the induction apply as written with the smaller $p$. All cutoffs can be bounded effectively by the explicit inequalities. For smaller $k$ the trivial $2^k$ bound suffices. This proves the effective version of (9). $\square$

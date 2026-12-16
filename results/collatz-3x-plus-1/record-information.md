# The information in the density of Collatz arrivals

16 December 2026 · Research manuscript

[Binary fourth moments, §5](tilted-energy.md#5-from-prefixes-to-clocks)
gives the joint bound $15n/16+O(1)$ for the three densities in §7.

Write $T(2z)=z$, $T(2z+1)=3z+2$, and let $D(x)$ be the time of the first visit to 1 under the ordinary rule (one extra step for each odd input of $T$), with $D(x)=\infty$ on nonarrival. Write
$$
 \gamma=\log_2 3,\qquad \sigma=1-\gamma/2,\qquad
 \theta=H_2(1/\gamma),\qquad \chi=1-\theta>0,\qquad L_y=1+\log_2 y .
$$
Here $H_2$ is binary entropy in bits. Let $p$ denote the natural density of starts reaching 1 and $b$ the natural density of starts with bounded orbits.

**Theorem 1.** The numbers $p,b,b-p$ exist and are left computably enumerable. Each has the Turing degree of the corresponding set of starts, respectively those reaching 1, those with bounded orbits, and those eventually entering a cycle other than the cycle of 1. More precisely, there is an absolute rational $c>0$ with the following properties for every integer $X\ge1$.

* A single rational approximation to $p$ of absolute error at most $c/X$ suffices to recover the entire table $(D(x))_{1\le x\le X}$, including all infinite values. There is a version using arithmetic enumeration of inverse words with no forward iteration of any specified start.
* The same precision for $b$ suffices to distinguish escape from boundedness for every $x\le X$. For a bounded orbit one can also recover its eventual cycle. The same precision for $b-p$ distinguishes the basins of nontrivial cycles, taken together, from their complement.
* Every nonarrival at $x$ implies $1-p\ge c/x$. Every escaping start implies $1-b\ge c/x$. Every orbit eventually on a nontrivial cycle implies $b-p\ge c/x$. Thus absence of escape is equivalent to $b=1$, and absence of nontrivial cycles to $b=p$.

The first assertion uses $\log_2 X+O(1)$ bits of precision in **one** constant, independently of the lengths of the successful trajectories. The argument supplies no running-time bound for decoding. Obtaining the required approximation to $p$ has exactly the computability obstruction indicated in the theorem. In particular we neither compute $p$ to arbitrary precision without an oracle nor deduce one of the stated equalities.

Here is the distribution underlying the theorem. Define
$$
 \begin{split}
 \mathcal V&=\{v\ge1:T^i v>v/2
                        \text{ for every }1\le i\le\lfloor\log_2 v\rfloor\},\\
 \mathcal U&=\{v\in\mathcal V:3\nmid v\},\qquad
 r(x)=\text{first member of }\mathcal V\text{ visited from }x .
 \end{split}                                                       \tag{1}
$$
In particular $1\in\mathcal U$. Membership in either test set involves only a short finite path.

**Theorem 2.** The value $r(x)$ exists, is a strict record (the start is a record), and is reached within $O(L_x^2)$ shortcuts. Its distribution for a uniform integer up to $Y$ converges in total variation to a **computable** probability vector $\beta$ supported exactly on $\mathcal U$. For every $\epsilon>0$,
$$
 \boxed{\begin{aligned}
     c_0/v\ \le\ \beta_v&\ll_\epsilon L_v^{2+\epsilon}/v
                                                      &&(v\in\mathcal U),\\
  L_Y^{-3/2}Y^{-\chi}\ \ll\
      \sum_{v>Y}\beta_v&\ll_\epsilon L_Y^{1/2+\epsilon}Y^{-\chi}
                                                      &&(Y\ge2).
 \end{aligned}}                                                    \tag{2}
$$
Here $c_0>0$ is absolute. A computable probability vector means an algorithm can produce finite rational approximants in $\ell^1$ to any required accuracy. Uniform finite averages also give the weighted series
$$
  p=\sum_{v\in\mathcal U}\beta_v{\bf1}_{D(v)<\infty},\qquad
  b=\sum_{v\in\mathcal U}\beta_v{\bf1}_{\text{orbit of }v\text{ bounded}} .
                                                                    \tag{3}
$$
The weights are independent of which of these questions is asked. Section 5 gives the sharp deterministic and randomized exponents for the precision problem with an arbitrary membership oracle on $\mathcal U$. Section 6 bounds the joint prefix complexity of the three densities by $\theta n+O(\log(n+2))$ bits at precision $2^{-n}$. This leading coefficient is optimal for general computably enumerable subsets of $\mathcal U$. Section 7 improves it to $9399/10000$ for the three dynamical densities by using [Tilted compression](tilted-compression.md), part 3, as a separate input. The worst-case lower bounds make no assertion about the particular dynamics of the success set.

**Inputs and status.** The proof uses [Record transfer](record-transfer.md), RT (1), (3), (10), including the proof of its regular extensions using [Integer clocks](integer-clocks.md), IC (13). For the computable distribution we use [Entrance densities](density-rate.md), DR (2)–(3), on a finite set of targets, taking the displayed error uniformly over the first-entrant tests. In particular no assumption about effective first-entry decisions is part of that analytic input. Their specialized external estimates include the published work of T. Tao, [Forum Math. Pi 10 (2022), e12](https://doi.org/10.1017/fmp.2022.8), as specified there. No separation or projection theorem for real correction measures is needed. The companion arguments and this one are paper proofs without formal verification or external review. Computability is meant in the classical existence sense. Fixed integer bounds for absolute constants in the analytic estimates can be built into a program. We do not supply numerical choices for those constants.

## 1. The first failed test

If a start passes the test for a drop to half its value, iterate to the first such drop and restart. The binary rank falls by at least one at each restart. This reaches a failure, possibly 1, in at most
$$
                 B(x)=\lfloor\log_2 x\rfloor
                       (\lfloor\log_2 x\rfloor+1)/2              \tag{4}
$$
shortcuts. There can be an earlier failure along the path. Its first occurrence can be found by checking the prefixes with the indicated finite lookahead.

In fact the first failure is always a record. If it were at a nonrecord $v$, let $w\le v$ be the last preceding strict record. Since $w$ passed, its first drop to at most $w/2$ must still be ahead of $v$, for it would otherwise give a later record. This drop comes within $\lfloor\log_2 w\rfloor\le\lfloor\log_2 v\rfloor$ more steps and is at most $v/2$, a contradiction. This proves (4) for the first visit and $r(x)\le x$. For computation one need only check the records and their lookahead, of length at most $\lfloor\log_2 x\rfloor$. In particular (1) is a total computable function even if $x$ escapes.

Let $\beta_Y$ be the actual law of $r(x)$ on $1\le x\le Y$, with $Y$ an integer. Applying RT (3), (10) to the first failure, whose earlier records passed, gives
$$
   \beta_Y(\{v\})\ll_\epsilon L_v^{2+\epsilon}/v,\qquad
   \beta_Y((A,\infty))\ll_\epsilon L_A^{1/2+\epsilon}A^{-\chi}
                    \quad(A\ge2) .                               \tag{5}
$$
Both estimates are uniform in $Y$. The same upper bounds, up to a constant, hold under bounded nonnegative weights supported on a fixed multiple of $[1,Y]$, normalized by $Y$.

## 2. A computable limiting distribution

For an integer $A\ge2$ first observe entrance into $[1,A]$. If the entrant is $y$, report $r(y)$, and count no mass in case of nonentry. Write $\beta^{(A)}$ for the limiting subprobability of these reported values. It exists by DR (3) at fixed $A$, since for any subset of reports the indicator is invariant under one shortcut at all inputs $>A$. Whenever $r(x)\le A$, this report exists and equals $r(x)$ by forward determinism. Hence for any $0<\delta<1/28$ and $Y\ge4A$,
$$
 \|\beta_Y-\beta^{(A)}\|_1
    \ll_{\delta,\epsilon}
          L_A^{1/2+\epsilon}A^{-\chi}
                     +(\log_2(Y/A))^{-\delta}.                  \tag{6}
$$
Here and below the norm is the sum of absolute masses. Uniform estimates on tests by sets give the norm bound with at most a factor two. In (6) the potentially uncomputable finite-target law is used only in the proof of the error estimate.

Taking $Y$ large simultaneously for two fixed cutoffs shows that $\beta^{(A)}$ is Cauchy in $\ell^1$ and differs from its limit $\beta$ by $O_\epsilon(L_A^{1/2+\epsilon}A^{-\chi})$. Its missing mass tends to zero by (5). Taking $A=\lfloor\sqrt Y\rfloor$ now gives
$$
           \|\beta_Y-\beta\|_1\ll_\delta(\log Y)^{-\delta}.
                                                                    \tag{7}
$$
The same argument with DR (2) gives for any fixed smooth nonnegative density $\phi$ of integral one and compact support in $(0,\infty)$, and any fixed $D_0>0$,
$$
 \left\|\frac1Y\sum_{x\ge1}\phi(x/Y)\delta_{r(x)}-\beta\right\|_1
                            \ll_{\phi,D_0}(\log Y)^{-D_0}.       \tag{8}
$$
In the two uses of $\delta$ here, $\delta_{r(x)}$ denotes a unit point mass.

Each $\beta_Y$ is a rational table computed by (4). For instance fix $\delta=1/32$ in (7) and a single integer upper bound for its constant, enlarged to cover small $Y\ge2$. To reach error $2^{-n}$ it suffices to use $Y=2^m$ with $m$ an integer at least $(C2^n)^{32}$. This is a computability assertion with a very large finite cost. Equation (8) also permits $\log_2 Y=O_\epsilon(2^{\epsilon n})$ for any fixed $\epsilon>0$, with a fixed computable smooth density and sufficiently precise rational approximations to its finitely many weights. One can use a normalized smooth bump on $[1,2]$. Its integral is computable by a Riemann sum with a bounded derivative.

Every odd shortcut gives a value prime to three and all subsequent shortcuts preserve this property. Thus reaching a specified multiple $v$ of three is possible only from $2^jv$, a set of density zero. Since $\beta$ is a probability on a countable set, it is supported on $\mathcal U$. The upper bounds in (2) follow from (5).

## 3. Each allowed failure has positive mass

### 3.1. Regular extensions that pass every earlier test

Fix $v\in\mathcal U$. We construct at every sufficiently large odd depth $d$ a family of legal inverse words ending at $v$ of total slope at least an absolute constant. Here odd depth means the number of odd input states, with no restriction on the parity of $d$. Every state before $v$ on each such path passes the test in (1).

Use the construction of RT (1). In reverse order,
$$
 z_0=v,\qquad 3z_i+1=2^{g_i}z_{i-1},\qquad
 S_i=g_1+\cdots+g_i,\qquad W_i=3^i2^{-S_i}.
$$
Take $g_1$ among six consecutive integers starting at a large absolute $G$, making $z_1$ integral and prime to three by the order of two modulo nine. IC (13) at $z_1$ gives tails of length $d-1$ with total tail weight bounded below absolutely, whose partial sums $S'_k=g_2+\cdots+g_{k+1}$ and additive corrections $B'_k$ satisfy
$$
 |S'_k-2k|\le K_*+k^{3/4},\qquad
 0\le B'_k\le1/2,\qquad
 z_i=(z_1-B'_{i-1})2^{S'_{i-1}}3^{-(i-1)} .                   \tag{9}
$$
Here $K_*$ is absolute, and $S'_0=B'_0=0$. Multiplication by $3\cdot2^{-g_1}$ leaves an absolute positive lower bound for the full weight once $G$ is fixed. For every large enough $G$ the bound $z_i\ge4v2^{\sigma i}$ holds simultaneously, by (9) and boundedness below of $\sigma k-K_*-k^{3/4}$. We also have $S_d\le3d$ for large $d$.

Every even state passes in one step. For each sufficiently large $i$ choose $j=\lfloor\sigma i/8\rfloor\ge1$. We have $i-j\ge1$ and
$$
 S_i-S_{i-j}=2j+O(i^{3/4}+K_*)\le \sigma i,\qquad
 \frac{z_{i-j}}{z_i}
     \le 2\cdot 3^j 2^{-(S_i-S_{i-j})}
     \le 2^{1-2\sigma j+O(i^{3/4}+K_*)}\le1/2 .
$$
This verifies a drop to half in at most $\lfloor\log_2 z_i\rfloor$ steps. The lower threshold on $i$ here is independent of $G$ because the first letter cancels.

There are now only a fixed number of smaller positive $i$ to consider. Increase $G$ once. If $S_i\le\lfloor\log_2 z_i\rfloor$, the endpoint $v$ gives the required drop. Otherwise set $l=\lfloor\log_2 z_i\rfloor<S_i$. There are at most $i$ odd inputs up to $l$. The affine identity gives
$$
 T^l z_i\le 3^i2^{-l}z_i+(3^i-1)/2 <3\cdot3^i .
$$
Indeed the additive correction starts at zero, decreases on even inputs and updates to $(3B+1)/2$ on odd inputs. Since $z_i$ grows uniformly to infinity with $G$ for these finitely many $i$, the last bound is at most $z_i/2$ when $G$ is large enough. This proves the assertion for all states before $v$.

### 3.2. Passing from one root to a density

Use the families in §3.1 at all integer depths $d\in[M,2M]$. Every resulting start $z_d$ has $r(z_d)=v$. The starts are distinct, since the initial segment up to the **first** visit to $\mathcal V$ determines both its odd count and the inverse word. Also $z_d\le v2^{6M}$ and $1/z_d\ge W_d/v$ by the affine identity. For an absolute $c'>0$ this gives
$$
             \sum_{\substack{x\le v2^{6M}\\r(x)=v}}\frac1x
                         \ge c'M/v .
$$
For each fixed $v$ the normalized harmonic sum has the same limit as the natural density by partial summation. Divide by $\ln(v2^{6M})$ and let $M\to\infty$. This proves $\beta_v\ge c_0/v$ with an absolute $c_0>0$.

### 3.3. The lower tail

Write $n=l-1$ for a large integer rank $l$. Choose binary words of length $n$ with $k=\lceil n/\gamma\rceil$ ones. At least $\binom nk/n$ such words satisfy $\gamma u_j>j$ at every positive prefix $j\le n$, where $u_j$ is its count of ones. Indeed each cyclic class has a representative starting just after a minimum of the partial sums of $\gamma\,\text{bit}-1$, since the total is positive and no nonempty partial segment can have zero sum.

Each word is a parity prefix for one residue modulo $2^n$. This is the binary parity bijection, since exposing each successive high bit changes the next parity by an odd coefficient. The residue has two representatives in $[2^l,2^{l+1})$, differing by $2^n$, at least one prime to three. At either representative $v$ the first $n$ iterates exceed $v$ by the linear part alone, and the last step through time $l=n+1$ leaves a value strictly greater than $v/2$. Thus the selected units belong to $\mathcal U$. By Stirling's estimate and the matching upper count in RT §5,
$$
         \#(\mathcal U\cap[2^l,2^{l+1}))\asymp
                                2^{\theta l}l^{-3/2}.            \tag{10}
$$
Using one complete octave above $Y$ and the preceding lower mass proves the second line of (2). This completes Theorem 2. $\square$

## 4. Decoding a table from one scalar

For any computably enumerable $B\subseteq\mathcal U$ put
$$
                          \omega(B)=\sum_{v\in B}\beta_v.
$$
Given an enumerator of $B$, the computable weights give increasing rational lower estimates tending to $\omega(B)$. One takes finite lists without repetitions and nonnegative lower estimates of the weights, keeping the maximum so far. Thus $\omega(B)$ is left computably enumerable. Conversely, given a membership oracle for $B$, one can compute $\omega(B)$ to any precision by the finite $\ell^1$ approximations in Theorem 2.

Fix a rational $0<c_1<c_0$. Suppose a rational $q$ is given with $|q-\omega(B)|\le c_1/(4X)$. Keep enumerating until the lower estimate $l$ satisfies
$$
                          q+c_1/(4X)-l<c_1/X .                 \tag{11}
$$
This test eventually succeeds because the left side tends to at most $c_1/(2X)$. Every member of $B$ at most $X$ must already be listed. A missing such member alone contributes at least $c_0/X$ to $\omega(B)-l$. This proves Turing equivalence, using the given enumeration for the direction from the real to the set. No assertion of unique expansion for arbitrary subsets is used.

The three orbit properties in Theorem 1 are unchanged on passing from $x$ to $r(x)$. For success this uses $1\in\mathcal V$. For boundedness use the equivalence of boundedness and eventual periodicity on positive integers. For nontrivial cycles use the eventual cycle itself. Each property is computably enumerable by dovetailing finite positive witnesses, and for a repetition one records the cycle. The law in Theorem 2 now proves (3) and the corresponding formula with $\omega(B)=b-p$ for nontrivial cycles. The countably many possible multiples of three outside $\mathcal U$ carry zero aggregate limiting mass by total variation convergence.

For $3\nmid x$ the value $r(x)$ belongs to $\mathcal U$ and is at most $x$. For $3\mid x$ write $x=2^a w$ with $w$ odd and put $z=(3w+1)/2$. Then $3\nmid z$, $z\le2x$ and $D(x)=a+2+D(z)$, allowing infinity. Boundedness and eventual cycle are unchanged. Apply (11) at $2X$ and take $c=c_1/8$. This determines the required membership table. The finite witnesses yield first times and cycles, using the bounded prefix to the first failure where needed. For the density gaps, a single $r(x)$ or $r(z)$ witnessing a property or its complement has weight at least $c_0/(2x)$. An unbounded positive orbit tends to infinity because a repeated state would imply boundedness. This proves all the density alternatives in Theorem 1.

### 4.1. Arithmetic enumeration of the first times

There is also a way to decode the time table without following a forward orbit from any queried integer. For each $k=0,1,\ldots$ and every subset $0\le i_1<\cdots<i_d<k$, form
$$
                y=\frac{2^k-\sum_{j=1}^d3^{d-j}2^{i_j}}{3^d}. \tag{12}
$$
Keep positive integers only. The parity bijection shows that the retained integers are exactly the starts with $T^k y=1$ and the indicated odd positions. Indeed the affine equation forces the unique corresponding residue of the start modulo $2^k$. At its first appearance the ordinary time is $k+d$. For a retained $y$ its test (1) can be evaluated from those same positions by the affine formulas on the required prefixes. The available length suffices since $T^k y\ge y2^{-k}$ implies $k\ge\lfloor\log_2 y\rfloor$. Thus (12) enumerates the successful members of $\mathcal U$ as well.

The separate weight computation can also avoid following any queried orbit. Use the uniform law on the integer octave $Y<y\le2Y$ with $Y>X$. The table $2\beta_{2Y}-\beta_Y$ has the same error order as (7). If desired, compute this table by listing all words of length $s=B(2Y)+\lfloor\log_2(2Y)\rfloor$. Assign $y$ to the unique word for which
$$
           2^{-s}\left(3^d y+\sum_{j=1}^d3^{d-j}2^{i_j}\right)
                         \text{ is integral}.
$$
Use the same formula on initial segments to test records through time $B(2Y)$ and their lookahead. This is sufficient by §1. Here the octave is exhausted deterministically.

At stage $k$ refine the lower weight estimate of the finite enumerated set to within $2^{-k}$ and keep earlier lower estimates. Let $K$ be the first stage passing (11) with $2X$ in place of $X$. Continue (12) through
$$
                        K+B(2X)+\lfloor\log_2 X\rfloor+1.       \tag{13}
$$
Every successful $x\le X$ appears by this stage. Indeed the initial reduction to a unit costs at most $\lfloor\log_2 X\rfloor+1$ shortcuts, the first failure costs at most $B(2X)$ by (4), and a successful failure value at most $2X$ already appeared by $K$. Missing starts now have infinite first time. This finishes the arithmetic version of Theorem 1. $\square$

Enumeration in (12) takes exponential effort in the stage. It uses an increasing depth and an approximation to $p$. It gives no speedup over following the trajectory of a successful start. The [circle formula](circle-clock.md) uses two limits without an input approximation to $p$. Its coefficient $L_*(0)$ equals $\sigma\ln2\,p$ by [All dates](all-dates.md), AD (20), so approximating even that one coefficient as a real is Turing equivalent to the success problem.

## 5. Precision versus the length and number of membership queries

Here $B$ may be any subset of $\mathcal U$, supplied solely by a membership oracle. A deterministic procedure must approximate $\omega(B)$ to absolute error at most $2^{-n}$ uniformly over these oracles. There is no restriction on ordinary computation in this comparison. The following upper bounds hold together and the leading exponents are sharp in the worst case:
$$
 \boxed{\begin{aligned}
   \text{maximum bit length queried}
           &\le n/\chi+O(\log(n+2)),\\
   \text{number of queries}
           &\le 2^{(\theta/\chi)n+O(\log(n+2))}.
 \end{aligned}}                                                  \tag{14}
$$
The queries attaining these bounds can be chosen in advance. Thus for $p$ one only needs success queries on the short-test failures in this range. For $b$ use boundedness and for $b-p$ use eventual membership in a nontrivial cycle.

To prove (14), truncate at rank $l=\lceil n/\chi+C\log_2(n+2)+C'\rceil$ with large absolute constants. The upper tail in (2) with $\epsilon=1$ is below $2^{-n-2}$. Sum the weights up to this rank to within $2^{-n-2}$ in total error using (7). The bound on the number of candidates follows from (10). Rounding $n/\chi$ to bounded accuracy suffices.

For the reverse bound take $l=\lfloor n/\chi-C\log_2(n+2)\rfloor$ with $C$ sufficiently large. In the octave of rank $l$ there are $\gg 2^{\theta l}l^{-3/2}$ candidates, each worth at least $c_0 2^{-l-1}$. If, on the all-negative oracle, fewer than half the candidates in this octave were queried, their unqueried total would exceed $2^{1-n}$ for large $n$. Declaring just these unqueried elements to be in $B$ leaves the answers and output unchanged, yet the two admissible output intervals are disjoint. This proves both lower bounds with $-O(\log(n+2))$ in place of the upper errors in (14). Even finite sets suffice for the comparison. It is a worst-case oracle statement, with no consequence of this kind for a specific enumerator of the success set.

### 5.1. The optimal exponent with random bits

With failure probability at most $1/3$ for every $B$, the two optimal worst-case bounds are
$$
 \boxed{\begin{aligned}
  \text{maximum bit length queried}
            &=n/\chi+O(\log(n+2)),\\
  \text{number of queries}
            &=2^{\,2\theta n/(1+\chi)+O(\log(n+2))}.
 \end{aligned}}                                                     \tag{15}
$$
The query-count lower bound holds even for the supremum over $B$ of the **expected** count. For failure probability at most $\eta\in(0,1/3]$, the upper bound on the count needs only an additional factor $O(\log(1/\eta))$. The ordinary work for the upper bounds is polynomial in $2^n$ and $\lceil\log(1/\eta)\rceil$.

**Upper bounds.** Write $\varepsilon=2^{-n}$. Take the dyadic $Y$ of §2 giving error at most $\varepsilon/8$ in (7), and a rank cutoff $L=n/\chi+O(\log(n+2))$ giving $\beta_Y(v>2^L)\le\varepsilon/8$ by (5). Independently sample
$$
                N=\left\lceil C\varepsilon^{-2}\log(8/\eta)\right\rceil
$$
uniform integers from $1$ through $Y$ and compute $v=r(x)$ for each. Count values outside $\mathcal U$ or above $2^L$ as zero contributions. By Hoeffding's inequality the average of all the remaining membership bits, divided in total by $N$, would be within $\varepsilon/4$ of its expectation except with probability at most $\eta/4$.

Choose an integer $\ell=2n/(1+\chi)+O(1)$. For $v\le2^\ell$ query each distinct candidate at most once. There are $O(2^{\theta\ell})$ by (10). In the remaining range $2^\ell<v\le2^L$, $v\in\mathcal U$, let $R$ count the sampled candidates with multiplicities. By (5) take a rational bound
$$
    \mathbb E(R/N)\le W,\qquad
    W\asymp(1+\ell)^{3/2}2^{-\chi\ell},\qquad W\ge\varepsilon.
$$
All rounding of exponents here needs only bounded absolute accuracy, and the constants can be enlarged for small $n$. If $R/N>2W$ return zero. This event costs at most $\eta/4$ by Hoeffding's inequality. Otherwise query only the first $\min(R,M)$ of these candidates, where
$$
                  M=\left\lceil C(W/\varepsilon)^2\log(8/\eta)\right\rceil .
$$
Use their mean times $R/N$ for this range, with zero contribution if $R=0$. Conditional on the indicators of inclusion in the range, the $R$ candidates are independent with the same conditional law. For $R>M$, both the first $M$ and all $R$ give means within $\varepsilon/(16W)$ of their common expectation except with conditional probability at most $\eta/2$, by increasing $C$. Thus this substitution changes the average by at most $\varepsilon/4$ on the good event. Adding the two deterministic errors proves the desired accuracy.

The two exponents agree because $\theta\ell=2n-2\chi\ell+O(1)$. All decisions about which candidates to query can precede the first oracle answer. Each sampled integer has $2^{O(n)}$ bits. Its tests by (4), including the intermediate integer arithmetic, take polynomial time in that bit length. The cutoff choices can use computable approximations to the fixed logarithms to $O(\log(n+2))$ bits, with absolute bounds built into the program as in §2. Storing and sorting the sampled values preserves the claimed ordinary time bound.

**Lower bounds.** On the empty oracle and the oracle consisting of the full rank $l=\lfloor n/\chi-C\log_2(n+2)\rfloor$ in $\mathcal U$, use the same random bits. The two outputs must both be correct with probability at least $1/3$. Their admissible intervals are disjoint by the lower estimate used for (14). Hence a query at this rank occurs with probability at least $1/3$ on the empty oracle. This proves the bound on worst-case length.

For the count choose instead
$$
      l=\left\lfloor 2n/(1+\chi)-C\log_2(n+2)\right\rfloor,\qquad
      A_l=\#(\mathcal U\cap[2^l,2^{l+1})).
$$
Give the $A_l$ candidates independent fair membership bits and all other integers a negative answer. Fix the internal coins. Conditional on any finite adaptive transcript, the unqueried bits remain independent and fair. If at least $A_l/2$ are left, each has weight at least $c_0 2^{-l-1}$. For any fixed output, the conditional chance of accuracy is at most
$$
                  C'\frac{1+2^{l-n}}{\sqrt{A_l}}=o(1).           \tag{16}
$$
Indeed partition the interval of length $2\varepsilon$ for the residual sum into $O(1+2^{l-n})$ intervals shorter than the minimum weight. The sets of positive bits giving a sum in any one such interval form an antichain. Among $m$ independent bits its probability is at most $2^{-m}\binom m{\lfloor m/2\rfloor}$ by Sperner's bound, obtained by counting occurrences on a uniformly random maximal chain. Finally (10) gives (16) for sufficiently large $C$, since $1-\theta/2=(1+\chi)/2$.

After averaging over transcripts and coins, success probability at least $2/3$ requires more than $A_l/2$ queries with probability at least $2/3-o(1)$ under this input law. Thus some finite oracle requires expected count $\gg A_l$. This proves (15).

## 6. A second interpretation of the density

There is a single algorithm driven by fair bits which selects a member of $\mathcal U$ with distribution $\beta$, then halts exactly on seeing its first visit to 1. Thus its probability of halting is precisely $p$. The expected number of random bits needed for the selection alone is finite. Indeed partition $[0,1)$ in increasing order of positive integers $v$ into intervals of lengths $\beta_v$, skipping the empty intervals. The endpoints are computable by §2. Use the bits as a uniform real and stop selecting once its observed dyadic interval lies inside an assigned interval. Conditional on the latter having length $w$, the probability that this inclusion fails at resolution $k$ is at most $\min(1,2^{1-k}/w)$ by the two ends. The endpoint comparisons can also be implemented with bounded precision at each stage. For example compute the cumulative masses through all integers $v\le 2^k$ within $2^{-k}$ and accept only with a margin larger than the error. This increases the bound to $\min(1,C2^{-k}/w)$ once $2^k\ge v$, replacing the earlier bound by one before that. The expected bit cost is therefore $O(1+\mathbb E_\beta\log v)$ by the lower mass and upper tail in (2), which is finite. This counts random bits and gives no bound on the deterministic work of evaluating the endpoints.

The selection does not require any success decisions. Failure to observe a halt in the subsequent computation does not certify nonarrival.

### 6.1. Information content of the digits

Write $s_n(u)$ for the binary word of length $n+1$ representing $\lfloor2^n u\rfloor$ on $[0,1]$, including the integer bit. This fixes the dyadic convention and allows the value 1. Write $K$ for prefix-free Kolmogorov complexity with respect to a fixed optimal machine. For any fixed finite collection of computably enumerable subsets $B_i$ of $\mathcal U$,
$$
         K\big((s_n(\omega(B_i)))_i\big)
                       \le\theta n+O(\log(n+2)).                 \tag{17}
$$
In particular the joint bound holds for $p,b,b-p$. Each of the three reals has upper effective dimension at most $\theta<1$ and hence is not Martin-Löf random.

To see (17), use §2 to compute a finite nonnegative rational table agreeing with $\beta$ to $\ell^1$ error at most $2^{-n-3}$, restricted to $\mathcal U$. Run the enumerations in parallel without repetitions within each list and add the table weights to the corresponding partial sums $q_i$, one new entry at a time. List the initial vector $(\lfloor 2^n q_i\rfloor)_i$ and its successive changes. Values $v\le2^n$ occur in at most $O(1+2^{\theta n}n^{-3/2})$ additions by (10). In each intervening stretch of additions with $v>2^n$, the number of changes is at most the number of coordinates plus $2^n$ times the total increment of the partial sums there. Over all stretches, the total increment is $O((1+n)^{3/2}2^{-\chi n})$ by (2) and the table error. The number of listed vectors is thus at most $2^{\theta n}(1+n)^{O(1)}$.

The finite table guarantees a last vector. Its index in this list, a description of $n$ and one correction in $\{-1,0,1\}$ per coordinate suffice. Encoding both integers with self-delimiting lengths gives (17). The description contains the index itself, so the decoder never needs to detect that enumeration has finished. For nonrandomness, fix a rational $\theta'$ strictly between $\theta$ and one. Enumerate, for each large $n$, the binary cylinders of all words with the given integer bit produced by programs of length at most $\theta'n$. Their total probability at that length is at most $2^{1-(1-\theta')n}$. Tails of this effectively summable sequence give a Martin-Löf test covering the fractional expansion in question. Dyadic rationals are also nonrandom under either convention.

The leading coefficient in (17) is sharp even for one computably enumerable set. In each rank $l$ with $A_l>0$, put $k_l=\lfloor\log_2 A_l\rfloor$. Whenever a new program of length at most $k_l$ halts on the fixed optimal prefix-free machine, enumerate the next candidate in this rank into a set $B_*$. Dovetail these procedures over all ranks. There are at most $2^{k_l}$ such programs by the prefix condition, so there is enough room. From $s_n(\omega(B_*))$, (11) determines all membership bits in rank $l=n-C$ for any sufficiently large fixed integer $C$. Their sum gives the exact number of halting programs of length at most $k_l$. Simulate them in parallel until that count is reached and output the first word of length $k_l+1$ absent from their outputs. The resulting word has complexity greater than $k_l$, and its construction is uniform in the supplied word, whose length gives $n$. Thus by (10)
$$
               K(s_n(\omega(B_*)))
                  \ge\theta n-\tfrac32\log_2 n-O(1).              \tag{18}
$$
This example is specific to the oracle problem. It yields no positive lower bound for the effective dimension of $p$.

For just the table $(D(x))_{x\le2^n}$ there is a direct description conditional on $n$. Supply the number of successful members of $\mathcal U$ up to $2^{n+1}$. The range of this integer is computable from $n$, and (10) gives a fixed-length description of $\theta n-\tfrac32\log_2 n+O(1)$ bits. Enumerate by (12) until this count is reached and continue as in (13). This gives a bound on advice length. The argument gives no algorithm for finding the correct advice from $n$ alone.

## 7. Fewer candidates for the dynamical densities

One can change the test when the property of interest persists along the orbit. Put $l(v)=\lfloor\log_2 v\rfloor$. Take any nondecreasing computable integer deadline $a(v)$ with
$$
                 l(v)\le a(v)\le C l(v),\qquad a(1)=0 .
$$
Use primes for the sets and first failure in (1) with this deadline. Suppose for some fixed $0<\zeta<1$ that
$$
            \#(\mathcal V'\cap[2^l,2^{l+1}))\ll 2^{\zeta l}
                       \qquad(l\ge1).                           \tag{19}
$$
The record proof in §1 applies because the deadline is nondecreasing. The stage bound is $C B(x)$ and $\mathcal V'\subseteq\mathcal V$. In particular
$$
       r'(x)=r'(r(x)),\qquad \beta'=r'_*\beta,\qquad
       \|r'_*\beta_Y-\beta'\|_1\le\|\beta_Y-\beta\|_1 .           \tag{20}
$$
Thus the same samples produce the new law with the same convergence bound. The new law is supported on $\mathcal U'$ since starts prime to three stay prime to three. At each $v\in\mathcal U'$ its mass is at least $\beta_v\ge c_0/v$ because $r'(v)=v$. The earlier records before $r'$ pass within $CL_v$ steps at their own values $v$. By RT (3) with exponent one and (19), uniformly in $Y$,
$$
  (r'_*\beta_Y)((A,\infty))+\beta'((A,\infty))
                     \ll_\epsilon L_A^{2+\epsilon} A^{-(1-\zeta)}
                      \qquad(A\ge2).                            \tag{21}
$$
The empirical term is why (19) includes failures at multiples of three.

For $p,b,b-p$ the membership bit of $r(v)$ equals that of $r'(v)$, so the densities are unchanged. Repeat the proof of (17) with $\beta'$ to obtain
$$
       \boxed{\displaystyle K(s_n(p),s_n(b),s_n(b-p))
                        \le \zeta n+O(\log(n+2)).}               \tag{22}
$$
The advice length for the table through $2^n$ becomes at most $\zeta n+O(1)$ conditional on $n$. The enumeration (12) still recognizes successful failures. If $y\ge2$ and $k<a(y)$, arrival itself witnesses a drop to at most $y/2$. Otherwise the required lookahead is present. In (13) use $\lceil C B(2X)\rceil$ in place of $B(2X)$. With polynomial-time deadlines, the query **upper** bounds (14), (15) for the three properties hold with $\theta,\chi$ replaced by $\zeta,1-\zeta$ for fixed computable exponents admitting efficient rounding. The additional polynomial in the tail bound changes only the logarithmic error in the exponents. These substitutions use the dynamical identities in (20) and need not preserve a general membership bit on $\mathcal U$.

In particular take $a(v)=\lceil4l(v)/3\rceil$. Part 3 of [Tilted compression](tilted-compression.md) on the octave of length $2^l$ bounds the number of original starts having no strict drop below half by $O(2^{\zeta l})$ for $\zeta=9399/10000$. Every failure here belongs to that set. This proves (19) for both sets at this value of $\zeta$ and gives (22). The compression input is a separate paper proof with ineffective constants. All results through §6 are independent of that input.

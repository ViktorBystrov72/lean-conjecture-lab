# Recovering the two Collatz clocks in parallel for almost all successful inputs

16 December 2026 · Paper proof · [First visits](delay.md) · [Clock counts](integer-clocks.md) · [Balanced clocks](balanced-clock.md)

For a positive integer $x$ write
$$
 T(2v)=v,\qquad T(2v+1)=3v+2,\qquad
 y_i=T^i x,\qquad u_i=\#\{j<i:y_j\text{ is odd}\}.
$$
Take $m=\min_{i\ge0}y_i,\ \tau=\min\{i:y_i=m\}$. Both exist even on an escaping orbit. If $m=1$, write $t=\tau,\ d=u_t$. The ordinary first arrival time is $D=t+d$. Let $n=\lfloor\log_2 x\rfloor+1$, $h=\lceil\log_2(2n)\rceil$.

**Theorem A.** A logspace-uniform family of bounded fan-in Boolean circuits of size
$O(n^{3/2}\operatorname{polylog}(2n))$ and polylogarithmic depth takes just the bits of $x$. It returns the exact first-arrival triple $(t,d,D)$ or a failure symbol. Every triple returned is correct, for every input. Moreover,
$$
 \#\{x\le X:m(x)=1,\ \text{the circuit fails on }x\}=o(X).
$$
The lower natural density of the basin of 1 is positive, so the fraction of missed answers **among the successful starts themselves** also tends to zero. The absolute estimate needs only two published results of Tao. Section 8 gives two routes to the denominator.

The bound concerns parallel depth. It gives no improvement in serial running time over every implementation of iteration. A failure is inconclusive. No bound on all first-arrival times, exclusion of nontrivial cycles or exclusion of escaping orbits follows.

**Theorem B.** The additive correction and the largest relative increase on *any* subinterval up to the first global minimum have the following orders. Put
$$
 W_{s,i}=3^{u_i-u_s}2^{s-i},\qquad Z_{s,i}=y_i-W_{s,i}y_s,
 \qquad Z_i=Z_{0,i},
$$
$$
 M=\max_{i\le\tau}Z_i,\qquad V=\max_{0\le s\le i\le\tau} y_i/y_s.
$$
For every function $\omega(x)\to\infty$ the inequalities
$$
 n/\omega(x)\le M,V\le n\,\omega(x)
$$
hold outside a set of natural density zero. This compares the worst correction anywhere along the descent with the bit length. The terminal correction at a first hit of 1 is always below 1.

Here is the simultaneous path control used below. Set
$$
 \gamma=\log_2 3,\quad \sigma=1-\gamma/2,\quad \kappa=1/256,\qquad
 Q=\max_{i\le\tau}|2u_i-i|,\quad
 R=\max_{0\le s\le i\le\tau}(\log_2 W_{s,i}+\kappa(i-s)).
$$
In natural density,
$$
 m=O_{\mathbb P}(1),\quad M=O_{\mathbb P}(n),\quad Q=O_{\mathbb P}(\sqrt n),
 \quad \tau=n/\sigma+O_{\mathbb P}(\sqrt n),\quad
 \#\{x\le X:R>10h\}=o(X).
 \tag{1}
$$
The convention $Y=O_{\mathbb P}(a)$ means
$\lim_{K\to\infty}\limsup_{X\to\infty}X^{-1}\#\{x\le X:|Y(x)|>K a(x)\}=0$.
All starts are included in (1).

## 1. A short edge can bypass a large correction

For $s\le r\le i$ the affine recursion gives
$$
 Z_{s,i}=W_{r,i}Z_{s,r}+Z_{r,i},\qquad
 Z_{s,i}=\frac13\sum_{\substack{s\le j<i\\ y_j\text{ odd}}}W_{j,i}.
 \tag{2}
$$
Each odd step adds $1/2$ after multiplication by $3/2$. Each even step adds zero after division by two. Thus $0\le Z_{s,i}\le Z_i$. Induction gives
$$
 W_{s,i}\le1+Z_{s,i},\qquad
 W_{s,i}\le y_i/y_s\le1+2Z_{s,i}.
 \tag{3}
$$
Indeed $1+Z_{s,i}$ is multiplied by $3/2$ on an odd step and changes to $(1+Z_{s,i})/2+1/2$ on an even step. For the second inequality use $y_s\ge1$.

When $W_{s,s+L}<1$, minimize $W_{s,r}$ over $s\le r\le s+L$. Then $r>s$ and
$$
 Z_r\le W_{s,s+L}Z_s+L/3.
 \tag{4}
$$
Every summand $W_{j,r}=W_{s,r}/W_{s,j}$ in (2) is at most one. Only this minimum inside the next window is needed.

## 2. A finite circuit with one-sided correctness

Use
$$
 B=5n,\qquad w=\lceil\sqrt n\rceil h,\qquad L=4096h,\qquad C=L+8 .
$$
The state space consists of triples $(i,a,c)$ with
$0\le a\le i\le B,\ |2a-i|\le w,\ 0\le c\le C$.
For each eligible pair precompute an integer $A(i,a)$ with
$$
 A(0,0)=x,\qquad A(i,a)\ge0,\qquad 0\le x3^a2^{-i}-A(i,a)<5 .
 \tag{5}
$$
The state represents $y=A(i,a)+c$. The initial state is $(0,0,0)$.

Prepare every row of the transition table independently. A represented value 1 gives the terminal answer $(i,a,i+a)$, and a fictitious zero gives failure. Otherwise examine at most $\min(L,B-i)$ local shortcuts. Take the first positive offset $j$ where either 1 occurs or the new triple is listed. With $b$ local odd inputs, its first two coordinates are $i+j,a+b$, and the third is $T^jy-A(i+j,a+b)$. In a tie report the first hit of 1. If neither event occurs, report failure. Make terminal states absorbing.

If the first table is $F_0$, set $F_{k+1}(v)=F_k(F_k(v))$ simultaneously at all vertices. After $\lceil\log_2(B+1)\rceil$ rounds the initial state points to a terminal answer. Every nonterminal edge increases the time index. Induction proves that on the path from the initial state the odd count and the represented integer are exact. No edge skips the first 1. The intermediate ordinary value omitted by an odd shortcut is $3y+1\ge4$. This proves soundness.

Suppose $m=1,\ \tau\le B,\ Q\le w$, and every length-$L$ subinterval ending by $\tau$ has multiplier at most $1/2$. From any reached state at $s$ we have $Z_s\le c\le C$. If there are at least $L$ steps left, (4) and (5) produce a next listed correction below $C/2+L/3+5\le C$, or the terminal hit. Otherwise the hit itself is in the window. Induction on the remaining time proves success. The hypothesis on multipliers holds when $R\le10h$, since $2^{10h-L/256}=2^{-6h}$. Thus (1) gives Theorem A's absolute estimate, using $\sigma^{-1}<5$ from $3^5<2^8$.

The broader table in [balanced-clock.md](balanced-clock.md) also jumps over missing corrections. Here the narrow odd-count band, the shared forecasts and the cost of accessing rows determine the size bound.

## 3. Circuit size including arithmetic and memory access

### 3.1. Computing all forecasts together

Set
$$
 R_0=3L+\operatorname{bitlength}(C+10)+5 .
$$
Bisect $[0,B+1)$ recursively in the variable $a$. Give the root $P=x2^w$. Each left child inherits $P$. The right child starting $k\ge1$ places from its parent's left end gets $\lfloor 3^kP/4^k\rfloor$. At leaf $a$,
$$
 0\le 2^w x(3/4)^a-P_a<4.
$$
Going left preserves the error. Going right multiplies it by at most $3/4$ and adds less than 1. Set $A(i,a)=\lfloor P_a/2^{i-2a+w}\rfloor$. The shift is in $[0,2w]$, so (5) holds.

At a node of length $m$, retain the low $2m+2w+R_0$ bits and one flag indicating any higher nonzero bit. A lost term $D2^{2m+2w+R_0}$ contributes exactly $3^kD2^{2(m-k)+2w+R_0}$ to the right child. Its new flag is the OR of the inherited flag and overflow from the retained part. Use ordinary truncation with the same flag rule on the left. The leaves furnish $A(i,a)\bmod 2^{R_0}$ and the flag $A(i,a)\ge 2^{R_0}$.

For completeness a multiplication of two $l$-bit integers has size $O(l^{3/2})$ and polylogarithmic depth. Use Toom–3 with blocks of $\lceil l/3\rceil$ bits, product evaluations at $0,1,-1,2,\infty$ and interpolation with fixed rational coefficients. Addition, subtraction and exact division by a fixed positive constant have size $O(l\log l)$ and depth $O(\log l)$ by parallel prefixes of carry maps or remainder maps. Handle signs separately. The recurrence is $5S(\lceil l/3\rceil+O(1))+O(l\log l)$, and $5<3^{3/2}$. The powers $3^k$ can be computed inside the circuit by binary powering, at most a logarithmic factor more.

The long operand at a short node must be split into $m$-bit blocks before multiplication by the $O(m)$-bit factor $3^k$. Only constantly many shifted products overlap at any bit, so a constant number of long additions suffice. The node costs $\widetilde O((m+w+R_0)\sqrt m)$, where the tilde hides powers of $\log(2n)$. Summing $O(n/m)$ comparable nodes per level gives
$$
 \widetilde O(n^{3/2}+n(w+R_0))=\widetilde O(n^{3/2})
$$
in polylogarithmic depth.

### 3.2. Local arithmetic with no false matches

Starting with $(A\bmod2^{R_0})+c$ gives the correct first $L$ parities. Every shortcut loses at most one bit of congruence precision. A set high-bit flag at the source disables *all* tests for 0 and 1 there, including the initial test. Indeed the true starting value is at least $2^{R_0}$ and decreases by at most a factor two per step. With the flag clear the local input is exact. Retain the carry out of this addition and the full local orbit in this case. Another $L+O(1)$ high bits suffice.

Write $2^j T^j y=3^b y+J$, starting with $J=0$. At parity $p\in\{0,1\}$ update $J\gets3^pJ+2^jp$. For a candidate pair in the band, set $A'=A(i+j,a+b)$ and compute
$$
 2^j c'=3^b(A+c)+J-2^j A'
 \tag{6}
$$
as the centered residue modulo $2^{R_0}$. Let $e,e'\in[0,5)$ be the respective forecast errors. Then
$$
 c'=3^b2^{-j}(c-e)+J2^{-j}+e'.
$$
By induction $0\le J2^{-j}\le(3/2)^j-1$. Hence $|2^j c'|\le2^{2L}(C+11)<2^{R_0-1}$, even at unreachable states. Centered recovery is exact, including high-bit targets. The candidate forecasts for $0\le b\le j\le L$ can be wired directly to each row. The work per row is polylogarithmic on $O(\log(2n))$-bit integers.

### 3.3. Following the pointers

There are $N\le(B+1)(w+1)(C+1)=\widetilde O(n^{3/2})$ rows with $O(\log(2n))$-bit addresses. Store a terminal answer as a field in a row. In a doubling round sort the requests together with the table by address, putting each answer before requests with its address. A parallel prefix scan of the latest answer and a sort by original row number implement all simultaneous reads, including repeated requests. Batcher's sorting network, comparisons and scans use $\widetilde O(N)$ gates per round and polylogarithmic depth. There are $O(\log(2n))$ rounds.

All wiring can be generated in logarithmic space. An interval or a Toom–3 recursion node is addressed by a constant-alphabet word of logarithmic length. Its current length and offset can be recomputed with logarithmic-size counters by scanning that word. The remaining operations use bit positions, levels, and for bitonic sorting the usual level numbers and bit masks. Circuit descriptions of gates can be numbered by enumeration with recomputation. No long constant from the specific input is needed by the generator. Inputs with leading zeroes may be rejected.


## 4. Random parity words and two published inputs

The first $K$ parities give a bijection between residues modulo $2^K$ and binary words of length $K$. Replacing $x$ by $x+2^K$ leaves these parities unchanged and changes $T^K x$ by the odd number $3^{u_K}$. This proves the induction step.

Under independent fair bits $p$, the recursion for the correction is
$Z\mapsto(3^p Z+p)/2$. Thus $Z_i$ is a nonnegative submartingale with conditional mean increment $1/4$. Doob's inequality gives $\Pr(\max_{i\le K} Z_i>H)\le K/(4H)$. Conditioning on the first bit being odd costs a factor at most two in any probability. In either model, for $K\ge1,\ H,U>0,\ V_0\ge1$,
$$
 \begin{aligned}
 \Pr\left(\max_{s\le i\le K}Z_{s,i}>H\right)&\ll K/H,\\
 \Pr\left(\max_{s\le i\le K}|2(u_i-u_s)-(i-s)|>U\right)&\ll K/U^2,\\
 \Pr\left(\max_{s\le i\le K}2^{\kappa(i-s)}W_{s,i}>V_0\right)&\ll K/\sqrt{V_0}.
 \end{aligned}
 \tag{7}
$$
For the first line use (2). The second follows from the maximal inequality for partial sums of independent signs by writing each interval sum as a difference. For the third fix $s$ and use the nonnegative supermartingale $(2^{\kappa(i-s)}W_{s,i})^{1/2}$ in the fair-bit model. Its mean factor is $2^{\kappa/2}(1+\sqrt3)/(2\sqrt2)<1$. Sum the maximal estimates over $s$ before imposing the first bit.

We use two propositions from T. Tao, [*Almost all orbits of the Collatz map attain almost bounded values*](https://doi.org/10.1017/fmp.2022.8), Forum of Mathematics, Pi **10** (2022), e12. We state both in the present notation.

* **Proposition 1.11, first-passage stabilization.** Take $\alpha=1.001$. Let $N_y$ be sampled from the odd integers in $[y,y^\alpha]$ with weights $1/v$. Let $P_z(v)$ be the first odd iterate at most $z$. Use $\partial$ on failure and $P_z(\partial)=\partial$. For large $z$,
$$
 d_{\rm TV}\big(P_z(N_{z^\alpha}),P_z(N_{z^{\alpha^2}})\big)\ll(\log z)^{-c}.
 \tag{8}
$$
  Tao uses the value 1 on failure. The same proposition bounds both failure probabilities by $O(z^{-c})$, so the change is harmless. The exponent $c>0$ can decrease from line to line.
* **Proposition 1.14, fine-scale mixing.** For independent letters $\Pr(g_i=r)=2^{-r}$, $r\ge1$, let
$$
 S_j=\sum_{i\le j}g_i,\qquad B_j=\sum_{i=1}^j 3^{i-1}2^{-S_i},\qquad
 \rho_j(a)=3^j\Pr(B_j\equiv a\bmod 3^j).
$$
  These dyadic rationals make sense modulo all powers of three. Lift the densities to $\mathbb Z_3$ with Haar probability measure. Then
$$
 \|\rho_j-\rho_l\|_1\ll_A l^{-A}\qquad(j\ge l\ge1,\ A>0).
 \tag{9}
$$
  Indeed $B_j\equiv B_l\bmod3^l$, so the norm is the oscillation in Tao's proposition.

The argument for (1) does not use mixing conditional on $S_j$ or a lower bound at every individual ternary unit.

## 5. Overlapping descent windows in logarithmic density

Put $l_j=\alpha^j l_0,\ X_j=2^{l_j}$ for $j\ge-1$, starting with large $l_0$. Take $N=N_{X_{J+1}}$ with $J\ge2$ and put $N_*=l_J$. For $1\le j\le J$,
$$
 d_{\rm TV}\big(P_{X_j}(N),P_{X_j}(N_{X_{j+1}})\big)
 \ll\sum_{k=j}^{J-1}l_k^{-c}\ll l_j^{-c}.
 \tag{10}
$$
In fact $P_{X_j}\circ P_{X_k}=P_{X_j}$ for $k\ge j$, including failures. Apply (8) at each $X_k$ and use contraction of total variation under the further passage to $X_j$.

### 5.1. A test on the single first-passage location

First work with the local source $N_{X_{j+1}}$. For $K_j=\lceil l_j/8\rceil$ the first $K_j$ parities have total variation distance $O(2^{K_j}/X_{j+1})$ from independent fair bits with the first bit odd. For any union of odd residue classes the unweighted discrepancy on every subinterval is at most $2^{K_j}$. Summation by parts with weight $1/v$ and normalization give the assertion.

Except with probability $O(2^{-c l_j})$, an odd value at most $X_{j-2}$ occurs by time $K_j$. Indeed for all $\lceil K_j/2\rceil\le r<K_j$ we may require $W_{0,r}\le 2^{-r/8}$, at least one odd $y_r$ among these indices, and $\max_{r\le K_j}Z_r\le2^{l_j/2}$. These follow from a binomial tail with $7/(8\gamma)>1/2$, the fair parities and (7), respectively. At an odd index in this range
$$
 y_r\le2^{(\alpha^2-1/128)l_j}+2^{l_j/2}<2^{\alpha^{-2}l_j}
$$
for large $l_j$, since $\alpha^2-\alpha^{-2}<1/128$.

Set $\delta=1/4000$. Outside another error of the same order the point $v=P_{X_j}(N_{X_{j+1}})$ lies in $[X_j^{1-\delta},X_j]$. A larger overshoot starting from the preceding odd value above $X_j$ would force at least $\lfloor\delta l_j\rfloor-1$ consecutive even inputs among the first $K_j$ bits. Sum over their possible starts.

Take $A_0\ge1$ and put
$$
 H=A_0N_*,\qquad U_j=A_0\sqrt{N_*}(l_j/N_*)^{1/3},\qquad
 V_j=\min(N_*^4,2^{\delta l_j}).
$$
Require that $v$ exists in the indicated range and that the segment from $v$ to the first odd value at most $X_{j-2}$ has length at most $K_j$ and satisfies all three bounds in (7) on every subinterval, with thresholds $H,U_j,V_j$. At $j=1$ stop at $X_0$ instead. This is a test of **one integer $v$** and its deterministic future. The failure probability in the local model is
$$
 \ll 2^{-c l_j}+l_j/H+l_j/U_j^2+l_j/\sqrt{V_j}.
 \tag{11}
$$
We applied (7) to the entire initial segment before restricting to its subintervals. Independence after a first-passage time is never required.

### 5.2. Simultaneous control and the two overlaps

From $N$ denote the first odd passage times of the $X_j$ by $b_j$, measured in $T$-steps. Apply (10) to transfer (11) to each $b_j$. At the top require the bounds from $0$ to $b_{J-1}$ directly under the local law at $j=J$, also with length at most $K_J$. All the times $b_0,\ldots,b_J$ then exist. The union of errors has probability
$$
 \ll l_0^{-c}+A_0^{-1}+A_0^{-2}+N_*^{-1}.
 \tag{12}
$$
Use $\sum l_j=O(N_*)$, $\sum(l_j/N_*)^{1/3}=O(1)$, $\sum l_j^{-c}=O(l_0^{-c})$, and $\sum l_j2^{-\delta l_j/2}\ll l_0^{-c}$. For estimates involving only multipliers, lengths and existence one can drop the terms in $A_0$ by dropping the other tests.

Each complete passage $[b_j,b_{j-1}]$ has
$$
 2^{\kappa(b_{j-1}-b_j)} W_{b_j,b_{j-1}}
 \le 2^{\kappa K_j}X_{j-1}/X_j^{1-\delta}<1
 \tag{13}
$$
for large $l_0$, by (3) and $1-\delta-\alpha^{-1}>\kappa/8$. Hence the weighted multiplier on any subinterval up to $b_0$ is at most $N_*^8$. There are at most two incomplete ends at cost $N_*^4$ each, including the possible first segment from 0 to $b_J$. Summing the $U_j$, with the top included a second time, bounds the prefix imbalance by $O(A_0\sqrt{N_*})$. The total length is $O(N_*)$.

For the correction we use both windows covering a passage. Initially $Z_i\le H$ up to $b_{J-1}$. If $i\in[b_j,b_{j-1}]$, $1\le j<J$, then
$$
 W_{b_{j+1},i}\le\frac{X_j}{X_{j+1}^{1-\delta}}V_j
 \le 2^{(1+\delta-\alpha(1-\delta))l_j}<1/2,\qquad
 Z_{b_{j+1},i}\le H.
 \tag{14}
$$
The first estimate uses the actual ratio across the preceding full passage and the multiplier test on the current one. The second uses the preceding window extending through the current passage. By (2) this proves $Z_i\le 2H$ down to $b_0$ by induction.

For the tail after $b_0$, the time to the first global minimum and the height up to it are bounded over the finite set of starts $1\le v\le X_0$. This only uses well-ordering. If the original minimum occurred earlier, truncate there. Otherwise the remaining contributions to time, imbalance and $R$ cost a constant depending on $X_0$, and $Z_i\le y_i$ controls the correction on the tail.

Fix $l_0,A_0$, let $J$ grow, and then make the fixed thresholds arbitrarily large. Since $n\ge N_*$, (12)–(14) give
$$
 m=O_{\mathbb P}(1),\qquad M=O_{\mathbb P}(n),\qquad
 Q=O_{\mathbb P}(\sqrt n),\qquad \Pr(R>9h)=o(1)
 \tag{15}
$$
in upper logarithmic density on odd $x\le Y$. More explicitly, the last assertion means $\sum_{x\le Y,\ x\ {\rm odd},\ R(x)>9h(x)}1/x=o(\log Y)$, and the first three have the corresponding successive limits. To pass from the windows to this statement sum over $[X_j,X_{j+1})$, extending the final partial window to a full one. Its enlarged upper endpoint has logarithm at most $\alpha\log Y$. Any fixed initial range contributes $o(\log Y)$.


## 6. From odd logarithmic density to natural density

The next argument works for arbitrary dense subsets of one interval. We count inverse paths at many depths and keep a wide range of starting heights. This avoids any need to prescribe the exact division sum in (9).

### 6.1. Positivity almost everywhere

By (9), $\rho_d\to\rho$ in $L^1(\mathbb Z_3)$, with $\rho\ge0$ of integral one. The integrals on the classes $0,1,2\bmod3$ are $0,1/3,2/3$ respectively, by the parity of $g_1$. Increasing $g_1$ by two divides $B_d$ by four and divides the word probability by four. This injection gives
$$
 \rho_d(a)\ge\tfrac14\rho_d(4a),\qquad
 \rho(a)\ge\tfrac14\rho(4a)\quad\text{almost everywhere}.
$$
The passage to the limit uses preservation of Haar measure by multiplication by 4. On either unit class the zero set is therefore contained in its inverse image up to a null set, hence is invariant up to a null set.

Multiplication by 4 is ergodic on each unit class. Cubing gives $v_3(4^{3^k}-1)=k+1$ by induction. Thus at every level $3^d$ all $3^{d-1}$ subcylinders of a given unit class form a single cycle. An invariant set has the same relative measure in every such cylinder. Approximation of the set by unions of cylinders makes its relative measure equal to its square. The positive integrals on both classes give
$$
 \rho>0\quad\text{almost everywhere on }\mathbb Z_3^\times .
 \tag{16}
$$
Consequently for any $\delta_0>0$ there are $\eta>0$ and $d_0$ such that for $d\ge d_0$
$$
 \#\{a\bmod3^d:3\nmid a,\ \rho_d(a)<\eta\}<(\delta_0/4)3^d .
 \tag{17}
$$
Choose $\eta$ with the unit part of $\{\rho<2\eta\}$ of measure less than $\delta_0/8$, then use $L^1$ convergence.

### 6.2. Propagating a dense set up the inverse tree

**Lemma.** For every $\delta_0>0$ there are $c_0,c_1>0$ such that, for all sufficiently large $X$, the following holds. Let $A\subset[X,2X)$ consist of integers coprime to 6 and satisfy $|A|\ge\delta_0 X$. There are distinct odd $z\in(2X,X^{11/10})$, each reaching some $a\in A$ by a path lying entirely above $c_0X$, with
$$
 \sum_z1/z\ge c_1\log X .
 \tag{18}
$$

**Proof.** Put $N=\log_2 X$. For every integer $N/100\le d\le N/50$ we have $3^d=o(X)$ uniformly. Each residue appears at most $X/3^d+1$ times in our interval. By (17),
$$
 \sum_{a\in A}\rho_d(a)\ge\eta\delta_0 X/2 .
 \tag{19}
$$
Remove words with $S_d>3d$ or with $S_j<(7/4)j$ at some $J\le j\le d$, for a sufficiently large constant $J=J(\delta_0)$. Chernoff bounds for sums of independent geometric letters of mean two give removed probability $O(e^{-cJ})$. Since each word gives just one class, this costs at most $3^d(X/3^d+1)O(e^{-cJ})$ in (19). Keep at least $\eta\delta_0X/4$.

For each retained word and $a\in A$ with $a\equiv B_d\bmod3^d$, form
$$
 z_0=a,\qquad z_j=\frac{2^{S_j}}{3^j}(a-B_j),\qquad
 3z_j+1=2^{g_j}z_{j-1}\quad(1\le j\le d).
 \tag{20}
$$
These are integers since $B_d\equiv B_j\bmod3^j$. The recursion gives oddness, and $0<B_j\le(3/2)^j-1=o(X)$ gives positivity. Each $z_{j-1}$ is odd, so $g_j$ is the exact number of divisions from $3z_j+1$ down to $z_{j-1}$.

For $j\ge J$ we have $z_j\ge(X/2)(2^{7/4}/3)^j>2X$ after increasing $J$. For $j<J$, $z_j\ge(X/2)(2/3)^J$ suffices. Intermediate even values are at least the next odd one. Also $z_d\le 2X\,2^{3d}<X^{11/10}$ for large $X$, and
$$
 1/z_d\ge(3^d/(2X))\,2^{-S_d}.
$$
The word probability is $2^{-S_d}$. At fixed $d$ all pairs of words and targets give distinct starts because their odd forward paths are unique. The harmonic mass at each depth is at least $\eta\delta_0/8$.

A start counted at depths $d_1<d_2$ has its first target equal to $z_{d_2-d_1}$ in the longer word. Thus $d_2-d_1<J$, since that target is below $2X$. Multiplicity is at most $J$. Sum over the chosen depths and divide by $J$. This proves (18). $\square$

### 6.3. Transfer of the exceptional sets

First $m=O_{\mathbb P}(1)$ on the integers coprime to 6 in $[X,2X)$. Otherwise there would be a fixed $\delta_0>0$ and arbitrarily large fixed $H_0$ such that at arbitrarily large $X$, at least $\delta_0X$ such targets have $m>H_0$. Every start produced by (18) also has $m>H_0$ once $c_0X>H_0$. This contradicts (15), since $c_1$ is independent of $H_0$.

For any fixed positive fraction of exceptional targets for $M,Q$ or $R$, discard those with $m>H_0$ at a loss of less than half the fraction. In the resulting application of (18) the first global minimum of the start occurs on the tail beginning at $a$. Hence
$$
 M(z)\ge M(a),\qquad R(z)\ge R(a),\qquad Q(z)\ge Q(a)/2 .
 \tag{21}
$$
These follow from (2), inclusion of subintervals, and writing a tail prefix as a difference of two full prefixes. We have $n(z)\le2n(a)$ and $h(z)\le h(a)+1$ for large $X$. The same contradiction with (15) now gives, on the integers coprime to 6 in these intervals,
$$
 M=O_{\mathbb P}(n),\qquad Q=O_{\mathbb P}(\sqrt n),\qquad
 \#\{a:R(a)>(19/2)h(a)\}=o(X).
 \tag{22}
$$
For example $R(a)>(19/2)h(a)$ implies $R(z)>9h(z)$ for large $X$.

For a general $x\in[X,2X)$ let $k=v_2(x),\ v=x/2^k,\ g=v_2(3v+1)$ and
$$
 y=(3v+1)/2^g=T^\ell x,\qquad \ell=k+g.
$$
Then $y$ is coprime to 6. Outside any preassigned small fraction, $\ell$ is bounded by a constant. First bound $k$ by counting multiples of a power of two. For each remaining $k$, $g\ge G$ requires one class of $v\bmod2^G$. For fixed $k,g$ the map $x\mapsto y$ is injective with $y\asymp x$, so only finitely many dyadic intervals for $y$ are needed.

Always $m(x)\le m(y)$. If $\tau(x)>\ell$, then $\tau(x)=\ell+\tau(y)$ and
$$
 M(x)\le\tfrac12+\tfrac32M(y),\qquad
 Q(x)\le\ell+Q(y),\qquad R(x)\le\ell+R(y).
$$
For the first estimate the initial correction is at most $1/2$, and then use (2) and $W_{0,i}(y)\le1+M(y)$. Each step adds at most 1 to the weighted logarithm in $R$. If $\tau(x)\le\ell$, all three statistics are bounded. This proves (22) on all starts with any fixed coefficient strictly above $19/2$ in the last assertion, for example $39/4$. Summing over decreasing dyadic intervals gives the versions on $[1,X]$.

### 6.4. The time of the first global minimum

The positive integers $y_i$, $i<\tau$, are distinct. A repetition before $\tau$ would have completed a period containing its minimum already. Thus
$$
 E=\sum_{\substack{0\le i<\tau\\ y_i\text{ odd}}}\log_2(1+1/(3y_i))
 =O(1+\log(1+\tau))
$$
by the harmonic sum. Taking logarithms of the exact step ratios yields
$$
 \sigma\tau=\log_2 x-\log_2 m+\tfrac{\gamma}{2}(2u_\tau-\tau)+E .
 \tag{23}
$$
With $m\ge1$ and $Q=O_{\mathbb P}(\sqrt n)$, absorb the logarithm in $\tau$ to obtain $\tau=O_{\mathbb P}(n)$. Now $m=O_{\mathbb P}(1)$ in (23) proves the time estimate in (1).


## 7. Why the correction can reach the scale of the bit length

The upper bounds for Theorem B follow from (3) and (22). For the lower bounds take $x$ uniform on $[2^N,2^{N+1})$, so $n=N+1$, and let $K=\lfloor N/3\rfloor$. Its first $K$ parities are exactly independent fair bits. With probability $1-o(1)$ we have $\tau\ge K$, since otherwise $m\ge2^{N-K}$, contrary to tightness on dyadic intervals.

Extend the bits by an independent fair continuation. Start an excursion with $W_0=1$, multiply by $1/2$ or $3/2$ according to the bits, and stop at the first $W_\nu\le1/2$, $\nu\ge1$. Restart from 1 using unused bits. Successive excursions are independent and identically distributed by partitioning over the possible stopping times. Their lengths have exponential tails, since for the process without a restart
$$
 \Pr(\nu>k)\le\Pr(W_k>1/2)\le\sqrt2\left(\frac{1+\sqrt3}{2\sqrt2}\right)^k .
$$
Thus for some $c>0$, the first $\lfloor cN\rfloor$ excursions fit in $K$ bits with probability $1-o(1)$.

In one excursion stop the positive martingale on exiting $(1/2,H)$, $H>1$. The stopped process is bounded by $3H/2$ and exits almost surely. If $p$ is the chance of an upper exit, then
$$
 1\le(1-p)/2+(3H/2)p,\qquad p\ge1/(3H-1).
$$
The probability that no subinterval before $\tau$ has $W_{s,i}\ge H$ is at most
$$
 o(1)+\left(1-\frac1{3H-1}\right)^{\lfloor cN\rfloor}.
$$
The two failure events about $\tau$ and the lengths were added separately. In particular, we never conditioned heights on lengths.

For $H=\varepsilon n+2$, $0<\varepsilon<1$, the upper limit is at most $\exp(-c'/\varepsilon)$ for an absolute $c'>0$. A single such subinterval implies $M\ge H-1,\ V\ge H$ by (2)–(3). Let $N\to\infty$ and then $\varepsilon\downarrow0$. Full dyadic intervals cover $[1,X]$ with a factor at most two and negligible fixed initial segment. This proves Theorem B and the same order for $\max_{s\le i\le\tau}W_{s,i}$.

Thus a representation storing the correction at *every* time needs more than an $o(n)$ band on almost every trajectory up to its first minimum. Short edges in (4) avoid that requirement.

## 8. A positive denominator

The central clock counts of [integer-clocks.md](integer-clocks.md), Theorem 2, already imply the required positive lower density. We give an alternative argument using only the scalar mixing in (9). This also gives positive lower density for the basin of every fixed nonperiodic odd root coprime to three.

The scalar part of §§2 and 4 of [integer-clocks.md](integer-clocks.md), formula (13), supplies absolute $c_*,K_*>0$ such that for each unit $a$ and every sufficiently large $d$, words satisfying
$$
 B_d\equiv a\bmod3^d,\qquad B_d\le1/2,\qquad |S_d-2d|\le K_*+d^{3/4}
$$
have total weight $\sum 3^d2^{-S_d}\ge c_*$. Its scalar proof uses only (9) from this note. Neither the present denominator nor joint mixing enters that proof.

### 8.1. Positive harmonic mass above a threshold

Let $N=\log_2 X$, $\lambda=2-\log_2 3$. The odd root 5 is nonperiodic for the Syracuse map since $5\mapsto1\mapsto1$. Take all $d$ for which $\lambda d/N$ lies in a fixed nondegenerate closed subinterval of $(\alpha,\alpha^2)$. At each of these $\gg N$ depths take the words just supplied for $a=5$. By (20),
$$
 z_d=2^{S_d}3^{-d}(5-B_d)\in[X^\alpha,X^{\alpha^2}]
$$
for all large $X$. At each depth the harmonic mass is at least $c_*/5$ and distinct depths give disjoint sources. Thus an odd $z$ sampled with weights $1/z$ in this interval hits 5 with probability bounded away from zero.

### 8.2. The first passage cannot concentrate on a set of vanishing relative size

For any $A_X\subset[1,X]$ with $|A_X|=o(X)$ we claim
$$
 \Pr(P_X(z)\in A_X)=o(1).
 \tag{24}
$$
The same holds along an arbitrary subsequence. The local estimate of §5.1 places the first odd passage below $X$ within $K=\lceil N/8\rceil$ shortcuts outside probability $o(1)$. Its point $a$ is then at least $X^{3/4}$, with $1\le d\le K$ odd inputs. We have $B_d\le(3/2)^K=o(X^{3/4})$, so each unnormalized source weight is at most $2\cdot3^d2^{-S_d}/a$.

Partition $[X^{3/4},X]$ into its intersections with $(X/2^{j+1},X/2^j]$. In the $j$-th piece the last division count $g_1$ exceeds $j$ since the preceding odd value exceeds $X$. At fixed $d,j$ the sum of unnormalized weights is at most
$$
 \frac{2^{j+2}}{X}\,3^d\left(\frac{X}{2^j3^d}+1\right)\Pr(g_1>j)
 \ll 2^{-j}.
$$
Here $3^d\le3^K=o(X^{3/4})$. Sum over $d\le K$ and normalize by the source harmonic mass of order $N$. The contribution from $j\ge J$ is $O(2^{-J})+o(1)$.

For fixed $J$, the contribution of $A_X$ in the remaining pieces at any one depth is bounded before normalization by
$(2^{J+2}/X)\sum_{a\in A_X}\rho_d(a)$. The $\rho_d$ are uniformly integrable by (9). In particular,
$$
 \sum_{a\in A_X}\rho_d(a)\le H|A_X|+(X+3^d)\int_{\{\rho_d>H\}}\rho_d .
$$
This is $o(X)$ uniformly for $d\le K$ by choosing $H$ large and then $X$ large. Sum over $d$, normalize and let $J\to\infty$ to obtain (24).

If the basin of 5 had lower natural density zero we could take for $A_X$ all its members in $[1,X]$ along a subsequence. For $X>5$ any source in §8.1 reaching 5 has $P_X(z)\in A_X$, contradicting (24). This proves the positive lower density for 5 and hence for 1. The proof with any fixed nonperiodic odd root coprime to three works verbatim, without a uniform claim on the dependence on that root. Together with (1) this completes Theorem A.

## 9. Scope and related work

For any fixed odd target $a\ge1$, replace the terminal test by equality to $a$ and add $\operatorname{bitlength}(a)$ to $R_0$. A high-bit source cannot reach $a$ within $L$ steps. If the global minimum occurs before the first hit, it is one of finitely many $m\le a$, each with a fixed remaining segment when it reaches $a$. The margins $\sigma^{-1}<5$ and $39/4<10$ in §6 absorb these extra steps. The number of missed first visits is again $o(X)$. The intermediate even output of an ordinary odd step cannot equal an odd target.

There is also an estimator of $(m,\tau)$ on all starts. Store the smallest observed value up to $n$, with its first time, merging these records during doubling. Treat larger values as a single symbol. Include every tested point up to the selected edge or terminal failure, including points of a final incomplete window. Under $m\le n,\ \tau\le B,\ Q\le w,\ R\le10h$, (4) ensures coverage up to the first minimum. This gives the exact pair outside $o(X)$ starts. A reported $m>1$ by itself carries no certificate of global minimality.

Natural-density control of the minimum and time to descent has precedents in research manuscripts, including [Allikvere](https://doi.org/10.5281/zenodo.21499244) and [rStation 6](https://rstation.ai/problems/collatz/papers/6). The proof here uses a many-depth inverse count to pass from (15) to (1), and controls $M$ across overlapping passages. The excursions in §7 concern every subinterval through the global minimum. An extremum relative to the initial value over an early block, as studied in [rStation 340](https://rstation.ai/problems/collatz/papers/340), is a different statistic. For inverse density and the selection in §8 see [El Jaouhari](https://doi.org/10.5281/zenodo.23377671) and the comparisons in [integer-clocks.md](integer-clocks.md). These manuscripts are distinct from the published inputs stated in §4.

The circuit argument combines short edges, shared low bits of forecasts with deterministic centered recovery, a sorting implementation of repeated reads, and a width bound derived from the path estimates. The local work on each row has logarithmic length. The depth bound comes from computing those rows simultaneously and composing a fixed table. It does not give a closed formula for the unknown odd count at every start.

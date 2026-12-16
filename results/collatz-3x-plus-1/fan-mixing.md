# Averaging the first Collatz minimum over powers of three

16 December 2026 · Research manuscript

Use $T(2x)=x,\ T(2x+1)=3x+2$, counting odd inputs by $u_s$ over the first $s$ steps. Put
$$
 \gamma=\log_2 3,\qquad \sigma=1-\gamma/2 .
$$
For a positive integer $x$ use its global minimum $m(x)$, the first shortcut time $s(x)$ attaining it, and the terminal coordinate
$$
         v(x)=\frac{x3^{u_{s(x)}(x)}}{2^{s(x)}m(x)}.
$$
In particular the event of reaching 1 is $m(x)=1$. All these quantities are defined without assuming boundedness of the orbit. We use $\xi$ for the limiting law of $(m,v)$ on integer octaves, as in [Minimum local time](minimum-local-time.md), ML (26)–(28), and $\pi$ for its first marginal. In formulas involving the Gaussian density we also use the usual circle constant.

Given a bounded continuous real $G$ on $\mathbb N_{>0}\times[0,1]$ with the discrete topology on the integer coordinate, put
$$
        g(x)=G(m(x),v(x)),\quad
        f_{H,j}(z)=g(\lfloor2^H3^j z\rfloor),\quad 1\le z<2,
        \qquad
        A_{H,K}(z)=\frac1K\sum_{j=0}^{K-1} f_{H,j}(z).
$$
Here $H$ is a positive real parameter, $j$ is integral and $K$ is a positive integer. For convenience set $g(0)=0$.

**Theorem 1.** If $H\to\infty,\ K/\sqrt H\to\infty,\ K=o(H)$, then
$$
       \boxed{\displaystyle
       \int_1^2 |A_{H,K}(z)-\xi(G)|^2\,dz\ \longrightarrow\ 0.}   \tag{1}
$$
The same holds on any interval of $K$ consecutive indices starting at $j_0=o(H)$, possibly negative, since this just replaces $H$ by $H+\gamma j_0$. In particular, on such rows the fraction reaching 1 tends in mean square to $p=\pi(1)$.

We use [Integer flow](integer-flow.md), IF (1), (4), hence [Joint projection](joint-projection.md), JP, and its scalar inputs. We also use [Pair activity](shift-collisions.md), CL (1), the conditional martingale estimate in [Coalescing Brownian motions](list-arratia.md), LA §2.1, and the pair estimates JP (2), (3) from [Universal return law](shift-entrance.md). The rotation comparison is related to [Clock spectrum](clock-spectrum.md), §4. These are research manuscripts. This argument has no external review or formal verification.

The proof compares averages at two heights $H,L$ with $L$ close to $H/2$, first through the square norm and separately through an inner product. The inner product uses the **width** of a conditional interval for one branch. The norm uses its full height and two branches. Together they give a summable bound for the change of the averages in $L^2$. Passing to an irrational rotation allows those bounds to be used with increasing averaging lengths.

## 1. Short comparisons

For now assume $|G|\le1$, that $G(a,\cdot)$ has Lipschitz constant at most one, and $G(a,\cdot)=0$ for $a>A$, with $A$ fixed. Constants may depend on this cutoff. Scaling covers any finite Lipschitz norm. We use $L^q[1,2]$ for Lebesgue measure unless otherwise indicated.

If the first $r$ positions $T^i x,\ 0\le i<r$, are at least $B>A$, then
$$
             |g(x)-g(T^r x)|\le r/(3B).                        \tag{2}
$$
Indeed if the later minimum is above $A$ both values vanish. Otherwise the minimum occurs later and
$$
 v(x)=v(T^r x)\prod_{\substack{0\le i<r\\T^i x\ {\rm odd}}}
                       (1+1/(3T^i x))^{-1}.
$$
This also proves $0<v\le1$. For real $h\asymp H$ and uniform $z\in[1,2)$ the law of $x=\lfloor2^h z\rfloor$ differs from an integer octave of real left endpoint $2^h$ by $O(2^{-h})$ in total variation. Its low $a\le h/2$ bits are uniform up to $O(2^{a-h})$, by counting. When $h\ge H-o(H)$, or more generally $h\ge cH$ for a fixed $c>0$, all positions through a sufficiently small multiple of $H$ steps are exponentially large by halving. We will apply (2) also to auxiliary starts of comparable size.

### 1.1. Removing an offset

Suppose $X$ is uniform in an interval of integers of length at least $2^{cH}$, up to a total variation error $O(2^{-cH})$. Suppose $w\ge0$ is an integer, and $d$ is an integer independent of $X$, with $|d|\le2^D,\ 0\le D=o(H)$. If $3^w X$ and $3^w X+d$ are both at least $2^{cH}$ on the sampled range, then
$$
          \mathbb E|g(3^w X+d)-g(3^w X)|
                        \ll_c \sqrt{(D+1)/H}.                  \tag{3}
$$
Use $\lfloor cH/4\rfloor$ low bits and JP (3) at equal initial counts, since multiplication by $3^w$ is odd. On agreement after that many steps use (2). This proves (3). It applies to the replacement
$$
 \lfloor3^w 2^h z\rfloor\ \longleftrightarrow\
                  3^w\lfloor2^h z\rfloor
$$
for $h\ge cH,\ w=o(H)$, with $D=\gamma w$. The fractional part of $2^h z$ is independent uniform given the integer part on complete unit cells. The two partial cells at the ends cost $O(2^{-h})$.

For every $h\ge cH$ the same argument comparing $X=\lfloor2^h z\rfloor$ and $3X+d,\ d=0,1,2$, now with initial gap 1 in JP (3), gives
$$
          \|f_{h,1}-f_{h,0}\|_1\ll_c H^{-1/2}.                 \tag{4}
$$
For the actual $d$ one may take the union of the three tests. By shifting $h$, adjacent rows have this bound whenever their log sizes are at least $cH$.

### 1.2. Advancing by a prescribed number of odds

For $h\ge cH$, nonnegative integers $q=o(H)$, $0\le u\le q$, $|u-q/2|\le C$, we claim
$$
 \int_1^2\left|g(\lfloor2^h z\rfloor)
      -g(\lfloor 3^u2^{h-q}z\rfloor)\right|\,dz
                      \ll_{C,c}\sqrt{(q+1)/H}.                 \tag{5}
$$
Indeed $3^u2^{-q}\le 3^C2^{-\sigma q}$. With $Y=\lfloor2^h z\rfloor$, the second argument is $\lfloor3^u2^{-q}Y\rfloor+d$ with $0\le d\le\lceil3^C\rceil$. For each such $d$, compare this state with $T^qY=3^a2^{-q}Y+Z$, where $a=u_q(Y)$ and $Z$ is the affine correction. Use initial counts $u,a$. Given the low $q$ bits of $Y$, the two states are affine on the remaining bits with coefficients $3^u,3^a$. Starting from the lower-count one, the other differs from $3^{|a-u|}$ times it by a fixed integer of size $O_C(3^{|a-u|}(1+Z))$. The remaining $\lfloor cH/4\rfloor$ bits are fair up to an exponentially small cost, by using all $q+\lfloor cH/4\rfloor$ bits together. Apply JP (3) at this fixed past and average. The binomial first absolute deviation of $a$ about $q/2$ is $O(\sqrt q)$ and $\mathbb E\sqrt Z\ll1$ by JP (2) under the fair law. This bounds disagreement by the right side of (5). All states stay exponentially large through this comparison by halving. Equation (2) and the fixed finite union over $d$ finish the proof.


## 2. Two versions of the integer comparison

We spell out the changes to IF needed here.

* For a large real width exponent $D$, in IF §§1–2 replace $N$ by $D$ and every reference interval by
$$
           [P_s P,P_s(P+1)),\qquad P_s=2^{D-s}3^{a_0(s)}
$$
with a fixed positive integer $P$ of arbitrary size. Keep $S=0$, initial counts $0\le a_i\le D^{3/5}$, and zero offsets. The initial reference may be restricted to $0\bmod3^{a_0(0)}$. Take the ending cut $l$ with $D-\sigma l\ge cD^{3/4}$ and $l\ge cD$, and delay $f_l=\lfloor(D-\sigma l)/4\rfloor$. Then the comparison IF (1) holds at $l$ with a fixed power saving $O(D^{-\zeta})$, for the indicated data, uniformly over $P$.
* Only $b=1,2$ are needed. At $P=1$ the case $l\asymp D,\ D-\sigma l\asymp D$ is included.

To check the first assertion, all discrepancy and endpoint estimates in IF §2 use the interval length $P_s$ and the translation by the affine correction. The image of the two new endpoints under the linear coefficient is exactly the corresponding pair of new endpoints at the next cut. Thus the same translations appear. The term $P$ cancels out of every relative offset. JP is uniform in the location. The initial projection may use length $\lfloor\min(l,D/4)\rfloor$, which is comparable to $D$ and handles $\log(3^{a_0(0)})=o(D)$. In the proof of IF (3) the lower bound on the next comparison length is a constant times $D-\sigma l$ and hence $\gg D^{3/4}$, unchanged for the power estimate. All other cut inequalities there hold literally. The small exceptional probability in IF (2) and its proof still apply. At the last cut one keeps the relative state and all absolute labels from $l+f_l$. These verifications prove the stated variant.

Choose
$$
   \tau=2\lfloor H/(4\sigma)\rfloor,\qquad
   L=H-\sigma\tau=H/2+O(1),\qquad W=H-L=\sigma\tau .
$$
For $|j|=o(H)$, every position from $\lfloor2^H3^jz\rfloor$ through time $\tau+\lfloor L/4\rfloor$ is at least $2^{cH}$ outside probability $O_B(H^{-B})$ for every fixed $B$, uniformly on each such range. Here and below $c>0$ can decrease. For clarity this version of IF (4) follows by its scalar proof up to these dates. At time $l$ in question the remaining log size $H+\gamma j-\sigma l$ is at least a fixed positive multiple of $H$. For $l$ below half the starting log size use halving. For the other dates, take that real starting log size as $D$ in the preceding comparison, using the scalar input IC (34a) with arbitrarily large prescribed power instead of JP at each cut, just as in IF §3. This gives the requisite binomial tail for each count, and a union bound and the affine lower bound finish the argument. Thus for each such $j$, in an integral against any weight of absolute value at most one, we may replace $g$ by $g$ of the state at any of these deterministic dates, with error $O_B(H^{-B})$ by (2). We use this assertion on the **original** input with $z$ uniform on its full interval.

## 3. The square norm

In §§3–5 take $\sqrt H\le K\le H^{9/16}$. We prove that for some absolute $a>0$, with constants allowed to depend on $A$,
$$
       \big|\|A_{H,K}\|_2^2-\|A_{L,K}\|_2^2\big|
             \ll H^{-a}+\left(\frac{\sqrt H}{K}\right)^{1/2}.     \tag{6}
$$
The exponents below need only be positive.

For $0\le i,j<K$ compare the two branches in their product. Put $X=\lfloor2^H z\rfloor$. Their initial positions can be changed to $3^i X,3^j X$ while observing the positions at $\tau+\lfloor L/4\rfloor$, at cost $O(\sqrt{(K+1)/H})$ in probability. Indeed the proof of (3) gives equality of positions by a short earlier date, after conditioning on the small independent offsets from the fractional part. Use §2 before the change to move the tests to that later date. We may replace $X$ by the exact integer uniform law on $[2^H,2^{H+1})$ at exponentially small cost.

Use the comparison of §2 with $D=H,\ P=1,\ l=\tau$, initial counts $i,j$ and reference $3^{\min(i,j)}X$ on its progression. In the fair relative experiment the two final counts at $\tau$ are
$$
        a_1=i+\tau/2+B_1,\qquad a_2=j+\tau/2+B_2.
$$
Each $B_\alpha$ has the centered binomial law. On good histories $|B_\alpha|\le H^{3/5}$, and the relative offsets are at most $2^{C H^{3/5}}$ by IF §2.1, with a negligible exception. At the fresh sampling stage the actual positions are
$$
      Y_\alpha=3^{a_\alpha-a_0}X_\tau+c_\alpha,\qquad
      X_\tau\text{ uniform on }[P_\tau,2P_\tau)\cap\mathbb Z .
$$
Here $a_0=\min(a_1,a_2)$, $P_\tau=2^{H-\tau}3^{a_0}$, and $\log_2 P_\tau=L+O(H^{3/5})$. By halving all positions from this cut through the required delay stay exponentially large. Equation (2) returns both tests to the fresh states. We can take $X_\tau=\lfloor P_\tau z'\rfloor$ with independent uniform $z'\in[1,2)$ at exponentially small cost. By (3), removing each $c_\alpha$ and putting the power of three inside the floor costs $O(H^{-1/5})$ in mean, uniformly over good histories. The common real variable $z'$ is used for both coordinates.

Define the bounded correlation on integer indices by
$$
       C_L(u,v)=\int_1^2 f_{L,u}(z)f_{L,v}(z)\,dz .
$$
We have proved uniformly over the two indices that
$$
      \int_1^2 f_{H,i} f_{H,j}\,dz
            =\mathbb E\, C_L(i+B_1,j+B_2)+O(H^{-a_1})             \tag{7}
$$
for some $a_1>0$. The expectation on the right uses the true joint law on **fair shared digits**. No independence has yet been inserted.

### 3.1. Removing the dependence on the initial indices

Let $D_*=(K\sqrt H)^{1/2}$, and omit pairs with $|i-j|\le D_*$ at average cost $O(D_*/K)$. For the other pairs, the two counts tie by $\tau$ with probability $O(H/D_*^2)$ by the two marginal maximal sign estimates, since their initial distance exceeds $D_*$. Continue their centered signs independently after the first count tie, leaving the original process through that tie. The continued vector of twice-centered increments has fair sign coordinates. Its predictable off-diagonal sum up to any time is the sum of $1-2A_s$ up to the earlier of that time and the tie, where $A_s$ indicates different input parities. By CL (1) with $\delta=1/16,\ 0<\lambda<1/4$, its expected maximum absolute value is $O(H^{1-1/16})$. Indeed all the gaps before stopping are nonzero, and the initial gap is polynomially bounded. Apply the estimate to the original pair before evaluating at the stopping time.

By the conditional martingale comparison LA §2.1, the continued law of $(2B_1,2B_2)/\sqrt\tau$ differs from two independent standard Gaussians by $O(H^{-1/64})$ against tests of Lipschitz constant one for the sum norm. To apply it, on $[-H^{2/3},H^{2/3}]^2\cap\mathbb Z^2$ the function $C_L$ has Lipschitz constant $O(H^{-1/2})$ by (4) and telescoping. Extend it by linear interpolation in each variable and clamping at the boundary, still bounded by one. The probability of either index exceeding this box under the continued or Gaussian law is exponentially small in a positive power of $H$, by the marginal tails. Rounding the Gaussian shifts to the nearest integers thus costs only $O(H^{-1/2})$. Consequently (7) can be averaged using shifts
$$
            (D_1,D_2)=
            \big(\operatorname{round}(\sqrt\tau Z_1/2),
                 \operatorname{round}(\sqrt\tau Z_2/2)\big)
$$
for independent standard $Z_1,Z_2$, the **same law for every pair**, at additional cost $O(H^{-1/64}+H/D_*^2+D_*/K)$. The omitted pairs can be restored at the last of these costs.

For any two fixed integer shifts, the average of $C_L(i+D_1,j+D_2)$ over $0\le i,j<K$ differs from the unshifted average by at most $2(|D_1|+|D_2|)/K$, by moving interval endpoints. Its expectation is $O(\sqrt H/K)$. This proves (6).


## 4. The mixed inner product

We next prove, with some $a_2>0$,
$$
 \left|\int_1^2 A_{H,K}A_{L,K}\,dz-\|A_{L,K}\|_2^2\right|
                  \ll H^{-a_2}+\sqrt H/K .                     \tag{8}
$$
We need the following estimate against a weight of the form $B(z)=b(\lfloor2^L z\rfloor)$, $|b|\le1$. Uniformly in such weights and $0\le i<K$,
$$
 \int_1^2 B(z) f_{H,i}(z)\,dz
   = \mathbb E_D\int_1^2 B(z) f_{L,i+D}(z)\,dz +O(H^{-a_2}),       \tag{9}
$$
where the distribution of $D$ is independent of $i,b$ and has $\mathbb E|D|\ll\sqrt H$.

For the proof put
$$
      l=2\left\lfloor\frac{W/\sigma-W^{3/4}}2\right\rfloor,\qquad
      h'=W-\sigma l\asymp H^{3/4},\qquad f'=\lfloor h'/4\rfloor .
$$
Use §2 on the unrestricted uniform $z$ to replace $g$ on the left by $g$ at date $l+f'$, which is before $\tau$. This step is valid against any bounded weight and does not assert an early minimum bound on each separate cell.

On a complete cell $P=\lfloor 2^L z\rfloor$, write $2^L z=P+y$, $y$ uniform on $[0,1)$. The original starting integer is now
$$
                \lfloor2^W3^i(P+y)\rfloor .
$$
Its conditional law is uniform on the corresponding integer interval up to $O(2^{-W})$. The weight is constant there. Use the one-branch comparison of §2 with $D$ there equal to the width exponent $W$, multiplier $P$ and initial count $i$, this time **without** a progression restriction. The bound $i\le W^{3/5}$ holds for large $H$. At the new cut the count is $i+l/2+D$, where $D$ now denotes a centered $\operatorname{Bin}(l,1/2)$. Its law is common to all cells and indices. The fresh interval has length
$$
                     P_l=2^{h'}3^{i+D}
$$
and endpoints $P_l P,P_l(P+1)$. For $|D|\le H^{3/5}$ its length is exponentially large in $h'$, and the absolute position is exponentially large in $H$. The complement has negligible probability. Apply (2) over the remaining delay $f'$ by halving, and realize the fresh integer as $\lfloor P_l(P+y')\rfloor$ with $y'$ uniform on $[0,1)$, up to exponentially small total variation error. Undoing the cell decomposition gives
$$
             \mathbb E_D\int_1^2 B(z)f_{L+h',i+D}(z)\,dz
$$
up to the claimed power error. Indeed the complete cells use the same independent law of $D$, and the two partial boundary cells have total measure $O(2^{-L})$.

Since $h'=\sigma(\tau-l)$, we may use (5) with $q=\tau-l$, $u=q/2$, $h=L+h'+\gamma(i+D)$, separately for each $|D|\le H^{3/5}$. It replaces the last height $L+h'$ by $L$ at cost $O(H^{-1/8})$ in the full integral, even with the bounded weight. This proves (9).

By (3), $A_{L,K}$ differs from the cell weight
$$
              B(z)=\frac1K\sum_{j<K,\ j\ge0}
                            g(3^j\lfloor2^Lz\rfloor)
$$
by $O(\sqrt{(K+1)/H})$ in $L^1$. Use (9) on that weight and average over $i$. The common shift $D$ costs $O(\mathbb E|D|/K)$ by moving the endpoints as in §3.1. Replace the weight back. This proves (8).

Combining (6), (8) and the polarization identity, there exists $a_3>0$ such that
$$
       \|A_{H,K}-A_{L,K}\|_2
               \ll H^{-a_3}+\left(\frac{\sqrt H}{K}\right)^{1/4}
           \qquad(\sqrt H\le K\le H^{9/16}).                    \tag{10}
$$

## 5. A rotation and summable changes of scale

Set $z=2^\theta$ for $0\le\theta<1$, $R\theta=\theta+\gamma\bmod1$, and use the notation
$$
  F_H(\theta)=f_{H,0}(2^\theta),\qquad
  P_J F(\theta)=\frac1J\sum_{j=0}^{J-1}F(R^j\theta).
$$
Lebesgue measure in $\theta$ and in $z$ have bounded density ratios. For all $J\to\infty,\ J=o(H)$, with $K=\lfloor\sigma J\rfloor$,
$$
 \int_0^1|P_J F_H(\theta)-A_{H,K}(2^\theta)|\,d\theta
                    \ll \sqrt{(J+1)/H}+1/J .                   \tag{11}
$$
To verify it put $i_j=\lfloor\sigma j\rfloor,\ u=j-i_j$, and choose $q=\lfloor\gamma j\rfloor$ or $q=\lfloor\gamma j\rfloor+1$ so that $3^j2^{-q}z\in[1,2)$. In (5) use $h=H+\gamma i_j$ and these $u,q$. Here $0\le u\le q,\ |u-q/2|\le2$, also for $j=0$ with $q=0$. For the two possible $q$'s the full-interval errors can be added. This replaces the $j$-th summand in $P_J F_H$ by $f_{H,i_j}(z)$ at mean cost $O(\sqrt{(j+1)/H})$. For $0\le i<K$ the accumulated number of occurrences of indices through $i$ among $i_j$ differs from $(i+1)/\sigma$ by at most one. There are $O(1)$ extra indices equal to $K$. Summation by parts using (4) therefore replaces the repeated rows by their uniform average at cost $O(H^{-1/2}+J^{-1})$, proving (11).

In particular, taking
$$
                    \alpha=17/32,\qquad J\asymp H^\alpha,
$$
(10), (11) at both heights, and boundedness give some $a_4>0$ with
$$
         \|P_J(F_H-F_L)\|_{L^2(d\theta)}\ll H^{-a_4} .           \tag{12}
$$
More generally for $C\sqrt H\le J\le H^{9/16}$, $C$ a sufficiently large absolute constant, the right side can be taken to be $O(H^{-a_4}+(\sqrt H/J)^{1/4})$, decreasing $a_4$ if necessary. The same $K=\lfloor\sigma J\rfloor$ is used at the two heights.

### 5.1. Increasing lengths

For $J(H)=2^{\lfloor\alpha\log_2 H\rfloor}$ we have
$$
                 \|P_{J(H)} F_H-\xi(G)\|_2\longrightarrow0.      \tag{13}
$$
Here the $L^2$ norm uses the uniform angle. Start at $H_0=H$, and iterate $H_{i+1}=H_i-2\sigma\lfloor H_i/(4\sigma)\rfloor$ until $H_m\in[M,3M]$, with $M$ fixed sufficiently large. The heights decrease geometrically until then. For any $d\mid J$, $P_J$ is an average of translates of $P_d$ and the translates act isometrically on $L^2(d\theta)$. Thus
$$
 \|P_{J(H)}(F_H-F_{H_m})\|_2
 \le\sum_{i<m}\|P_{J(H_i)}(F_{H_i}-F_{H_{i+1}})\|_2
 \ll\sum_{i<m} H_i^{-a_4}\ll M^{-a_4}.                         \tag{14}
$$
The divisibility is the reason for the dyadic choice of length. No change of the angular variable with the height is used in the telescoping sum.

For fixed $M$ the functions $F_h,\ h\in[M,3M]$, are bounded step functions with a common finite bound on the number of intervals. Irrationality of $\gamma$ gives uniform convergence of $P_J F_h$ to their respective means as $J\to\infty$, uniformly over this family. Indeed the geometric sum for every fixed nonzero Fourier mode tends to zero uniformly over the starting point. Approximate the indicators of a fixed finite interval grid from above and below by continuous functions, use trigonometric approximation, then approximate arbitrary intervals by the grid with an error tending to zero as the grid is refined. Irrationality follows from the prime factorization of powers of two and three.

Finally $\int_0^1 F_h\,d\theta\to\xi(G)$ as $h\to\infty$ by ML (28). For the logarithmic weight $dz/(z\log2)$, subtract the cumulative estimates for integer endpoints of every fixed subinterval of $[1,2)$, then approximate this weight uniformly by step functions. Rounding at endpoints costs $O(2^{-h})$ per interval. Thus in (14) let $H\to\infty$ and then $M\to\infty$. This proves (13).

### 5.2. Arbitrary lengths above the square root

For $J/H^\alpha\to\infty$ one can decompose into complete intervals of length $J(H)$ and a remainder to obtain (13) with $J$. In fact for every fixed $c_0>0$ it holds uniformly for $J\ge c_0 H^\alpha$. Apply (13) and (14) with each shorter dyadic length $2^{-d}J(H)$ for a fixed integer $d\ge0$, changing the constants in (12). The same proof works with that factor on every scale down to sufficiently large fixed $M$. Decomposing at this shorter length costs at most $2^{1-d}/c_0$ for the remainder. Take $d\to\infty$ after $H\to\infty$.

For $J/\sqrt H\to\infty,\ J<H^\alpha$, iterate the same height reductions down to the first $H_m$ with $J\ge H_m^\alpha$. This time keep $J$ fixed. At earlier heights $J\le H_i^{9/16}$, so the general form of (12) gives
$$
 \|P_J(F_H-F_{H_m})\|_2
 \ll H_m^{-a_4}+\left(\frac{\sqrt H}{J}\right)^{1/4}=o(1).
$$
Both sums are geometric, and $H_m\asymp J^{1/\alpha}\to\infty$. Apply the previous paragraph at $H_m$. Thus the angular conclusion holds for all $J/\sqrt H\to\infty$. For (1) take $J=\lceil K/\sigma\rceil$ in (11) and use boundedness and equivalence of the two measures. This proves (1) for the tests of §1.

An arbitrary bounded continuous $G$ can be truncated to $m\le A$ and uniformly approximated there by functions Lipschitz in $v$. For the omitted part use Jensen's inequality and the uniform tail of $m$ from ML (8) on all rows, whose log sizes tend uniformly to infinity. Then let $A\to\infty$. This proves Theorem 1. $\square$


## 6. Independence on prescribed separated rows

**Theorem 2.** Fix $b\ge1$ and $0<\omega<1/2$. For each $H$ let $j_1,\ldots,j_b$ be integers such that
$$
       \max_i|j_i|\le H^{1-\omega},\qquad
       \min_{i\ne l}|j_i-j_l|/\sqrt H\ \longrightarrow\ \infty .
$$
Omit the second condition for $b=1$. At the **specified** inputs $X_i=\lfloor2^H3^{j_i}z\rfloor$ with a common uniform $z\in[1,2)$,
$$
      \boxed{\displaystyle
      ((m(X_i),v(X_i)))_{i=1}^b
                        \ \Longrightarrow\ \xi^{\otimes b}.}     \tag{15}
$$
In particular the success indicators of reaching 1 tend to independent Bernoulli variables with parameter $p$.

For (1) and for convergence of the product expectation in (15), one may also use any fixed bounded real marker $g_i$ on the positive integers with a natural mean $\bar g_i$ and $g_i(x)=g_i(Tx)$ for all $x>A_i$, where $A_i$ is fixed. The corresponding factor is then $\bar g_i$. These assumptions are imposed individually, and different kinds of tests can be mixed. An example is the indicator of a specified first entrant into a fixed finite set, provided its scalar density exists. No independence is claimed for observations at two starts on the same row.

### 6.1. The comparison to a shorter interval of heights

It suffices to show convergence for products of the real tests in §1 and the extra markers just described, normalized to absolute value at most one. For the latter, (2) holds with zero error while all early positions exceed the threshold. Their mean on logarithmically weighted octaves follows from their natural mean by subtraction and step approximation, just as in §5.1. These are the only changes needed in §§1–5. For general $G_i(m,v)$, use marginal tightness and uniform Lipschitz approximation at finitely many $m$. Product tests determine the joint law by polynomial approximation on compact sets and tightness of the finitely many marginals.

Translate the indices by their minimum and change $H$ by $\gamma\min_i j_i$. The new height is asymptotic to the old one. Thus assume $0\le j_i\le C H^{1-\omega}$ with fixed $C$. Fix $0<\epsilon<1/2$ and take
$$
      \tau=2\lfloor(1-\epsilon)H/(2\sigma)\rfloor,\qquad
      L=H-\sigma\tau=\epsilon H+O(1).
$$
For integer $a=(a_i)$ write
$$
         C_L(a)=\int_1^2\prod_{i=1}^b
                            g_i(\lfloor2^L3^{a_i}z\rfloor)\,dz .
$$
The analogue of (7) is
$$
 \mathbb E_z\prod_i g_i(X_i)=\mathbb E C_L(j+B)+o_\epsilon(1),    \tag{16}
$$
where $B_i$ is the centered count increment through $\tau$ on common fair bits for the inputs $3^{j_i}X$ with initial counts $j_i$. Here $o_\epsilon(1)$ tends to zero for each fixed $\epsilon$.

We verify the range extension in (16). Every remaining log size through $\tau+\lfloor L/4\rfloor$ is $\gg_\epsilon H$. The scalar early bound of §2 therefore applies as proved there. Before treating the original inputs as $3^{j_i}X$, use the proof of (3) at a short time simultaneously on the finitely many branches, with $D=O(H^{1-\omega})$. In the IF proof the count deviations from the nominal half-time, including the initial counts, are now $O(H^{1-\omega})$ simultaneously except on a negligible event. This follows by the same maximal sign bound, with the stochastic part tested at $H^{1-\omega}$. The logarithms of the offset bounds in IF (2) are also $O_b(H^{1-\omega})$ by the formula immediately following that estimate. Since **every** comparison length in IF (3) is $\gg_{\epsilon,b} H$, JP with exponent parameter $\omega/2$ admits these bounds. All interval translations and progression restrictions are still within the same margins. There is no initial restriction if the smallest exponent is zero. The fresh positions at $\tau$ are exponentially large in $H$ through the delay. Formula (3) removes the offsets and puts the powers inside the floors at cost $O_\epsilon(H^{-\omega/2})$, with the common fresh real parameter as in (7). This proves (16).

### 6.2. Independent smoothing of the indices

With probability tending to one there is no tie between any two counts through $\tau$, by the separation hypothesis and the marginal maximal sign bounds. Continue by independent signs after the first tie. For each pair CL (1) gives the same predictable covariance bound as in §3.1, since the gaps on the stopped part are nonzero. Thus LA §2.1 gives a Gaussian comparison against bounded Lipschitz tests on the scale $\sqrt\tau$. On $|a_i|\le H^{1-\omega/2}$, (4) gives a Lipschitz bound $O_b(1/\sqrt L)$ in the sum norm for $C_L$. Extend by interpolation and clamping as in §3.1. Since $L\asymp_\epsilon H$, the resulting tests on the normalized scale have bounded Lipschitz constant for each fixed $\epsilon$, and the probability of leaving the box is negligible. With $D_i$ independent copies of $\operatorname{round}(\sqrt\tau Z/2)$ for a standard normal $Z$, it follows from (16) that
$$
      \mathbb E_z\prod_i g_i(X_i)
       =\int_1^2\prod_i U_{i,H,\epsilon}(z)\,dz+o_\epsilon(1),
 \quad U_{i,H,\epsilon}(z)=
       \mathbb E_{D_i}\,g_i(\lfloor 2^L3^{j_i+D_i} z\rfloor).
                                                                    \tag{17}
$$
This factorization uses independence of the Gaussian shifts, with the variable $z$ still common.

We claim
$$
       \lim_{\epsilon\downarrow0}\limsup_{H\to\infty}
                  \|U_{i,H,\epsilon}-\bar g_i\|_2=0               \tag{18}
$$
where $\bar g_i=\xi(G_i)$ for the original tests. Indeed for a fixed large $M$ and $0<d<1$ approximate the distribution of $D_i$ by a mixture of uniform laws on consecutive intervals of length $K=\lfloor d\sqrt H\rfloor$ meeting $[-M\sqrt H,M\sqrt H]$. Give each full interval its original probability mass and drop the tail. The total $\ell^1$ error is $O(e^{-cM^2}+d)$ uniformly for $0<\epsilon<1/2$. To see the second term, replacing the probabilities on a block by their average costs at most $K$ times the sum of the adjacent absolute differences on it. The total such variation is twice the maximum atom, $O(H^{-1/2})$, by unimodality.

There are only $O(M/d+1)$ blocks. For each of them apply (1) at height $L$ with the indicated starting index shifted by $j_i$. In the iterated limit every starting index is $o(L)$, $K=o(L)$, and $K/\sqrt L$ tends to infinity as $\epsilon\downarrow0$. Formally, a failure of the resulting iterated estimate would give a sequence $\epsilon_r\downarrow0$ and arbitrarily large $H_r$ at each $r$, so choose them with all index ratios to $L_r$ and $K_r/L_r$ tending to zero. The ratio $K_r/\sqrt{L_r}$ then tends to infinity. This contradicts (1). The error in (18) is therefore bounded by $O(e^{-cM^2}+d)$ in the iterated limit. Let $M\to\infty$ and $d\downarrow0$.

Finally the left side of (17) is independent of $\epsilon$. Use (18) and telescope the bounded products in (17), first with $H\to\infty$ and then with $\epsilon\downarrow0$. This proves (15). $\square$


## 7. Simultaneous first arrivals at 1

We give an application to **actual** first clocks for fixed integer translations. Use the notation in IF §§3–5, including an integer octave $[2^N,2^{N+1})$ with a uniform $x$, fixed inputs $x+d_i$, a partition $\mathcal P$ with $k\ge2$ blocks, and one representative from each block. Write
$$
            \beta=k(k-1)/4,\qquad
            t=\lfloor N/\sigma-N^{3/4}\rfloor .
$$
Choose any one of the first odd count $d_*$, shortcut time $J_2$, ordinary time $J_3$ to the global minimum. Let $\Pi(A)$ be the partition by this clock and $W_R^\uparrow$ its sorted representative vector after normalization as in IF (9). Use the limiting constant $H_{\mathcal P}$ of the fair-bit partition in IF (7) and the ordered kernel $\mathcal K_k$ in IF (8). For the $l$-th block in **increasing clock order** let $M_l$ denote the pair $(m,v)$ at its representative, using a fixed deterministic tie rule where needed.

**Theorem 3.** For bounded Lipschitz $\phi$ and bounded continuous $G_1,\ldots,G_k$ as above,
$$
 \boxed{\displaystyle
 N^\beta\mathbb E\!\left[
       {\bf1}_{\Pi(A)=\mathcal P}\,\phi(W_R^\uparrow)
                           \prod_{l=1}^k G_l(M_l)\right]
  =\sigma^\beta H_{\mathcal P}\mathcal K_k(\phi)
                       \prod_{l=1}^k\xi(G_l)+o(1).}             \tag{19}
$$
Fixed assignments of the tests to named blocks work as well. Within a block the minima are the same and the coordinates $v$ differ by $o(1)$ apart from an event of probability $o(N^{-\beta})$ on the indicated partition. As in IF the clocks can be used simultaneously. In particular the coefficient remains valid when $H_{\mathcal P}=0$, as an additive statement.

### 7.1. Proof

First take the finite-support Lipschitz tests of §1. Use the cut $q=\lfloor\rho_0 N\rfloor$ and the good histories of IF §4.2. As in IF §4.3, restrict to at least $k$ surviving blocks there, of probability $O(N^{-\beta})$, and then to the indicated partition at $t$ with cost $o(N^{-\beta})$ for (19). For the actual trajectories IF (4) lets us move the tests to $t+f$ by (2), with error $O_B(N^{-B})$ for every $B$, where $h=N-\sigma t\asymp N^{3/4}$ and $f=\lfloor h/4\rfloor$. This also proves the within-block assertion about $v$ whenever the minimum is attained later, since every $v$ is at most one. ML (8) at threshold $2^{h/2}$ together with IF (4) bounds the probability of any early global minimum by $O_B(N^{-B})$ for every $B$, even without truncation. These observations are functions of the actual states at $t+f$, including the counts for the augmented clocks. IF (1) compares them to the experiment with error $O(N^{-\beta-\zeta_b})$ on the stated early histories.

In the experiment use IF (6) to replace the normalized clocks by the normalized counts at $t$ and the order by their order there. The total error is $o(N^{-\beta})$ as in IF §4.3. On good relative states put
$$
                j_i=a_i(t)-\lfloor t/2\rfloor,\qquad
                H=N-t+\gamma\lfloor t/2\rfloor=h+O(1).
$$
All $|j_i|\le C N^{3/5}$ and all logarithmic offset sizes are $O(N^{3/5})$. Move the tests back across the delay $f$ by (2) and halving. Exactly as in the fresh sampling step of (7), (3) compares all representative marks with those at
$$
                        \lfloor 2^H3^{j_i} z\rfloor
$$
for a common uniform $z$, independently of the history. The mean error is $O_b(\sqrt{N^{3/5}/H})=o(1)$ uniformly on the good states. The least row is sampled on an interval of length $2^{H+O(N^{3/5})}$, sufficient for (3). No independent copies of $z$ have been used.

On the part of the experiment having the prescribed partition at $t$, the scaled mass of any gap at most $N^{7/16}$ between representative counts tends to zero by IF (11), since $N^{7/16}/\sqrt t\to0$ and the limiting measure gives no mass to ties. For the other states $N^{7/16}/\sqrt H\to\infty$, and the exponents are bounded by $H^{1-\omega}$ with, for instance, $\omega=1/10$. Theorem 2 applies uniformly there. Uniformity follows by choosing a violating sequence if it were to fail. The product expectation is now $\prod_l \xi(G_l)+o(1)$, uniformly under either assignment of the tests. These conditional $o(1)$ errors are paid on mass $O(N^{-\beta})$. Formula IF (11) and $N/t\to\sigma$ give (19). Marginal tightness in IF §3.1 and the earlier scaled restriction allow the same approximation by finite-support tests as in §6.1. This proves Theorem 3. $\square$

### 7.2. Constants for the clocks at 1

Let $\mathcal L_i$ be the first odd count, shortcut time or ordinary time to 1, or their full vector, at $x+d_i$, with a common extra symbol $\bot$ for nonarrival. Put
$$
                c_{\mathcal P}=\sigma^\beta
                         H_{\mathcal P}\mathcal K_k(1).
$$
Then
$$
 \begin{split}
 \Pr(\Pi(\mathcal L)=\mathcal P,\ \text{all reach }1)
        &=(p^k c_{\mathcal P}+o(1))N^{-\beta},\\
 \Pr(\Pi(\mathcal L)=\mathcal P)
        &=\big((p^k+k(1-p)p^{k-1})c_{\mathcal P}+o(1)\big)
                                                            N^{-\beta}.
 \end{split}                                                     \tag{20}
$$
In fact the partition by the finite labels at $t$ refines $\Pi(\mathcal L)$ except on an event of probability smaller than any power of $N^{-1}$. More than $k$ surviving blocks are negligible at this scale, by IF (10) at $q$. With exactly $k$ blocks at $t$, the partition by the clocks of the minimum is the same except on $o(N^{-\beta})$, by IF §4.3. Mark these $k$ blocks by success in (19). To retain the partition of size $k$ we can have either no failure or exactly one failed block. If a specified block alone fails its coefficient is $(1-p)p^{k-1}c_{\mathcal P}$. This proves both assertions.

For a nonzero fixed integer $d$, take the two inputs $x,x+d$, and write $g_{\rm shift}(d)$ for the limiting mean absolute difference of their fair-bit counts, the function $g(d)$ in IF §5. For this pair put
$$
        c_d=2\sqrt{\sigma/\pi}\,g_{\rm shift}(d) ,
$$
where the denominator uses the circle constant. Formula (20) yields
$$
 \begin{split}
 \Pr(\text{both reach }1,\ \mathcal L_1\ne\mathcal L_2)
        &=(p^2 c_d+o(1))/\sqrt N,\\
 \Pr(\text{exactly one reaches }1)
        &=(2p(1-p)c_d+o(1))/\sqrt N,\\
 \Pr(\mathcal L_1\ne\mathcal L_2)
        &=(p(2-p)c_d+o(1))/\sqrt N .
 \end{split}                                                     \tag{21}
$$
Conditioning the first line on both reaching 1 divides its coefficient by $p>0$, since the probability of this conditioning event tends to $p$ by the second line and the marginal density. For three consecutive inputs the all-singleton coefficient in (20) is positive by [The limiting kernel](list-kernel.md), LK (2), with $k=3$ and $\beta=3/2$.

More generally for any fixed finite family containing at least two distinct shifts, the probability that the first-arrival labels are not all equal is
$$
       \big(2p(2-p)\sqrt{\sigma/\pi}\,H_{\rm range}+o(1)\big)/\sqrt N
$$
by summing over the two-block partitions as in IF §5. These statements give the leading constants in terms of scalar and finite-label limits. They do not evaluate $p$ or decide whether $p=1$.


## 8. Quantitative mixing and growing sets of marks

This section adds the scalar rate [Density rate](density-rate.md), DR (3), and the exponent-14 bound of [Two logarithms](approximations.md). All constants in the exponents below can be taken positive and absolute. Dependence on the number $b$ of branches, a fixed $\omega>0$, or a fixed regularity exponent $\vartheta>0$ is allowed in the implicit constants and starting thresholds.

**Theorem 4.** There exist $c_*,a_*>0$ with the following properties. Suppose $A\le H^{c_*}$, $A\ge1$, and the real tests, possibly depending on $H$, satisfy
$$
         |g(x)|\le1,\qquad |g(x)-g(Tx)|\le(A/x)^\vartheta
                     \quad(x>A)                                  \tag{22}
$$
for some fixed $\vartheta>0$. Let $\bar g$ be the natural mean from DR. For $1\le K\le H$,
$$
     \|A_{H,K}-\bar g\|_2
          \ll_\vartheta (\log H)^{-a_*}
                         +(\sqrt H/K)^{1/8}.                     \tag{23}
$$
For fixed $b$, $0<\omega<1/2$, $\max_i|j_i|\le H^{1-\omega}$, and $X_i$ as in Theorem 2, one has
$$
  \left|\mathbb E_z\prod_{i=1}^b g_i(X_i)-\prod_i\bar g_i\right|
       \ll_{b,\omega,\vartheta}
          (\log H)^{-a_*}+
             \sum_{i<j}\exp\big(-c(j_i-j_j)^2/H\big).            \tag{24}
$$
The tests need not be identical. Each has its own mean at the indicated height. In (24) it is the **same constant $a_*$** for all fixed $b,\omega$.

There is a total variation version for first-entry marks. Let the $i$-th mark give the first member reached in an arbitrary set $E_i\subset[1,A]$ or a separate symbol for nonentry. Use the product of their individual limiting natural laws as comparison. Then
$$
 d_{\rm TV}\left(\mathcal L((M_i(X_i))_{i=1}^b),
                            \bigotimes_{i=1}^b\mathcal L_{\infty,i}\right)
    \ll_{b,\omega}
     \sqrt{A+1}\,(\log H)^{-a_*}
              +\sum_{i<j}\exp\big(-c(j_i-j_j)^2/H\big).         \tag{25}
$$
In particular the joint approximation tends to zero even with $A$ growing as a sufficiently small positive power of $\log H$, for all fixed $b$ and gaps large compared with $\sqrt H$. The scalar test in (24) permits a larger threshold.

### 8.1. A finite stopping height in the rotation comparison

There is an absolute $\epsilon_*>0$ such that at height $h$ the estimates (10)–(12) hold for (22) whenever $\log_2 A\le\epsilon_* h$, with constants uniform in $A,g$. Indeed (2) is only used on segments of $O(h)$ steps at values at least $2^{c_0h}$ for some absolute $c_0>0$, with the scalar exceptions in §2. This holds at both heights $h$ and $h/2+O(1)$, also in (9) after the complete cells have been put together. One may decrease $c_0$ to cover the short comparisons, by halving. The total drift from (22) on each such segment is $O(h\,2^{-\vartheta c_0h/2})$ for $\epsilon_*<c_0/2$. This replaces every use of (2). The remaining errors in §§1–5 through (12) come from the same estimates on the inputs and their counts, independent of $g$. The power $a_4$ in (12) can thus be the same for all fixed $\vartheta>0$.

Take
$$
    M_0=(\log_2 H)/256,\qquad \alpha=17/32 .
$$
Start the iteration of §5.1 at any $H_0$ comparable to $H$, and stop the first time $h_i=H_i\le3 M_0$. Then $h_i\ge M_0$ for large $H$. We will also use starting heights $H_0\in[H^{3/4},4H]$ under the same convention. Fix $c_*>0$ small enough that $\log_2 A\le \min(\epsilon_*,1/2)M_0$. For a dyadic integer $J_0$ with $\sqrt{H_0}\le J_0\le H_0^\alpha$, at each earlier height $h$ use
$$
             J_h=\min(J_0,2^{\lfloor\alpha\log_2 h\rfloor}).
$$
It divides $J_0$. The argument of (14), using the general form of (12), gives
$$
 \|P_{J_0}(F_{H_0}-F_{h_i})\|_2
        \ll M_0^{-a_4}+M_0^{-(\alpha-1/2)/4}
                              +(\sqrt{H_0}/J_0)^{1/4}.          \tag{26}
$$
Terms with $J_h$ below the constant multiple of $\sqrt h$ required in (12) use the trivial bound, covered by the same second term of (12) after enlarging its constant. Where $J_h=J_0$ the sum of $h^{1/8}J_0^{-1/4}$ is controlled by its first term. On the remaining heights use $J_h\ge h^\alpha/2$ and sum in reverse order.

For the final rotation use $\|n\gamma\|\gg n^{-14}$ from the stated arithmetic estimate. The geometric progression bound and the Erdős–Turán inequality with cutoff $\lfloor J_0^{1/15}\rfloor$ give interval discrepancy $O(J_0^{-1/15})$ uniformly in the initial angle. The sum of the contributions of modes $1\le n\le B$ is $O(B^{14}/J_0)$. The function $F_{h_i}$ has at most $2^{3M_0+2}$ constant pieces, so
$$
        \left\|P_{J_0}F_{h_i}-\int_0^1F_{h_i}\right\|_\infty
          \ll 2^{3M_0}J_0^{-1/15}\ll H^{-c_1}
$$
for some $c_1>0$, since $J_0\ge H^{3/8}$. By DR (3) at exponent $1/32$ and partial summation in the octave with density $1/(z\ln2)$, the final integral differs from $\bar g$ by $O_\vartheta(M_0^{-1/32})$. The log gap is at least $M_0/2$. This proves a bound for $P_{J_0}F_{H_0}-\bar g$ by the right hand side of (26) plus $O_\vartheta(M_0^{-1/32})$.

To pass to arbitrary $K$ at $H$, take $K/\sqrt H$ larger than a sufficiently large absolute constant, since otherwise (23) is immediate. Choose $J_0$ dyadic comparable to
$\min(H^\alpha,(K\sqrt H)^{1/2})$, rounded down. Split the $K$ indices into blocks of $K_0=\lfloor\sigma J_0\rfloor$ and an incomplete remainder. Each full block uses a new $H_0\in[H,(1+\gamma)H]$, with $J_0\ge\sqrt{H_0}$ for the indicated range. Use (11), boundedness and equivalence of the measures at this $H_0$. The additional $L^2$ error is $O((J_0/H_0)^{1/4}+J_0^{-1/2})$. The remainder costs $O(J_0/K)$. The last term of (26) is $O(H^{-(\alpha-1/2)/4}+(\sqrt H/K)^{1/8})$, and the same bound covers the remainder. This proves (23), for instance after choosing $a_*<\min(a_4,1/128)$. The proof also gives (23) at heights in $[H^{3/4},2H]$ with the original threshold $A\le H^{c_*}$, by keeping the same $M_0$ throughout.

### 8.2. A shrinking fraction of remaining height

In §6 translate the indices by their minimum as there, writing $H$ for the resulting height, comparable to the original. Take $\delta=\min(\omega/4,1/64)$ and use
$$
        \tau=2\lfloor(H-H^{1-\delta})/(2\sigma)\rfloor,\qquad
                         L=H-\sigma\tau .
$$
We verify (16) with an error $O_{b,\omega,\vartheta}(H^{-c_2})$ for some $c_2=c_2(b,\omega)>0$. All comparisons in IF (3) have length $\gg L\asymp H^{1-\delta}$. The count exponents and logarithmic offset bounds may be taken $O_b(H^{1-\omega})$ by §6.1. Indeed the random deviations have size below this bound outside $O_b(\exp(-cH^{1-2\omega}))$. The strict inequality
$(1-\delta)(1-\omega/2)>1-\omega$ allows JP with parameter $\omega/2$ at all these lengths. The other interval costs in IF §2 are exponentially small in $L$, and the $O(\log H)$ cuts preserve a power saving. The scalar early bound through $\tau+\lfloor L/4\rfloor$ follows from the scalar version of the same proof with arbitrary inverse powers as in IF (4), since the remaining nominal height is $\gg L$, with deviations $o(L)$. Thus the early positions used in (22) can be taken at least $2^{cL}$ on the full original sample outside that exception. The same lower bound through the delay holds by halving on the fresh sample. Removing the offsets and moving powers inside the floors at this last step costs $O(\sqrt{H^{1-\omega}/L})$ by the proof of (3). This is a negative power of $H$. These checks prove the claimed quantitative version of (16).

The tie probability through $\tau$ is $O_b(\sum_{i<j}e^{-c(j_i-j_j)^2/H})$ by the two marginal maximal sign bounds, including the trivial bound at zero separation. For the continued processes the comparison LA §2.1 costs $O_b(H^{-1/64}\sqrt{H/L})$ in (17). Indeed the test of the indices on the normalized scale has Lipschitz constant $O_b(\sqrt{H/L})$ by (4), now used at $L$. One may interpolate and clamp on a box of radius $C_b H^{1-\omega}$ enclosing the shifted indices with exponentially small exceptions under both laws. Rounding adds $O_b(L^{-1/2})$. All these errors other than ties have a fixed power saving at each $b,\omega$.

For the Gaussian shifts in (17) use the partition into consecutive blocks of length $K_1=\lfloor H^{1/2-\delta/4}\rfloor$. Discard the tail beyond $\sqrt H\log H$ on either side. Replacing the Gaussian probabilities by their block means costs $O(K_1/\sqrt H)$ in total variation by §6.2, independently of the number of blocks. The effective heights $L+\gamma(j_i+D_{\rm start})$ are all $L+o(L)$, and $K_1/\sqrt L\asymp H^{\delta/4}$. Apply (23) to each block and use the triangle inequality with their **probability weights**. Uniformly in $i$,
$$
              \|U_i-\bar g_i\|_2\ll_{b,\omega,\vartheta}
                                             (\log H)^{-a_*},   \tag{27}
$$
where $U_i$ is the Gaussian average in (17) at this $L$. Constant changes of the initial height are harmless by decreasing $c_*$ once. Telescoping the bounded products proves (24).

### 8.3. Total variation

For the discrete marks, the argument through (17) works against **any** bounded joint test of the marks. In the offset comparisons the marks agree on merger before the threshold. The Lipschitz estimate for the joint expectation at adjacent indices uses only the probability of changing one mark, by (4). Neither estimate counts the number of possible marks. The output after independent Gaussian smoothing is the average over $z$ of a product of conditional probability vectors $\mathbf U_i(z)$. Let $\mathbf p_i$ be the corresponding limiting marginal. For arbitrary signs on the entries, (27) applies to their scalar product with $\mathbf U_i(z)-\mathbf p_i$, because the signed first-entry test satisfies (22) with zero difference above $A$. Squaring and averaging over independent fair signs gives
$$
      \int_1^2\|\mathbf U_i(z)-\mathbf p_i\|_{\ell^2}^2\,dz
                               \ll_{b,\omega}(\log H)^{-2a_*}.
$$
Each vector has at most $\lfloor A\rfloor+1$ coordinates. Apply Cauchy–Schwarz and telescope the product laws in total variation. The earlier power errors are absorbed by the first term in (25), which proves that estimate. $\square$


**Further estimate.** [Arbitrary logarithmic accuracy](fan-rates.md) replaces $a_*$ in (23)–(25) by any fixed $D>0$, with a possibly smaller absolute $c_*$. The proof retains (12), (14), (26) and the comparison in §8.2. It estimates the final rotation on a higher octave by testing one Fourier band at a time. [Growing prefixes](prefix-diagonal.md) uses the scalar product estimate for a bounded number of entrance tests whose threshold and values can vary with the initial octave.

# Choosing one residue for recovery at a Collatz cut

A residue can reach the recovery threshold of an unrestricted
message, including its half-logarithmic saving. The choice of
modulus matters in the proof. We obtain a mean bound on every
dyadic interval of moduli, with the supremum over sampling intervals
**inside** the mean. One may therefore choose a single modulus
that works for all those intervals. The same result holds if the
choice is restricted to odd moduli. Section 6 gives a randomized
polynomial-time preprocessing algorithm to choose the modulus
with a prescribed confidence, with no shared coins in subsequent use.

This is a paper argument. It uses the joint ternary and mixed-modulus
estimates of [Integer clocks](integer-clocks.md), IC (7), and
[Mixed moduli](mixed-moduli.md), MM (12), via
[The logarithmic saving in recovering a start](cut-information-sharp.md),
CS. We also use [Cut information](cut-information.md), CI, for
the elementary branch identities. The proof below does not require
mixing up to a modulus of the size of the message alphabet. It
uses a change of divisor for short lists and the large sieve for
long lists. Both need mixing only for small auxiliary factors.

## 1. Statements

Take $T(2u)=u$, $T(2u+1)=3u+2$, continuing through 1. The input
$x$ is uniform on an interval $\mathcal I$ of $N\ge2^p$ consecutive
positive integers, $p\ge1$. The first $p$ parities form a word $w$
of weight $J$ and the endpoint is $Y=T^p x$. Put
$$
 \gamma=\log_2 3,\quad \sigma=1-\gamma/2,\quad
 v_p=(\gamma/2)\sqrt p,\quad D_j=2^p/3^j,\quad
 z(h,L)=\frac{\log_2(hL)+\tfrac12\log_2 p-\sigma p}{v_p}.
$$
Let $\Phi$ be the standard normal distribution function.
The first observation is $(J,Y)$. Fix integers $h,L\ge1$.

* $P_{\rm free}$ is the best probability of recovering the start
  with any $h$-symbol message and a list of at most $L$ guesses.
* $P_{\rm res}$ requires the message to be $x\bmod h$. The decoder
  still has up to $L$ guesses. $P_{\rm scan}$ uses the explicit
  decoder below. The two optima may use the sampling interval.
* $U$ is the probability that at most $L$ starts in $\mathcal I$
  share all three values $(J,Y,x\bmod h)$ with the input.
* $\Delta$ is the least total variation distance to an independent
  uniform output on $L$ symbols given these three values. We allow
  any deterministic function of the input and take the distance
  jointly with the observations, keeping their true marginal.

All these quantities depend on $p,h,L,\mathcal I$. Define
$$
 \mathcal E_{p,h,L}=\sup_{\mathcal I}
 \max\left\{
     \max_{P\in\{P_{\rm free},P_{\rm res},P_{\rm scan},U\}}
                 |P-\Phi(z(h,L))|,\quad
       |\Delta-(1-1/L)\Phi(z(h,L))|
 \right\}.
$$

**Theorem 1.** For all positive integers $H,p,L$,
$$
       \frac1H\sum_{H\le h<2H}\mathcal E_{p,h,L}
                           \ll p^{-1/2}.                          \tag{1}
$$
The implied constant is absolute. In particular for any fixed
$\delta>0$ all but a fraction at most $\delta$ of the moduli in
the block have error $O_\delta(p^{-1/2})$, simultaneously for
every sampling interval. The exceptional set may depend on $p,L$.
One may also average over odd moduli in the block, since they form
at least a fixed positive fraction. No assertion for every individual
modulus near the transition is implied.

**Decoder.** Given $(j,Y,r)$ with $r=x\bmod h$, put
$$
  T_j(h,L)=\log_2(hL\sqrt p/D_j),\qquad
  \widehat x=r+h\left\lfloor
              \frac{2^pY-3^j r}{3^j h}\right\rfloor.
$$
Give an empty list if $T_j(h,L)<0$. Otherwise scan
$$
    \widehat x-i h,\qquad 0\le i\le
           \left\lfloor L\sqrt p\,2^{-T_j(h,L)/2}\right\rfloor,   \tag{2}
$$
in that order. Return the first $L$ positive candidates passing
the exact test for $(j,Y)$, or all that pass if fewer do. This
test can use just the numerator $2^pY-3^j x'$ of the proposed
start $x'$. With $j'$ ones remaining, divide an even numerator by
two. For an odd numerator require $j'>0$, subtract $3^{j'-1}$,
divide by two and decrease $j'$ by one. Reject negative values
and require numerator and remaining count zero after $p$ steps.
The identity in §2 proves this test by peeling off the first parity.

The comparison with zero and the floor in (2) use only integer
comparisons. The fourth power of the expression inside the floor is
$pL^2D_j^2/h^2$. There are $O(L\sqrt p)$ candidate tests in the
worst case and $O(L)$ in expectation for **every** $h$ and interval.
Indeed $\Pr(J=j)\ll p^{-1/2}$ by word domination, and nonnegative
$T_j(h,L)$ increase in steps of $\gamma$. The sum of
$2^{-T_j(h,L)/2}$ on this range is bounded. Each test has polynomial
bit cost in $p$ and the bit lengths of the numerical inputs. The
encoder uses ordinary reduction modulo $h$ and has no need to compute
the cut. The decoder is given that cut.

**Corollary 2.** For fixed $0<\xi<1$ let $h_{\min}$ be the smallest
modulus for which the decoder with one guess has success at least
$\xi$ simultaneously on all the sampling intervals. Then
$$
 \log_2 h_{\min}
    =\sigma p+v_p\Phi^{-1}(\xi)-\tfrac12\log_2 p+O_\xi(1).         \tag{3}
$$
This also holds with the best decoder, with odd moduli only, or
with just one specified sampling interval. For the unfiltered
one-division rule CI (2) the logarithmic term is absent
by CS (1).

Indeed the lower bound follows from the uniform converse in CS (1).
For the upper bound take $\log_2 H$ equal to the main terms of (3)
plus a sufficiently large constant depending on $\xi$, rounding
$H$ up to an integer. At least a fixed positive fraction of the odd
moduli in $[H,2H)$ have the simultaneous error bound of (1) with
an absolute constant. The derivative of $\Phi$ at $\Phi^{-1}(\xi)$
is positive, so the shift can be chosen to absorb this error.
Decreasing $\delta$ gives any desired fixed fraction at the cost
of a larger constant. This proves (3) without monotonicity in $h$.

A shared random choice from the block gives the expected guarantee
in (1) without a search. The explicit procedure in §6 chooses a
single fixed modulus for (3) by randomized preprocessing. We do
not give a deterministic polynomial-time selection algorithm.

## 2. Groups of words

For any chronological word $w$ of length $p$, put
$$
 C_w=\sum_{a:w_a=1}2^a3^{\sum_{l>a}w_l},\qquad B_w=2^{-p}C_w
$$
with zero-based indices. Write $j(w)$ for its weight. As in CI (4),
$$
 2^pY=3^J x+C_w,\qquad C_{uv}=3^{j(v)}C_u+2^{|u|}C_v.
$$
Words are in bijection with residues of $x$ modulo $2^p$.
In particular every event on words on the given interval has
probability at most twice its probability under the fair independent
word law $\Pr_0$. A word and a positive $Y$ giving an integer start
automatically give the indicated parities and a positive start.

Group words by their count and numerator class. Write
$$
   \Gamma=(j,c),\qquad j=j(w),\qquad c=C_w\bmod 3^j,\qquad
   v_w=(c-C_w)/3^j\in\mathbb Z
$$
with least nonnegative representatives. For each realized pair
$(j,Y)$ the full fiber of all positive starts is in bijection with
this group of words, using $c=2^pY\bmod3^j$. A common translate
of $v_w$ gives the starts. These integers are distinct within each
group since the first bit and then the rest of a word can be recovered
from its numerator and count. In particular
$$
         v_{w'}-v_w=D_j(B_w-B_{w'}).                             \tag{4}
$$
The group size $M=M_\Gamma$ is the full fiber size. Given $\Gamma$
a fair word is uniform on the group.

We record two estimates. Use $T_j=T_j(H,L)$, common to the block
of moduli. Then
$$
 \mathbb E_0\left[\mathbf1_{\{T_J\ge0\}}\min(1,M/(HL))\right]
                     \ll p^{-1/2}.                               \tag{5}
$$
Indeed this is the estimate in CS §3 after (12), also valid for the
truncated ratio itself. At $j\ge p/4$ write $\pi_p(j)=2^{-p}\binom pj$
and $P$ for the conditional law of $B_w\bmod3^j$ on this count.
At a sampled residue $u$,
$$
 M/(HL)=\sqrt p\,\pi_p(j)\,2^{-T_j}\,3^jP(u).
$$
Use CS (7) to exclude $3^jP(u)>2^{T_j/2}$ at joint cost
$O(p^{-1/2}(1+T_j)^{-3})$ for this $j$. On the rest the ratio
is $O(2^{-T_j/2})$ and the count has mass $O(p^{-1/2})$.
Sum the two convergent bounds and omit $j<p/4$ at exponentially
small cost.

Next let $\tau$ be the last $r=\lfloor p/8\rfloor$ bits of $w$
in chronological order. Retain the words satisfying
$$
                  B_\tau\le p^2,\qquad B_w-B_\tau\le p^{-2}.       \tag{6}
$$
The first exclusion has fair mass $O(1/p)$ by CI (5). The second
has exponentially small mass by CS (31). Directly, if $w=u\tau$,
then $B_w-B_\tau=3^{j(\tau)}2^{-r}B_u\ge0$ and the expectation
of its square root is at most a constant times
$((1+\sqrt3)/(2\sqrt2))^r$ by independence.
The retained values $v_w$ in a group lie in some interval of length
at most $(p^2+p^{-2})D_j$ by (4). All arguments below may take $p$
sufficiently large, with bounded $p$ covered by the absolute
constants.

## 3. Small factors with the last bits specified

We need a statement conditional on $\Gamma$ and the terminal
word $\tau$. For every positive integer $q=2^b Q\le p^4$ with
$Q$ odd, there are probability laws $\nu_{\Gamma,\tau,q}$
on $\mathbb Z/q\mathbb Z$ with the following properties.

* Each atom has mass at most $2/q$.
* The masses depend only on the residue modulo $2^b$.
* For every fixed $D>0$,
$$
  \mathbb E_0\,d_{\rm TV}\big(
    \mathcal L_0(v_w\bmod q\mid\Gamma,\tau),\nu_{\Gamma,\tau,q}\big)
                        \ll_D p^{-D}.                             \tag{7}
$$

Here and later a bound in mean allows exceptional groups. The
last bits are needed to localize the **real** displacement in (4)
without sacrificing the uniformity along odd residue classes.

**Proof.** Write $w=a u\tau$ with $|a|=b$. Set
$P=p-r$, $n=P-b$, $i=j(a)$, $k=j(u)$, $j'=i+k$ and $c'=j(\tau)$.
For the shorter word $a u$ use
$$
 V=B_{a u}\bmod 3^{j'}Q,\qquad
 V=B_u+3^k2^{-n}B_a\pmod{3^{j'}Q}.
$$
All the modular powers of two are units. Given $\tau$, the group
$\Gamma$ is equivalent to $(j',V\bmod3^{j'})$, because
$$
    B_w=B_\tau+3^{c'}2^{-r}B_{a u},\qquad j=j'+c'.
$$
At fixed $\Gamma,\tau$ the $Q$ lifts in $V$ correspond bijectively
to the $Q$ possible residues of $v_w\bmod Q$. Indeed increasing
$V$ by $3^{j'}$ changes $v_w$ modulo $Q$ by $-2^{p-r}$, a unit.
This argument includes multiples of three in $Q$. The binary
part $v_w\bmod2^b$ is a bijective function of $a$ at fixed
$\Gamma$, since it equals $3^{-j}c-3^{-i}C_a$ modulo $2^b$
and $-3^{-i}C_a$ runs through the binary residues by the
parity bijection.

Put $d=\lfloor p^{1/10}\rfloor$. At fixed
$i,k$ with $k\ge n/4$ replace the law of $B_u\bmod3^{j'}Q$
by its uniform lift from $3^d$. For any prescribed $D$ the
variation cost averaged over $k$ is $O_D(p^{-D})$ uniformly
in each prefix. Indeed the extra ternary depth is at most
$b+\nu_3(Q)=O(\log p)$ and the log of the prime-to-six part
is $O(\log p)$. Use CS (5) first at depth $k$ with exponent
$D+2$ and then at natural modulus with depth $d$ and exponent
$10(D+2)$. All conditions hold for sufficiently large $p$.
The small counts may be removed at exponentially small cost.
The shift involving $a$ disappears in the lift since it is a
multiple of $3^k$.

Here are the details of the binary part of the lifted law. We
may restrict to
$$
         |2j'-P|\le p^{3/4}.
$$
The complement has exponentially small probability in $\sqrt p$
by binomial concentration, and on the indicated event every
prefix has $k=j'-i\ge n/4$. Generate the coarse value by reading
the fair word $a u$ from its right end. The last $d$ ones occur
in $u$ on this event, and their reverse positions determine
$B_u\bmod3^d$. Give the lifts above this depth fresh uniform
digits at fixed $j'$. This is precisely the projected law
just constructed. The position $s$ of the $d$-th one from
the right, starting at one, exceeds $4d$ with probability
$O(e^{-c_0 d})$ in the unconditioned fair model. Omit this
event as well.

Given $j'$ and the length-$s$ terminal pattern of $a u$, the
remaining $P-s$ bits are a uniform word with $j'-d$ ones.
The conditional probability of any specified $a$ is
$$
    \frac{(j'-d)_i(P-s-j'+d)_{b-i}}{(P-s)_b}
     \le 2^{-b}\big(1+O(p^{-1/4})\big)^b\le 2^{1-b},              \tag{8}
$$
where $(z)_l=z(z-1)\cdots(z-l+1)$. Indeed at every draw the
fraction of either symbol differs from $1/2$ by $O(p^{-1/4})$,
and $b=O(\log p)$. The extra digits in the lift are independent
of this choice. Thus after conditioning on the coarse value
and the lift up to $3^{j'}$ the same upper bound holds by mixing
the permitted patterns. The remaining $Q$ lifts stay uniform and
independent of $a$. This proves the two claimed properties for
the conditional laws in the adjusted model.

Normalize after the omissions, whose total mass is smaller than
every inverse power, and choose the uniform law on any conditioning
values absent from the adjusted model. Restoring the true marginal
of $\Gamma,\tau$ costs at most the variation error again by
contraction. This proves (7).

For brevity write
$$
 \epsilon_q(\Gamma)=\mathbb E_0\left[
 d_{\rm TV}\big(\mathcal L_0(v_w\bmod q\mid\Gamma,\tau),
                 \nu_{\Gamma,\tau,q}\big)\,\middle|\,\Gamma\right],
 \quad
 \rho(\Gamma)=\Pr_0(B_w-B_\tau>p^{-2}\mid\Gamma).
$$
By (7) and §2,
$$
 E_\Gamma=\sum_{q\le p^4}\epsilon_q(\Gamma)+p^4\rho(\Gamma),
       \qquad \mathbb E_0 E_\Gamma\ll_D p^{-D}                    \tag{9}
$$
for every fixed $D$, using spare powers in (7).

## 4. A mean collision bound on each favorable count

Write $S_\Gamma$ for the retained set (6) in a group. For a
modulus $h$ let $N_{h,a}$ be the number of its members with
$v_w\equiv a\bmod h$. For $T_j\ge0$ we claim
$$
 \mathcal C_\Gamma=
 \frac{1}{MHL}\sum_{H\le h<2H}\sum_{a\bmod h}N_{h,a}(N_{h,a}-1)
   \ll \frac{M}{HL}(1+E_\Gamma)+p^{-1/2}.                         \tag{10}
$$
The denominator uses the original size $M$, including discarded
words. We use both factors of a displacement, in different regimes.

### 4.1. Short lists and the complementary divisor

Suppose $L<\sqrt p$. Fix a retained word $w$ and choose $w'$ uniformly
from its original group. In a collision of distinct retained words
write $|v_{w'}-v_w|=mh$. Since $D_j/H\le L\sqrt p$,
$$
       1\le m\le (p^2+p^{-2})D_j/H\le p^4
$$
for large $p$. At fixed $w,w',m$ there is at most one such $h$.
Necessarily $v_{w'}\equiv v_w\bmod m$. With $\tau'$ the terminal
word of $w'$, (4) and (6) also give
$$
      \frac{mH}{2D_j}\le |B_w-B_{\tau'}|
                          \le\frac{3mH}{D_j}.                     \tag{11}
$$
Indeed the difference between the true and displayed absolute
displacements in units of $D_j$ is at most $p^{-2}$, whereas
$H/D_j\ge1/(L\sqrt p)>1/p$.

For each $m$, condition on $\Gamma,\tau'$ and use (7). The
probability of the congruence and (11) is at most $2/m$ times
the probability of (11), plus $\epsilon_m(\Gamma)$ after averaging
over $\tau'$. For each value of $|B_w-B_{\tau'}|$ the sum of $1/m$
over (11) is bounded by an absolute constant. All eligible positive
integers lie in an interval whose endpoints have ratio six, or
there are none. Consequently the mean over $H\le h<2H$ of the
number of other retained words colliding with $w$ is at most
$$
                   O\big((M/H)(1+E_\Gamma)\big).
$$
Sum over the at most $M$ choices of $w$ and divide by $ML$.
This proves (10) in the first regime.

### 4.2. Long lists and reduced frequencies

Now take $L\ge\sqrt p$. Put $e(t)=\exp(2\pi i t)$ and
$$
                 F(\alpha)=\sum_{w\in S_\Gamma}e(\alpha v_w).
$$
Orthogonality of characters, followed by reducing the fractions,
gives
$$
 \begin{aligned}
 \sum_{H\le h<2H}\sum_{a\bmod h}N_{h,a}^2
 &=\sum_{H\le h<2H}\frac1h\sum_{a\bmod h}|F(a/h)|^2\\
 &\le 2\sum_{q<2H}\frac1q
               \sum_{\substack{a\bmod q\\(a,q)=1}}|F(a/q)|^2 .
 \end{aligned}                                                     \tag{12}
$$
The denominator one includes the zero frequency. A reduced
fraction of denominator $q$ occurs for at most $2H/q$ moduli
and each weight is at most $1/H$.

First consider $q\le p^4$. For $q$ a power of two, including one,
each class contains at most $M(2/q+\epsilon_q(\Gamma))$ words
even before the restriction (6). Thus Parseval with all frequencies
bounds the inner sum divided by $q$ by
$M^2(2/q+\epsilon_q(\Gamma))$.
For $q$ having a nontrivial odd factor, the mean of a primitive
character under $\nu_{\Gamma,\tau,q}$ vanishes. Indeed it sums
to zero on every class of the binary residue. The first restriction
of (6) is a function of $\tau$, and imposing the second removes
at most $M\rho(\Gamma)$ words. Therefore for $(a,q)=1$,
$$
           |F(a/q)|\le M(2\epsilon_q(\Gamma)+\rho(\Gamma)).
$$
Using $|F|\le M$ for the second factor and summing the geometric
series over powers of two, the total small-denominator contribution
to (12) is $O(M^2(1+E_\Gamma))$.

For $q>p^4$ use the elementary additive large sieve. On any interval
$B<q\le2B$ the reduced frequencies are separated on the circle
by at least $1/(4B^2)$. With $D=(p^2+p^{-2})D_j$ we have
$$
   \sum_{B<q\le2B}\sum_{\substack{a\bmod q\\(a,q)=1}}|F(a/q)|^2
                          \ll(B^2+D)M .                           \tag{13}
$$
To see this, translate all exponents so that they lie in $[0,D]$,
which preserves the absolute values. On a disjoint arc of length
$1/(4B^2)$ centered at a sample point, bound its squared value by
the average of $|F|^2$ on the arc plus the integral of $2|F F'|$
there. Summing and applying Cauchy–Schwarz gives (13) by Parseval,
since the exponents are distinct and the derivative multipliers
are at most $2\pi D$. This convenient version does not require
the best large sieve constant.

After division by $q$ and summation over the dyadic ranges starting
at $p^4$, the large-denominator contribution to (12) is
$O(M(H+D/p^4))$. Dividing by $MHL$ costs
$$
          O\left(1/L+D/(p^4HL)\right)=O(p^{-1/2}),
$$
since $D_j/(HL)\le\sqrt p$. With the small-denominator bound this
proves (10), even with the diagonal included in this regime.

### 4.3. Removing exceptional groups

Given a fair word in a favorable group, consider the mean over $h$
of the loss
$$
 \mathbf1_{\{w\in S_\Gamma\}}
    \min\big(1,(N_{h,v_w\bmod h}-1)/L\big)
$$
where the loss is defined as zero outside $S_\Gamma$.
Its conditional mean on $\Gamma$ is at most
$\min(1,\mathcal C_\Gamma)$. Since
$\min(1,u(1+E))\le\min(1,u)+E$ for $u,E\ge0$, (5), (9) and
(10) prove
$$
 \frac1H\sum_{H\le h<2H}\mathbb E_0\left[
    \mathbf1_{\{T_J\ge0,\ w\in S_\Gamma\}}
       \min\big(1,(N_{h,v_w\bmod h}-1)/L\big)\right]
                         \ll p^{-1/2}.                            \tag{14}
$$

## 5. Transfer to success, uniqueness and extraction

On every interval, CS (8) and the binomial normal approximation give
$$
         \Pr_{\mathcal I}(T_J\ge0)=\Phi(z(H,L))+O(p^{-1/2}).
                                                                    \tag{15}
$$
Replacing $H$ by any $h$ in the block inside $\Phi$ costs
$O(p^{-1/2})$. CS (1) gives the required upper bound uniformly
for all recovery probabilities, including $U$ since every fiber
of size at most $L$ is recoverable. One may also obtain the upper
bound directly by the endpoint count in CI §2. On $T_j<0$ the
success at count $j$ is at most $3hL/D_j\le6\cdot 2^{T_j}/\sqrt p$,
a summable geometric bound.

### 5.1. The filtered list

The event of failure of (2) at fixed $p,h,L$ depends only on the
word. Indeed
$$
       \widehat x-x=h\left\lfloor D_J B_w/h\right\rfloor,
$$
and larger compatible starts correspond exactly to larger $v_{w'}$
in the same congruence class in the full group. The ordering and
window translate with the start. This permits the use of fair
probabilities before taking a supremum over sampling intervals.

On $T_j\ge0$ and $h\ge H$ the scan is enabled. If a true start is
outside the scanned window, it must have
$$
              B_w>2^{T_j(h,L)/2}\ge2^{T_j/2}.
$$
By the slice moment CS (13) the joint fair probability with $J=j$
is $O(p^{-1/2}2^{-T_j/4})$. Summing on the favorable side costs
$O(p^{-1/2})$ uniformly. The total fair mass outside (6) is
$O(p^{-1})$.

At each residue class in a full group, its list contains exactly
the smaller of $L$ and the number of all members inside the scan
window. In particular the number recovered is at least
$\min(L,N_{h,a})$ minus the number of retained members outside
the window. This inequality allows unretained members to displace
retained ones in the scan. Among $N_{h,a}$ retained words the
loss $(N_{h,a}-L)_+$ is bounded by their number times
$\min(1,(N_{h,a}-1)/L)$ for $N_{h,a}>0$. Thus (14) gives
$$
 \frac1H\sum_{H\le h<2H}
       \Pr_0(\text{failure of (2)},\ T_J\ge0)\ll p^{-1/2}.        \tag{16}
$$
For each modulus separately, twice this fair failure probability
bounds the corresponding probability on **every** interval.
Together with (15) and the upper bound this proves (1) for
$P_{\rm scan},P_{\rm res},P_{\rm free}$.

### 5.2. Small fibers

Take $L'=\max(1,\lfloor L/2\rfloor)$. On a fiber of size greater
than $L$, any list of size $L'$ has conditional failure at least
$1/2$. This includes $L=1$. The event $T_J(H,L')\ge0$ is constant
on the fiber. Apply (16) with $L'$ and word domination, then use
(15) with $L'$ in place of $L$. Since $1\le L/L'\le3$, the
change in the normal approximation is $O(p^{-1/2})$. This
proves the lower bound for $U$ with the same order of averaged
uniform error, completing that case.

### 5.3. Extraction

For a uniform fiber of size $m$ the minimum variation from
uniform on $L$ symbols is
$$
 d_L(m)=\frac{r(L-r)}{mL},\qquad r=m\bmod L .
$$
Balance the output counts to differ by at most one, as in
[Extracting nearly all the bits hidden at a Collatz cut](cut-extraction.md),
(5). The unnormalized cost $m d_L(m)$ extends to the nonnegative
$1$-Lipschitz function $L\{m/L\}(1-\{m/L\})$ of real $m\ge0$,
where braces denote the fractional part. It is bounded by $L/4$.

At unfavorable $j$ the upper bound on the number of triples in
CI §2 therefore bounds the mean contribution by $3hL/(4D_j)$.
Their sum is $O(p^{-1/2})$. On the other counts use the trivial
upper bound $1-1/L$ on variation. For the lower bound on those
counts first remove the starts outside (6). This changes the sum of
unnormalized costs divided by $N$ by at most their probability,
which is $O(p^{-1})$ by word domination. On a remaining fiber of
positive size $m$ the shortfall satisfies
$$
          0\le 1-1/L-d_L(m)\le\min(1,(m-1)/L).
$$
This follows from $d_L(m)=1-m/L$ for $m\le L$ and the trivial
bound thereafter. Each remaining fiber has size at most the
corresponding full retained count $N_{h,a}$. Consequently (14)
and word domination bound the averaged shortfall on all intervals
by $O(p^{-1/2})$, including the cost of the removed starts.
Equation (15) gives (1) for $\Delta$. Taking the finite sum of
the error bounds also bounds the maximum in (1).

## 6. Selecting the modulus without the constants

For any fixed rational target $0<\xi<1$ and integer $t\ge1$, one
can choose an odd modulus in randomized preprocessing of polynomial
bit cost in $p,t$ and the bit length of $\xi$. With probability at
least $1-2^{-t}$, the selected modulus both attains success at least
$\xi$ with the one-guess scan on **all** sampling intervals and has
logarithm given by the right side of (3), with a constant independent
of $t$. After preprocessing there is no randomness in the code.
The procedure needs neither a normal quantile nor any constant in
the mixing estimates.

Write $P=2^p$ and let $g_h(s)$ be the success indicator for
$x\bmod P=s$. This is well-defined by §5.1. Denote uniform
averaging on the cycle of $P$ residues by $\mu$. For a cyclic
interval $C$ of $0$ through $P-1$ consecutive residues, the
success on $k\ge1$ complete periods followed by $C$ is
$$
          \frac{k\,\mu(g_h)+\mu(g_h\mathbf1_C)}{k+|C|/P}.
$$
For fixed $C$ its infimum over $k$ is attained at one or is the
limit $\mu(g_h)$. The empty interval already gives that limit
at one. Every such cyclic interval occurs after one period in a
sampling interval of positive integers. Consequently the worst
success is exactly
$$
       G_h=\min_C\frac{\mu(g_h)+\mu(g_h\mathbf1_C)}{1+|C|/P}.     \tag{17}
$$

Independently sample
$$
           m=128p(4p+t+8)
$$
fair words. Their corresponding binary residues are
$s=-3^{-j}C_w\bmod P$. For a given $h$ evaluate $g_h$ using,
for example, the positive representative $x=P+s$ and
$Y=(3^j x+C_w)/P$. Use the same words for every trial modulus.
Estimate (17) by replacing the two averages by empirical averages,
keeping the denominator exact. This takes polynomial time. Include
the empty interval. A cyclic interval omitting a sampled success
can be extended until the two neighboring residues on the outside
are sampled successes, without increasing the quotient. An interval
containing every sampled success gives a quotient no smaller than
the empty interval's. Thus at most $m^2$ pairs of boundary points
suffice, including the possibility that the same point bounds both
sides. Repeated sample points are counted with multiplicity.

Put $\epsilon=1/\lceil\sqrt p\rceil$. With probability at least
$1-2^{-t-2}$ the empirical estimates of $G_h$ differ from the
truth by at most $\epsilon/4$ simultaneously for all $h<2P$.
In fact require both averages accurate to $\epsilon/8$. Including
the full cycle for the first average, there are at most $2^{3p+2}$
modulus and interval pairs in the union bound. Hoeffding's inequality
gives failure probability at most
$$
       2^{3p+3}\exp(-2m(\epsilon/8)^2)\le 2^{-t-2},
$$
using $\lceil\sqrt p\rceil\le2\sqrt p$. This union bound is for
the proof only. Computing the estimates uses just the trial moduli.

For each $0\le j\le p$ choose $t+2$ independent uniform odd
integers in $[2^j,2^{j+1})$. Test the chosen moduli and return the
smallest whose estimate is at least $\xi+\epsilon/2$. If there is
none, use $P+1$. That fallback always succeeds since
$D_JB_w=C_w/3^J<2^p$ by CI (12), so the scan is enabled and its
first candidate is $x$.

For all large $p$ depending only on $\xi$, the proof of (3) gives
a dyadic block with lower endpoint of log size
$\sigma p+v_p\Phi^{-1}(\xi)-\tfrac12\log_2 p+O_\xi(1)$ in which
at least half of the odd moduli have $G_h\ge\xi+\epsilon$.
Indeed increase the constant shift to cover both the error in
(1) for half the odd moduli and the extra margin, and round the
lower endpoint up to a power of two. The block lies among the
ones tried since $0<\sigma<1$. The probability of missing these
moduli in it is at most $2^{-t-2}$. On the two good events some
modulus in this block passes and every passing choice has
$G_h\ge\xi$. The smallest passing choice satisfies the upper
bound (3), and the converse gives its lower bound. Bounded smaller
$p$ are covered by increasing the constant in (3), since success
is still certified on the good estimation event or guaranteed by
the fallback. This proves the preprocessing assertion.

## 7. Scope and sources

The proof compares exact starts, hence also their complete parity
words given $J,Y$. It obtains no estimate for the error of a
specific large modulus such as a fixed power of two beyond those
in CI. The extra outer average in (1) is over moduli. It neither
changes the sampling intervals nor imposes any hypothesis of
eventual arrival.

The use of the additive large sieve in (13) is classical. See
H. L. Montgomery, [*The analytic principle of the large sieve*](https://doi.org/10.1090/S0002-9904-1978-14497-8),
Bulletin of the American Mathematical Society **84** (1978),
547–567. The elementary proof here specifies the form used for
the translated exponents. For the analytic hypotheses behind
CS (5), (7), (8) and (13), see CS §§2–3 and the references in
CS §7. In particular the estimate retaining the geometric total
and the mixed-modulus extension are research inputs described
there. The unrestricted normal threshold with the half-logarithm
is already in CS. The focus here is prescribing the input residue
when the modulus can be chosen.

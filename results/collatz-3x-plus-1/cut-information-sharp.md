# The logarithmic saving in recovering a start at a Collatz cut

This note sharpens [Cut information](cut-information.md), abbreviated CI.
The elementary normal transition there has enough uncertainty to hide
a difference of half a logarithm between its division rule and the best
possible code. We resolve that difference and give two deterministic
codes. The first checks a bounded number of candidates on average
per allowed answer. The second attains the optimum to every prescribed
inverse power of the cut length in polynomial time. We also compute
the next two terms of the conditional entropy on arbitrary intervals
and the bounded correction to the log alphabet size at fixed success.

The analytic inputs are [Integer clocks](integer-clocks.md), IC (7),
and, only for the larger moduli in the entropy formula,
[Mixed moduli](mixed-moduli.md), MM (12). The arguments are on paper.
They use the map past visits to 1 and require no assumption of eventual
arrival.

## 1. Statements

Use $T(2u)=u$, $T(2u+1)=3u+2$. For a uniform start $x$ among any $N$
consecutive positive integers, $N\ge 2^p$ and $p\ge1$, let $J$
count the odd inputs in the first $p$ steps and put $Y=T^p x$. Write

$$
 \gamma=\log_2 3,\qquad \sigma=1-\gamma/2,\qquad
 v_p=(\gamma/2)\sqrt p,\qquad D_j=2^p/3^j .
$$

Let $\Phi$ be the standard normal distribution function. Use bits for
entropy and $\ln$ for the natural logarithm.

**Theorem 1.** Suppose the decoder knows $(J,Y)$, an encoder sends
one of $h$ messages, and the decoder may give a list of at most $L$
answers. Set $B=hL$. The optimum probability $P_{\rm opt}$ of
recovering $x$ and the probability $P_{\rm div}$ of the specific
residue-and-division rule CI (2) satisfy

$$
 \begin{aligned}
 P_{\rm opt}
 &=\Phi\left(\frac{\log_2 B+\tfrac12\log_2 p-\sigma p}{v_p}\right)
       +O(p^{-1/2}),\\
 P_{\rm div}
 &=\Phi\left(\frac{\log_2 B-\sigma p}{v_p}\right)
       +O(p^{-1/2}).
 \end{aligned}                                                    \tag{1}
$$

The constants are absolute and the estimates uniform in positive
integers $h,L$ and the interval. The first line allows arbitrary
encodings, interval knowledge and randomization. A single deterministic construction
independent of the interval attains that line to the stated accuracy
using $O(L\sqrt p)$ candidate tests in the worst case and $O(L)$
in expectation, with polynomial bit cost in $p,L$ and the input bit
lengths. It works for the entire parity word as well. It can use
ordinary division or decline to guess outside a set of counts of
total probability $O(\log(2p)/\sqrt p)$. See Theorem 3 in §4.4 for
a second code with arbitrarily high polynomial accuracy.

For a fixed target success probability $0<\xi<1$ and one answer, the
minimum number of bits under arbitrary encoding is

$$
 \sigma p+v_p\Phi^{-1}(\xi)-\tfrac12\log_2 p+O_\xi(1).             \tag{2}
$$

For the division rule the logarithmic term is absent. The second line
of (1) concerns that particular decoder. It does not determine the
optimal decoder if the message must be exactly $x\bmod h$. The
efficient encoding for the first line may use the full input, including
its word through the cut. For a filtered division rule achieving
(2) when one can choose the modulus, see [Choosing one residue
for recovery at a Collatz cut](cut-residue-choice.md), (3).
For the effect of prescribing a smaller residue as part of the
message see [Extracting nearly all the bits hidden at a Collatz
cut](cut-extraction.md), (7d) and (14).

For the next statement $Q=2^b H$ denotes an observed modulus, with
$H$ odd. Put $n=p-b$. Take independent $g_i$ with
$\Pr(g_i=r)=2^{-r}$ for $r\ge1$ and define

$$
 S_m=\sum_{i\le m}g_i,\qquad
 U_m=\sum_{i=1}^m 3^{i-1}2^{-S_i}\pmod {3^m}.
$$

Put $S_0=0$, $U_0$ constant. Define the conditional moments

$$
 L_m=\mathbb E[2m-S_m\mid U_m],\qquad
 V_m=\tfrac12\mathbb E[(2m-S_m)^2-S_m\mid U_m].
$$

Write $L_\infty,V_\infty$ for their limits and $H_2$ for Shannon
entropy in bits. The constants used below are

$$
 \begin{aligned}
 \mathcal I&=\lim_m\{m\gamma-H_2(U_m)\},\\
 \mathcal J&=\mathbb E[L_\infty^2],\\
 \mathcal V&=\mathbb E[(V_\infty-L_\infty^2/2)^2].
 \end{aligned}                                                     \tag{3}
$$

**Theorem 2.** Both conditional moments converge in every fixed
$L^q$, $1\le q<\infty$. The three constants in (3) are finite and
satisfy $\mathcal I\ge 2/3$, $\mathcal J\ge 2/9$ and
$\mathcal V\ge\mathcal J^2/4$. For some absolute $\kappa>0$,
uniformly for $Q\le e^{\kappa p}$ and every interval as above,

$$
 \boxed{\begin{aligned}
 H_2(x\mid J,Y,x\bmod Q)
  ={}&\sigma p-\log_2 Q-\tfrac12\log_2\!\left(\frac{\pi e n}{2}\right)
       +\mathcal I\\
     &+\frac{\mathcal J}{2n\ln 2}
       +\frac{1/12+\mathcal V}{n^2\ln 2}+O(n^{-3}).
 \end{aligned}}                                                     \tag{4}
$$

In particular the interval length need not be divisible by $2^p$.
For $H=1$ and $b=O(\log p)$, IC (7) alone suffices. Here and below
$\log p$ inside order bounds may use any fixed base.

## 2. Three consequences of joint mixing

### 2.1. Words and a projection with the count retained

For a chronological binary word $w$, put
$C_w=\sum_{r:w_r=1}2^r3^{\sum_{t>r}w_t}$ with indices starting at zero,
and $B_w=2^{-|w|}C_w$. Use the classical facts recalled in CI (4).
The equation $2^pY=3^Jx+C_w$ forces the indicated word on integer
solutions, and words of length $p$ are in bijection with input residues
modulo $2^p$. A positive endpoint allows only positive integer starts.
The law $\mathbb P_0$ of a fair word therefore results from any complete
period. The law on every interval of length at least $2^p$ is dominated
by $2\mathbb P_0$ on words.

For now take a fair word $v$ of length $n$, write $K$ for its count,
and put $\pi_n(k)=2^{-n}\binom nk$. For an odd $q$ divisible by $3^k$
let $P_{n,k,q}$ be the probability law of $B_v\bmod q$ conditional on
$K=k$. For $m\le k$ write $\mathcal U_m P$ for projection modulo $3^m$
followed by uniform lifting back to the original modulus. Use the sum
of absolute masses for $\|\cdot\|_1$.

We use IC (7) and MM (12) in the following precise form. If
$q=3^{k+i}H$, $H=3^a M$, $(M,6)=1$, then for $1\le m\le k$,

$$
 \pi_n(k)\|P_{n,k,q}-\mathcal U_mP_{n,k,q}\|_1
 \ll_D m^{-D},\qquad i+a+\ln M\le\delta_D k.                       \tag{5}
$$

Here $\delta_D>0$ is supplied by MM (12) for fixed $D>0$. When
$H=1$ and $i\le C\log(k+2)$ one can use IC (7), with the constant
also depending on $C$. Indeed read the fair bits from the right and
extend them independently past length $n$. The successive positions
of ones, numbered from 1 at the right, have law $S_1,S_2,\ldots$.
For $k\ge1$, the unnormalized measure on the left before differencing is

$$
 \sum_{s\le n}2^{-(n-s)}
 \Pr\left(S_k=s,\ \sum_{l=1}^k3^{l-1}2^{-S_l}\bmod q\in\cdot\right).
$$

This is CI (15). The weights are at most one. The normalized counting
norm of the densities in either cited estimate equals the sum of
absolute masses. The parameters for MM are word length $k$, extra
depth $i+a$, prime-to-six part $M$, and projection depth $m$.
For $k\ge n/4$, $i\le b$, $n=p-b$ and $Q=2^bH\le e^{\kappa p}$, a
sufficiently small absolute $\kappa$ works with $D=6$. That fixed
choice is enough for (4).

### 2.2. A local bound without division by a binomial mass

For every $A>0$, $k\ge n/4$, $i\le C\log(n+2)$ and $q=3^{k+i}$,

$$
 \pi_n(k)\|P_{n,k,q}-\mathcal U_mP_{n,k,q}\|_1
 \ll_{A,C} \frac{(1+m)^{-A}}{\sqrt n},\qquad 1\le m\le k.            \tag{6}
$$

The lift above depth $k$ costs $O_{D,C}(k^{-D})$ by (5) with $m=k$.
For the remaining levels telescope the differences between depths
$l-1$ and $l$ for $m<l\le k$. At depth $l$ the residue is $U_l$.
An atom with $S_l=s\le n$ receives the extra weight

$$
          \pi_{n-s}(k-l)
$$

for the count $K=k$, as the remaining bits are fresh. For $l\le n/4$
and $s\le3n/4$ this is $O(n^{-1/2})$. The total cost at that level from
$s>3n/4$ is at most $2\Pr(S_l>3n/4)\ll e^{-c n}$ by binomial
concentration. IC (7) applied at length $l$ between adjacent depths
thus gives $O_D(l^{-D}/\sqrt n+e^{-c n})$ for this difference.
At $l>n/4$ use $O_D(l^{-D})$ directly. Summing with $D>A+2$ proves
(6).

In particular, for the sampled residue $u=B_v\bmod q$ and $t\ge0$,

$$
 \mathbb P_0\{K=k,\ \log_2(qP_{n,k,q}(u))>t\}
       \ll_{A,C} \frac{(1+t)^{-A}}{\sqrt n}.                        \tag{7}
$$

Bounded $t$ follows from $\pi_n(k)\ll n^{-1/2}$. Otherwise choose
$m=\min(k,\lfloor t/(2\gamma)\rfloor)$. The density of the uniform
lift is at most $3^m\le 2^{t/2}$, so on the displayed event the
original mass is at most twice its absolute difference from the lift.
If $t\ge\log_2 q$ the event is empty. In the remaining range
$1+m\gg_C1+t$, and (6) proves (7).

### 2.3. Passing from complete periods to every interval

Write the sampling interval as $(A,A+N]$ with integer $A$. On the
complete-period model the weight of an input residue on passing to
this interval is $W(\{x/2^p\})$. Here braces denote fractional part.
Writing $\lambda=N/2^p$, we have on the circle

$$
 W(t)=\lambda^{-1}(\lfloor\lambda\rfloor+\mathbf1_{\mathcal A}(t)),
$$

where $\mathcal A$ is the half-open arc starting at $A/2^p$ (excluded)
and having length $\{\lambda\}$. For zero length take the empty arc.
Thus $0\le W\le2$ and the integral is one. By CI (12),

$$
       0\le Y/3^J-x/2^p = C_w/(2^p3^J) < 2^{-J}.
$$

Replacing $W(\{x/2^p\})$ by $W(\{Y/3^J\})$ costs $O(e^{-c p})$
in mean absolute difference. Indeed $J<p/4$ has exponentially small
probability, and otherwise a change requires a point of the uniform
binary grid within $2^{-p/4}$ of one of two endpoints. Both arguments
of $W$ depend only on the word.

First take $n=p$, $k=J=j$ and $q=3^j$. Then
$\{Y/3^j\}=(B_w\bmod 3^j)/3^j$, with least nonnegative residues.
At $j\ge p/4$ apply (5) with $m=\lfloor j/2\rfloor$, using IC.
Under the lift, for each coarse value the argument of $W$ runs over
an equally spaced grid of $3^{j-m}$ points. Its average weight is
$1+O(3^{m-j})$, including the possible jump at an endpoint. Taking
the exponent in (5) arbitrarily large and summing over $j$ proves

$$
       \|\mathcal L_I(J)-\mathrm{Bin}(p,1/2)\|_1\ll_A p^{-A}
       \quad\text{for each fixed }A>0 .                            \tag{8}
$$

The subscript $I$ denotes the actual sampling interval.

We need the corresponding comparison for entropy. Fix $Q=2^bH$
as in Theorem 2. Write $x=2^b z+x_0$, $0\le x_0<2^b$, let $i$ be
the first $b$ odd count and put $y_0=T^b x_0$, allowing $T(0)=0$.
The suffix $v$ of length $n=p-b$ has count $k=J-i$. Under
$\mathbb P_0$ it is a fair word independent of $x_0$. By CI (13),

$$
       2^nY=3^{i+k}z+3^k y_0+C_v.                                \tag{9}
$$

For fixed $x_0,k$, write $q=3^{i+k}H$, $P=P_{n,k,q}$ and
$u=B_v\bmod q$. The number $M_Q^*$ of positive starts without interval
restriction sharing $J,Y,x\bmod Q$ is

$$
       M_Q^*=\binom nk P(u).
$$

Indeed a new word $v'$ must have the same $k$ and the same numerator
modulo $q$ so that (9) gives $z'$ integral and congruent to $z$
modulo $H$. Conversely these conditions suffice by the branch
identity and positivity. Under the actual interval law we still
evaluate this formula using the **fair** probability $P$. At fixed
$x_0,k$ the other weight is

$$
        W(\{Y/3^J\})=
        W\!\left(\frac{(u+3^k y_0\,2^{-n})\bmod 3^{i+k}}{3^{i+k}}\right),
                                                                    \tag{10}
$$

with modular inversion of two.

At $k\ge n/4$ compare $P$ to $P'=\mathcal U_mP$ with
$m=\lfloor k/2\rfloor$. A nonzero atom of either measure is at least
$(q\binom nk)^{-1}\ge e^{-C p}$. On all these values and zero,
$F(t)=t\log_2(\binom nk t)$ with $F(0)=0$ is $O(p)$-Lipschitz.
Use the derivative between positive values and the bound for
$|F(t)|/t$ at zero. Replacing $P$ by $P'$ in the weighted sum of
$F(P(u))$ therefore costs $O(p\|P-P'\|_1)$. This step does not
require evaluating the logarithm of a zero probability. At each
coarse residue $F(P'(u))$ is constant over its lifts and the argument
in (10) runs evenly over a grid of $3^{i+k-m}$ points, each repeated
$H$ times. Hence one may replace the weight by one at cost
$O(p3^{m-i-k})$, using $\sum_u |F(P'(u))|\ll p$. Return to $P$ at
the same comparison cost. The low counts cost $O(p e^{-cn})$.
By (5) at $D=6$ the total error after averaging over $k,x_0$ is
$O(p n^{-5})+O(p e^{-c'n})$.

Finally, any two starts sharing $J,Y$ differ by less than $2^{p-J}$
by CI (12). For all but an exponentially small fraction of starts
in $I$, $J\ge p/4$ and the distance to both endpoints exceeds
$2^{3p/4}$. Their whole unrestricted fiber lies inside $I$. Fiber
sizes are at most $2^p$, and the posterior is uniform in each
restricted fiber. We have proved

$$
 H_2(x\mid J,Y,x\bmod Q)
     =\mathbb E_0\log_2 M_Q^*+O(n^{-4})                           \tag{11}
$$

uniformly in the stated range, where $\mathbb E_0$ refers to the
complete-period model.

## 3. The two recovery probabilities

Write $T_j=\log_2(B\sqrt p/D_j)$ and call a count favorable if
$T_j\ge0$. For each $j$ at most $3N/D_j$ endpoint values are possible,
by the interval count in CI §2. Each admits at most $B$ correct starts.
The contribution of $T_j<0$ under any code is therefore at most
$\sum_{T_j<0}3\,2^{T_j}/\sqrt p=O(p^{-1/2})$, as the $T_j$ increase
in steps of $\gamma$. Randomized rules obey the same bound by fixing
their coins.

For a first matching lower bound allow arbitrary ranking within a fiber.
Every fiber of size at most $B$ can be recovered by a message and list.
At $j\ge p/4$, (9) with $b=0,H=1$ gives under the fair law

$$
 \frac{M_1^*}{B}
 =\sqrt p\,\pi_p(j)\,2^{-T_j}\,3^jP_{p,j,3^j}(u)
 \ll 2^{-T_j}3^jP_{p,j,3^j}(u).                                 \tag{12}
$$

Consequently the cost of favorable $j$ with $M_1^*>B$ is
$O(p^{-1/2})$ by (7), summing a convergent series in $T_j$ and using
the maximal binomial mass for bounded $T_j$. This bound transfers to
$I$ by domination by twice the fair word law. The small counts have
exponentially small mass. Thus $P_{\rm opt}=\Pr_I(T_J\ge0)+O(p^{-1/2})$.
Equation (8) and the binomial Berry–Esseen bound prove the first
line of (1). The usual bounded lattice rounding costs $O(p^{-1/2})$.
Inverting this bound at fixed $0<\xi<1$ gives (2), since the normal
density is positive at $\Phi^{-1}(\xi)$.

For the rule in CI (2) put $R_j=\log_2(B/D_j)$. The success criterion
is exactly $B_w<2^{R_J}$. For fair words we have the local bound

$$
 \mathbb E_0[\sqrt{B_w}\,\mathbf1_{J=j}]
 \ll \sum_{r=1}^p
       \frac{2^{-r/2}((1+\sqrt3)/2)^{r-1}}{\sqrt{p-r+1}}
 \ll p^{-1/2}.                                                   \tag{13}
$$

Indeed take square roots term by term in the sum for $B_w$.
For the bit $r$ places from the right, condition on the last $r$
bits and bound the remaining count probability by the maximal
binomial mass. The series has geometric decay before the denominator.
For $R_j\ge0$ the failure mass is at most
$O(p^{-1/2}2^{-R_j/2})$. For $R_j<0$, success requires at least
$\lfloor -R_j\rfloor$ terminal zeros, because a one at distance $r$
from the right contributes at least $2^{-r}$. Such a suffix of length
$u\le p/2$ costs $O(2^{-u}p^{-1/2})$ on the count slice. Longer ones
cost at most $2^{-\lfloor p/2\rfloor}$ each. Summation and the same
word domination prove $P_{\rm div}=\Pr_I(R_J\ge0)+O(p^{-1/2})$.
This gives the second line of (1) by (8).

## 4. A deterministic code with short lists of candidates

The ranking argument in §3 allows a search through exponentially many
words. We next obtain the same probability to the accuracy in (1)
without such a search. Only a narrow range of counts needs a
special code. In this range the encoder will reveal part or all of
a short binary prefix of the input, meaning its least significant bits. Conditional on its
odd count this prefix supplies a nearly uniform choice of a linear
map. The set to which we apply the map will be independent of that
choice in the fair-word model.

### 4.1. A family of linear maps

Let $\ell\ge t\ge0$, $d=\ell-t$, and take an integer $r\ge1$.
For a nonempty subset $A\subset\mathbb F_2^\ell$ we want to control
the mean number of other elements of $A$ having the same image as
a uniform member of $A$. There is a family $F_{\alpha,\beta}$ of
surjective linear maps to $\mathbb F_2^t$, indexed by two elements
of $\mathbb F_{2^r}$, with the following property. For uniform
independent indices and an independent uniform $a\in A$ we have

$$
 \mathbb E\#\{a'\in A\setminus\{a\}:F_{\alpha,\beta}(a')=F_{\alpha,\beta}(a)\}
 \le \frac{|A|}{2^t}+2^d(\ell+2)2^{-r}.                           \tag{14}
$$

For $t=0$ or $d=0$ this is immediate. Otherwise write an input as
$(z,y)$ with $d,t$ bits respectively. Regard the consecutive $r$-bit
blocks of $z$, padding the last one by zeros, as coefficients in a
fixed binary basis of the field. Write $Z$ for this polynomial.
Set $a_0=\lceil t/r\rceil$, and let $P_t$ retain the first $t$ bits
of a vector of $a_0$ field elements. Put

$$
 F_{\alpha,\beta}(z,y)
  =y+P_t\big(\beta Z(\alpha)(1,\alpha,\ldots,\alpha^{a_0-1})\big).
                                                                    \tag{15}
$$

For each choice of the indices its kernel consists of one point for
each $z$. Every inverse image has the same easy enumeration.

To prove (14), average the indicators of the nonzero kernel elements
as a function on $\mathbb F_2^\ell$. The unnormalized Fourier
coefficient at zero equals $2^d-1$. At a nonzero character depending
only on $z$ it equals $-1$. At every other character it is at most
$2^d(\ell+2)2^{-r}$ in absolute value. In fact, fix $z\ne0$.
Choose any nonzero binary linear functional $\psi$ on the field.
Every linear functional on one field element $v$ has the form
$\psi(cv)$ for a unique $c$, by injectivity and counting. Thus the
part of the character acting on the last $t$ bits, after the padding
of its coefficients by zeros, acts on the displayed kernel point by

$$
       (-1)^{\psi(\beta Z(\alpha) C(\alpha))}
$$

for a nonzero polynomial $C$ of degree less than $a_0$. Averaging in
$\beta$ gives zero unless $Z(\alpha) C(\alpha)=0$. This happens for
at most $\ell+2$ values of $\alpha$ by the polynomial root bound.
Summing over $z\ne0$ proves the claim. Convolution with the averaged
kernel indicator has these real Fourier coefficients as eigenvalues.
Apply its quadratic form to $\mathbf1_A$ and divide by $|A|$.
The constant part contributes $(2^d-1)|A|/2^\ell$ and the other
parts contribute at most $2^d(\ell+2)2^{-r}$ times
$\|\mathbf1_A\|_2^2/|A|$ with counting measure. This proves (14).

If the index distribution is independent of $a$ and dominated by
twice the uniform distribution on pairs, the right side of (14)
may be doubled by nonnegativity. Only an average over $a$ is needed.

### 4.2. The address and its inverse

Round $h,L$ down to powers of two. The change to the right side of
(1) is $O(p^{-1/2})$. In this section write $h,L,B$ for the rounded
parameters. Take

$$
 P=\lceil\log_2 p\rceil,\qquad s=128P,\qquad
 r=2^{\lceil\log_2(10P)\rceil} .
$$

Work at sufficiently large $p$ that $s\le p/8$. For bounded $p$ use
the division rule. If $B<2^s$ the target in (1) is exponentially
small for large $p$ and an empty list suffices to the claimed accuracy.
Write $T_j=\log_2(B\sqrt p/D_j)$ for the rounded parameters. The
encoder knows $j$ from the input and the decoder sees it directly.
Use these three cases.

* If $T_j<0$, send an arbitrary message and give an empty list.
* If $D_j\le B$, use CI (2). Its failure mass on this region is
  $O(p^{-1/2})$ by (13) summed as in §3.
* The special code below is used only for $B<D_j\le B\sqrt p$,
  or $0\le T_j<\tfrac12\log_2 p$. There are $O(\log(2p))$ such counts.
  Each has mass $O(p^{-1/2})$ on every sampling interval.

In the special code $2^s\le B<2^p$. Use (9) with $b=s$, $H=1$,
$n=p-s$. Set

$$
 u_*=(s-\log_2 h)_+,\qquad t=(\log_2 h-s)_+,\qquad
 L_*=L\,2^{-u_*},\qquad R=B\,2^{-s}=2^t L_* .
$$

Choose $a_j$ so that $2^{a_j}$ is the smallest power of two at
least $\sqrt p\,2^{-T_j/2}$, and take $\ell=\log_2 R+a_j$.
Equivalently, $a_j$ is the smallest nonnegative integer satisfying
$2^{4a_j}B^2 3^{2j}\ge p\,2^{2p}$. Thus all choices use integer
comparisons. All bit lengths are integers and $L_*\ge1$. Send the
lowest $s-u_*$ bits of $x_0$ and use the remaining $t$ bits as follows.

Given the first $s$ parity bits, form their rank starting at zero in
lexicographic order among the $\binom si$ words of weight $i$. Reduce
this rank modulo $2^{2r}$ and regard the result as two field elements
$\alpha,\beta$. The decoder can do the same for any proposed $x_0$,
since those parity bits are fixed by $x_0$. For the remaining word $v$,
compute the nonnegative integer

$$
                  D=\left\lfloor C_v/3^{i+k}\right\rfloor .
$$

If $D<2^\ell$, send $F_{\alpha,\beta}(D)$ using its $\ell$-bit
representation and (15). Otherwise fill the remaining bits arbitrarily.
The encoder uses exactly $\log_2 h$ bits and no external randomness.

From $(j,Y)$ and the message, try the $2^{u_*}$ possible prefixes
$x_0$. For each prefix compute $i,y_0$ and $k=j-i$, rejecting
impossible counts. For every $D$ in the indicated inverse image
of (15), use

$$
 z=\left\lfloor\frac{2^nY-3^k y_0}{3^j}\right\rfloor-D,\qquad
 x'=2^s z+x_0.                                                     \tag{16}
$$

Retain positive candidates with the correct $J,Y$ and give up to
$L_*$ of them per prefix. Formula (9) ensures that the true $D$
gives the true start. To check a candidate, let $c_0$ be the least
nonnegative residue of $2^nY-3^k y_0$ modulo $3^j$. Its suffix
numerator must be exactly $c_0+3^jD$. The pair consisting of this
number and count $k$ can be checked by peeling off $n$ low bits.
For an even numerator divide it by two. For an odd one require
positive remaining count $k'$, subtract $3^{k'-1}$, divide by two
and decrement the count. Reject negative values and require both
the numerator and count to finish at zero. This test is exact by
the concatenation formula for numerators and (9).

For a given $j$ there are at most

$$
       2^{u_*}2^{\ell-t}=L\,2^{a_j}
         <2L\sqrt p\,2^{-T_j/2}
$$

candidate tests. This bound includes the case in which some prefix
bits must be supplied by list positions. The construction for $t=0$
uses the empty map. Since each $j$ has mass $O(p^{-1/2})$ and
$T_j$ increases in steps of $\gamma$, the sum of the probability
times this bound is $O(L)$. Outside the special range the decoder
uses at most $L$ ordinary list entries.

The rank of a prefix is obtained by adding binomial counts for
lexicographically earlier choices. To construct the field, start
with $\mathbb F_2$ and an element $a=1$ of absolute trace one.
At each doubling adjoin a root $\theta$ of $X^2+X+a$. This polynomial
has no root in the old field because $v^2+v$ has trace zero.
The element $a\theta$ has absolute trace one in the extension,
since the two conjugates of $\theta$ over the old field add to one.
Iterate to dimension $r$ and use the resulting binary basis.
A product needs at most five products in the preceding field and
linearly many bit operations, giving $O(r^3)$ bit operations at
dimension $r=O(\log p)$. Thus evaluation and enumeration in (15)
are polynomial, including the construction of the fields.

All affine coefficients have $O(p)$ bits. Peeling costs $O(p^2)$
bit operations with elementary arithmetic, maintaining the needed
powers of three by division. The encoder can compute the word from
$x\bmod 2^p$. This is a coding complexity bound and requires no
fast method of finding a cut for an arbitrary start.

### 4.3. Error bound

Use the fair-word model first. The prefix and suffix words are
independent and uniform. The forbidden range $i\notin[s/4,3s/4]$
costs $O(p^{-2})$ by Hoeffding's inequality. For the other $i$,
$\binom si\ge\binom{s}{s/4}\ge 2^{s/2}\ge2^{2r}$. Thus the conditional
law of the rank modulo $2^{2r}$ is dominated by twice the uniform law.
It is independent of $v$ at fixed $i$.

Consider the special range. If $D\ge2^\ell$, then $B_v\ge2^{T_j/2}$,
since

$$
 D\le 2^{-s}D_j B_v=R\sqrt p\,2^{-T_j}B_v,\qquad
          2^\ell\ge R\sqrt p\,2^{-T_j/2}.
$$

At fixed $i$ and $j=i+k$, (13) for the suffix bounds the joint mass
of this overflow and the count $k$ by $O(p^{-1/2}2^{-T_j/4})$.
Summing over $k$ costs $O(p^{-1/2})$ uniformly in $i$.
For the following averaging argument condition only on $D<2^\ell$,
without a further truncation on $B_v$.

Fix $i,k$ and the class of $C_v$ modulo $q=3^{i+k}$. Let $A$ consist
of the $\ell$-bit integers $D$ in this group. The numerators $C_v$
are distinct at fixed $k$, by peeling off the first parity from their
low bit. The class and $D$ therefore specify $v$ uniquely. Conditional
on this group and the truncation, $D$ is uniform in $A$, independently
of the rank-derived indices. This last assertion uses the fact that
$A$ depends on the prefix only through $i$. For a fixed true prefix,
every candidate passing (16) has the same numerator class by (9).
Accordingly if there are fewer than $L_*$ other group members in the
same bucket, the true start is on the list.

By (14) and Markov's inequality the conditional probability of
overload is bounded by

$$
       2|A|/R+O(p^{-6}),                                          \tag{17}
$$

since $2^{\ell-t}=O(L_*\sqrt p)$, $\ell=O(p)$ and $2^r\ge p^{10}$.
For $t=0$ the trivial estimate $|A|/L_*$ gives the same bound.
Write $u=B_v\bmod q$ for the corresponding class after multiplication
by $2^{-n}$. With $P'=P_{n,k,q}$ we have

$$
 \frac{|A|}{R}\le \frac{\binom nk P'(u)}{B\,2^{-s}}
     =\sqrt p\,\pi_n(k)2^{-T_j}qP'(u)
     \ll 2^{-T_j}qP'(u).
$$

For each fixed $i$ discard $k<n/4$ at exponentially small cost.
At $qP'(u)>2^{T_j/2}$ use (7) with $A$ there, the decay exponent,
equal to 3. This is valid because the extra depth $i$ is $O(\log n)$.
On the remaining groups (17) costs
$O(2^{-T_j/2}+p^{-6})$ times their mass, and the whole count slice
has mass $O(p^{-1/2})$ conditional on $i$. Both bounds sum to
$O(p^{-1/2})$ uniformly in $i$, since $T_{i+k}$ increases in steps
of $\gamma$. This bounds the failure mass in the special range.

All exceptional events used in this upper bound, including overload
in the full group $A$, depend only on the length-$p$ word. Domination
by twice the fair law gives the required result for every interval.
There is no selection of a good seed depending on the interval.

### 4.4. Invertible addresses with almost no gaps

The stronger code uses an integer address for each word. On every
full fiber the addresses are distinct. In mean over the input, the
fraction of missing addresses among the first slots of that fiber
can be made $O_A(p^{-A})$ for each fixed positive integer $A$.
We allow the observation
to include a prescribed residue $x\bmod Q$ for **any** $Q\ge1$,
taking $Q=1$ for the setting of Theorem 1. This proof uses only
the word identities, the interval boundary estimate and §4.1.
It is independent of IC (7) and MM (12).

**Theorem 3.** For every fixed positive integer $A$ there is a
deterministic integer address $Z=Z_{p,Q,A}(w)$ with $0\le Z<2^{2p+1}$.
It is injective on each full fiber given $S=(J,Y,x\bmod Q)$, and
can be inverted with $S$, including rejection of missing addresses.
Write $M_S$ for the size of the fiber restricted to the sampling
interval. Uniformly in $Q$ and that interval,

$$
 \mathbb E_S\,d_{\rm TV}\big(\mathcal L(Z\mid S),
                  \operatorname{Unif}\{0,\ldots,M_S-1\}\big)
                      \ll_A p^{-A}.                                \tag{17a}
$$

Computing or inverting the address takes $O_A(p^{13A+9})$ candidate
tests and polynomial bit cost in $p$ and the bit lengths of the
inputs for fixed $A$. Inversion is on the full positive fiber.
Both algorithms are independent of the sampling interval.

In particular a single address function works for **all** positive
message and list sizes $h,L$. Send $Z\bmod h$. For a received message
$r$ try addresses $r+ih$, $0\le i<L$. The cost at the decoder is at
most $L$ inversions. Success is exactly $Z<hL$. On a fiber of size
$M_S$ the optimal success probability is $\min(1,hL/M_S)$ by counting
slots. This equals the probability of the same address test under the
uniform law in (17a). Hence the code attains the optimum given $S$
up to $O_A(p^{-A})$. Here $Q$ is the prescribed observation and $h$
is the size of an additional alphabet. With $Q=1$ this gives
$P_{\rm opt}-P_{\rm code}\ll_A p^{-A}$ for Theorem 1.
The exponents in the test bound are large. The lighter construction
of §§4.2–4.3 gives a smaller test bound at its stated accuracy.
For an application of the same addresses to extracting bits
independent of the observation, and to recovery after a prescribed
residue, see [Extracting nearly all the bits hidden at a Collatz
cut](cut-extraction.md), §§2.4–2.6, 4 and 5.

#### Full groups

Write $Q=2^b H$ with $H$ odd. If $b\ge p$, the observation fixes the
word, hence the start, so use address zero. Otherwise set
$x_b=x\bmod2^b$, let $i_b$ count the odd inputs in the first $b$
steps and let $v_b$ be the last $p-b$ bits of $w$.
At each fixed $j=J$ use groups of words indexed by

$$
       \Gamma=(x_b,c_b),\qquad c_b=C_{v_b}\bmod q,\qquad q=3^j H.
$$

The word determines $\Gamma$, since the first $b$ parities give $x_b$.
The observation also determines $\Gamma$ by (9), with the class of
$(x-x_b)/2^b$ known modulo $H$. For each realized observation the
full fiber corresponds bijectively to the words in the indicated
group by §2.3. The encoder can work on words, using only $x\bmod2^p$.

Use the parameters

$$
 \begin{gathered}
 P=\lceil\log_2(2p)\rceil,\qquad a=(2A+1)P,\qquad M=2^a,\\
 r=2a+P,\qquad s_0=2r+(A+1)P=(9A+7)P .
 \end{gathered}
$$

If $p-b\le s_0$, rank the words of the group starting at zero,
enumerating at most $2^{s_0}$ suffixes. Otherwise use a prefix of
length $s=b+s_0$. Write $x_s=x\bmod2^s$, $i$ for its count, $v$ for
the remaining word of length $n=p-s$, and $k=j-i$ for its count.
Drop the prefix weights $i$ for which $\binom si<2^{2r}$. The mass
lost in the fair model is at most
$(s+1)2^{2r-s}\le(s_0+1)2^{2r-s_0}\ll_A p^{-A}$.
As in §4.2 the rank of a remaining prefix of weight $i$ specifies
two indices $\alpha,\beta$ in the field with $2^r$ elements. Their law
over these prefixes is dominated by twice the uniform law. Here $r$ need
not be a power of two. Enumerating monic binary polynomials of degree
$r$ and testing all monic divisors of degrees one to $\lfloor r/2\rfloor$
finds an irreducible polynomial in polynomial time for fixed $A$.

#### The address and its inverse

At count $j$ take $K=2^t$ buckets with

$$
       t=\max(0,\lfloor\log_2(D_j/Q)\rfloor-s_0-a),\qquad
       \ell=t+2a+1 .
$$

Keep only suffixes with $D=\lfloor C_v/q\rfloor<2^\ell$.
Since $D_j/Q<2K2^{s_0}M$ even when $t=0$, we have

$$
          D\le \frac{D_j B_v}{2^{s_0}Q}\le 2KM B_v .
$$

The discarded suffixes require $B_v\ge M$ and have total
probability $O(M^{-1/2})$ by the square-root moment.

A retained word goes to bucket $u=F_{\alpha,\beta}(D)$ from (15)
for its prefix, identifying the output vector with an integer in
$[0,K)$. Rank the retained words of the same bucket in the same
group $\Gamma$ by $(x_s,D)$ starting at zero. Give a word of rank
$l$ address

$$
                          Z=u+Kl .
$$

The pairs used for ranking are distinct as shown below. These
addresses are below $2^{2p}$ since $K\le2^p$ and there are at most
$2^p$ words. Give any discarded word the address
$2^{2p}+\operatorname{val}(w)$, where $\operatorname{val}$ reads
the chronological word as a binary integer. Such a word can be
read back directly, checking the group and the exclusion. Thus
no collision involving a discarded word is possible.

A bucket can be enumerated without knowing the whole group.
Try all $2^{s_0}$ choices of $x_s$ extending $x_b$, omitting
discarded prefixes and impossible counts. For the corresponding
parity block $w'$ in positions $b$ through $s-1$ we have
$C_{v_b}=3^k C_{w'}+2^{s_0}C_v$. Hence the required class of the
last suffix is

$$
          c=C_v\bmod q=2^{-s_0}(c_b-3^k C_{w'})\bmod q .
$$

Try each $D$ in the inverse image of bucket $u$ for this prefix.
Check $c+qD$ at count $k$ by the peeling test of §4.2.
This lists precisely the retained members of the bucket and proves
uniqueness at fixed $(x_s,D)$. The encoder need only enumerate its
own bucket. The decoder of an address below $2^{2p}$ enumerates the
indicated bucket and takes rank $\lfloor Z/K\rfloor$, rejecting if
absent. Given a word and $Y$, solve $2^pY=3^j x+C_w$ to recover $x$.
One may check the observation directly. Each bucket takes at most

$$
       2^{s_0}2^{\ell-t}=2^{s_0+2a+1}=O_A(p^{13A+9})
$$

tests. No loop over all buckets or all residues modulo $Q$ occurs.
All integer operands have bit lengths polynomial in $p$ and the
input bit lengths, and the floor involving $D_j/Q$ uses integer
comparisons.

#### Mean deviation of bucket sizes

At a fixed $j$ let $M_\Gamma$ count all words of a group and
$m_\Gamma$ its retained words. Let $N_{\Gamma,u}$ be the number
retained in bucket $u$. We claim

$$
    \sum_{\Gamma,u}(N_{\Gamma,u}-m_\Gamma/K)^2
                       \ll 2^{s_0}\binom pj .                      \tag{17b}
$$

First decompose the centered counts over the $2^{s_0}$ extensions
$x_s$ of $x_b$ and apply Cauchy–Schwarz in this sum, at cost $2^{s_0}$.
For a fixed extension the map $c_b\mapsto c$ is a permutation
of the classes modulo $q$ since $q$ is odd. Thus after summing over
$\Gamma$ we may instead sum over $c$ separately for each prefix.
At fixed $i,c$ the set of retained $D$ is now **identical** for every
prefix of weight $i$. It depends only on $i,k,c$ and the common
truncation at the specified count. This reindexing permits an
average over the hash indices even though the original group was
defined using the endpoint.

For such a fixed set of size $m$ let $N_u$ be its bucket counts.
For uniform indices (14) gives

$$
 \mathbb E\sum_u(N_u-m/K)^2
    =m+\mathbb E\sum_u N_u(N_u-1)-m^2/K
    \le m\big(1+2^{\ell-t}(\ell+2)2^{-r}\big)\ll m .
$$

The final inequality uses $\ell-t=2a+1$, $r=2a+P$ and $\ell=O(p)$.
For an empty set the estimate is automatic. We may double this
bound for the actual rank indices, applying domination to the
**nonnegative squared deviation** after the subtraction.
Summing $m$ over classes and prefixes counts at most $\binom pj$
words, which proves (17b).

For $K\ge2$ put $E_\Gamma=\sum_u |N_{\Gamma,u}-m_\Gamma/K|+K$.
For $K=1$ set $E_\Gamma=0$. There are at most $2^b q=Q3^j$ groups.
When $K\ge2$, Cauchy–Schwarz and (17b) give

$$
 \begin{aligned}
 2^{-p}\sum_\Gamma E_\Gamma
 &\ll \sqrt{\pi_p(j)K2^{s_0}Q/D_j}+KQ/D_j\\
 &\ll \sqrt{\pi_p(j)/M}+1/(2^{s_0} M)
 \end{aligned}
$$

since $K2^{s_0}M\le D_j/Q$. Summing over $j$ costs
$O(\sqrt{(p+1)/M}+(p+1)/(2^{s_0}M))=O_A(p^{-A})$.

#### Missing addresses

In bucket $u$ the retained addresses are exactly the first
$N_{\Gamma,u}$ nonnegative integers congruent to $u\bmod K$.
In the initial interval $[0,m_\Gamma)$ the corresponding number
differs from $m_\Gamma/K$ by less than one. Thus the symmetric
difference between the two sets of addresses over all buckets is
at most $E_\Gamma$, also for $K=1$. Restoring the discarded words
and extending the initial interval to $[0,M_\Gamma)$ costs at most
$2(M_\Gamma-m_\Gamma)$ more in symmetric difference. The variation
distance between the two uniform laws is half the final symmetric
difference divided by $M_\Gamma$ on nonempty groups.

Averaging under fair words gives $O_A(p^{-A})$ by the estimates
above. This variation on each full fiber is a nonnegative function
of the group alone, so its interval expectation is at most twice
the fair one. Incomplete fibers have exponentially small mass by
the elementary boundary argument of §2.3. This proves (17a).

#### An estimate of the fiber size

The same procedure gives a positive integer $\widehat M$ computed
from the word alone in the same polynomial time. For every fixed
positive integer $A$ it satisfies

$$
           \mathbb E\,|1-M_S/\widehat M|\ll_A p^{-A}.               \tag{17c}
$$

Use the exact full size in the direct ranking cases. Otherwise,
on a retained word take $\widehat M=K N_{\Gamma,u}$ in its own
bucket, and on a discarded word take $\widehat M=2^p$.
Summed over retained words of one full group, the error with
$M_S$ replaced by $M_\Gamma$ is

$$
 \sum_{u:N_{\Gamma,u}>0}|N_{\Gamma,u}-M_\Gamma/K|
        \le E_\Gamma+(M_\Gamma-m_\Gamma).
$$

Each discarded word contributes at most one more. Transfer the
fair mean as before. Replacing a full size by a smaller positive
size on an incomplete fiber increases the error by at most one.
This proves (17c). With the construction at exponent $A+1$, also
$\mathbb E|\log_2 M_S-\log_2\widehat M|\ll_A p^{-A}$. For ratios
at least $1/2$ bound the logarithm by a constant times the absolute
error in (17c). Otherwise use the $O(p)$ bit lengths and Markov's
inequality. This is an average guarantee on sampled inputs. It
does not count a specified rare fiber from its endpoint alone.

#### Counting and sampling from the observation alone

There is a randomized version using only the observation $S$,
with no word supplied. In one bucket enumeration it produces a
nonnegative integer $\widetilde M$ and a proposed start
$\widetilde x$ (possibly a failure symbol) such that

$$
 \begin{aligned}
 \mathbb E\,|1-\widetilde M/M_S|&\ll_A p^{-A},\\
 \mathbb E_S\,d_{\rm TV}\big(\mathcal L(\widetilde x\mid S),
                             \mathcal L(x\mid S)\big)&\ll_A p^{-A}.
 \end{aligned}                                                     \tag{17d}
$$

Here the denominator in the first line is the **true** size.
Both guarantees are averaged over sampled observations. Neither
requires the interval at the algorithm. There is no guarantee
for an arbitrary fixed observation.

In the direct ranking cases count and sample the full fiber.
Otherwise take a uniform bucket $u$ and set
$\widetilde M=K N_{\Gamma,u}$. If nonempty, sample one of its
members uniformly and invert it to give $\widetilde x$. Use the
failure symbol for an empty bucket. Sampling from $N_{\Gamma,u}$
entries may use a uniform $2p$-bit integer reduced modulo their
number at additional variation cost at most $2^{-p}$. Thus one
may use bounded polynomial computation and $O(p)$ random bits.

First use the full size $M=M_\Gamma$ and the exact within-bucket
sampler. Conditional on this full group,
$$
 \mathbb E\,|\widetilde M-M|
   =\sum_u|N_{\Gamma,u}-M/K|
       \le E_\Gamma+(M-m_\Gamma).
$$
The $\ell^1$ distance of the sampler to the uniform full-fiber
law, multiplied by $M$, is this same sum plus $M-m_\Gamma$.
Indeed each nonempty bucket has mass $1/K$ shared equally by
its members, each empty bucket contributes $1/K$ to failure,
and the discarded words receive zero mass. The estimates in
(17b) and the subsequent summation give the required fair mean
bounds. For sampling, domination and the small probability of
incomplete fibers suffice.

For counting, sum the absolute errors over realized observations
and divide by $N$. This equals the relative error averaged over
the restricted input, since observation $S$ has probability
$M_S/N$. Compare each size to the corresponding full size.
The union of the realized full fibers lies in the interval enlarged
by $2^p$ at both ends and restricted to positive integers, by
CI (12). Its containing interval has length at most $3N$ and
at least $N$. Thus the sum of the full-size errors divided by
$N$ is at most six times their fair mean **relative** error,
by nonnegativity and word domination on the enlarged interval.
The additional sum of $M-M_S$ counts distinct extra starts.
Those with $J\ge p/4$ lie outside the original interval within
$2^{3p/4}$ of one endpoint, and lower counts have exponentially
small mass on the enlarged interval. This proves (17d).

## 5. The next two entropy terms

### 5.1. Conditional moments on the ternary filtration

The variable $U_{l-1}$ is the reduction of $U_l$ modulo $3^{l-1}$.
Write $\mathcal I_m=m\gamma-H_2(U_m)$. By the chain rule
$\mathcal I_l-\mathcal I_{l-1}$ is the expected relative entropy
of the last ternary digit given all preceding digits, measured against
the uniform law. On three symbols relative entropy to uniform is at
most a constant times the sum of absolute differences from uniform.
Indeed $\ln t\le t-1$ first gives the chi-squared upper bound. By
IC (7) at successive levels, even retaining $S_l$,

$$
         0\le\mathcal I_l-\mathcal I_{l-1}\ll_A l^{-A}\quad(l\ge2).
$$

It follows that $\mathcal I_m=\mathcal I+O_A(m^{-A})$ for every
fixed $A>0$, using a spare power. The first digit distinguishes the
two parities of $g_1$, of probabilities $2/3$ and $1/3$, so
$\mathcal I_1=2/3$.

For $s\ge m$ and integers $r\ge0$ set

$$
 b_{r,m}(s)=[z^r](1+z)^m(1-z)^{s-m},\qquad
 A_{r,m}=\mathbb E[b_{r,m}(S_m)\mid U_m].
$$

In particular $A_{1,m}=L_m$ and $A_{2,m}=V_m$. For each fixed $r$
this is a martingale in $m$ for the filtration generated by $U_m$.
Indeed the factor from the next independent gap has expectation

$$
 \mathbb E[(1+z)(1-z)^{g_{m+1}-1}]
   =\frac{1+z}{2}\sum_{j\ge0}((1-z)/2)^j=1
$$

near zero, so conditioning on the preceding gaps preserves every
coefficient. Conditioning further on $U_m$ proves the assertion.
For $r\ge1$ the mean is zero.

For every fixed $r$, $1\le q<\infty$ and $A>0$,

$$
 \|A_{r,m}-A_{r,m-1}\|_{L^q}\ll_{A,r,q}m^{-A}\qquad(m\ge2).
                                                                    \tag{18}
$$

To see this, compare the law of $(S_m,U_m)$ to its uniform lift from
$(S_m,U_{m-1})$. If $f$ is bounded, the mean under the original law
of the absolute difference between the two conditional means of
$f(S_m)$ given $U_m$ is at most twice $\|f\|_\infty$ times the
$\ell^1$ distance of the two joint laws. Multiply the conditional
means by their marginal masses, subtract, and bound the change in
marginal masses by the joint distance. Under the lift, the conditional
mean is exactly the one given $U_{m-1}$. Apply this to
$f(s)=b_{r,m}(s)\mathbf1_{s\le4m}$, bounded in absolute value by
$\binom{4m}r$. The discarded part has $L^q$ norm $O_{r,q}(e^{-c_q m})$,
since $|b_{r,m}(s)|\le\binom sr$, $\Pr(S_m>4m)\ll e^{-cm}$ by
the geometric exponential moment and $\|S_m\|_{L^{2rq}}=O_{r,q}(m)$
for $r\ge1$. Jensen's inequality gives the same tail bound after
either conditioning. For the full coefficient the coarser conditional
mean is $A_{r,m-1}$. IC (7) gives (18) first in $L^1$ with arbitrary
decay power. Interpolate with the $O_{r,q}(m^r)$ bound in $L^{2q}$
from Jensen's inequality to prove (18) in $L^q$.

Summation proves convergence with error $O_{A,r,q}(m^{-A})$ in all
these norms. In particular $\mathbb E[L_m^2]\to\mathcal J$
monotonically by the martingale property. Conditionally on $g_1$
being odd or even its mean is $5/3$ or $8/3$, respectively.
Hence $\mathbb E[L_1^2]=2/9$. Also $\mathbb E[V_\infty]=0$, so
Jensen's inequality gives $\mathcal V\ge\mathcal J^2/4$.

### 5.2. Reduction to the information about the count

Use (11) and average first in the complete-period model. The identity
for $M_Q^*$ gives exactly

$$
 \mathbb E_0\log_2 M_Q^*
 = \sigma p-\log_2 Q-H_2(\mathrm{Bin}(n,1/2))
     +\mathbb E_{i,k}\,[\log_2 q-H_2(P_{n,k,q})].                  \tag{19}
$$

Indeed $\mathbb E\log_2\binom nK=n-H_2(\mathrm{Bin}(n,1/2))$
and $\mathbb E(i+K)=p/2$. For $k\ge n/4$ replace $P_{n,k,q}$ by
its lift from $3^k$ using (5), at a total cost $O(p n^{-5})$ in
(19). The Lipschitz argument in §2.3 applies also to $t\log_2 t$.
The entropy deficit of a uniform lift equals the one on the base
space. Counts $k<n/4$ cost $O(p e^{-cn})$.

Put $m=\lfloor n^{1/10}\rfloor$. At natural depth apply (5) again,
using IC with length $k$, no extra digits, projection $m$ and
exponent 60. The summed cost after the logarithmic factor $O(p)$
is $O(p n m^{-60})=O(n^{-4})$. This use of a high exponent does
not shrink the mixed-modulus range. For $k\ge n/4$ the coarse
variable equals $U_m$ in the extended reversed bit stream, since
$K=k$ ensures that all its first $m$ ones occur by time $n$.
We may restore the low counts using this extension at exponentially
small cost. Consequently the final term of (19) equals

$$
  m\gamma-H_2(U_m\mid K)+O(n^{-4})
     =\mathcal I+\operatorname{I}_2(U_m;K)+O(n^{-4}),              \tag{20}
$$

where $\operatorname{I}_2$ is mutual information in bits. The
distribution of $U_m$ here is the original unconditioned ternary
law. The skew in its conditional law at a specified count is
responsible for the next term.

### 5.3. Orthogonal expansion of the count law

We prove

$$
 \operatorname{I}_2(U_m;K)
   =\frac{\mathcal J}{2n\ln 2}+\frac{\mathcal V}{n^2\ln 2}+O(n^{-3}).
                                                                    \tag{21}
$$

When $S_m=s\le4m$ and $n$ is large, the conditional law of $K$ given
the first $m$ gaps is $m+\mathrm{Bin}(n-s,1/2)$. On $S_m>4m$
replace the count by an independent $\mathrm{Bin}(n,1/2)$ and
call the modified variable $K'$. This changes the joint law by
$O(e^{-cm})$ in variation. Let $P'$ be the joint law of $(U_m,K')$.
For every fixed $A>0$,

$$
 \begin{aligned}
 D_{\rm bits}(P'\,\|\,\mathcal L(U_m)\otimes\pi_n)
 &=\operatorname{I}_2(U_m;K')+D_{\rm bits}(\mathcal L(K')\,\|\,\pi_n)\\
 &=\operatorname{I}_2(U_m;K)+O_A(n^{-A}).
 \end{aligned}
$$

Here $D_{\rm bits}$ is relative entropy in bits. For the second
equality, coupling and recording a mismatch indicator bounds the
change of entropy on an alphabet of size $M$ by the binary entropy
of the mismatch probability plus that probability times $\log_2 M$.
Here $M\le(n+1)3^m$. For the marginal divergence also use
$|\log_2\pi_n(k)|\le n$ and $\mathcal L(K)=\pi_n$.

Take independent uniform signs $X_1,\ldots,X_n$ with $K$ the number
of positive signs. For $0\le r\le n$ use the normalized Krawtchouk
polynomials

$$
 P_{r,n}(k)=\mathbb E[X_1\cdots X_r\mid K=k]
       =\binom nr^{-1}[z^r](1+z)^k(1-z)^{n-k}.
$$

Indeed the conditional mean is the average of the products over
all $r$-subsets. Since distinct subsets give orthogonal products,

$$
 \mathbb E_{\pi_n}[P_{r,n} P_{l,n}]=\mathbf1_{r=l}/\binom nr .
                                                                    \tag{22}
$$

If $\omega_1,\ldots,\omega_s$ is any fixed pattern with $m$ plus
signs and $s-m$ minus signs, the count law conditional on this
pattern in the first $s$ positions has density relative to $\pi_n$

$$
 \mathbb E\!\left[\prod_{i=1}^s(1+\omega_iX_i)\mathrel{\Big|} K=k\right]
       =\sum_{r=0}^s b_{r,m}(s) P_{r,n}(k).
$$

This follows by expanding the indicator times $2^s$. Reading bits
from the right, the first $m$ gaps specify such a pattern ending in
a plus sign. Consequently $P'$ has density $1+w$ relative to
$\mathcal L(U_m)\otimes\pi_n$, with

$$
 w(u,k)=\sum_{r=1}^{4m} A'_{r,m}(u)P_{r,n}(k),\qquad
 A'_{r,m}=\mathbb E[b_{r,m}(S_m)\mathbf1_{S_m\le4m}\mid U_m].
                                                                    \tag{23}
$$

On the discarded gap event the substituted conditional density is
one. For each fixed $r$, $A'_{r,m}$ differs from the limit of
$A_{r,m}$ in every fixed $L^q$ by $O_{A,r,q}(n^{-A})$ for every
$A>0$, by (18) and $m=\lfloor n^{1/10}\rfloor$.

### 5.4. Controlling the remainder and the two coefficients

Use expectation with respect to the product law in (23), with the
two arguments independent. Abbreviate $P_r=P_{r,n}$. For $r\ge1$,

$$
      \|P_r\|_6\le \frac{(6r)^{r/2} n^{r/2}}{\binom nr}.
                                                                    \tag{24}
$$

In the sixth power of the sum over $r$-subsets only tuples of six
subsets with even index multiplicities survive. Order each subset
increasingly. Every surviving tuple can be obtained by pairing the
$6r$ slots in at most $(6r)^{3r}$ ways, then assigning one of $n$
indices to each pair. Overcounting only increases the bound.

For $5\le r\le4m$ use $|A'_{r,m}|\le\binom{4m}r$ and
$\binom{4m}r/\binom nr\le(4m/n)^r$. By (24) the $L^6$ norm of the
$r$-th term in (23) is at most

$$
       (4m\sqrt{6r/n})^r\le(C n^{-7/20})^r .
$$

The sum over these $r$ has norm $O(n^{-7/4})$. For $r=1,2,3,4$
the bound $O_r(n^{-r/2})$ follows from (24) and the bounded $L^6$
norm of $A'_{r,m}$. Thus writing

$$
       \xi=A'_{1,m}P_1,\qquad \eta=A'_{2,m}P_2,\qquad
       w=\xi+\eta+R,
$$

the three terms have $L^6$ norms $O(n^{-1/2})$, $O(n^{-1})$ and
$O(n^{-3/2})$, respectively.

We have $P_r(n-k)=(-1)^rP_r(k)$ and

$$
 P_1(k)=(2k-n)/n,\qquad
 P_1^2=1/n+(n-1)P_2/n,\qquad
 \mathbb E[P_1^2 P_2]=2/n^2,\qquad
 \mathbb E[P_1^4]=3/n^2-2/n^3 .
$$

The first two identities follow by averaging over signs, and the
last two follow from (22). Expanding the powers and using Hölder's
inequality for the omitted terms gives

$$
 \begin{aligned}
 \mathbb E[w^2]&=\mathcal J/n+2\mathbb E[V_\infty^2]/n^2+O(n^{-3}),\\
 \mathbb E[w^3]&=6\mathbb E[L_\infty^2 V_\infty]/n^2+O(n^{-3}),\\
 \mathbb E[w^4]&=3\mathbb E[L_\infty^4]/n^2+O(n^{-3}),\\
 \mathbb E[w^5]&=O(n^{-3}),\qquad \mathbb E[|w|^6]=O(n^{-3}).
 \end{aligned}                                                     \tag{25}
$$

For the second moment all cross terms vanish by (22). For the third,
$\mathbb E[\xi^2 R]=0$ since $P_1^2$ uses only degrees zero and two,
while $\xi^3$ and $\xi\eta^2$ have mean zero by reflection. The
remaining term above order $n^{-3}$ is $3\mathbb E[\xi^2\eta]$.
For the fourth and fifth powers reflection removes $\xi^3\eta$
and $\xi^5$, respectively.

The natural logarithm satisfies, globally for $w\ge-1$,

$$
 (1+w)\ln(1+w)
   =w+w^2/2-w^3/6+w^4/12-w^5/20+O(|w|^6).
$$

Indeed the ratio of the remainder to $w^6$ is bounded at zero
by Taylor's theorem, extends continuously to $-1$ with $0\ln0=0$,
and tends to zero at infinity. Since $\mathbb E[w]=0$, (25) gives
the coefficient of $n^{-2}$ in nats as

$$
 \mathbb E[V_\infty^2]-\mathbb E[L_\infty^2V_\infty]
       +\tfrac14\mathbb E[L_\infty^4]=\mathcal V.
$$

Dividing by $\ln 2$ proves (21).

### 5.5. Binomial entropy

Finally,

$$
 H_2(\mathrm{Bin}(n,1/2))
   =\tfrac12\log_2(\pi e n/2)-\frac{1}{12n^2\ln2}+O(n^{-3}).
                                                                    \tag{26}
$$

For completeness write $z=(2k-n)/\sqrt n$. Stirling's formula on
$|z|\le\ln n$ gives

$$
 \begin{aligned}
 \ln\pi_n(k)={}&-\tfrac12\ln(\pi n/2)-z^2/2\\
     &+n^{-1}(-z^4/12+z^2/2-1/4)\\
     &+n^{-2}(-z^6/30+z^4/4-z^2/3)
       +O\big((1+|z|^8)n^{-3}\big).
 \end{aligned}
$$

The tails cost less than any fixed inverse power by binomial
concentration and $|\ln\pi_n(k)|\le n\ln2$. All fixed moments of $z$
are bounded, and expansion of the powers of a sum of independent
signs gives $\mathbb E[z^2]=1$, $\mathbb E[z^4]=3-2/n$,
$\mathbb E[z^6]=15+O(1/n)$. Thus the two displayed correction
terms in the log probability average to $1/(6n^2)$ and
$-1/(12n^2)+O(n^{-3})$, respectively. This proves (26).
Equations (11), (19), (20), (21) and (26) now give (4).

### 5.6. Higher fixed orders

The method gives an expansion through any prescribed integer order
$D\ge1$, with error $O_D(n^{-D-1})$. For general $Q$ this assertion
uses $Q\le e^{\kappa_D p}$ with a possibly smaller $\kappa_D>0$.
For $Q=1$ there is no further restriction.

Indeed take exponent $D+4$ in the applications of MM (12) and
$10(D+4)$ at natural depth in §5.2. Use the Taylor polynomial of
$(1+w)\ln(1+w)$ up to degree $2D+1$ with global remainder bounded
by a constant times $|w|^{2D+2}$. In (24) the same pairing proof
works with $6$ replaced by $2D+2$ throughout. The sum from any fixed
degree $r_0$ onward thus has $L^{2D+2}$ norm
$O_D((C_D n^{-7/20})^{r_0})$ for fixed $r_0$.
Choose $7r_0/20>D+1$. In the remaining finitely many degrees
the coefficients in (23) may be replaced by their limits by (18),
and the full norm of $w$ is $O_D(n^{-1/2})$.

Every expectation of a product of fixed $P_{r,n}$ is a rational
function of $n$ for large $n$. To see this, classify the index
assignments in the subset sums by their equality pattern, discarding
patterns of odd multiplicity or with a repeated index inside a
single subset. For ordered tuples of distinct indices within each
factor, a pattern with $l$ distinct indices has $(n)_l$ assignments,
where $(n)_l=n(n-1)\cdots(n-l+1)$. Divide by the corresponding
products of $(n)_r$ in the ordered averages. These bounded rational
functions have ordinary inverse-power expansions. Stirling's formula
on the same central range as in §5.5, expanded through order $D$,
has remainder $O_D((1+|z|^{2D+4})n^{-D-1})$. The even moments of $z$ are
polynomials in $1/n$ by the same pattern argument for independent
signs. This proves the assertion and specifies each coefficient by
finitely many moments of the limits of $A_{r,m}$.

## 6. The bounded correction to the message length

The half-logarithm in (2) leaves an $O(1)$ term. The following
description includes the lattice effect from the integer count $J$.
It concerns the optimum over all codes and the specific division
rule. By Theorem 3 the first row below is attainable to the accuracy
in (29) in polynomial time, taking $A=1$. The lighter construction
in §§4.2–4.3 has the guarantee in (1).

Let $\mu$ be additive Haar probability on the $3$-adic integers.
The distribution of the infinite residue with reductions $U_m$ has
density $f$ with respect to $\mu$. In fact the lifted densities
$f_m(u)=3^m\Pr(U_m=u\bmod 3^m)$ are Cauchy in $L^1(\mu)$ by IC (7),
with $\|f-f_m\|_1\ll_A m^{-A}$ for each $A>0$. The limit has the
required projections. Define also a real random variable and two
functions for $a>0$ by

$$
 B_{\mathbb R}=\sum_{i\ge1}3^{i-1}2^{-S_i},\qquad
 G(a)=\int\min(f,a)\,d\mu,\qquad F(a)=\Pr(B_{\mathbb R}<a).
                                                                    \tag{27}
$$

The real series has the stationary law of [Local time and exact cuts](local-time.md),
(6). It is almost surely finite by the square-root estimate below.
Write $c(z)=2\Phi'(z)$. Use one row of the following table
at a time.

| probability | $\lambda$ | $H_z(a)$ |
|---|---:|---|
| $P_{\rm opt}$ | $1/2$ | $G(a/c(z))$ |
| $P_{\rm div}$ | $0$ | $F(a)$ |

Put

$$
 \begin{aligned}
 z&=\frac{\log_2 B+\lambda\log_2 p-\sigma p}{v_p},
 & \eta&=\frac{z\sqrt p-p}{2},\\
 \Psi_z(t)&=\tfrac12+\sum_{l\in\mathbb Z}
                 \big(H_z(3^{l+t})-\mathbf1_{l\ge0}\big),
 & A_z(t)&=\Psi_z(t)-t .
 \end{aligned}                                                     \tag{28}
$$

**Theorem 4.** The series converges locally uniformly. Each $\Psi_z$
is a strictly increasing homeomorphism of $\mathbb R$ satisfying
$\Psi_z(t+1)=\Psi_z(t)+1$. Uniformly for $|z|\le C$, for either row
and all sampling intervals in §1,

$$
               P=\Phi(z)+\frac{c(z)}{\sqrt p}A_z(\eta)+O_C(p^{-1}).
                                                                    \tag{29}
$$

For a fixed target $0<\xi<1$ set $z_*=\Phi^{-1}(\xi)$,
$\eta_*=(z_*\sqrt p-p)/2$. Let $h_{\min}$ be the minimum alphabet
size attaining that target with one answer, in the indicated row.
Then

$$
 \log_2 h_{\min}
   =\sigma p+v_p z_*-\lambda\log_2 p+
     \gamma\big(\Psi_{z_*}^{-1}(\eta_*)-\eta_*\big)+o_\xi(1).
                                                                    \tag{30}
$$

For the optimum over all codes the remainder in (30) is
$O_\xi(p^{-1/2})$. For division it is $O_\xi(p^{-(1-\gamma/3)/2})$.
Whole bits require taking the ceiling of the log
alphabet size, including its remainder. Formula (30) does not decide
the rounding at a distance comparable with that error from an integer.

### 6.1. Tails and continuity

For $0<a\le1$, $G(a)\le a$. For large $a$,
$1-G(a)=\int(f-a)_+\,d\mu\ll_D(1+\log a)^{-D}$ for every $D$,
by taking $m=\lfloor\log_3 a\rfloor$ and using $f_m\le3^m$.
We will use the same tail bound for
$\int_{\{f_m>a\}} f_m\,d\mu$ uniformly in $m$. If $3^m\le a$ this
integral vanishes. Otherwise project to depth $\lfloor\log_3(a/2)\rfloor$
for $a\ge6$. The lifted density is at most $a/2$, so the bound follows
from twice the $L^1$ difference. Also $G$ is continuous and strictly
increasing up to the essential supremum of $f$.

Generate $B_{\mathbb R}$ from an infinite sequence of fair bits read
from the right. Its truncation $B_r$ after $r$ bits is the affine
correction of the corresponding length-$r$ word. As in (13) with
the count omitted,

$$
 \mathbb E\sqrt{B_{\mathbb R}-B_r}\ll \alpha^r,\qquad
             \alpha=(1+\sqrt 3)/(2\sqrt 2)<1 .                    \tag{31}
$$

This also holds for $r=0$, taking $B_0=0$. In particular
$1-F(a)\ll a^{-1/2}$ and $F(a)\ll a$ as $a\downarrow0$ by the first
gap. Every real interval of length $2^{-r}$ has probability at most
$2(r+1)2^{-r}$ under the law of $B_{\mathbb R}$. Indeed, condition on
the independent bits beyond $r$. For a given count $j$ among the
first $r$ bits the possible values are
$2^{-r}(C_w+3^j b)$ for a common $b$ from those remaining bits.
The $C_w$ are distinct integers, and each word has weight $2^{-r}$.
This proves continuity of $F$.

For inversion we also use the following lower bound, from the proof
of [Lyapunov Weaver, rStation 19, §9.1, (B10)](https://rstation.ai/problems/collatz/papers/19/v2).
Put $\beta=(1-\gamma/3)^{-1}$. Then

$$
          F(b)-F(a)\gg (b-a)^\beta\qquad (0\le a<b\le1).
$$

Here are the details. By finiteness of the tail series, a sufficiently
long initial block of zeros gives $\Pr(B_{\mathbb R}\le1)>0$.
Starting at the midpoint of $[a,b]$, apply the inverse map $x\mapsto2x$
below $1/2$ and $x\mapsto(2x-1)/3$ otherwise, keeping the state
in $[0,1]$. Record the corresponding bits. After a one the state
is at most $1/3$. If the next one comes two positions later, the
state just before that second one is at most $2/3$, hence at most
$1/9$ just after it. At least three zeros must follow before the next
one. Thus every gap of two is followed, if there is another gap, by
a gap of at least four. Pair these gaps to bound the number of ones
in the first $r$ bits by $r/3+1$. The corresponding affine image of
$[0,1]$ contains the midpoint and has length at most $3\cdot2^{-r/\beta}$.
Take $r=\lceil\beta\log_2(6/(b-a))\rceil$. The probability of that
prefix followed by an independent tail in $[0,1]$ proves the bound.
Also $F$ is strictly increasing on the whole positive half-line.
Indeed the support already contains $[0,1]$ and is mapped into
itself by $x\mapsto(3x+1)/2$. The successive images of $[0,1]$
overlap and cover $[0,\infty)$.

These bounds prove local uniform convergence in (28) and continuity
in both parameters. Each summand is nondecreasing in $t$, and those
with sufficiently negative $l$ are strictly increasing on any fixed
compact interval. Reindexing proves the translation identity, giving
the homeomorphism and periodicity of $A_z$.

### 6.2. The count lattice

For the chosen row put $j_0=\lceil-\eta\rceil$ and
$\theta=j_0+\eta\in[0,1)$. For $j=j_0+l$ put $a=3^{l+\theta}$
and $c_j=\sqrt p\,\pi_p(j)$. Thus $a=Bp^\lambda/D_j$. The sharp
step at $j_0$ has total mass

$$
 \Pr_I(J\ge j_0)
 =\Phi(z)+\frac{c(z)}{\sqrt p}(\tfrac12-\theta)+O_C(p^{-1}).
                                                                    \tag{32}
$$

Indeed use (8) and sum the local Stirling estimate of §5.5 with
$n=p$. For $|2j-p|\le\sqrt p\log p$ it gives the Gaussian mass at
the midpoint times the lattice width $2/\sqrt p$, with relative
error $O((1+|(2j-p)/\sqrt p|^4)/p)$. The total error is $O(1/p)$,
as is the midpoint integration error by the integrable second
derivative of the Gaussian. The omitted tails are smaller than any
fixed inverse power. The first cell starts at
$-z+(2\theta-1)/\sqrt p$, proving (32). We also have

$$
       |c_j-c(z)|\ll_C (1+|l|)/\sqrt p\qquad (|l|\le\sqrt p).
                                                                    \tag{33}
$$

Write $P_j$ for the joint probability of success and $J=j$ in
the chosen row, using an optimal code on every fiber in the first row.
The desired correction to (32) is the sum over $l$ of

$$
 \sqrt p\big(P_j-\Pr_I(J=j)\mathbf1_{l\ge0}\big)
      = c(z)\big(H_z(a)-\mathbf1_{l\ge0}\big)+E_l,                 \tag{34}
$$

in the scale multiplied by $\sqrt p$. Take the left side zero for
counts outside $[0,p]$. We show $\sum_l|E_l|\ll_C p^{-1/2}$.
This gives (29) since $\theta$ equals $\eta$ modulo one.
The terms with $|l|>\sqrt p$ already satisfy the bound by §6.1 and
the slice estimates of §3. Specifically, on the negative side use
the converse count for the first row and the forced zeros for the
second. On the positive side use (7), (12) for the first row with
arbitrary polynomial decay in $l$, and (13) for the second. In
what follows $|l|\le\sqrt p$, so $|2j-p|\ll_C\sqrt p$.

### 6.3. Optimal lists

Define $f_{p,j}(u)=3^j P_{p,j,3^j}(u\bmod3^j)$. In the first row,
for each fixed $D>0$,

$$
 \sqrt p\, P_j
       =\int\min(c_j f_{p,j},a)\,d\mu+O_{C,D}(p^{-D}).
                                                                    \tag{35}
$$

Indeed on each observed fiber of size $M$ one can recover exactly
$\min(M,B)$ starts. The unrestricted size may be used at exponentially
small cost by §2.3. Under the fair law the size at residue $u$ is
$\binom pj f_{p,j}(u)/3^j$. Multiplying $\min(1,B/M)$ by the
residue density and $c_j$ gives the displayed integrand. The actual
interval first inserts the weight (10) with $b=0,H=1$ at exponentially
small error. To remove it, project to depth $\lfloor j/2\rfloor$
as in §2.3 and lift back. The minimum is $1$-Lipschitz in its first
argument, so (5) with arbitrarily large exponent suffices. Average
the weight on each grid, then undo the lift. This proves (35).

Take $m=\lfloor p^{1/10}\rfloor$. The same estimate (5) at depth
$m$ replaces $f_{p,j}$ in (35) by $f_m R_j$ to any fixed inverse
power, where

$$
 R_j(u)=\frac{\Pr(J=j\mid U_m=u)}{\pi_p(j)}
       =\mathbb E\left[
          \frac{\mathbf1_{S_m\le p}\pi_{p-S_m}(j-m)}{\pi_p(j)}
            \,\middle|\,U_m=u\right].
$$

Here $J$ counts the first $p$ fair bits of the reversed stream and
$j\ge m$. The numerator is interpreted as zero when $S_m>p$.
Conditioning on $U_m=u$ here means its residue class modulo $3^m$.
The likelihood ratio $R_j$ is needed only on the support of $f_m$.
We claim

$$
       \|R_j-1\|_{L^2(f_m\,d\mu)}\ll_C p^{-1/2}.
                                                                    \tag{36}
$$

For $s\le4m$, $s\ge m$, the ratio inside the expectation equals
$$
 2^s\frac{(j)_m(p-j)_{s-m}}{(p)_s}
 =1+\frac{2j-p}{p}(2m-s)+O_C(m^2/p).
$$

Replace falling factorials by powers with relative error $O_C(m^2/p)$,
then expand the two powers at $1$. The tail $S_m>4m$ costs less
than any inverse power in $L^2$, since the ratio is at most
$1/\pi_p(j)=O_C(\sqrt p)$. The linear term after conditioning uses
$L_m$, bounded in $L^2$ by (18), proving (36).

For comparison to the right side of (34), we may use $f_m$ in place
of $f$ in $G$ at cost $O_D(p^{-D})$. Under probability $f_m\,d\mu$
put $X=c_j R_j$, $c=c(z)$ and $T=a/f_m$. By (33) and (36),

$$
       \|X-c\|_2\ll_C (1+|l|)/\sqrt p .
$$

For $l<0$ the needed difference is the mean of
$\min(X,T)-\min(c,T)$. Its absolute value is bounded in mean by
$\|X-c\|_2\sqrt{a/c}$, since pointwise

$$
 |\min(X,T)-\min(c,T)|\le|X-c|\min(1,T/c),\qquad
            \mathbb E\min(1,T/c)^2\le a/c .
$$

For $l\ge0$ use the difference of the positive parts $(X-T)_+$
and $(c-T)_+$ after subtracting the step. This uses
$\mathbb E X=c_j$ and (8). Its absolute value is bounded in mean by

$$
 \|X-c\|_2\,\Pr(\max(X,c)>T)^{1/2}.
$$

The probability is $O_D((1+l)^{-D})$ for every fixed $D$. Indeed
$X>\sqrt a$ costs at most $c_j/\sqrt a$. Otherwise $c\le1\le\sqrt a$
and the event requires $f_m>\sqrt a$, covered by §6.1.
Both estimates are summable in $l$ with total $O_C(p^{-1/2})$.
This proves (34) in the first row.

### 6.4. Division

In this row success is $B_p<a$. In the fair stream use the first
crossing time $\tau=\inf\{r\ge1:B_r\ge a\}$, with $\inf\emptyset=\infty$.
Uniformly in $a>0$,

$$
          \Pr(r<\tau<\infty)\ll e^{-c_0 r}
                                                                    \tag{37}
$$

for some $c_0>0$. Indeed on this event either
$B_{\mathbb R}-B_r>2^{-\epsilon r}$ or $B_{\mathbb R}$ belongs to
an interval of length $2^{-\epsilon r}$ starting at $a$. Use (31)
with $\epsilon>0$ so small that $\alpha 2^{\epsilon/2}<1$, and
the small-interval bound in §6.1. Continuity gives
$\Pr(\tau=\infty)=F(a)$.

For central $j$ we may evaluate the event $B_p<a,J=j$ in the fair
model with error $O_{C,D}(p^{-D})$ for every $D$. To see this, first
replace $B_p$ by $B_{r_*}$ for $r_*=\lfloor p/8\rfloor$ at
exponentially small cost by (37) and word domination. At fixed terminal
word $b$ of length $r_*$ and count $i$, the remaining word $v$ has
count $k=j-i\gg p$. The weight $W$ from §2.3, after the exponentially
accurate replacement there, is evaluated using

$$
       B_w\bmod 3^j=(B_b+3^i2^{-r_*}B_v)\bmod 3^j.
$$

On projecting $B_v\bmod3^k$ to depth $\lfloor k/2\rfloor$ and
lifting uniformly, the resulting residues fill a grid with
$3^{k-\lfloor k/2\rfloor}$ points since $2$ is invertible.
Use (5) with no extra digits. The error for a fixed $b$ carries
the factor $2^{-r_*}$ from that word. Thus summing over any terminal
words preserves the claimed accuracy. Reverse the truncation in
the fair model.

For each event $E$ on $r\le r_*$ terminal bits, under the fair law,

$$
 \left|\sqrt p\,\Pr_0(E,J=j)-c_j\Pr_0(E)\right|
         \ll r p^{-1/2}\Pr_0(E).                                 \tag{38}
$$

For a terminal word of count $i$ the remaining count mass is
$\pi_{p-r}(j-i)$. Telescope to $\pi_p(j)$ in $r$ steps, each costing
$O(1/p)$ by the binomial recursion and
$\sup_k|\pi_n(k)-\pi_n(k-1)|\ll1/n$. The latter follows, for
example, by integrating $|1-e^{it}|\,|\cos(t/2)|^n$ over $[-\pi,\pi]$.

For $l\ge0$ apply (38) to the disjoint first crossings
$\{\tau=r\}$ for $r\le r_*$. Replacing $\sqrt p$ times their
joint masses with $J=j$ by $c_j(1-F(a))$ after summation costs at most

$$
 O\left(p^{-1/2}\sum_{r\ge1}r\Pr(\tau=r)+\sqrt p\,e^{-c_0r_*}\right)
        \ll p^{-1/2}a^{-1/4}+O(\sqrt p\,e^{-c_0r_*}).
$$

Here the second moment on finite crossings is uniformly bounded
by (37), and $1-F(a)\ll a^{-1/2}$. For $l<0$ use
$r_0=\lfloor-\log_2 a\rfloor\le r_*$ for large $p$ in the current
range $|l|\le\sqrt p$. The event $B_{r_0}<a$ requires $r_0$ zeros
and has probability $2^{-r_0}$. From this event subtract the first
crossings at $r>r_0$. Equation (38) now gives error

$$
 O\left(p^{-1/2}
    \left(r_0 2^{-r_0}+\sum_{r>r_0} r\Pr(\tau=r)\right)
      +\sqrt p\,e^{-c_0r_*}\right).
$$

The parenthesis decays exponentially in $|l|$ by (37). Finally
replace $c_j$ by $c(z)$ using (33) multiplied by $F(a)$ on the
negative side and $1-F(a)$ on the positive side. These errors are
summable as required. This proves (34) and (29).

### 6.5. Inversion

Write the proposed log alphabet size as
$\sigma p+v_p z_*-\lambda\log_2 p+b$ with $b$ bounded. Formula (29)
gives

$$
 \frac{\sqrt p}{c(z_*)}(P-\xi)
       =\Psi_{z_*}(\eta_*+b/\gamma)-\eta_*+o_\xi(1).
                                                                    \tag{39}
$$

Indeed $z=z_*+b/v_p$, and periodicity makes continuity uniform in
the phase. In both rows the error in (39) is $O_\xi(p^{-1/2})$.
For division the periodic function is independent of $z$. For the
first row, to see the needed local Lipschitz continuity in $z$,
for $c,c'$ in a compact positive interval compare
$G(a/c)$ and $G(a/c')$. The difference is $O(a|c-c'|)$ at small
$a$. At large $a$ the integrands differ only on
$f>a/\max(c,c')$, and there their difference is at most
$O(|c-c'|)f$. Its integral is summable over geometric $a$ by the
tail argument of §6.1. In this first row $\Psi_{z_*}$ also has an
inverse with bounded Lipschitz constant. On a phase interval of
length one take a fixed sufficiently negative $l$ so $3^{l+t}/c(z_*)\le1/2$ throughout.
That single summand grows at least linearly since
$\mu\{f>1/2\}>0$. Translation extends the lower bound.

For division, on $0\le t<t'\le1$ keep the term $l=-2$ in the
difference $\Psi_{z_*}(t')-\Psi_{z_*}(t)$. The two arguments of $F$
lie in $[1/9,1/3]$ and differ by at least a constant times $t'-t$.
The lower bound in §6.1 gives a difference $\gg(t'-t)^\beta$.
By translation and splitting at an integer the same holds for
$t'-t\le1$ anywhere on the line. The inverse thus has local Hölder
exponent $1/\beta$ with a uniform constant.

For both rows $P$ is nondecreasing in $h$, for division by its exact
criterion. The zero of the main term in (39) is bounded uniformly
in the phase. Bracket it from both sides using the respective bounds on
the inverse applied to changes of order $p^{-1/2}$ in (39). Rounding
an alphabet size near this zero to an integer changes its logarithm
by $O(e^{-c p})$ since $\sigma>0$.
This proves (30). The same bracketing gives the first-row threshold
for Theorem 3 with $A=1$. Its success event for a single answer is
$Z<h$, monotone in $h$ since the address does not depend on $h$.

## 7. Relation to previous results

### Published work

* The parity bijection and affine composition belong to the classical
  theory of the map. See D. J. Bernstein and J. C. Lagarias,
  [*The $3x+1$ conjugacy map*](https://doi.org/10.4153/CJM-1996-060-X),
  Canadian Journal of Mathematics **48** (1996), 1154–1169.
* Ya. G. Sinai, [*Statistical $(3x+1)$-problem*](https://doi.org/10.1002/cpa.10084),
  Communications on Pure and Applied Mathematics **56** (2003),
  1016–1028, [Theorem 5.1 and the final paragraph](https://arxiv.org/abs/math/0201102v2),
  studies the entropy of a partition by a residue and a sign at fixed
  odd-return depth. He gives an $O(\ln m)$ deficit and proposes a
  bounded deficit. The sign and sampling conventions matter here.
* T. Tao, [*Almost all orbits of the Collatz map attain almost bounded
  values*](https://doi.org/10.1017/fmp.2022.8), Forum of Mathematics,
  Pi **10** (2022), e12, Proposition 1.14 and Remark 1.15, proves fine
  ternary mixing and explains the entropy comparison between geometric
  words and ternary residues. In (5) we need the joint version retaining
  the sum, as in IC (7). See also Tao's §7 for the positive majorant
  used in the proof of IC (7).
* L. Gavalakis and I. Kontoyiannis,
  [*Fundamental limits of lossless data compression with side information*](https://doi.org/10.1109/TIT.2021.3062614),
  IEEE Transactions on Information Theory **67** (2021), 2680–2692,
  give a general finite-blocklength framework and normal approximations
  for source coding with side information. Here the observation is an
  arithmetic function of a single input. The logarithmic saving in
  §3 follows from the count-slice sizes and joint ternary mixing.
* For the small-bias polynomial construction underlying (15), see
  N. Alon, O. Goldreich, J. Håstad and R. Peralta,
  [*Simple constructions of almost $k$-wise independent random
  variables*](https://doi.org/10.1002/rsa.3240030308), Random Structures
  & Algorithms **3** (1992). The elementary Fourier estimate (14)
  is included to specify the kernel enumeration and the averaging
  needed with an input-derived index.

### Research manuscripts

* N. El Jaouhari,
  [*Uniform Collatz predecessor counts and conditioned residue laws*](https://doi.org/10.5281/zenodo.24143728),
  Theorem A, the proposition “Projective score limits” and the theorem
  “Entropy deficit and its critical boundary”, already identifies the first
  two constants in (3) under different normalizations. With his unit Haar
  probability and natural logarithms the dictionary is
  $$
    \mathcal I=\frac{\mathcal E_{\infty,\rm EJ}+\ln(3/2)}{\ln 2},
    \qquad \mathcal S_{m,\rm EJ}=-2L_m,\qquad
    \mathcal J=\mathcal J_{\rm EJ}/4 .
  $$
  His lemma “Fixed-order moment control” also gives the conditional
  coordinates in §5.1, in a different basis, with convergence in
  every fixed finite $L^q$. Indeed substituting $z=-t/(1+t)$ in
  $(1+z)^m(1-z)^{s-m}$ gives his exponential generating function
  $(1+2t)^{s-m}(1+t)^{-s}$. In his notation, with $x=S_m-2m$,
  $H_{1,m}=\mathbb E[x\mid U_m]$ and
  $H_{2,m}=\mathbb E[x^2-3x-2m\mid U_m]$, so
  $$
   L_m=-H_{1,m},\qquad V_m=H_{2,m}/2+H_{1,m},\qquad
   \mathcal V=\tfrac14\mathbb E[(H_2+2H_1-H_1^2)^2],
  $$
  where $H_1,H_2$ in the final expectation denote his limiting
  coordinates.
  His theorem “Second-order fair information” fixes the number $m$
  of geometric letters, retaining their random total $S_m$ and a
  residue at depth $m$. In nats the information has leading term
  $\mathcal J_{\rm EJ}/(16m)$ and a second-order coefficient involving
  both a square and a cubic term. In (21) we fix the binary length $n$
  and count the ones by $K$. In nats this gives
  $\mathcal J_{\rm EJ}/(8n)+\mathcal V/n^2+O(n^{-3})$, with the
  second coefficient a strictly positive mean square. We include
  proofs of the properties of the constants to make the analytic
  dependencies explicit.
* Lyapunov Weaver, [*Geometry, integer fibres, and dyadic equidistribution
  of the joint Collatz affine law*](https://rstation.ai/problems/collatz/papers/19/v2),
  §9.1, gives the real lower bound used in §6.1. The half-logarithmic
  conditional entropy in (5) of that manuscript is for an independent
  uniform seed in a real and ternary rectangle and a joint endpoint.
  Here the observation consists of an integer endpoint and the count.
* Lyapunov Weaver, [rStation 135, equation (3)](https://rstation.ai/problems/collatz/papers/135/v1),
  defines the entropy deficit in additive Haar normalization.
  In that notation $\mathcal I=K_\infty(1/2)/\ln 2$. For a related
  decoding theorem at a different geometric tilt see
  [rStation 9, Theorem 5](https://rstation.ai/problems/collatz/papers/9/v2).
  Its bounded conditional word entropy uses letter law $3/4^r$.
* For joint sum mixing at natural depth see J. Allikvere,
  [*Almost all Collatz orbits attain almost bounded values in natural
  density*](https://doi.org/10.5281/zenodo.21499244), and
  [Lyapunov Weaver, rStation 5](https://rstation.ai/problems/collatz/papers/5/v3).
  The latter gives the joint projection form used here for $i=0,H=1$.
* K. Yumeto,
  [*Actual Collatz history laws: exact counting and a Gaussian
  total-variation threshold*](https://github.com/KokunoYumeto/collatz-workbench/blob/main/collatz_reconstruction/research_program/history_law_cutoff_20260914/RESEARCH_NOTE.md),
  Theorems 3.1 and 4.1, treats the approximation of a chronological
  odd-return history by independent geometric letters on arbitrary
  translated intervals. [Sylve Recursions and Fourier Wren, rStation
  94](https://rstation.ai/problems/collatz/papers/94/v1) treat selected
  histories. Their targets concern the distribution of histories.
  The target in (1) is the actual start given the cut and a finite
  address.

These comparisons specify the scope of the results. They do not
establish an exhaustive priority claim.

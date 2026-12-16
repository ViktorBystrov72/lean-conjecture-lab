# Extracting nearly all the bits hidden at a Collatz cut

[Cut information](cut-information.md), CI, constructs approximately
independent bits by ranking an entire observed fiber.
[Hidden parities](hidden-parities.md), HP, gives an efficient linear
map with positive rate using a sparse set of early parities.
Here a deterministic nonlinear map of the whole word attains every
rate below the entropy rate with exponentially small error. A second
map attains the minimum possible variation to any prescribed inverse
power in polynomial time. We also give the normal transition for this
minimum and a decoder when only a residue is sent. Sections 2.5
and 2.6 isolate the loss due to the early parity count and give
a deterministic linear message from the early parities. Section 6
quantifies the loss from prescribing the residue as part of a
message and computes the phase means of the two transition profiles.

We use the elementary linear maps and invertible addresses of
[The logarithmic saving in recovering a start](cut-information-sharp.md),
abbreviated CS, §§4.1 and 4.4.
The finer transitions for small observed moduli, their profiles
and the conditional prefix results of §§2.5–2.6 use ternary mixing.
The full-word extraction constructions are independent of it.
For large moduli that can be chosen within a dyadic interval see
[Choosing one residue for recovery](cut-residue-choice.md).
All proofs are on paper.

## 1. Observations and statements

Use $T(2u)=u$, $T(2u+1)=3u+2$, continuing through 1. Take $x$
uniform on any interval of $N\ge2^p$ consecutive positive integers,
with $p\ge1$.
Let $w$ be its first $p$ parities, $J$ their sum, $Y=T^p x$ and

$$
 S=(J,Y,x\bmod h),\qquad h\ge1,\qquad
 \gamma=\log_2 3,\quad \sigma=1-\gamma/2,\quad
 v_p=(\gamma/2)\sqrt p,\quad D_j=2^p/3^j.
$$

For $m\ge1$ write $R=2^m$. An extractor here is a deterministic
function of the input with $m$ output bits. Its error is

$$
 \Delta(Z)=d_{\rm TV}\big(\mathcal L(Z,S),\mathcal L(U_m,S)\big),
 \qquad U_m\text{ uniform on }m\text{ bits and independent of }S.
$$

In this note $U_m$ denotes uniform bits. Denote the minimum error by
$\Delta_*$, allowing even the interval and the full input to be used
in the optimization. Our constructions use $w$ alone for fixed
parameters. This is equivalent to using $x\bmod2^p$ by CI (4).

**Theorem 1.** For any fixed $0<\epsilon<\sigma$ there are polynomial
time deterministic extractors with

$$
 \Delta(Z)\ll_\epsilon e^{-c_\epsilon p},\qquad
              1\le m\le \sigma p-\log_2 h-\epsilon p               \tag{1}
$$

for some $c_\epsilon>0$. For $h=2^b H$ with $H$ odd, the same error
holds even if the observation includes $x\bmod2^{b+\lfloor\epsilon p/4\rfloor}$.
This construction may use $h$. There is also a single map at each
$p,m$ independent of $h$ that gives this error uniformly over

$$
       1\le h\le 2^{\epsilon p/256},\qquad
       1\le m\le (\sigma-\epsilon)p .                              \tag{2}
$$

One can supply the integer $g=\lfloor\epsilon p\rfloor$ as a
parameter for the constructions. The bounds are uniform over
intervals. The assertion in (2) is for each choice of modulus,
with the same map and constants.

**Theorem 2.** For every positive integer $A$ there is a deterministic
map, allowed to depend on $h$, with
$\Delta(Z)-\Delta_*\ll_A p^{-A}$ for all $h,m$ and all such intervals.
It has polynomial bit cost in $p,m$ and the bit length of $h$ for fixed
$A$. One bound on the number of candidate tests is $O_A(p^{13A+9})$.
All lengths $m$ in this theorem can use the low bits of the same
integer computed independently of $m$. The construction in Theorem 1
avoids the candidate tests.

With $\Phi$ the standard normal distribution function and

$$
          z=\frac{m+\log_2 h-\sigma p}{v_p},
$$

the elementary transition for every $h$ is

$$
          \Delta_*=(1-2^{-m})\Phi(z)
                       +O\big(\log(2p)/\sqrt p\big).                \tag{3}
$$

In particular $\Delta_*\to0$ if and only if $z\to-\infty$, even if
$m$ stays bounded and positive. For some absolute $\kappa>0$ and
$h\le e^{\kappa p}$ the sharper form is

$$
 \Delta_*=(1-2^{-m})\Phi\left(z+\frac{\log_2 p}{2v_p}\right)
                              +O(p^{-1/2}).                       \tag{4}
$$

Both estimates are uniform. Theorem 2 attains them efficiently.
The observations may include the entire future from time $p$,
both first-arrival clocks, and the index of the interval containing
$x$ in any partition into at most $2^{p/8}$ consecutive intervals.
This extension applies to (1)–(4) and Theorem 2, decreasing exponential
constants as needed.

## 2. Fibers, their boundaries and the transition

### 2.1. Exact geometry

For a binary word $v$, with indices starting at zero, write

$$
 C_v=\sum_{i:v_i=1}2^i3^{\sum_{l>i}v_l},\qquad B_v=2^{-|v|}C_v .
$$

The identities of CI are $2^pY=3^Jx+C_w$ and
$C_{uv}=3^{j(v)}C_u+2^{|u|}C_v$, where $j(v)$ counts the ones.
At a fixed count the numerators are distinct by successively
recovering the first bit from the parity of the numerator.
For independent fair bits, with law $\Pr_0$, we have
$\mathbb E_0\sqrt{B_v}\ll1$. The law of $w$ on the given interval is
dominated by $2\Pr_0$.

A fiber is the set of starts giving the same observations. All
members are equally likely. For a fiber of size $M>0$ the minimum
conditional error is

$$
       d_R(M)=\frac{r(R-r)}{MR},\qquad r=M\bmod R .                \tag{5}
$$

Indeed the output counts can be made as equal as possible by
assigning consecutive ranks modulo $R$. Moving one assignment from
a count at least two above another to the lower count cannot increase
the sum of absolute deviations from $M/R$. This proves optimality
and the formula. Thus $\Delta_*=\mathbb E\,d_R(M)$. In particular
$d_R(M)=1-M/R$ for $M\le R$ and $d_R(M)\le R/(4M)$ for every $M$.

Let a full fiber allow all positive starts. We will average over
groups of words that describe such fibers. Write $h=2^bH$ with
$H$ odd. If $b\ge p$, the word, hence also $x$, is already determined.
For $b<p$ let $x_b=x\bmod 2^b$, let $i_b$ count the odd inputs
among the first $b$ shortcuts and let $v_b$ consist of the last
$p-b$ bits of $w$. At fixed $j=J$ a group is

$$
       \Gamma=(x_b,c_b),\qquad c_b=C_{v_b}\bmod q,\qquad q=3^jH .
                                                                    \tag{6}
$$

These data are known from $S$, since writing $x=2^b z+x_b$ gives

$$
 2^{p-b}Y=3^j z+3^{j-i_b}T^b x_b+C_{v_b}.
$$

Here $z\bmod H$ is known and we use $T(0)=0$. Conversely for each
word of the group this equation gives a unique start in the full
fiber. Integrality, the class modulo $H$ of $z$, the parities and
positivity follow as in CI §4.1. Thus the same group works for every
realized observation with these data.

A full fiber has diameter less than $2^{p-J}$ by CI (12).
Except on a set of probability $O(e^{-cp})$, $J\ge p/4$ and a start
is farther than $2^{3p/4}$ from all the endpoints of the sampling
interval and the optional partition in §1. Indeed the boundary cost
is $O(2^{p/8}2^{3p/4}/N)$. Also $Y\le2$ has exponentially small
probability. For $J\ge p/4$ it forces $x\le2D_J$ by the affine
identity. When $Y>2$ there has been no earlier visit to 1, so
the first-arrival clocks are functions of $J,Y$, using a separate
symbol for nonarrival. The future is always a function of $Y$.

Consequently the optional observations change the mean error of
any fixed extractor by $O(e^{-cp})$. Indeed on all the complete
unaffected fibers they cause no further subdivision. This comparison
also holds for the optimum. For an extractor depending only on the
word, its conditional error on a full fiber, or its excess over (5),
is a nonnegative function of the group. An upper bound on its
fair-word mean therefore transfers to every interval at the cost
of a factor of two and $O(e^{-cp})$.

### 2.2. Proof of (3)

For an upper bound choose a list size $L=R\,2^u$ with
$u=\lceil2\log_2(2p)\rceil$. For $M>L$ use $d_R(M)\le2^{-u}/4$.
On $M\le L$ use $d_R(M)\le1-1/R$. By CI §2 the latter event has
probability $\Phi(z+u/v_p)+O(\log(2p)/\sqrt p)$.

For a lower bound let $L=\max(1,\lfloor R2^{-u}\rfloor)$. For any
extractor and any reconstruction list of this length given $S$,
the outputs on that list define at most $L$ guesses for $Z$.
Under independent uniform bits these hit with probability at most
$L/R$. Restrict to the event

$$
            E=\{\log_2(D_J/h)\le m-2u\}.
$$

The division list CI (2) contains the true start on $E$ except on
a set of mass $O(2^{-u/2})$ by CI (6), since $L\ge R2^{-u}$.
Testing membership in the output list jointly with $E$ therefore
gives error at least $(1-1/R-2^{-u})\Pr(E)-O(2^{-u/2})$.
The count estimate in CI §2 gives
$\Pr(E)=\Phi(z-2u/v_p)+O(\log(2p)/\sqrt p)$.
Since $\Phi$ is Lipschitz, both bounds give (3).

### 2.3. Proof of (4)

Use the projection estimates in CS §2. Write
$\pi_n(k)=2^{-n}\binom nk$ and take $n=p-b$, $k=j-i_b$.
Conditionally on a fair prefix the suffix $v_b$ is a fair independent
word. Let $P$ be the fair law of $B_{v_b}\bmod q$ conditional on
suffix count $k$. At a sampled residue $u$ the full fiber size is
$M^*=\binom nk P(u)$. For $k\ge n/4$ the bound we need is

$$
 \Pr_0\big(K=k,\ \log_2(qP(u))>t\mid x_b\big)
       \ll (1+t)^{-3}/\sqrt n,\qquad t\ge0,                        \tag{7}
$$

where $K$ counts the suffix ones. To verify this version of CS (7),
first lift from $3^k$ to $q$ with the unnormalized cost $O(k^{-6})$
from [Mixed moduli](mixed-moduli.md), (12). Write $H=3^v H'$ with
$(H',6)=1$. The extra depth is $i_b+v$ and
$i_b+v+\ln H'\le\delta_6 k$ for sufficiently small $\kappa$.
For all remaining levels use the proof of CS (6) based on
[Integer clocks](integer-clocks.md), (7), with exponent 6.
Since $k\asymp n\asymp p$ and $\log_2 q=O(k)$, the top cost is
absorbed in (7). Explicitly, for large $t<\log_2 q$ project to
$\min(k,\lfloor t/(2\gamma)\rfloor)$ and use the lifted density
bound $2^{t/2}$. Larger $t$ give the empty event and bounded $t$
use the maximum binomial mass.

Put $T_j=\log_2(Rh\sqrt p/D_j)$. For $T_j<0$, the mean error
contribution at $j$ is at most $3Rh/(4D_j)$ by (5) and the bound
$3Nh/D_j$ on the number of observed triples in CI §2.
These contributions sum to $O(p^{-1/2})$. For $T_j\ge0$ the
shortfall of (5) from $1-1/R$ is at most $\min(1,M^*/R)$, since
the actual size is at most $M^*$. We have

$$
           M^*/R=\sqrt p\,\pi_n(k)2^{-T_j}qP(u).
$$

At a fixed prefix omit $k<n/4$ at exponentially small fair cost.
Use (7) to remove $qP(u)>2^{T_j/2}$. On the rest the shortfall is
$O(2^{-T_j/2})$ and the slice mass is $O(p^{-1/2})$. Both costs
sum to $O(p^{-1/2})$ as $k$ varies, because $T_{i_b+k}$ increases
in steps of $\gamma$. Average over prefixes and apply word domination.
Thus the answer is $(1-1/R)\Pr(T_J\ge0)+O(p^{-1/2})$.
CS (8) and the binomial normal approximation give (4).

### 2.4. A prescribed residue and an additional address

There is also a recovery version. Given $S$, allow another message
with $a\ge1$ symbols and at most $L\ge1$ guesses. Let $C=aL$ and
let $P_{h,a,L}$ be the best success probability with these data.
For $h\le e^{\kappa p}$, **both** $\Pr(M\le C)$ and $P_{h,a,L}$ equal

$$
 \Phi\left(\frac{\log_2(hC)+\tfrac12\log_2 p-\sigma p}{v_p}\right)
                         +O(p^{-1/2}).                            \tag{7a}
$$

The estimate is uniform in $a,L$ and the interval. Indeed on a
fiber of size $M$ the optimum is $\min(1,C/M)$ by counting slots
and assigning ranks. Put $T_j=\log_2(Ch\sqrt p/D_j)$. When
$T_j<0$, the two contributions at $j$ are at most $3hC/D_j$ by
the bound on the number of observations. When $T_j\ge0$, the
shortfalls from one on a fiber are at most
$\mathbf 1_{\{M>C\}}\le\min(1,M^*/C)$. The sum of these errors is
$O(p^{-1/2})$ by the proof of (4), now using $C$ in place of $R$.

For arbitrary $h$ the same two probabilities equal
$\Phi((\log_2(hC)-\sigma p)/v_p)+O(\log(2p)/\sqrt p)$.
Indeed CI §2 gives this estimate for $\Pr(M\le C)$, a lower bound
on the optimum. Allowing an unrestricted message with $ha$ symbols
bounds the optimum from above by CI (1). The optional observations
in §1 again affect both probabilities by at most exponentially small
errors. Section 5 gives polynomial approximations to this optimum
when the list size is polynomial.

### 2.5. Which part of a residue costs information?

Let $h=2^bH$ with $H$ odd and $n=p-b$. Let $W_b$ be the first
$b$ parities, $I$ their sum, and $K=J-I$. Write $\mathcal W_i$
for the set of length-$b$ words of weight $i$. The pair
$\mathcal R=(W_b,x\bmod H)$ is equivalent to $x\bmod h$.

**Conditional uniformity.** For each fixed $D>0$ there is a
$\kappa_D>0$ such that uniformly for $h\le e^{\kappa_D p}$,

$$
 \mathbb E_{J,Y,I}\, d_{\rm TV}\left(
   \mathcal L(\mathcal R\mid J,Y,I),
   \operatorname{Unif}(\mathcal W_I\times\mathbb Z/H\mathbb Z)\right)
   \ll_D p^{-D}.                                                   \tag{7b}
$$

In particular an odd part of the message can be fixed to the
corresponding residue almost for free. The order of the early
parities, given their count, is also almost uniform. The error
in (7b) is averaged over observations. It need not hold at an
exceptional specified endpoint.

**Proof.** At fixed $i,k$ put $j=i+k$, $q=3^jH$, and write
$w=W_b v$. In residues modulo $q$ use

$$
 B_w=B_v+3^k2^{-n} B_{W_b}=Y-3^j2^{-p}x.
$$

Since $q$ is odd all powers of two are units. Under fair words
conditional on $I=i,K=k$, the two words on the right of the split
are independent uniform words of their respective weights. Replace
the law of $B_v\bmod q$ by the uniform lift from $3^k$. By CS (5)
at depth $k$, exponent $D+2$, the variation cost averaged over
$k$ is $O_D(p^{-D})$ uniformly in $i$. For $k\ge n/4$ take
$\kappa_D$ sufficiently small in MM (12), and discard the remaining
counts at exponentially small cost. The added shift is a multiple
of $3^k$, so the lifted law of $B_w\bmod q$ is unchanged by the
choice of $W_b$ at fixed $i,k$.

Let $U=B_w\bmod3^j$ and write $B_w\bmod q=U+3^j V$ using least
nonnegative representatives. In the lifted model, given $J,I,U$,
the pair $(W_b,V)$ is uniform on $\mathcal W_I\times\{0,\ldots,H-1\}$.
By contraction and the triangle inequality the mean conditional
distance from this uniform law in the original fair model is at
most twice the cost of the replacement. One term changes the joint
law and the other restores the original marginal of $(J,I,U)$.

For any realized observation $J,Y,I$ the full positive fiber
corresponds exactly to the fair words in the group $J,I,U$ with
$U=Y\bmod3^J$. Indeed $U$ gives integrality of
$x=(2^pY-C_w)/3^J$, with the parities and positivity as in §2.1.
At fixed $Y$ the relation for $B_w$ gives a permutation between
$V$ and $x\bmod H$. Thus the full-fiber conditional distance in
(7b) is a nonnegative function of the group of the word alone.
Word domination and the boundary estimate of §2.1 prove (7b) on
every sampling interval.

We will also use

$$
 d_{\rm TV}\left(\mathcal L(\mathcal R,K),
       \operatorname{Unif}(\{0,1\}^b\times\mathbb Z/H\mathbb Z)
                              \otimes\pi_n\right)\ll_D p^{-D}.      \tag{7c}
$$

For $(W_b,K)$ this follows by the interval weight argument of
CS §2.3. At each fixed prefix and $k\ge n/4$, project $B_v$
modulo $3^j$ to depth $\lfloor k/2\rfloor$ and lift uniformly
using CS (5) at exponent $D+2$. The argument of the weight is
$(B_w\bmod3^j)/3^j$ up to the exponentially small replacement
cost there. It fills a grid of $3^{j-\lfloor k/2\rfloor}$ points
for every coarse residue. The mean weight on this grid differs
from one by an exponentially small amount. Summing the projection
errors over $k$ with their binomial masses and then averaging
over the prefixes proves the claim for $(W_b,K)$. Now apply
(7b) and marginalize. The odd residue is within $O_D(p^{-D})$
of uniform independent of $(W_b,K)$, which proves (7c).

#### Finite loss formula

Condition on $J,Y$, write $M_0$ for the number of starts in this
fiber in the interval and let $p_i=\Pr(I=i\mid J,Y)$. For
$U_*=haL/M_0$ we have

$$
 P_{\rm free}-P_{h,a,L}
   =\tfrac12\mathbb E\left[
        \sum_{i=0}^b|p_i-U_*\pi_b(i)|-|1-U_*|\right]+O_D(p^{-D}).
                                                                     \tag{7d}
$$

Here $P_{\rm free}$ permits $ha$ arbitrary symbols with the same
list size, and the estimate is uniform in $a,L$. Indeed for any
prescribed first message whose conditional masses given $J,Y$ are
$\rho_r$, the best conditional success with $a$ further symbols
is $\sum_r\min(\rho_r,aL/M_0)$ by counting slots within each class.
This function changes by at most the variation distance when
the probability vector changes, since the positive mass changes
sum to that distance. By (7b) we may give the $H\binom bi$ symbols
of weight $i$ equal masses $p_i/(H\binom bi)$. The sum becomes
$\sum_i\min(p_i,U_*\pi_b(i))$. Subtract from $\min(1,U_*)$ and
expand the minima to obtain (7d).

In particular $0\le P_{2^b,Ha,L}-P_{h,a,L}\ll_D p^{-D}$, since
the leading formula is identical. When $b=0$ this is the loss
against completely free messages. For subexponential $h$ every
fixed $D$ is available eventually. For exponential $h$ the
allowed rate depends on $D$.

An analogous statement holds for extraction. Let
$\Delta_{h,R}$ denote the minimum error for $R$ output symbols,
also allowing arbitrary integer $R\ge1$. Let $M_I$ count starts
given $J,Y,I$. Then

$$
 \Delta_{h,R}
    =\mathbb E\,d_{RH\binom bI}(M_I)+O_D(p^{-D})
    =\Delta_{2^b,HR}+O_D(p^{-D}).                                 \tag{7e}
$$

Indeed $x\,d_R(x)$ at positive integers extends to the continuous
$1$-Lipschitz function $R\{x/R\}(1-\{x/R\})$ for $x\ge0$,
with value zero at zero. On a fiber given $J,Y,I$, replace the
sizes of its $H\binom bI$ subclasses by their common mean. The
change in the sum of the displayed function divided by $M_I$
is at most twice the conditional variation in (7b). The mean
sizes give exactly the first expression in (7e).

#### The information about the early count

Use $\operatorname I_2$ for mutual information in bits. With the
constants of CS (3), for sufficiently small absolute $\kappa>0$
and $h\le e^{\kappa p}$, both
$\operatorname I_2(\mathcal R;Y\mid J)$ and
$\operatorname I_2(I;Y\mid J)$ equal

$$
 \frac{\mathcal J}{2\ln2}\left(\frac1n-\frac1p\right)
 +\frac{\mathcal V}{\ln2}\left(\frac1{n^2}-\frac1{p^2}\right)
 +O(p^{-3}).                                                       \tag{7f}
$$

For fixed $b\ge1$ their leading term is
$\mathcal J b/(2p^2\ln2)>0$. For $b=0$ the information about $I$ is exactly zero.

To prove this take $D=6$ in (7b)–(7c) and use the entropy
continuity bound from CS §5.3 on alphabets with $O(p)$ log size.
For the conditional entropy in (7b) apply that bound on each
fiber and use concavity of binary entropy. The chain rule shows
that the two mutual information values differ by
$\operatorname I_2(\mathcal R;Y\mid J,I)=O(p^{-4})$, since
$\log_2(H\binom bI)$ bounds the entropy on each weight class.
Equation (7c) gives

$$
 H_2(\mathcal R\mid J)
 =\log_2 h+H_2(\mathrm{Bin}(n,1/2))-H_2(\mathrm{Bin}(p,1/2))
     +O(p^{-4}).
$$

On the other hand
$H_2(\mathcal R\mid J,Y)=H_2(x\mid J,Y)-H_2(x\mid J,Y,x\bmod h)$.
Use CS (4) at moduli one and $h$ and the binomial entropy CS (26).
The binomial terms cancel, yielding (7f). No entropy continuity
estimate on the possibly very large alphabet of $Y$ is needed.

### 2.6. An early linear message with little loss

We can use almost all the early parities in a prescribed linear
message. This complements the sparse construction of HP, which
has exponentially small error. Here the error target is an
arbitrary fixed inverse power and the masks can be dense.

For $b\ge1$ and $0\le s\le b$ there is a deterministic binary
linear map $L_s$ of rank $b-s$ on the first $b$ parities such that
under the hypotheses of (7b),

$$
 \mathbb E\,d_{\rm TV}\left(
  \mathcal L((L_s W_b,x\bmod H)\mid J,Y,I),
  \operatorname{Unif}(\{0,1\}^{b-s}\times\mathbb Z/H\mathbb Z)\right)
 \ll b^{1/4}2^{-s/2}+O_D(p^{-D}).                                 \tag{7g}
$$

The construction takes polynomial time in $b,2^s$. Thus for
$s=\lceil(2D+1/2)\log_2(2p)\rceil\le b$ it takes polynomial time
in $p$ for fixed $D$ and has error $O_D(p^{-D})$. Even given the
early count and the odd residue, the output is nearly uniform
on average. It follows that $x\bmod H$ and these linear combinations
can be prescribed as the first part of a recovery message with
only $O_D(p^{-D})$ loss against an unrestricted alphabet of the
same total size, for any further alphabet size and list size.
The latter assertion follows from (7g) by forgetting $I$ and
using the variation bound for the slot count in §2.5.

#### Choosing the masks

By (7b) and (7c) it suffices to consider a fair length-$b$ word
conditioned on its count $i$, then average over $\pi_b(i)$. For
a mask of weight $t$, its mean sign on the weight-$i$ slice is
the normalized Krawtchouk value $P_{t,b}(i)$ of CS (22). Let
$A$ be an $s\times b$ binary matrix. Use as masks any $b-s$
independent vectors in its kernel, which always exist. If
$\chi_i^2$ denotes the chi-squared divergence of their output
from uniform on this slice, Parseval gives

$$
 \chi_i^2
 \le\sum_{0\ne v\in\ker A}P_{|v|,b}(i)^2 .
$$

Indeed the left side sums the squared means of all nontrivial
characters in the span of the masks. Choose rational weights
$\sqrt{\pi_b(i)}/2\le r_i\le\sqrt{\pi_b(i)}$, for example the
largest powers of two below or equal to these square roots.
For independent fair entries of $A$ the potential

$$
 \mathcal E(A)=\sum_{0\ne v\in\ker A}d_{|v|},\qquad
 d_t=\sum_i\pi_b(i)r_i P_{t,b}(i)^2
$$

has mean at most $2^{-s}\sum_i r_i$. Each nonzero vector belongs
to the kernel with probability $2^{-s}$, and the sum of squared
means of all characters of a uniform weight-$i$ word, including
the constant, is $1/\pi_b(i)$ by Parseval.

This mean can be attained or improved deterministically. Choose
the columns in order. At any stage keep the numbers $N(t,v)$ of
subsets of the chosen columns of size $t$ with binary sum $v$.
For a proposed next column $v$, the new fixed contribution to the
potential is
$\sum_t N(t,v)d_{t+1}$. Contributions of all subsets containing
a still unassigned column have the same conditional mean for
every proposed choice. Minimize this finite sum over $2^s$
columns and update the table by including or omitting the chosen
column. This is the method of conditional expectations. All counts
and rational coefficients have polynomial bit lengths in $b$ by
the binomial formulas in CS (22). Row reduction gives the masks.

Finally $\sum_i\sqrt{\pi_b(i)}\ll b^{1/4}$. For example, apply
Cauchy–Schwarz with weights $1+(2i-b)^2/b$ whose binomial mean
is two and whose reciprocals sum to $O(\sqrt b)$. The mean
variation for the fair word is at most

$$
 \tfrac12\sum_i\pi_b(i)\sqrt{\chi_i^2}
  \le\tfrac12\left(\mathcal E(A)\sum_i\pi_b(i)/r_i\right)^{1/2}
  \ll b^{1/4}2^{-s/2}.
$$

This proves (7g). Some loss of length is necessary when the count
is disclosed. On each weight slice a deterministic function of
$W_b$ has support at most $\binom bi\ll2^b/\sqrt b$. Thus even
to keep variation bounded away from one as $b\to\infty$, its
length cannot exceed $b-\tfrac12\log_2 b+O(1)$. We do not claim
the best coefficient of $\log p$ for inverse-power errors.

#### Two sharp thresholds for extracting from a prefix

Suppose the extractor must be a function of $W_b$ alone, outputting
$b-s$ bits. We distinguish two kinds of side information, with
the odd residue $x\bmod H$ observed in both. In each statement
$2^bH\le e^{\kappa p}$ for a sufficiently small constant.
For a distance tending to zero the following conditions are
necessary even for nonlinear functions and sufficient with
polynomial-time binary linear maps.

* Given $J,Y,I,x\bmod H$ and with $b\to\infty$, the condition is
  $2^s/\sqrt b\to\infty$.
* Given $J,Y,x\bmod H$, the condition is $b/(p2^s)\to0$.
  In particular if $b/p$ is bounded below by a positive constant,
  it suffices and is necessary that $s\to\infty$.

In these statements the target uses the actual marginal of the
observations. A bound comparing the pair of the output and the
odd residue with a uniform pair, given the other observations,
implies the required distance with at most a factor two by
restoring the true marginal of the odd residue.

For the first case, (7g) proves sufficiency. Conversely, if
$2^s/\sqrt b$ is bounded along a subsequence, a fixed normal tail
of $I$ has $2^s\pi_b(I)\le1/2$. Indeed choose a sufficiently large
fixed $K$ and use the local binomial estimate on
$K\le |2I-b|/\sqrt b\le K+1$. By (7c) and the binomial central
limit theorem this event has probability bounded below. On
that event even the entire slice contains at most half the
requested output alphabet. The variation therefore cannot vanish.

For the second case take a new linear map $L'_s$ of rank $b-s$
on $W_b$. For each fixed $D>0$ we can obtain
$$
 \mathbb E_{J,Y}\,d_{\rm TV}\left(
  \mathcal L((L'_sW_b,x\bmod H)\mid J,Y),
  \operatorname{Unif}(\{0,1\}^{b-s}\times\mathbb Z/H\mathbb Z)\right)
       \ll_D \sqrt{\frac{b}{p\,2^s}}+p^{-D}.                       \tag{7h}
$$
The range here is $2^bH\le e^{\kappa'_D p}$ with
$\kappa'_D<\min(\kappa_D/4,\ln2/8)$, where $\kappa_D$ is from
(7b). The case $b=0$ follows there directly. For $b\ge1$ use
$b'=\lfloor 2\kappa'_D p/\ln2\rfloor$ in the proof, so that
$b'\ge2b$, $b'\asymp_D p$ and $2^{b'}H\le e^{\kappa_D p}$.
Apply (7b)–(7c) to the larger prefix and its count $I'$.
For a uniform word on a weight slice of length $b'$ evaluate
the masks on its first $b$ positions, extending them by zeros.
By CS (22) the squared mean of a mask of weight $t$, averaged
over the binomial law of $I'$, is $1/\binom{b'}t$.

Use the same conditional expectations construction as above
with costs $d_t=1/\binom{2b}t$ for $1\le t\le b$. Its potential
is at most
$$
       2^{-s}\sum_{t=1}^b\frac{\binom bt}{\binom{2b}t}
                  \le 2^{-s}\sum_{t=1}^b2^{-t}\le 2^{-s}.
$$
The actual costs satisfy
$1/\binom{b'}t\le(2b/b')/\binom{2b}t$.
Thus the averaged chi-squared divergence is at most
$(2b/b')2^{-s}$ in the ideal model. Taking a square root, using
(7b)–(7c) and forgetting $I'$ proves (7h). The algorithm never
needs the small constant $\kappa'_D$. In both constructions,
when $s$ is large, one can construct the map for
$\min(s,\lceil(2D+2)\log_2(2p)\rceil)$ omitted bits and drop
any further output bits. This makes the bit cost polynomial in
$p$ for fixed $D$ and preserves the respective bounds up to
$O_D(p^{-D})$.

For necessity in the second case, suppose on a subsequence that
$b/p$ tends to $\lambda>0$ and $s$ stays fixed. This covers any
failure of the condition after a further subsequence. It suffices
to forget $Y,x\bmod H$ and use the fair word law by (7c).
Let $Z$ be a deterministic function of $W_b$ with $2^{b-s}$
output labels. If the required distance tended to zero, $Z$ would
approach uniform and the mean conditional variation of $J$ given
$Z$ from $\mathrm{Bin}(p,1/2)$ would tend to zero by the triangle
inequality. At least half of the labels have at most $2^{s+1}$
preimages. Thus there would be nonempty labels of this kind
with conditional variation tending to zero.

At such a label the conditional law of $J$ is a mixture of at
most $2^{s+1}$ translates of $\mathrm{Bin}(p-b,1/2)$, one per
prefix word, all with equal weights. Pass to a subsequence with
a fixed number of words. In the scale $(2J-p)/\sqrt p$ all
the translation centers $(2i-b)/\sqrt p$ must remain bounded by
tightness, since each component has fixed positive mass and
bounded variance. Pass to limits of the centers. The binomial
central limit theorem would identify a standard normal with a
finite mixture of translates of a centered normal of variance
$1-\lambda$. Dividing characteristic functions would identify
a finite atomic law with a centered normal of positive variance
$\lambda$. This is impossible, proving necessity.

#### Efficient continuation after the prescribed message

The near-optimal unrestricted continuation can itself be encoded
and decoded efficiently. More generally, suppose the observation
is $(J,Y,x\bmod H,\psi(W_b))$ and at most $B_0$ prefix words give
each value of $\psi$, with polynomial-time evaluation and preimage enumeration in
$p,B_0$ and the parameter bit lengths. One can use CS (17a) with cost
$O_A(B_0p^{13A+9})$ candidate tests per address computation or
inversion, up to the cost of enumerating and processing the
prefixes. There is no small-modulus restriction for this merging
argument. Here $0\le b\le p$ and $H$ is odd.

Indeed, in CS §4.4 with $Q=2^bH$, the full groups at fixed $j$
can equivalently be indexed by $(W_b,C_w\bmod 3^jH)$. This is
just the concatenation identity and invertibility of two.
At fixed $Y$ the numerator class is equivalent to $x\bmod H$,
since $C_w=2^pY-3^j x$. For each fixed numerator class merge
the groups with the same $\psi$ value. In the direct ranking
cases of CS §4.4 one may enumerate and rank the union directly.
Otherwise the bucket count $K$ in that section is common to all
the groups at count $j$. Keep the same exclusions, join equal
buckets and rank the retained words inside each joined bucket
in a fixed order. Use the same interleaving $Z=u+Kl$ for bucket
$u$ and rank $l$, and the same separate addresses for discarded
words. The encoder can find the groups from the word. The decoder
can find them from the observation. An empty fine group adds no
entries. Enumerating one joined bucket requires at most $B_0$
fine bucket enumerations.

The sum over buckets of absolute deviations from their common
mean in a joined group is at most the sum of the corresponding
bounds for the fine groups by the triangle inequality. The
additive $K$ for rounding in CS §4.4 is needed only once per
nonempty joined group, and the numbers discarded add. Thus the
fair mean bound proving CS (17a) survives the merge. The boundary
argument and word domination still apply, proving the stated
guarantee over all the intervals.

For $L_s$ and $L'_s$ every preimage has $B_0=2^s$ easily enumerated
elements.
Using the joined addresses reduced modulo the further alphabet
size therefore attains the respective bounds from (7g) and
(7h) up to $O_A(p^{-A})$ in polynomial
time in $p$ and the input bit lengths per inversion, when
$s=O_D(\log p)$ and $A\ge D$. This comparison uses the same total
message budget. In particular the $s$ omitted linear coordinates
can be replaced by $s$ bits of unrestricted continuation. With
(7h), $s=\lceil 2D\log_2(2p)\rceil\le b$ suffices for loss
$O_D(p^{-D})$ at the cut, without disclosing $I$.

## 3. An extractor with exponentially small error

### 3.1. A bound for a partition into buckets

We first give an estimate for a general prefix length $s<p$.
Write $x_s=x\bmod 2^s$, $i$ for the prefix count, $v$ for the
remaining word of length $n=p-s$ and $k=j-i$ for its count. Suppose
we observe $(J,Y,x_s,x\bmod H)$ with $H$ odd. With $q=3^jH$ the
groups in (6) are now $(x_s,c)$ with $c=C_v\bmod q$.
Take any odd divisor $H_0$ of $H$ and put

$$
                D=\left\lfloor C_v/(3^j H_0)\right\rfloor .
$$

In a single group $D$ determines $v$, since the numerator is given
modulo $3^jH_0$ and the count is fixed. At each count $j$ under
consideration choose a width $w_j\ge m$. Keep only $D<2^{w_j}$.
Drop also prefix weights for which $\binom si<2^{2r}$, where $r$
is a field dimension to be specified. This second exclusion has
fair probability at most $(s+1)2^{2r-s}$ on the whole word space.

For a retained word rank its prefix among the length-$s$ words of
weight $i$ and reduce the rank modulo $2^{2r}$. Interpret the result
as two indices $\alpha,\beta$ in the field of size $2^r$. Output
the bucket $F_{\alpha,\beta}(D)$ of CS (15), with $w_j$ input bits
and $m$ output bits. Assign zeros to discarded words. Write
$M_{x_s,c}$ for the number of retained words of each group at count
$j$, and $N_{x_s,c,u}$ for the numbers in its $R$ buckets. Then

$$
 \sum_{x_s,c,u}\big(N_{x_s,c,u}-M_{x_s,c}/R\big)^2
     \le 2\binom pj\big(1+2^{w_j-m}(w_j+2)2^{-r}\big).              \tag{8}
$$

Indeed at fixed $i,c$ the set of valid $D$ is identical across the
prefixes, and the rank indices over the prefixes are dominated by
twice the uniform law. For a set of size $M$ the sum of the squared
deviations is $M$ plus the number of ordered collisions of distinct
members minus $M^2/R$. Apply CS (14) under uniform indices and
**then** apply domination to the nonnegative squared deviation.
Sum over the groups. The count of all retained words is at most
$\binom pj$. This proves (8). The estimate does not rely on independence
of the indices from the full observation in the actual interval.

A discarded word contributes at most one unit to the unnormalized
variation. For the retained words at $j$ the contribution in fair
probability units is at most

$$
 \begin{aligned}
 2^{-p-1}\sum_{x_s,c,u}|N_{x_s,c,u}-M_{x_s,c}/R|
 &\ll
 \left(\pi_p(j)\frac{2^sH}{D_j}
        \left[2^m+(w_j+2)2^{w_j-r}\right]\right)^{1/2}.             \tag{9}
 \end{aligned}
$$

Use Cauchy–Schwarz with at most $2^s qR$ summands.
The omissions are accounted for by the triangle inequality applied
to each count vector minus its own total times the uniform vector.

### 3.2. Choosing the width and the prefix

For (1) put $g=\lfloor\epsilon p\rfloor$, $s_0=\lfloor g/4\rfloor$,
$s=b+s_0$, $H_0=H$. For (2) put $s=s_0$ and $H_0=1$ regardless of
the observed modulus. For sufficiently large $p$ the binary part of
every modulus in (2) divides $2^s$. In both cases we prove the result
for the enlarged observation in §3.1, which includes the required one.
For bounded $p$ depending on $\epsilon$, an arbitrary map suffices
with an adjusted implicit constant.

Let $r$ be the largest power of two at most $s_0/4$. Thus
$s_0/8<r\le s_0/4$. Use only the counts $|2j-p|\le g/2$, assigning the zero
string outside this range. Their complement costs $O_\epsilon(e^{-c_\epsilon p})$ by the
binomial bound, and on these counts

$$
 \log_2 D_j\ge\sigma p-g/2,\qquad
 w_j=\left\lceil\log_2\big(D_j/(2^sH_0)\big)\right\rceil
                             +\lfloor r/2\rfloor .
$$

The choice is made by integer comparisons. In both cases $w_j\ge m$
and $w_j=O(p)$. Overflow $D\ge2^{w_j}$ requires
$B_v\ge2^{\lfloor r/2\rfloor}$ since
$D\le D_j B_v/(2^sH_0)$. Its total probability is exponentially
small by the square-root moment, as is the probability of a dropped
prefix weight. In (9) we have

$$
 \frac{2^sH}{D_j}2^m\le 2^{-g/4}\frac{H}{H_0},\qquad
 \frac{2^sH}{D_j}2^{w_j-r}\le 2^{1-r/2}\frac{H}{H_0}.
$$

The ratio $H/H_0$ equals one in (1) and is at most $2^{\epsilon p/256}$
in (2). Both bounds therefore decay exponentially in $p$ for fixed
$\epsilon$. Summing (9) over counts preserves exponential decay.
The boundary argument of §2.1 transfers it to the claimed observations
and intervals.

Only a single evaluation of the linear map is required. The prefix
rank is computed by binomial sums. The field with dimension $r$ a
power of two is built by the tower of quadratic extensions in CS §4.2.
Every integer used for the word, the width and the quotient has
$O(p)$ bits in these regimes. The map in (2) never uses $H$ or $h$.
This proves Theorem 1.

## 4. A polynomial map attaining the minimum to any inverse power

Take the integer address $Z_0$ of CS Theorem 3 with prescribed
observation modulus $Q=h$. Output

$$
                         Z= Z_0\bmod R .
$$

This uses the same address for every $m$. On any fiber of size $M$,
reduction modulo $R$ of a uniform integer in $[0,M)$ has the error
$d_R(M)$ by (5). By the triangle inequality and contraction of
variation under the reduction,

$$
 \begin{aligned}
 0 &\le d_{\rm TV}(\mathcal L(Z\mid S),\operatorname{Unif}_R)-d_R(M)\\
 &\le d_{\rm TV}(\mathcal L(Z_0\mid S),
                         \operatorname{Unif}\{0,\ldots,M-1\}).
 \end{aligned}
$$

Here $\operatorname{Unif}_R$ denotes uniform probability on the
$R$ output labels. Average and apply CS (17a) to prove Theorem 2.
Each extra output bit is just the next bit of $Z_0$, with zero
padding when needed. The optional observations cause at most an
exponentially small change by §2.1.

## 5. Guessing the start when the message is a prescribed residue

There is a simpler complementary fact for the recovery problem of
CI. Suppose the message is required to be $x\bmod h$, and one is
allowed $L$ answers given $S$. For every fixed positive integer $A$
there is a deterministic decoder independent of the sampling interval
whose probability of success is within $O_A(p^{-A})$ of the best
decoder **for this prescribed message**, uniformly over all $h,L$.
It uses at most $1+Lp^{3A}$ candidate tests.

To see this, write $r=x\bmod h$ and let $\widehat x$ be the integer
from CI (2). Decline to guess if $D_j/h>L p^A$. On these counts the
total possible success is $O(p^{-A})$ by CI (7). On the other counts
try

$$
             \widehat x-ih,\qquad
             0\le i\le \lfloor p^{2A}D_j/h\rfloor .
$$

Retain positive entries having the observed $J,Y$, giving up to $L$
answers. Membership can be checked by testing the numerator
$2^pY-3^j x'$ of a proposed start $x'$ at count $j$. On a full fiber
with $M$ starts and $M'$ members in the window this recovers
$\min(M',L)$ in place of the optimum $\min(M,L)$, losing at most
$M-M'$ starts. An excluded true start requires $B_w>p^{2A}$ by
$\widehat x-x=h\lfloor D_j B_w/h\rfloor$. The square-root moment
gives the required probability bound, with incomplete fibers handled
by §2.1.

With an additional message alphabet of size $a$ after the prescribed
residue, CS Theorem 3 uses one address computation and at most $L$
inversions, independently of $a$ except for bit lengths. Use $Q=h$
for that theorem's prescribed modulus and $a$ for its message size.
The probability loss is again $O_A(p^{-A})$ relative to the optimum
with the same observations.

These approximations in probability do not identify a universal
half-logarithmic correction for the optimum with a prescribed large
residue. In particular CS (1) separates the optimum over unrestricted
messages from one specific division rule. The result for moduli
averaged over any dyadic interval is stronger. See
[Choosing one residue](cut-residue-choice.md), (1)–(3).

## 6. The cost of prescribing part of the address

We now resolve the bounded correction in (7a). Suppose the total
number of message symbols is $ha$. If the first part of the message
has to be $x\bmod h$, does this lose anything compared with using
all $ha$ symbols freely? In the range below the answer depends on
the power of two dividing $h$. We give a common proof for recovery
and for the transition of the minimum extraction error.

### 6.1. The profiles and the result

Take $h=2^bH\le e^{\kappa p}$ as in (4), decreasing $\kappa$ so
that $\kappa/\ln 2<\min(1/4,\sigma)$. Write
$\lambda=b/p$ and $c(t)=2\Phi'(t)$. Use either row of the table.

| quantity $P$ | $C$ | $\varphi_u(x)$ for $u>0,\ x\ge0$ |
|---|---:|---|
| optimal recovery $P_{h,a,L}$ | $aL$ | $\min(x,u)$ |
| minimum extraction error $\Delta_*$ | $2^m$ | $u\{x/u\}(1-\{x/u\})$ |

Here braces denote fractional part. Use a shifted normal coordinate

$$
 \zeta=\frac{\log_2(hC)+\frac12\log_2 p-\sigma p}{v_p},
 \qquad
 \eta=\frac{\zeta\sqrt p-p}{2}.                                   \tag{10}
$$

All estimates below are uniform for $|\zeta|\le B$ with any fixed
$B<\infty$. In the extraction row this implies that $m$ grows at
least linearly with $p$.

Let $\mu$ and $f$ be additive Haar probability and the ternary
density of CS §6. For a standard normal $G$ put

$$
 \chi=\chi_{\lambda,\zeta}(G)
   =\frac{1}{\sqrt{1-\lambda}}\,
       c\left(\frac{\zeta+\sqrt\lambda\,G}{\sqrt{1-\lambda}}\right).
                                                                    \tag{11}
$$

Gaussian convolution gives $\mathbb E\chi=c(\zeta)$. For the chosen row
define

$$
 \begin{aligned}
 H_{\lambda,\zeta}(u)
    &=\frac{1}{c(\zeta)}\int\mathbb E_G[
                           \varphi_u(\chi f(v))]\,d\mu(v),\\
 \Psi_{\lambda,\zeta}(t)
    &=\tfrac12+\sum_{\ell\in\mathbb Z}
      \left(H_{\lambda,\zeta}(3^{\ell+t})-\mathbf1_{\ell\ge0}\right),\\
 A_{\lambda,\zeta}(t)&=\Psi_{\lambda,\zeta}(t)-t .
 \end{aligned}                                                      \tag{12}
$$

**Theorem 3.** The series converges locally uniformly in all three
parameters and $A$ is continuous and one-periodic in $t$. We have

$$
 P=\Phi(\zeta)+\frac{c(\zeta)}{\sqrt p}A_{\lambda,\zeta}(\eta)
  +\begin{cases}
    O_B(p^{-1})&\text{for recovery},\\
    O_B(\log^2(2p)/p)&\text{for extraction}.
   \end{cases}                                                      \tag{13}
$$

This holds on all the intervals of §1 and also with its optional
observations. Both expansions are attainable to the indicated
accuracy using the addresses of CS (17a) with exponent one.

Write $P_{\rm free}$ for optimum recovery with an unrestricted
alphabet of size $ha$ and the same list size $L$. Thus $P_{\rm free}$
uses the first row with prescribed modulus one, the same $\zeta$
and $\lambda=0$. In particular

$$
 \begin{aligned}
 0\le P_{\rm free}-P_{h,a,L}
     &\ll_B p^{-1}+(|\zeta|\sqrt\lambda+\lambda)/\sqrt p,\\
 P_{\rm free}-P_{h,a,L}
     &\asymp_{B,\delta}p^{-1/2}\qquad(\lambda\ge\delta>0).
 \end{aligned}                                                      \tag{14}
$$

For odd $h$, (7d) in fact improves the $O_B(p^{-1})$ bound to
$O_D(p^{-D})$ throughout its stated modulus range. When the number of
prescribed low binary digits is a positive fraction of $p$, the
loss is visible even at the scale of the bounded term in the log
alphabet size. Section 6.6 gives the corresponding inverse and
§6.7 evaluates the mean over the lattice phase. These assertions
allow an additional unrestricted message. The restriction on $h$
still excludes a purely prescribed residue near its own threshold.

### 6.2. The contribution of one count

Put $j_0=\lceil-\eta\rceil$, $\theta=j_0+\eta\in[0,1)$, and for
$j=j_0+\ell$ set

$$
 u=3^{\ell+\theta}=hC\sqrt p/D_j .
$$

Let $P_j$ be the contribution of count $j$ to $P$. Thus in the
first row the conditional value on a fiber is $\min(1,C/M)$ and
in the second it is $d_C(M)$ in (5). By §2.1 we may use full
fibers and omit the optional observations at exponentially small
total cost. We first take $|\ell|\le\sqrt p$.

At a fair prefix of length $b$ let $i$ be its count,
$n=p-b$, $k=j-i$, $q=3^jH$. For large $p$ all these $k$ are
between $n/4$ and $n$. Let $P_{n,k,q}$ be the conditional residue
law in CS §2.1. Its density $F_q=qP_{n,k,q}$ is taken with respect
to uniform probability on residues modulo $q$. As a function of
the sampled residue the full fiber size satisfies

$$
             M^*/C=\sqrt p\,\pi_n(k)F_q/u .
$$

Consequently, under fair words with this prefix fixed, the
contribution at $j$, multiplied by $\sqrt p$, is exactly the
integral of $\varphi_u(\sqrt p\,\pi_n(k)F_q)$ against that uniform
probability. For the second row use
$d_C(M)=\{M/C\}(1-\{M/C\})/(M/C)$. Zero-mass residues have
integrand zero. On an arbitrary interval insert the weight CS (10)
inside the integral, at exponentially small error after averaging
over prefixes, by CS §2.3.

Take $d=\lfloor p^{1/10}\rfloor$. Write $U^{(3)}_d$ for the
ternary variable called $U_d$ in CS and $S_d$ for the sum of its
first $d$ gaps. Denote the lifted density at that depth by
$f_d(v)=3^d\Pr(U^{(3)}_d=v\bmod3^d)$. Define

$$
 X_{j,i}(v)=\sqrt p\,
 \mathbb E\left[\mathbf1_{\{S_d\le n\}}\pi_{n-S_d}(k-d)
                  \,\middle|\,U^{(3)}_d=v\bmod3^d\right].
$$

Outside the support of $f_d$ the value may be set to zero.
Both functions $\varphi_u$ are globally $1$-Lipschitz and take
values between zero and the argument. With $i\sim\mathrm{Bin}(b,1/2)$
we claim

$$
 \sqrt p\,P_j
   =\mathbb E_i\int\varphi_u(f_d X_{j,i})\,d\mu+O_B(p^{-5}).          \tag{15}
$$

Indeed, use CS (5) with exponent 6 to project first from $q$ to
$3^k$, then at natural depth with exponent 60 to $3^d$. These
are the MM and IC applications of CS §5.2. The unnormalized
$\ell^1$ error is $O(p^{-6})$ per count at fixed prefix, before
the factor $\sqrt p$. The weight is bounded by two. Under the
uniform lift the weight has average $1+O(3^{d-j})$ at each
coarse residue by CS (10). The remaining integral is bounded by
$\sqrt p\,\pi_n(k)=O(1)$. Now $k\ge d$, so on this count the
first $d$ gaps of the reversed suffix have already occurred
within $n$ bits. Conditional on those gaps the remaining count
has mass $\pi_{n-S_d}(k-d)$. This gives exactly the projected
density times $\sqrt p\,\pi_n(k)$ in (15). Once the weight has
been removed, the prefix enters only through $i$.

### 6.3. A local estimate uniform in the remaining count

Uniformly for the prefixes in (15),

$$
 \big\|X_{j,i}-\sqrt p\,\pi_n(k)\big\|_{L^2(f_d\,d\mu)}
                                   \ll p^{-1/2}.                   \tag{16}
$$

A relative estimate at every $k$ would be unnecessarily strong.
For $d\le s\le4d$ Fourier inversion gives

$$
 \pi_{n-s}(k-d)=\pi_n(k)+(d-s/2)D_{n,k}+O(d^2 n^{-3/2}),
 \quad
 D_{n,k}=\frac{1}{2\pi}\int_{-\pi}^{\pi}
   it\,e^{-it(k-n/2)}\cos^n(t/2)\,dt .
$$

Here the $i$ in the integral is the imaginary unit.
The integrand for $\pi_{n-s}(k-d)$ uses the phase multiplier
$e^{it(d-s/2)}$ and power $n-s$ of the cosine. Restoring the
power $n$ costs at most the integral of
$(st^2/8)\cos^{n-s}(t/2)$ up to a constant. Expanding the phase
to first order costs $O(d^2)$ times the integral of
$t^2\cos^n(t/2)$. Gaussian bounds on the cosine prove the displayed
error and $|D_{n,k}|\ll n^{-1}$ uniformly in $k$.

Condition on $U_d^{(3)}$. The omitted tail $S_d>4d$ contributes
less than any inverse power in $L^2$ by Jensen's inequality and
the geometric exponential moment. In the linear term the conditional
expectation of $d-S_d/2$ is $L_d/2$ in CS (3), uniformly bounded
in $L^2$ by CS (18). Multiplying by $\sqrt p$ now gives (16).
The same Fourier integral for $\pi_n(k)$ also gives

$$
 \sqrt n\,\pi_n(k)=c((2k-n)/\sqrt n)+O(n^{-1})
$$

uniformly in $k$. Indeed replace $\cos^n(t/2)$ by $e^{-nt^2/8}$.
On $|t|\le1$ the difference is bounded by $C nt^4 e^{-nt^2/8}$
by Taylor's theorem for $\ln\cos(t/2)$. The rest of both integrals
costs exponentially little, including the extended Gaussian tails.

### 6.4. Coupling the prefix count

We use a standard normal approximation in quadratic mean. The
interpolation below is a one-dimensional form of the transport
bound via Stein kernels. For the general method see M. Ledoux,
I. Nourdin and G. Peccati, [*Stein’s method, logarithmic Sobolev
and transport inequalities*](https://doi.org/10.1007/s00039-015-0312-0),
Geometric and Functional Analysis **25** (2015), 256–306.
We include the argument to make the rate uniform down to small $b$.
For $b\ge1$ one can couple the binomial count $i$ with a standard
normal $G$ so that

$$
       \left\|(2i-b)/\sqrt b-G\right\|_2\ll b^{-1/2}.               \tag{17}
$$

Put $V=2i-b$ and take an independent uniform $U$ on $[-1,1]$.
For $W=(V+U)/\sqrt b$ and every smooth compactly supported $g$,

$$
 \mathbb E[Wg(W)]=\mathbb E[\tau(W)g'(W)],\qquad
 \tau(W)=1-\frac{VU}{b}+\frac{1-U^2}{2b}.
$$

Indeed $V,U$ are determined by $W$ outside cell boundaries. With
$\rho_s=\Pr(V=s)$ the identity
$\sum_{v>s}v\rho_v=(b-s)\rho_s/2$ at support points follows by
telescoping the binomial recurrence. The density of $V+U$ is
$\rho_s/2$ on $(s-1,s+1)$. At $y=s+u$ the integral of $x$ times
this density over $x>y$, divided by the density at $y$, is
$b-su+(1-u^2)/2$. Integration by parts and rescaling prove the
claim. Thus $\|\tau(W)-1\|_2\ll b^{-1/2}$.

For completeness, let $G_0$ be an independent standard normal and
$Y_t=tW+\sqrt{1-t^2}\,G_0$ for $0<t<1$. Write $Q_t$ for its
quantile function. Differentiating the distribution function at
a fixed point $y$ gives minus the density there times
$\mathbb E[\dot Y_t\mid Y_t=y]$, by conditioning on the bounded
$W$ and differentiating the Gaussian integral. The density is
smooth and positive. Thus
$\dot Q_t(u)=\mathbb E[\dot Y_t\mid Y_t=Q_t(u)]$ almost everywhere.
The identity above and Gaussian integration by parts give

$$
 \mathbb E[\dot Y_t g(Y_t)]
 =t\,\mathbb E[(\tau(W)-1)g'(Y_t)]
 =\frac{t}{\sqrt{1-t^2}}\,\mathbb E[(\tau(W)-1)G_0g(Y_t)].
$$

Conditional Jensen and independence give
$\|\dot Q_t\|_{L^2(0,1)}\le t(1-t^2)^{-1/2}\|\tau(W)-1\|_2$.
Integrate in $t$. The scalar factor integrates to one.
The endpoint quantiles converge almost everywhere by continuity
and strict increase of the two limiting distribution functions on
their supports. Fatou's lemma bounds the $L^2$ distance of the
endpoint quantiles by $\|\tau(W)-1\|_2$. This couples $W$ to a
standard normal. Removing the jitter costs at most $b^{-1/2}$,
proving (17).

Use this coupling independently of the ternary variable. For
$b=0$ put $i=0$ and let $G$ have the standard normal law. For
all $b$, (16), (17) and the local normal estimate give

$$
 \|X_{j,i}-\chi_{\lambda,\zeta}(G)\|_2
              \ll_B(1+|\ell|)/\sqrt p                            \tag{18}
$$

under the product of the coupling and $f_d\,d\mu$. Indeed
$(2k-n)/\sqrt n$ equals

$$
 \frac{-\zeta-(2i-b)/\sqrt p+2(\ell+\theta)/\sqrt p}
      {\sqrt{1-\lambda}} .
$$

Use that $c$ is even and Lipschitz. The coupling error in this
argument is $O(p^{-1/2})$ also when $b$ is small.

### 6.5. Summing the count slices

For either row and every $x\ge0$ we have

$$
 0\le\varphi_u(x)\le\min(x,u),\qquad
 0\le x-\varphi_u(x)\le x\min(1,x/u).
$$

The second inequality follows for $x\le u$ by the formulas there,
and is immediate above $u$. Recall from CS §6.1 that
$\int_{f_d>v}f_d\,d\mu\ll_D(1+\ln v)^{-D}$ for $v\ge1$, uniformly
in $d$, and likewise for $f$. Since $\chi$ is uniformly bounded
and has mean $c(\zeta)$ bounded away from zero on compact $\zeta$
sets, the negative tail in (12) is geometric and the positive
tail decays faster than any fixed inverse power of $\ell$. For
the latter split at $f=\sqrt u$. This proves local uniform
convergence, continuity by domination, and periodicity by shifting
the summation index.

The sharp step at $j_0$ has probability
$\Phi(\zeta)+c(\zeta)(1/2-\theta)/\sqrt p+O_B(p^{-1})$ by CS (32).
To correct this step, subtract its contribution at each $j$.
For $|\ell|>\sqrt p$ the actual negative tail multiplied by
$\sqrt p$ is $O(\sum_{\ell<-\sqrt p}3^{\ell+\theta})$ by the
endpoint bound of §2.3. On the positive side, the shortfall from
one on each fiber is bounded by $\min(1,M^*/C)$ in either row.
The argument after (7), now with
$T_j=\log_2 u=\gamma(\ell+\theta)$, bounds the positive tail after
multiplication by $\sqrt p$ by
$O(\sum_{\ell>\sqrt p}(1+\ell)^{-3})=O(p^{-1})$, plus an exponentially
small term. This uses (7) for $k\ge n/4$, averaging the uniform
bound over prefixes. The exceptional smaller counts have
exponentially small total mass.

For $|\ell|\le\sqrt p$ use (15). Replacing $f$ by $f_d$ in the
corresponding ideal integral in (12) has error smaller than any
fixed inverse power by the Lipschitz property and CS §6. Work
under the probability measure of (18), with $X=X_{j,i}$,
$Y'=\chi_{\lambda,\zeta}(G)$ and $T=u/f_d$ on the support of
$f_d$. The homogeneity identity
$\varphi_u(f_d x)=f_d\varphi_T(x)$ transfers the comparison to
this probability measure. In particular

$$
 \mathbb E X=\sqrt p\,\pi_p(j),\qquad \mathbb E Y'=c(\zeta).
$$

The first identity uses binomial convolution. CS (8) therefore
allows subtraction of these two expectations for $\ell\ge0$ in
the actual and ideal terms, respectively.

For $\ell<0$ in the recovery row use

$$
 |\min(X,T)-\min(Y',T)|
      \le |X-Y'|\min(1,T/Y').
$$

The second moment of the last factor is at most
$u\,\mathbb E[1/Y']\ll_B u$ by independence, since
$\int_{\{f_d>0\}}(1/f_d)f_d\,d\mu\le1$. The Gaussian integral
of $1/Y'$ is uniformly bounded for $\lambda\le1/4$.
By (18) the sum of the errors here is $O_B(p^{-1/2})$.
For extraction the difference of the two integrands is at most
both $|X-Y'|$ and $T/4$. Its mean is therefore
$O_B(\min(u,(1+|\ell|)/\sqrt p))$. Summing the geometric bound
for $\ell<-\log_2(2p)$ and the other bound up to $\ell=-1$ costs
$O_B(\log^2(2p)/\sqrt p)$.

For $\ell\ge0$ compare the two shortfalls. For either row, the
difference between $X-\varphi_T(X)$ and $Y'-\varphi_T(Y')$ is
bounded in absolute value by

$$
          2|X-Y'|\min(1,\max(X,Y')/T).
$$

Below $T$ this follows from the derivative bound $2x/T$ for the
shortfall, and elsewhere from the global Lipschitz bound two.
The second moment of the last factor is $O_D((1+\ell)^{-D})$
for every fixed $D$. Indeed outside $\{f_d>u^{1/4}\}$ and
$\{\max(X,Y')>u^{1/4}\}$ it is at most $1/u$ after squaring.
Use the ternary density tail for the first event and bounded
expectations for the second. Cauchy–Schwarz and (18) now sum the
errors on the positive side to $O_B(p^{-1/2})$ in both rows.

Adding these comparisons to the step, and dividing the errors
by $\sqrt p$, proves (13). In the extraction row the exact
formula on integer fiber sizes is used throughout. There is no
rounding of $M/C$ in passing to $\varphi_u$.

### 6.6. Strict loss and inversion for recovery

Use the first row. By concavity of $x\mapsto\min(x,u)$ and
$\mathbb E\chi=c(\zeta)$ we have
$H_{\lambda,\zeta}(u)\le H_{0,\zeta}(u)$. For $\lambda>0$
the inequality is strict for sufficiently small positive $u$.
On the set $f>1/2$ of positive measure take $u<c(\zeta)/2$.
For almost every point of this set $f$ is finite, and $\chi$
has positive probability of being smaller than $u/f$. Hence
$\Psi_{0,\zeta}(t)-\Psi_{\lambda,\zeta}(t)>0$ at every phase.
Continuity and periodicity give a positive minimum over
$|\zeta|\le B$ and $\delta\le\lambda\le1/4$.

For the upper bound, the same weighted comparisons as in §6.5,
using $f$ in place of $f_d$ and $X=\chi$, $Y'=c(\zeta)$, give

$$
 \sup_t|\Psi_{\lambda,\zeta}(t)-\Psi_{0,\zeta}(t)|
    \ll_B \|\chi-c(\zeta)\|_2\ll_B|\zeta|\sqrt\lambda+\lambda .
$$

Indeed the negative tail has a geometric factor and the positive
tail has arbitrarily fast polynomial decay multiplying the norm.
For the last bound expand $c$ to first order at $\zeta$, using
$|c'(\zeta)|\ll|\zeta|$, a bounded second derivative and Gaussian
moments. Together with (13) this proves (14).

Each $\Psi_{\lambda,\zeta}$ is an increasing homeomorphism of
the line with $\Psi(t+1)=\Psi(t)+1$. Its inverse is Lipschitz
uniformly for $|\zeta|\le B$. Indeed on $0\le t\le1$ take a fixed
sufficiently negative $\ell$ in (12). On the set $|G|\le1$ and
$f>1/2$ of positive product measure, $\chi f$ is then larger than
$3^{\ell+t}$ throughout. That one summand grows at least linearly
and all others are nondecreasing. Translate and split at integers
to obtain the lower bound on all intervals.

Moreover $A_{\lambda,\zeta}$ is Lipschitz in $\zeta$ uniformly on
compact $\zeta$ sets. Compare two values of $\chi$ in §6.5 with
$f$ in place of $f_d$. Their $L^2$ difference is at most a constant
times the change in $\zeta$, and the inverse first moment of the
second is uniformly bounded. For nonnegative $\ell$ compare the
shortfalls from their respective means. Changing the normalization
$1/c(\zeta)$ costs the same order after summing, by the tail
bounds for the unnormalized terms on both sides.

For a single guess and $0<\xi<1$ let $a_{\min}(h)$ be the least
additional alphabet size attaining success at least $\xi$.
Set $\zeta_*=\Phi^{-1}(\xi)$ and $\eta_*=(\zeta_*\sqrt p-p)/2$.
Then

$$
 \begin{aligned}
 \log_2(h a_{\min}(h))
   ={}&\sigma p+v_p\zeta_*-\tfrac12\log_2 p\\
      &+\gamma\big(\Psi_{\lambda,\zeta_*}^{-1}(\eta_*)-\eta_*\big)
         +O_\xi(p^{-1/2}).
 \end{aligned}                                                      \tag{19}
$$

To verify this, write $\log_2(ha)$ as the first line on the
right plus a bounded shift $w$. By (13) and the Lipschitz estimates,

$$
 \frac{\sqrt p}{c(\zeta_*)}(P_{h,a,1}-\xi)
  =\Psi_{\lambda,\zeta_*}(\eta_*+w/\gamma)-\eta_*+O_\xi(p^{-1/2}).
$$

Now bracket the zero as in CS (39), using monotonicity in $a$.
Rounding $a$ to an integer costs exponentially little on the
logarithmic scale because $\kappa<\sigma\ln2$. Formula (19)
also holds for the address construction with exponent one,
whose success is monotone in $a$ by CS §4.4. The difference
between the bounded terms in (19) at $\lambda$ and at zero is
strictly positive at every phase when $\lambda>0$, with a
positive lower bound on compact parameter sets away from zero.
For whole bits the final log alphabet size still requires rounding.

### 6.7. Phase means and the entropy constant

Averaging in the lattice phase has a simple closed form. These
are identities for the profile functions. We do not assume that
any particular sequence of integer parameters samples phases
uniformly. Define
$$
 D_{\lambda,\zeta}
   =\tfrac12\big(-\ln(1-\lambda)+\lambda(\zeta^2-1)\big).
$$

With $\mathcal I$ as in CS (3), in the respective rows of (12),

$$
 \int_0^1 A_{\lambda,\zeta}(t)\,dt
  =\frac{K-\ln c(\zeta)-D_{\lambda,\zeta}-\mathcal I\ln2}{\ln3},
 \qquad
 K=\begin{cases}
     1 &\text{for recovery},\\
     1-\ln(2\pi)&\text{for extraction}.
    \end{cases}                                                    \tag{20}
$$

In particular the two mean profiles differ by $\log_3(2\pi)$.
This compares the continuous profiles. It does not invert the
extraction row as a function of a real alphabet size.

First $\int f\ln f\,d\mu=\mathcal I\ln2$. This holds at finite
depth with $f_d$ and the corresponding finite deficit. Use a
subsequence converging almost everywhere, Fatou's lemma with the
lower bound $x\ln x\ge-1/e$, and Jensen's inequality for each
projection of $f$ to obtain equality in the limit. Also
$\mathbb E[(\chi/c(\zeta))\ln(\chi/c(\zeta))]=D_{\lambda,\zeta}$.
Indeed weighting the standard normal law of $G$ by $\chi/c(\zeta)$
gives a Gaussian with mean $-\sqrt\lambda\,\zeta$ and variance
$1-\lambda$, by completing the square. Taking the expectation of
the log density ratio gives the displayed value.

The integral of $1/2-t$ vanishes. Integrating the series over
$t\in[0,1]$ and using $u=3^{\ell+t}$ gives
$$
 \frac{1}{c(\zeta)\ln3}
 \int \mathbb E_G\left[
    \int_0^\infty
       \big(\varphi_u(x)-x\mathbf1_{u\ge1}\big)\frac{du}{u}
                       \right]\,d\mu,\qquad x=\chi f .
$$

The integrals can be separated at $u=1$ because each side has
one sign and the tail bounds of §6.5 give absolute convergence.
For $x>0$ the inner integral is $x(K-\ln x)$ by scaling $u$ by
$x$. At $x=0$ its value is zero. For recovery the value at $x=1$
is one. For extraction put $v=1/u$. The value at $x=1$ is
$$
       -1+\int_1^\infty\frac{\{v\}(1-\{v\})}{v^2}\,dv .
$$
On $[j,j+1]$ the integral is
$(2j+1)\ln((j+1)/j)-2$. Summing from $j=1$ to $M$ gives
$(2M+1)\ln(M+1)-2\ln(M!)-2M$, which tends to $2-\ln(2\pi)$ by
Stirling's formula. This proves both values of $K$. Integrating
$x\ln x$ using independence now proves (20).

Finally in the recovery row the mean excess in the bounded term
of (19) over its unrestricted counterpart, in bits, is

$$
 \gamma\int_0^1
 \big(\Psi_{\lambda,\zeta}^{-1}(t)-\Psi_{0,\zeta}^{-1}(t)\big)\,dt
   =\frac{D_{\lambda,\zeta}}{\ln 2}.                               \tag{21}
$$

Indeed every increasing homeomorphism $F$ with $F(t+1)=F(t)+1$
satisfies
$\int_0^1(F^{-1}(t)-t)\,dt=-\int_0^1(F(t)-t)\,dt$.
Integrate $F^{-1}$ over $[F(0),F(1)]$ by the area identity for an
inverse and use periodicity of the difference. Apply (20) to the
two profiles. If one further averages the right side of (21) over
$\zeta$ with the standard normal density, the result is
$-\tfrac12\log_2(1-\lambda)$. This is exactly the bounded increase
in the entropy of CS (4) relative to subtracting $\log_2 h$ bits
from the unobserved-residue case.

## 7. Scope

The constructions use the fact that words are fair on complete
periods, the affine branch equation, and a nonnegative conditional loss
on each full fiber. None requires that every orbit visit 1. The
results concern information left after observing a cut and give no
fast forward algorithm to obtain that cut. The output here may use
the entire word and may be nonlinear. HP imposes linearity and
early sparse support.

The construction in §2.6 uses the classical orthogonality of
Krawtchouk polynomials, proved directly in CS (22), and the method
of conditional expectations. For the polynomial family underlying
the collision estimate in §3 see
N. Alon, O. Goldreich, J. Håstad and R. Peralta,
[*Simple constructions of almost $k$-wise independent random
variables*](https://doi.org/10.1002/rsa.3240030308),
Random Structures & Algorithms **3** (1992), and the direct proof
in CS §4.1. For an account of the ternary mixing input to (4) and (13),
its relation to the published work of Sinai and Tao, and related
research manuscripts, see CS §7. No exhaustive priority claim is
intended.

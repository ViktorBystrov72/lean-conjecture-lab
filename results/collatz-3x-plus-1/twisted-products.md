# Which ordered Collatz products survive exact position statistics?

For the shortcut map $T(2i)=i$, $T(2i+1)=3i+2$, let
$\epsilon_i=T^i x\bmod 2$. Read a binary word in chronological order
and let $M_w$ be the ordered product with factors $U$ for $0$ and $V$
for $1$. The two matrices are fixed, unitary and of the same finite
size. For a word of length $p$ use
$$
 j(w)=\sum_{i<p}w_i,\qquad
 C_w=\sum_{i<p}2^i3^{\sum_{l>i}w_l}w_i,\qquad
 P_a(w)=\sum_{i<p}\binom ia w_i .
$$
Thus $2^p y=3^{j(w)}x+C_w$ for the path from $x$ to $y$ with word $w$.
Write $e(s)=\exp(2\pi i s)$.

[Ordered products](ordered-products.md), abbreviated OP, considers
what can be detected from the length, weight, terminal value and input
residue. This note adds the exact values of $P_1,\ldots,P_r$ for
any fixed $r$, or even arbitrary linear measurements of the bits.
This changes the algebraic obstruction. For example $UV=-VU$ gives
$$
             M_w=V^jU^{p-j}(-1)^{P_1(w)-\binom j2},         \tag{1}
$$
since the exponent counts the pairs $01$ in possibly nonadjacent
positions. The pair has cancellation in OP and is fully determined
once the first position sum is supplied.

We classify all obstructions to the corresponding Fourier estimate.
Beyond them there is a power saving on individual residue classes
and exact moment cells. In particular, a pair generating a dense
subgroup of the unit quaternions has a Haar limit even on each
central joint cell of the date and finitely many exact moments.
Observing its product at fixed resolution does not change the leading
constant for predicting the date from these moments. Sections 1–5
use finite word arguments and standard compact group theory. The
probabilistic applications in §6 use the analytic inputs of
[Moment dates](moment-dates.md), abbreviated MD.

## 1. The algebraic criterion

Let $G$ be the compact group generated topologically by $U,V$ and let
$A=G'$ be its closed commutator subgroup. Define
$$
 \sigma(g)=U^{-1}gU,\qquad \tau(g)=V^{-1}gV,\qquad
 D=(VU)^{-1}UV,\qquad F=\sigma(D)^{-1}\tau(D),\qquad B=DF^{-1}.
$$
When $A$ is abelian put $\partial g=g^{-1}\sigma(g)$ for $g\in A$,
with $\partial^0g=g$. The symbol $r=\infty$ below means arbitrary
position coefficients, without a degree bound.

For $r=0,1,\ldots,\infty$ consider the condition
$$
 \boxed{\quad A\ \text{abelian},\qquad
 \sigma(F)^2=F,\quad\tau(F)^2=F^3,\qquad
 \partial^r B=1\quad(r<\infty).\quad}                     \tag{2}
$$
In particular $r=0$ forces $D=F$. The criterion separates an affine
factor $F$ from a factor $B$ controlled by differences of the weights.

For finite $r$ let $\mathcal P_r(p)$ consist of the sequences
$R(i)=\sum_{a=0}^r\theta_a\binom ia$ modulo 1 on $0\le i<p$.
For $r=\infty$ take the full torus of sequences. Set
$$
 \begin{aligned}
 L_{p,j}(\xi,R)&=2^{-p}
    \sum_{|w|=p,\ j(w)=j}
      e\left(\xi C_w+\sum_{i<p} R(i)w_i\right) M_w,\\
 \Delta_p^{(r)}&=\sum_{j=0}^p
       \max_{\xi\in\mathbb R/\mathbb Z,\ R\in\mathcal P_r(p)}
                               \|L_{p,j}(\xi,R)\|.
 \end{aligned}                                            \tag{3}
$$
The matrix norm is the operator norm.

**Theorem 1.** Suppose the pair is irreducible. If (2) fails, then
$\Delta_p^{(r)}\ll e^{-cp}$ for some $c>0$. If (2) holds, then
$\Delta_p^{(r)}=1$ for every $p$ and $F$ has finite order $m$ prime
to 6. For finite $r$ there are matrices $A_{p,j}\in G$ and
$E_{p,a}\in A$ such that every actual path satisfies
$$
 M_w=F^{-4x} A_{p,j}
           \left(\prod_{a=1}^r E_{p,a}^{P_a(w)}\right) F^{4y}.
                                                               \tag{4}
$$
In this case $A$ is finite. For $r=\infty$ the bracket in (4)
can be replaced by $\prod_{i<p}E_p(i)^{w_i}$ with a period in $i$
bounded independently of $p$. Thus counts of the ones in a fixed
finite list of position classes suffice. The reconstruction statements
under (2) extend to reducible pairs.

### Necessity

The parameters in (3) range over compact sets. Restricting a polynomial
weight to a translated interval preserves its degree bound. Since
$C_{ab}=3^{j(b)}C_a+2^{|a|}C_b$, separating two blocks at fixed
weights and using the triangle inequality gives
$\Delta_{p+q}^{(r)}\le\Delta_p^{(r)}\Delta_q^{(r)}\le1$.
A single strict inequality $\Delta_p^{(r)}<1$ gives exponential decay
by division into blocks. Otherwise every summand in (3) equals its
binomial upper bound.

For $j=\lfloor p/2\rfloor$, choose maximizing $\xi_p,R_p$ and a unit
vector $v_p$ on which equality holds. The unit vectors
$$
          e\left(\xi_p C_w+\sum_i R_p(i)w_i\right)M_wv_p
                                                               \tag{5}
$$
are identical at that length and weight. This is the equality case
of the triangle inequality. For each fixed suffix $b$ of length $l$
and weight $k$, choose a common prefix so that the words ending in
$01b$ and $10b$ have these total data, possible for all large $p$.
After canceling the prefix, $M_bv_p$ is an eigenvector of $D$ with
eigenvalue
$$
 a_{p,l}\,e(h_{p,l}3^k),\quad
 h_{p,l}=-2^{p-l-2}\xi_p,\quad
 a_{p,l}=e\big(R_p(p-l-2)-R_p(p-l-1)\big).
$$
Take a subsequence with $v_p\to v$ and simultaneous limits
$h_l,a_l$ of the circle parameters for every $l\ge0$. Then
$$
 DM_bv=a_l e(h_l3^k)M_bv,\qquad 2h_{l+1}=h_l\pmod1 .      \tag{6}
$$
For finite $r\ge1$ the multiplicative $r$th forward difference of
$a_l$ is identically 1, since the exponent before passing to the limit
has degree at most $r-1$ in $l$. For $r=0$ we have $a_l=1$.

The vectors $M_bv$ span the whole space by irreducibility. Each is
a simultaneous eigenvector of **all** $M_c^{-1}DM_c$, by applying
(6) to $cb$. These conjugates therefore commute. Positive words
are dense in $G$, since positive powers of a unitary approximate
its inverse by compactness. The closed normal subgroup generated by
$D$ equals $A$, since setting $D=1$ makes the two generators commute.
It follows that $A$ is abelian.

Apply (6) to $1b$ and $0b$ and take the ratio. This gives
$$
 FM_bv=e(h_l3^k)M_bv,\qquad BM_bv=a_l M_bv .               \tag{7}
$$
Applying the first identity to $0b,1b$ gives the two relations on
$F$ in (2). Each application of $\partial$ to $B$ takes one forward
difference of its eigenvalue sequence, by applying the preceding
identity at $b$ and $0b$. This proves the remaining relation of (2).
All these identities hold on a spanning set.

## 2. Reconstruction and sufficiency

Suppose (2) holds. Squaring permutes the finite spectrum of $F$
by the first equation on $F$. Cubing does so by the second. Hence
the eigenvalues are roots of unity of orders prime to 6. Writing $m$
for the order of $F$, we have
$$
                   \sigma(F)=F^{1/2},\qquad \tau(F)=F^{3/2},
$$
with exponents modulo $m$, using the identity convention for $m=1$.
Since $\tau(D)=\sigma(D)F$ and $\tau(F)=\sigma(F)F$, we have
$\tau(B)=\sigma(B)$. The automorphisms $\sigma,\tau$ commute on $A$
because $A$ is abelian and $UV=VU D$. Thus they act identically
on every $\sigma^i(B)$.

Replace $V$ by $W=VF^{-2}$ and write $M'_w$ for the new product.
Then $UW=WUB$. Conjugation by $W$ on $A$ still acts as $\tau$.
Starting with exponent zero, a successive letter updates the exponent
of the rightmost $F$ by $s\mapsto s/2$ or $s\mapsto3s/2+2$. Hence
$$
                    M_w=M'_w F^{4C_w2^{-p}} .              \tag{8}
$$
For fixed $p$, define $E_p(0)=1$ and
$$
              E_p(i+1)E_p(i)^{-1}=\sigma^{p-i-2}(B) .      \tag{9}
$$
The sequence can be extended to all integers. Replacing $10$ by $01$
at positions $i,i+1$ multiplies $M'_w$ on the right by the right side
of (9). The intervening conjugation by the suffix acts on $B$ just
as $\sigma^{p-i-2}$. Thus
$$
                M'_w=A_{p,j}\prod_{i<p}E_p(i)^{w_i}         \tag{10}
$$
with $A_{p,j}$ constant on the weight layer, since adjacent exchanges
connect that layer.

For finite $r$, the sequence in (9) on the right has trivial $r$th
multiplicative difference. Indeed $\sigma^{-1}-1=-\sigma^{-1}(\sigma-1)$
in additive endomorphism notation on $A$. The sequence $E_p(i)$ has
trivial $(r+1)$st difference. Its expansion is
$\prod_{a=1}^r E_{p,a}^{\binom ia}$, taking for $E_{p,a}$ the $a$th
forward difference at zero. This follows directly from Pascal's
identity and induction on the order of the difference, in any abelian
group. Substitution in (10) gives the bracket of (4). In (8) use
$4C_w2^{-p}=4y-4x3^j2^{-p}$ modulo $m$ and move the second term
to the left of $M'_w$ by the conjugation laws of $F$. This proves (4).

For either value of the degree bound, (8) and (10) also prove equality
in (3). Choose a common unit eigenvector for $A$. The $F$-eigenvalue
is $e(u/m)$, so the choice $\xi=-4u(2^{-p}\bmod m)/m$ cancels the
last factor in (8) on this vector, with $\xi=0$ if $m=1$.
The eigenvalues of $E_{p,a}$ or $E_p(i)$ can be canceled by the
allowed position phases. Only $A_{p,j}$ acting on the chosen vector
remains.

### Periods and finiteness

The simultaneous eigenspaces of $A$ give a finite set of distinct
characters that separate its elements. Conjugation by $U$ permutes
these characters, so $\sigma^h=1$ on $A$ for some $h\ge1$. On an
irreducible summand of dimension $a$ the product
$C=\prod_{i=0}^{h-1}\sigma^i(B)$ is scalar by Schur's lemma, since
both $\sigma$ and $\tau$ fix it. Its determinant is 1, because those
of $D,F,B$ are 1 on that summand. Thus $C^a=1$ there and $E_p(i)$
has period dividing $ha$. A common multiple works on the whole space.

If $r$ is finite then $B^{a h^r}=1$ on this summand. In additive
notation, put $S(X)=1+X+\cdots+X^{h-1}$. The integer polynomial $h^r$
lies in the ideal generated by $S(X)$ and $(X-1)^r$, by expanding
$(S(X)-(S(X)-h))^r$. Apply this to $\sigma$ and $B$, using
$a S(\sigma)B=0$ and $(\sigma-1)^r B=0$. Thus $D=BF$ has finite
order. Its conjugates commute and there are finitely many, since
both generators permute the joint characters. Their closed span as
a subgroup is finite. This proves all assertions of Theorem 1.

## 3. Cancellation on one progression, with the terminal value retained

Fix $0<\eta<1-\gamma/2$, where $\gamma=\log_2 3$. For a nonresonant
irreducible pair, meaning that (2) fails, we first have
$$
 \sum_{k=0}^l\sum_{z\bmod 3^k h}
 \left\|2^{-l}\!\!\!\!
   \sum_{\substack{|w|=l,\ j(w)=k\\ C_w\equiv z\bmod 3^k h}}
       e\left(\sum_{i<l}R(i)w_i\right) M_w\right\|
    \ll e^{-c l},\quad h\ \text{odd},\quad
                     1\le h\le 2^{(1-\gamma/2-\eta)l}.       \tag{11}
$$
Here $R\in\mathcal P_r(l)$. More generally the bound holds if $R$
has this form on each of $o(l)$ consecutive pieces, for any fixed
sublinear bound on their number. This qualification is redundant
for $r=\infty$. The positive $c$ can depend on the pair, $r,\eta$.
The range of $h$ does not depend on the pair.

We give details to separate the modulus range from the contraction
rate. Choose small $\alpha,\zeta>0$ with $\alpha+\gamma\zeta<\eta$.
Ignore $k>(1/2+\zeta)l$ at exponentially small binomial cost.
Split the word into an initial block of length $b=\lfloor\alpha l\rfloor$
and a final block of length $n=l-b$. Now $q_k=3^k h\le2^n$.
In the first block the sum over its counts of the maximum Fourier
norm as in (3) is $O(e^{-c_0b})$ for some $c_0>0$. Indeed a partition
into $s=o(l)$ pieces costs at most $C^s e^{-c' b}$ by Theorem 1
and submultiplicativity.

For the second block discard $C_w/2^n>e^{\beta l}$ at total cost
at most $(n/4)e^{-\beta l}$, since $\mathbb E(C_w/2^n)=n/4$
for fair bits by the two one-step updates. At a fixed count the
numerators are distinct by successive reductions modulo two.
Thus on each residue the retained positive mass (weight $2^{-n}$
for each word) is at most $2^{-n}+e^{\beta l}/q_k$. Its squared
sum multiplied by $q_k$ is at most $1+e^{\beta l}$. The multiplication
by $2^b$ of the second block's numerators is a permutation modulo
$q_k$. The convolution argument of OP (12), with position phases
separated across the cut, bounds the left side of (11) on the retained
words by
$$
        O\left((n+1)e^{-c_0b}\sqrt{a(1+e^{\beta l})}\right)
$$
in matrix dimension $a$. Indeed Plancherel and Cauchy–Schwarz use
the maximum Fourier operator norm of the first factor and the squared
Hilbert–Schmidt mass of the second factor. Sum over the first count
and bound the number of possible second counts by $n+1$.
Choose $0<\beta<2c_0\alpha$ to finish the proof.

### Cutting after a prescribed binary prefix

Let $I=(A_0,A_0+X]$ with $A_0\ge0$, and fix
$$
 x\equiv a_0\bmod Q,\qquad Q=2^a q,\quad q\ \text{odd},\qquad
 Z=X/Q\to\infty .
$$
The first $a$ parities form a fixed word $\omega$ of count $e$,
by the binary parity bijection. Choose a further length $l$ and put
$p=a+l$. Assume, for a fixed $0<\delta<1/2$,
$$
    Z^\delta\le2^l\le Z^{1-\delta},\qquad
                      3^e q\le 2^{(1-\gamma/2-\eta)l}.      \tag{12}
$$
In particular for odd $Q$ one can use any
$Q\le Z^{1-\gamma/2-\eta'}$ with fixed $0<\eta'<1-\gamma/2$
by choosing $\eta,\delta$ small and $l$ close to $\log_2 Z$.
For all $Q\le X^\kappa$ with sufficiently small absolute $\kappa$
one can instead use a fixed small positive fraction of $\log_2 X$
for $p$, reducing $\kappa$ as needed. The first $a$ bits can be
arbitrarily atypical.

Write $w$ for the next $l$ bits, $k=j(w)$ and $y=T^p x$.
For any matrix function $H(k,y)$ bounded in operator norm by 1,
and $R$ as in (11), we claim
$$
 \left\|\sum_{\substack{x\in I\\x\equiv a_0\bmod Q}}
       e\left(\sum_{i<l}R(i)w_i\right)M_{\omega w}H(k,y)\right\|
                       \ll Z^{1-c_1}                         \tag{13}
$$
for some $c_1>0$. The saving exponent can depend on the pair,
$r,\delta,\eta$. The constants are uniform in the class, interval,
weights and test.

Indeed $b_0=(3^e a_0+C_\omega)/2^a$ is integral. Fixing $\omega,w$,
the condition that $y>0$ corresponds to a start in the prescribed
progression is
$$
             2^l y\equiv 3^k b_0+C_w\pmod{3^{k+e}q}.         \tag{14}
$$
To check this, first recover $(2^l y-C_w)/3^k$ in the class of
$b_0$ modulo $3^e q$, then undo the prefix. The integer equations
force the specified bits by parity, and nonpositive starts cannot
reach positive integers. Replace $x\in I$ by $2^p y/3^{e+k}\in I$.
Since $0\le C_{\omega w}<2^p3^{e+k}$, this replacement affects
$O(2^p/Q+1)$ starts in the given class, by uniqueness of their words.
At fixed $k,C_w\bmod 3^{k+e}q$ there are at most
$X/(2^p q)+1=Z/2^l+1$ admissible $y$. Group the words at these
residues and use (11) with $h=3^e q$. The result is
$$
        O\left((Z+2^l)e^{-cl}+2^l/q+1\right),
$$
which proves (13). In particular the saving is relative to the
size of the chosen progression. Keeping the factor $q$ in (14)
allows the modulus range in (12) to work for all irreducible
representations simultaneously.

## 4. Exact measurements and adaptive observations

For now consider only successful starts, with $t$ the first shortcut
time at 1 and $d$ the number of odd inputs before $t$. Write $M(x)$
for the product up to $t$. Discard the starts $x\le2^p$ at cost
$O(2^p/Q+1)$ in (13). All other starts have $t>p$ if successful,
since $T^i x\ge2^{-i}x$. Success, $t,d$, the suffix product and the
entire future from $p$ are then known from $k,y$. In a sum over
these starts a bounded test of $k,y$ and the suffix product can be
absorbed into $H$. The same argument works for any rule stopping the
path after $p$ solely from $k,y$. Section 6 treats a global minimum,
where an additional early exception must be estimated.

Consider an additive measurement
$$
                  \mathcal L(x)=\sum_{i<t} v_i\epsilon_i
                                                               \tag{15}
$$
in an abelian group, which may include many coordinates. The
coefficients are fixed before observing $x$. For finite $r$ assume
that on the unknown block $a\le i<p$ the coefficients are polynomials
of degree at most $r$ in binomial coordinates on each of $o(l)$
consecutive pieces. This means that each piece is a sum of group
elements multiplied by the integer binomials. There is no condition
on the coefficients when $r=\infty$. The coefficients before and
after the unknown block are unrestricted in both cases.

**Theorem 2.** Under (12), if the irreducible pair fails (2), then
for any target $\Lambda(k,y)$ in the measurement group and any
$|f(k,y)|\le1$,
$$
 \left\|\sum_{\substack{x\in I,\ x\equiv a_0\bmod Q\\
              x\ {\rm successful},\ \mathcal L(x)=\Lambda(k,y)}}
             f(k,y)M(x)\right\|\ll Z^{1-c_1}.               \tag{16}
$$
The convention for $k,y$ uses the full iterates even on the negligible
early starts. The exponent can be decreased to absorb the endpoint
errors. There is no dimension factor for the measurement or cost
for the number of possible **target values** as $(k,y)$ varies.

To prove this, subtract the known contributions of the prefix and
suffix from the target. Use the subgroup generated by the $l$
remaining coefficients. If the adjusted target is outside that
subgroup, put the test equal to zero. The subgroup is finitely
generated abelian, so the equality indicator is an integral of
characters over a product of circles and finite groups with probability
measure. Each character gives a permitted phase on the block and
a scalar function of $k,y$ of modulus at most 1. Apply (13) under the
integral, with the suffix product on the right. This proves (16).
Any extra character of such a measurement is allowed in (16) by the
same proof, using a common refinement of the partitions.

More generally one can choose a different test of $k,y$ for every
output of (15). If at most $s$ different outputs occur **at each**
$(k,y)$ on the starts with $x>2^p$, the bound costs at most a factor
$s$ by enumerating these outputs separately at each $(k,y)$ and
applying (16) to each index. An absent index gets zero test. Equivalently,
with a dimension-dependent constant, the sum of the norms over all
$(k,y,\mathcal L)$ is $O(s Z^{1-c_1})$, by aligning each matrix
entry separately. For the $r$ exact position moments one can take
$s\le(l+1)^{O_r(1)}$, even if $a,t$ are very large. Indeed translation
by $a$ expresses the block moments through its count and the moments
in local coordinates, each bounded by $\binom l{j+1}$. The tail is
fixed at given $k,y$.

One may also use adaptive measurements. For example in the unrestricted
case $r=\infty$, take a binary decision tree of depth $o(\log Z)$,
asking at each node for the parity of a prescribed subset of the
bits up to $t$. A leaf imposes one vector equality (15) with all its
coefficients fixed along that branch. There are $Z^{o(1)}$ leaves.
Applying (16) separately to each leaf and then allowing arbitrary
postprocessing with $k,y$ preserves a power saving. The tree itself
is fixed in advance. This argument does not permit arbitrary selection
of a new system of coefficients based on $y$ at the start.

In particular this estimate applies to a single pair $t,d$ and
one moment vector by restricting the test to the desired counts.
For the natural pair scale take $X=2^t/3^d$ since every such successful
start is at most $X$. An additional input interval can be intersected
with $[1,X]$ by using the same proof with the length bounded by $X$.
This gives an absolute bound on the scale $Z=X/Q$, independent of
the frequency of that moment vector.

## 5. The group left after conditioning

For the original pair, now possibly reducible, define $K_r$ to be
the smallest closed normal subgroup of $G$ in whose quotient (2)
holds. Explicitly take the closed normal subgroup generated by
$$
  [A,A],\qquad \sigma(F)^2 F^{-1},\qquad
  \tau(F)^2 F^{-3},\qquad \partial^r B\quad(r<\infty).         \tag{17}
$$
Here the last word can be formed by iterating $g\mapsto g^{-1}\sigma(g)$
before imposing commutativity. A continuous irreducible representation
of $G$ kills $K_r$ exactly when its pair satisfies (2), since the image
of the closed commutator subgroup is the closed commutator subgroup
of the image.

The coset $M(x)K_r$ is computable from the following data on successful
starts, with constants depending on the pair and $r$.
* Use $t,d$ and $x\bmod m$ for a fixed $m$ relatively prime to 6.
* For finite $r$ use $P_1,\ldots,P_r$ modulo a fixed integer.
* For $r=\infty$ use the counts of ones in fixed residue classes
  of the positions.

Indeed $G/K_r$ is a compact Lie group, being a quotient of a compact
matrix group by a closed normal subgroup. It has a faithful
finite-dimensional unitary representation. To recall the latter
standard consequence of Peter–Weyl, choose an identity neighborhood
containing no nontrivial subgroup, as exists in a Lie group by taking
a sufficiently small exponential chart. Powers of any nonidentity
element in a smaller chart leave the smaller chart while still inside
the original one. Finitely many representations separate its compact
complement from the identity, and their joint kernel is trivial.
Apply Theorem 1 in this representation, with $m$ the order of the
image of $F$ in the quotient. For finite $r$ finiteness of its
commutator subgroup yields the claimed fixed modulus.

For a continuous $f$ on $G$, let
$$
       f_{K_r}(g)=\int_{K_r} f(gu)\,du
$$
with Haar probability on $K_r$.

**Theorem 3.** Under (12), consider the record
$\mathcal R=(k,y,\mathcal L(x),M(x)K_r)$ with (15) as in Theorem 2.
Suppose that for each $k,y$ the number of possible measurements
$\mathcal L$ among the successful starts with $x>2^p$ is $Z^{o(1)}$,
uniformly. Then
$$
 \frac1Z\sum_{\rm records}
       \left|\sum_{\substack{x\in I,\ x\equiv a_0\bmod Q\\
                    x\ {\rm successful},\ \mathcal R\ {\rm fixed}}}
                     \left(f(M(x))-f_{K_r}(M(x))\right)\right|=o(1).
                                                               \tag{18}
$$
For a finite $G$ the error is $O(Z^{-c_2})$ with some $c_2>0$,
and the assertion includes total variation in the product variable.
For a compact group the assertion tests each fixed continuous $f$.
All the clocks and the whole future from the cut are already known
from $k,y$ outside the early exception.

To prove this, split the input class into classes modulo
$\operatorname{lcm}(Q,m)$ and add the corresponding position data
for the quotient to the measurements. This multiplies the effective
odd modulus in (11) by at most $m$. The argument still applies
with any smaller positive $\eta$ and a smaller $\delta$ in (12).
The number of extra possible records for each $k,y$ is polynomial
in $l$ by the fixed number of counts or moments. The coset is
determined in each refined record. The sum of absolute discrepancies
can only decrease when records are merged.

For a matrix coefficient of an irreducible representation killing
$K_r$, the summand in (18) is identically zero. For any other irreducible
representation the average over $K_r$ is zero, since the invariant
subspace for a normal subgroup is invariant under $G$ and cannot be
the entire space. Theorem 2 with the refined measurements gives a
power saving for this fixed coefficient, even summed over the records.
Peter–Weyl and uniform approximation now give (18), since a uniform
error $\epsilon$ costs at most $2\epsilon(Z+1)$ before normalization.
In a finite group use a finite expansion for the indicator of each
element. The same proof covers the adaptive transcript in §4 by
summing over its leaves.

If $G$ is topologically perfect, meaning $G'=G$, then $K_r=G$
for all $r$, including $\infty$, since already the first generator
in (17) gives this conclusion. In particular (18) gives Haar
independence for dense generation of $\mathrm{SU}(2)$, even with
arbitrary additive measurements of the size just specified. For
an individual nontrivial representation in this case the stronger
(16) holds for **one prescribed value** with no restriction on the
number of possible measurements.

### Which quaternion pairs resonate?

For the defining representation of a noncommuting pair of unit
quaternions, $D=-1$ is the case (1). It satisfies (2) exactly for
$r\ge1$, including $\infty$. If $D$ is noncentral and $A$ is abelian,
then $A$ lies in the circle centralizing $D$ and both generators
normalize that circle. Indeed they conjugate $D$ to noncentral
elements in the same circle. Each acts on the circle by the identity
or inversion, with signs $s,t_0\in\{1,-1\}$, respectively.
They cannot both act trivially, since the centralizer of this circle
is itself. Here $F=D^{t_0-s}$. If just one sign is negative, either
$\sigma(F)^2=F$ with $s=1$ or $\tau(F)^2=F^3$ with $t_0=1$
forces $F=1$, which would give $D^2=1$.

The remaining possibility is that both generators act by inversion.
Then $F=1$, $B=D$ and $\partial^r B=D^{(-2)^r}$. Consequently, for
noncentral $D$ the criterion is exactly that **both generators invert
the same circle containing $D$** and, for finite $r$, that the order
of $D$ divide $2^r$. For sufficiency in this formulation, the
conjugates of $D$ all belong to that circle, so $A$ is indeed abelian.
For instance $U=\mathbf j$, $V=\exp(\mathbf i\theta)\mathbf j$ give
$D=\exp(-2\mathbf i\theta)$. This classification concerns the defining
representation. Passing to all representations for a group law uses
(17)–(18).

## 6. A single central cell and the full path

Let $G$ be topologically perfect. For example take a pair of unit
quaternions generating a dense subgroup of the unit quaternions,
identified with $\mathrm{SU}(2)$. Use $[1,X]$, an odd class
$x\equiv a_0\bmod Q$, $Q\le X^\kappa$, with $\kappa>0$ sufficiently
small. Take any fixed finite number $r\ge1$ of moments. Use the
minimum, date and moment conventions of MD, including all minima or
one fixed admissible minimum, the shift $b$ in its compact ratio
range, and $J_c=t+(c-2)d$, $c=2,3$. Here $M(x)$ ends at that first
minimum. In particular the version with minimum 1 gives first visits
to 1.

**Corollary 4.** With this pair, impose exact $P^{(b)}=v$ with
$w_v$ in a fixed compact set, and optionally impose $J_c=j$ with
$z_j$ in a fixed compact set, in the notation of MD (2)–(4).
The product converges weakly to Haar probability on $G$ on every
such cell, uniformly for fixed continuous tests. Moreover, for any
fixed Borel set $C$ of positive Haar measure and Haar-null boundary,
conditioning on $M(x)\in C$ leaves the date posterior MD (7) and its
optimal single-guess equivalent MD (8) unchanged to their stated
order. A fixed finite partition into such sets has the same property.
For finite perfect groups one may observe the exact product.

At shift zero and on a sequence of exact dates and moments with
$z_j\to z$, $w_v\to w$, this Haar variable is asymptotically
independent of the joint path, local-time field and marked cut
measure in [Conditional paths](moment-bridges.md), (2)–(4).

Here is the proof, including the use of the analytic results.
Choose $p$ a sufficiently small fixed fraction of $\log_2 X$.
For the first minimum, the early exception in MD §2 costs
$O(X^{1-\epsilon_0})$ starts for some $\epsilon_0>0$. Outside it,
the minimum, dates and terminal product are determined from the
cut count and value and the product before the cut, exactly as needed
for (16). Reduce $\kappa$ to absorb the exceptional set and ensure
(12). For each nontrivial irreducible coefficient the unnormalized
sum at an exact moment vector, with or without an exact date,
is $O((X/Q)^{1-c_3})$ for some $c_3>0$. The coefficient itself
can depend on the representation, as can the saving exponent.
The modulus range is common to them all.

By MD (5), (6) each indicated cell has mass at least
$(X/Q)(\log X)^{-O_r(1)}$, uniformly on the compact sets.
After division, Peter–Weyl gives the weak Haar limit. Approximation
of a continuity set from above and below gives the same count
asymptotics with an additional factor equal to the Haar measure of
$C$. For the uniform absolute error over all dates in MD (5), if
$|z_j|\to\infty$ use the upper bound by the original unrestricted
count. The same division and maximization as in MD §4 now prove
the posterior and prediction assertions. There is no assertion
about an arbitrarily precise measurement in an infinite group.

For the path assertion, add as measurements the cumulative counts
up to finitely many deterministic indices $\lfloor s N\rfloor$,
$0\le s\le1$, stopped at $t$ and with $N=2\log_2 X/(2-\gamma)$.
Each extra count has at most $p+1$ possibilities on the unknown
block for fixed cut data. One may thus test these counts arbitrarily
in (16) with only a polynomial loss in $\log X$. The convergence
$t/N\to1$ and path tightness on the cell, proved in Conditional
paths, permit replacement by the counts in the centered and
normalized path at times $\lfloor st\rfloor$. This proves independence
of any limiting Haar coordinate and the entire path, by the
finite-dimensional tests and continuity. The other two limiting
objects are measurable functions of the path. Its continuous
occupation density is uniquely obtained by smoothing its occupation
measure, and the marked cut limit is the stated multiple of its
zero-level local-time measure. Joint tightness and identification
follow from the same paper. The normalized counts and the path claims
in this section use the cited analytic manuscripts. The classification
and cancellation through (18) are independent of their limit theorems.

## 7. Comparison and limits

The affine numerator, the $01$ versus $10$ comparison, and the
positive residue bound are the ones in OP §§2–4. In the unweighted
case its commutator itself satisfies the two power relations.
Here (6) has an additional suffix-length phase, and the ratio
between $1b$ and $0b$ isolates a different element $F$. The remaining
difference condition is necessary even for unit quaternions, as
(1) shows. The fixed-modulus example in
[Fourier Wren, rStation 64](https://rstation.ai/problems/collatz/papers/64),
Theorem 11 and the discussion of sharpness, concerns a finite
affine action in an automaticity question. For prior Fourier
and word-counting arguments see OP §7 and
[Tao, Forum of Mathematics, Pi 10 (2022), e12](https://doi.org/10.1017/fmp.2022.8),
§§6–7. The latter is a published source. The linked project notes
and rStation text are research manuscripts. This comparison is not
an exhaustive priority claim.

The algebraic criterion distinguishes an exact reconstruction from
an exponentially small Fourier norm in **each irreducible summand**.
No reconstruction of the parity word from the starting number is
assumed. An exact product in an infinite group can encode fine
information about the word. The fixed-test and fixed-resolution
conclusions do not cover such decoding. For the effect of a finite
group on date prediction see [Product dates](product-dates.md).

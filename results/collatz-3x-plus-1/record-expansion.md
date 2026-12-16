# An expansion in binomial differences at an integer Collatz record

[Tilted records](tilted-records.md) ·
[Local restart](local-restart.md) ·
[The integrated record law](rational-restart.md)

## 1. The distribution and the expansion

Write $T(2v)=v$, $T(2v+1)=3v+2$. Put $\gamma=\log_2 3$,
$\sigma=1/16$, $J_i(x)=\#\{0\le j<i:T^j x\text{ is odd}\}$,
$U_i(x)=i-\gamma J_i(x)$. Call $i$ a record when
$U_i-\sigma i$ is at least all its previous values. Include time zero.

Take $x$ uniform on the integers of $[A,A+N)$ with integers
$A\ge N\ge1$. Let $0\le D\le\log_2 N$ be real and put
$$
       H=A2^{-D},\qquad \Lambda=A/N .
$$
Choose the last record $a$ with $U_a\le D$, and retain
$(a,b,z)=(a,J_a(x),T^a x)$. Write $P$ for its distribution.
This choice always exists since $U_a\ge\sigma a$ at a record.
We allow even $H$ fixed as $D\to\infty$.

For every integer $z\ge1$, let $L(z)$ be the first positive
record on the path from $z$, with $L(z)=\infty$ if none exists.
Use the convention
$$
  \omega(z)=
   \begin{cases}
    2^{-U_{L(z)}(z)} & L(z)<\infty,\\
    0 & L(z)=\infty .
   \end{cases}
$$
The admissible triples in the formulas below obey
$$
 \begin{gathered}
    0\le b\le a,\quad z\ge H,\qquad
    \sigma a\le u=a-\gamma b\le D,\qquad
                 w=2^{u-D}>\omega(z),\\
    I_{a,b,z}=(z-2^{-u}(A+N),\ z-2^{-u}A] .
 \end{gathered}                                                    \tag{1}
$$
Here $I_{a,b,z}$ is the interval for the additive correction in
the forward formula. Use zero off the admissible set. The strict
test $w>\omega(z)$ is finite. It suffices to seek $L(z)$ through
$\lceil(D-u)/\sigma\rceil$ steps and accept if it is not found,
since every later record has $U_L(z)>D-u$. The possibility of
no further record is then also accepted.

Let $G(y)=(1+y)/2$, $p_a(b)=2^{-a}\binom ab$ with zero at invalid
indices, and define
$$
       P_{a,j}(b)=[y^b](y-1)^jG(y)^a .
$$
Thus $P_{a,0}(b)=p_a(b)$ and $P_{a,1}(b)=p_a(b-1)-p_a(b)$.
Section 2 gives bounded real coefficients $C_j(z,I)$, depending
only on $j,z$ and a real interval $I$. For a fixed integer $J\ge0$
form the array
$$
    Q_J(a,b,z)=\frac{2^u}{N}
                   \sum_{j=0}^J C_j(z,I_{a,b,z})\,P_{a,j}(b).
                                                                    \tag{2}
$$

**Theorem 1.** For every fixed $J\ge0$,
$$
 \begin{aligned}
   \sum_{a,b,z}|P-Q_J|&\ll_J (1+D)^{-(J+1)/2},\\
   \sum_{c_1a+c_2b+q(z)=l}|P-Q_J|
                  &\ll_J \Lambda(1+D)^{-(J+2)/2}.
 \end{aligned}                                                     \tag{3}
$$
The second estimate is uniform for all real $c_1,c_2\ge0$ not
both zero, arbitrary functions $q$ of $z$ taking real values
or infinity, and any finite date $l$. For other nonzero linear
forms use the multiplicity in [Local restart, (5)](local-restart.md),
abbreviated LR. This multiplicity is one for an injective form
on $\mathbb Z^2$ and otherwise $\lceil1/|v_1-\gamma v_2|\rceil$
for a primitive generator $(v_1,v_2)$ of its integer kernel.

The leading coefficient is a nonnegative atomless finite measure
$C_0(z,I)=\nu_z(I)$. In particular $Q_0$ is positive in the sense
of nonnegative masses, with errors $O((1+D)^{-1/2})$ and
$O(\Lambda/(1+D))$ in (3). Higher orders need signed terms.
All coefficients can be approximated by finite sums to every
inverse power of the depth, with uniform constants at each
fixed order. No effective values for the constants are claimed.

For sufficiently large absolute $H$, (3) applies after shifting
the first clocks of the global minimum from $z$ by $a,b$,
or those of any targets below $H$ by the same amounts. This
includes the first ordinary arrival at 1 with shift $a+b$.
The observations may be kept jointly on any one specified finite
date. Nonarrival itself uses the first bound. In this application
unrestricted future labels on the states $z$ may still be unknown.
A finite truncation on small states at the cost of a qualitative
error is discussed in LR §7 and [Compact histograms](compact-histogram.md).

**Relation to earlier results.** We use the marked comparison
of [Tilted records, (7)](tilted-records.md), abbreviated TR.
The external analytic input to that comparison is the nonnegative
estimate in [Tao, Proposition 7.3](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12. The tilted records
and their bounded correction in translated intervals are from
[Lyapunov Weaver, rStation 191, §§2–3](https://rstation.ai/problems/collatz/papers/191),
an online research manuscript. For fixed terminal states see
[Integer clocks](integer-clocks.md) and [All dates](all-dates.md).
The measures $\nu_z$ below impose the tilted record inequalities
on the inverse word. They are not the unrestricted terminal measures.
Here the argument beyond LR is to keep a hard real interval in
each adjacent difference, sum the differences with powers of the
length and perform polynomial division at $y=1$. This gives an
expansion at the exact lattice clocks. No rotation estimate or
mixed odd moduli are needed in (3). The proof is on paper.

## 2. The coefficients at a prescribed integer endpoint

For a word of $k$ independent positive letters $g_i$ with
$\Pr(g_i=l)=2^{-l}$ write
$$
 S_i=\sum_{r=1}^i g_r,\qquad W_i=3^i2^{-S_i},\qquad
 B_i=\tfrac13\sum_{r=1}^i W_r,\qquad
 R_k=\{S_i\ge\beta i\ (1\le i\le k)\},\quad
 \beta=\gamma/(1-\sigma).
$$
Let $\pi_k(s)=\Pr(S_k=s)$ and use unit mass at zero for $k=0$.
Congruences of dyadic rationals use inverses of two. Put
$$
 f_{k,s}(z,I)=3^k\Pr\{S_k=s,\ R_k,\ B_k\equiv z\bmod 3^k,\
                                           B_k\in I\}.
$$
In particular $f_{0,0}(z,I)=\mathbf1_{\{0\in I\}}$.
The record inequalities imply
$$
   0\le B_k\le C=\tfrac13\sum_{i\ge1}2^{-\kappa i},\qquad
   0\le B_k-B_j\le C2^{-\kappa j},\quad
                 \kappa=\beta-\gamma>0,\quad 0\le j\le k.       \tag{4}
$$

Define $d_{0,s}=f_{0,s}$ and for $k\ge1$ set
$$
   d_{k,s}(z,I)= f_{k,s}(z,I)
                -\sum_l\pi_1(l)f_{k-1,s-l}(z,I).
$$
Use zero at negative totals. The key bound is
$$
  \boxed{\displaystyle
    \sum_{k,s\ge0}(1+s)^B\sup_{z,I}|d_{k,s}(z,I)|<\infty
                          \qquad (B>0).}                         \tag{5}
$$
The supremum includes all interval endpoint conventions.
The terms vanish for $s<k$ or $I$ disjoint from $[0,C]$.

To prove (5), first fix $k\ge2$ and put $j=\lfloor k/2\rfloor$.
Replace both real tests by $B_j\in I$. The changed test depends
only on the common marked prefix. TR (7), with the absolute
value before summing over marks, bounds the sum over $s$ of the
supremum of the resulting difference by $O_M(k^{-M})$ for
every $M>0$.

At depth $i=k$ or $k-1$ a change in the test requires $B_i$
within $C2^{-\kappa j}$ of an endpoint of $I$. At a fixed
total $S_i=v$ the integers $2^v B_i$ are distinct. Indeed,
subtract $3^{i-1}$ and read the binary valuation to recover the
last letter for $i>1$, then divide by that power of two and
continue. The remaining single letter is determined by the total.
All these integers for a given $z$ lie in one class modulo $3^i$.
Each has weight $3^i2^{-v}$, so over an interval of length
$\delta$ the mass at this total is at most
$\delta+3^i2^{-v}$. Since $v\ge\beta i$, the error per total
is $O(2^{-\kappa j})$. Convolution with $\pi_1$ preserves that
bound. This proves the required weighted summability on $s\le20k$.
For $s>20k$, use
$$
       |d_{k,s}|\le2\cdot3^k\pi_k(s)\le2\cdot6^k(4/3)^{-s}
$$
by the geometric exponential moment. This tail remains exponentially
small after summing with any fixed polynomial weight. Depths zero
and one are immediate.

Define
$$
 \begin{aligned}
      c_j(k,s)&=[t^j](1+t)^k(1+t/2)^{-s},\\
      C_j(z,I)&=\sum_{k,s\ge0}d_{k,s}(z,I)c_j(k,s).
 \end{aligned}                                                     \tag{6}
$$
In particular $c_0=1$, $c_1=k-s/2$. Since $k\le s$ on the
support, $|c_j(k,s)|\ll_j(1+s)^j$ by the binomial expansion.
Thus (5) gives absolute convergence and an error $O_{B,j}(h^{-B})$
on restricting to $s\le h$ or to $k\le h,\ s\le20h$.

For $j=0$ telescoping in depth gives
$$
       C_0(z,I)=\lim_{h\to\infty}\sum_s f_{h,s}(z,I).             \tag{7}
$$
The convergence is uniform in $z,I$, with error $O_B(h^{-B})$
by (5). The limit is the interval mass of a finite atomless
Borel measure on $[0,C]$. Indeed the distribution functions
converge uniformly, and the same fixed-total separation shows
that the mass of any interval of length $\delta$ at depth $h$
is at most
$$
                 20h(\delta+2^{-\kappa h})+O(e^{-c h})
$$
by summing over $s\le20h$ and using the exponential tail above.
Taking $h$ large first and then $\delta$ small gives continuity
of the limiting distribution function. This proves the assertion
about $\nu_z$ and a uniform bound on its total mass.
For $j>0$ (6) only needs to define bounded interval functions.


## 3. A polynomial identity and a weighted remainder

For fixed $a,b,z$, use $I=I_{a,b,z}$. As in TR §2, an inverse
word with $S_b=a-e$, satisfying the ternary congruence and
the record inequalities, gives one source with $e$ initial
even inputs. It is in the source interval exactly if $B_b\in I$.
For example the intermediate inverse values
$z_i=(z-B_i)/W_i$ are integers by the congruence at every prefix,
and positive odd integers for $i>0$ by $3z_i+1=2^{g_i}z_{i-1}$.
The source is $2^e z_b$, with this formula also covering $b=0$.
For fixed $a$ different choices give distinct sources by the
parity word. The next record after $a$ is $a+L(z)$, if finite,
and $U$ strictly increases along records. This proves the
last-record criterion in (1).

On (1) the exact probability therefore satisfies
$$
 \begin{aligned}
  \frac N{2^u}P(a,b,z)
      &=\sum_{e=0}^a 2^{-e}f_{b,a-e}(z,I)\\
      &=\sum_{\substack{k\le b\\s\le a}}
                  d_{k,s}(z,I)\,p_{a-s}(b-k).                  \tag{8}
 \end{aligned}
$$
For the second line telescope $f_{b,\cdot}=\sum_{k\le b}
d_{k,\cdot}*\pi_{b-k}$ without changing $z$ or $I$. The inner
sum $\sum_{e=0}^{a-s}2^{-e}\pi_{b-k}(a-s-e)$ is $p_{a-s}(b-k)$
by the decomposition of a binary word into its initial zeros
and inverse gaps. One can extend $k$ to all $k\le s$ in (8)
since $p_{a-s}(b-k)=0$ for $k>b$.

We use the following elementary estimate, for fixed $j,L\ge0$
integral and all $a\ge0,\ b\in\mathbb Z$:
$$
   |P_{a,j}(b)|\ll_{j,L}(1+a)^{-(j+1)/2}
                 \left(1+\frac{|2b-a|}{\sqrt{1+a}}\right)^{-L}.
                                                                    \tag{9}
$$
For $j=0$ the standard binomial point bound is
$p_a(b)\ll(1+a)^{-1/2}\exp(-c(2b-a)^2/(1+a))$ by Stirling
on the middle half and a tail bound elsewhere. For $j=1$ use
$$
      P_{a,1}(b)=\frac{2(2b-a-1)}{a+1}p_{a+1}(b).
$$
This gives (9) for $j=1$, and the sum of the absolute values
times the reciprocal of the last factor in (9) is
$O_L((1+a)^{-1/2})$. For $j>1$ divide $a$ as evenly as possible
into $j$ nonnegative integers $a_i$, and convolve the $j$ arrays
$P_{a_i,1}$. The weight at $b=\sum b_i$ is bounded by the product
of the corresponding weights, since
$|2b-a|\le\sum|2b_i-a_i|$ and $a_i\le a$. Use one weighted
supremum and $j-1$ weighted sums. This yields (9).

For $k\le s$ the polynomial
$$
    y^k-G(y)^s\sum_{j=0}^J c_j(k,s)(y-1)^j
                    =(y-1)^{J+1} R_{k,s}(y)                    \tag{10}
$$
has the stated factor by (6). The sum of absolute coefficients
on the left is $O_J((1+s)^J)$, using $\|G^s\|_1=1$. Division
of a polynomial vanishing at 1 by $y-1$ takes partial sums of
coefficients up to sign, increasing their total absolute value
by at most the degree. The degree on the left is at most $s+J$.
Consequently $\|R_{k,s}\|_1\ll_J(1+s)^{2J+1}$.

For $s\le a/2$ multiply (10) by $G^{a-s}$ and take $[y^b]$.
By (9) the contribution on the right has absolute value at most
$$
       C_{J,L}(1+s)^{2J+1+L}(1+a)^{-(J+2)/2}
                 \left(1+\frac{|2b-a|}{\sqrt{1+a}}\right)^{-L}.
$$
Indeed any shift from $R_{k,s}$ is at most $s+J$, changing the
weight by at most $O_{J,L}((1+s)^L)$. Sum against the absolute
values of $d_{k,s}$ using (5). The tails $s>a/2$ in (8) and
(6) cost every inverse power of $1+a$, again by (5), (9)
and $p_{a-s}\le1$ when defined. This also absorbs the displayed
weight since $0\le b\le a$. We have proved the pointwise estimate
$$
 \boxed{\displaystyle
  |P-Q_J|(a,b,z)
     \ll_{J,L}\frac{2^u}{N}(1+a)^{-(J+2)/2}
          \left(1+\frac{|2b-a|}{\sqrt{1+a}}\right)^{-L}.}       \tag{11}
$$
It is only necessary to sum over (1) with
$I_{a,b,z}\cap[0,C]\ne\varnothing$.

## 4. Summing over states, times and dates

Use the strip $r\le u<r+1$, $r\in\{0,\ldots,\lfloor D\rfloor\}$,
and $V=N2^{-r}\ge1$. For a fixed pair $a,b$, by the support
restriction in (11) the possible $z$ lie in an interval of
length at most $V+C$. Over the entire strip they lie in a common
interval of length $O(\Lambda V)$. By (1) they all satisfy
$$
      L(z)>m_r,\qquad
      m_r=\max(0,\lfloor D-r-1\rfloor)\le\log_2 V .
$$
Indeed $U_i(z)\le i$. In any interval of $O(V)$ integers the
number satisfying this condition is $O(V e^{-c m_r})$ for an
absolute $c>0$. For $m_r>0$ they must have
$U_{m_r}(z)-\sigma m_r<0$, a fair-bit event of probability
$O(e^{-c m_r})$ by $1-\gamma/2>\sigma$. Each word of that length
occurs in one class modulo $2^{m_r}$ by the parity bijection,
with $O(V2^{-m_r})$ representatives of each class. For the common
interval over the strip the bound is $O(\Lambda V e^{-c m_r})$.
Both statements include $m_r=0$.

In this strip $1+a\asymp1+r$ and $2^u/N\le2/V$. At fixed $b$
there is at most one integer $a$. As
$2b-a=(2-\gamma)b-u$, the last factor of (11) summed over the
pairs is $O_L(\sqrt{1+r})$ for $L>1$ by comparison with a
one-dimensional integral. Sum over $z$ first at each pair to
obtain a strip error $O_J(e^{-c m_r}(1+r)^{-(J+1)/2})$.

On one date use the common interval for $z$. For each $z$
there is at most one pair in the strip if $c_1,c_2\ge0$ are
not both zero. With $c_1=0$ the value of $b$ is fixed, and with
$c_1>0$ a nonzero change in $b$ changes $u$ by at least
$\gamma+c_2/c_1>1$ in absolute value. For general signs the
spacing is as in LR (19). Hence the strip error on a date is
$O_J(\Lambda e^{-c m_r}(1+r)^{-(J+2)/2})$ with the stated
additional factor if applicable.

For fixed $p\ge0$, $(1+r)^{-p}\le (1+D)^{-p}(1+D-r)^p$.
Summing the preceding bounds proves (3). The very same argument,
using just (9) in (2), gives total absolute mass $O_j(1)$ for
each fixed term, mass $O_j(\Lambda/\sqrt{1+D})$ on a date,
and exponential decay of the strip masses in $D-r$.

Finally, for $i<a$ one has
$$
             T^i x\ge2^{\sigma(a-i)}(z-C)
$$
by the record inequality and (4). For $H>C/(1-2^{-\sigma})$
this is greater than $z\ge H$. All skipped ordinary states exceed
their predecessors. This proves the assertions about shifting
future labels and completes the proof.

## 5. A finite depth at a fixed height

There is also a positive approximation without the coefficients
of (6), for *any* integer depth $h\ge2$. Keep only $D-h<u\le D$
in (1), check the next record through $16h$ as explained there,
and use LR (3) with $k=\min(b,h)$ and $S_k\le20h$. Then
$$
 \begin{aligned}
   \sum|P-\widehat P_h|&\ll_B h^{-B},\\
   \sum_{c_1a+c_2b+q(z)=l}|P-\widehat P_h|
            &\ll_B\Lambda h^{-B}/\sqrt{1+D}                    \tag{12}
 \end{aligned}
$$
for every $B>0$, with the same coefficient convention. In
particular $h$ does not have to be bounded by $\log_2(NH/A)$.

To see this, discard $u\le D-h$ by the exponential strip bound
for $Q_0$ and (11), at the costs in (12). On the retained set
replace the sum in (8) by the part $k\le h$, keeping *all*
totals initially. By telescoping this is the convolution from
depth $\min(b,h)$, giving exactly LR (3) without its total cutoff.
The removed terms with $k>h$ have the pointwise bound (11)
with the time factor replaced by $O_{B,L}(h^{-B}(1+a)^{-1/2})$.
For $s\le a/2$ use (9) at order zero with shift $k\le s$ and
then (5) with extra powers since $s\ge k>h$. For $s>a/2$ use
(5) with extra powers of both $1+a$ and $h$. To impose the
cutoff at depth $k=\min(b,h)$, the omitted prefix densities
at $s>20h$ are bounded by $6^k(4/3)^{-s}$, summably with any
power of $1+s$ and exponentially small in $h$ even summed over
$k\le h$. The same pointwise estimate applies. Summing as in
§4 proves (12). Keeping $L(z)>16h$ with the exact acceptance
rule is essential at fixed small $H$.

The leading term (7), the restriction $w>\omega(z)$ and the
finite-depth rule are used to obtain a rational approximation
after averaging the clocks in [The integrated record law](rational-restart.md).

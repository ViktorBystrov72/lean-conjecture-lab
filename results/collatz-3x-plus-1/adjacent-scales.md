# Adjacent comparisons and the Euclidean algorithm for a rotation

This note uses the uniform interval estimate and the finite set of
powers of two from [the two-row argument](two-row-scales.md), §§1, 3, 5.
It counts dyadic scales of periods for which some rotation of a
Collatz exponent word has few mismatches. It also bounds the order
of a shift effectively by its mismatch count. For adjacent segments
the cost at the real place starts from just one input.

Write $\alpha=\log_2 3$, $\beta=\alpha-1$. For an integer $s\ge0$ set
$$
 \begin{gathered}
     r=s+1,\qquad b=4,\qquad N=2^{12}r^2 4^r,\qquad
     D_4(s)=2^{128N(r^2+\lceil\log_2 N\rceil)},\\
     A_*=2^{12Nr},\qquad n_0=A_*^2,\qquad
     \omega=1/(2^{22}br^2).
 \end{gathered}                                                \tag{1}
$$

**Theorem.** Let $q$ be the least odd period of a primitive positive
integer Collatz cycle with a nonidentity rotation of its cyclic
exponent word at Hamming distance at most $S$. Across all such cycles
the number of distinct indices $\lfloor\log_2 q\rfloor$ is at most
$$
              E(S)=(S+4)D_4(S).
                                                               \tag{2}
$$
In particular $\log_2\log_2 E(S)=2S+O(\log(S+2))$. For an integer $J$
large enough, put $u=\log_2\log_2 J$. Among $1\le j\le J$, at most
$\sqrt J$ indices admit even one cycle with $2^j\le q<2^{j+1}$ and
a nonidentity shift with at most $\lfloor(u-6\log_2 u)/2\rfloor$
mismatches. This counts the exceptional indices without locating
them. It does not give an effective growing bound at every period.

For a half-turn the count improves to
$2D_4(\lfloor S/2\rfloor)$, with double logarithm
$S+O(\log(S+2))$.

**Order bound.** For every shift $0<h<q$ with $S$ mismatches,
$$
         \log_2\left(\frac q{\gcd(q,h)}\right)
                          \le 4(S+16)(D_4(S)+1).
$$
In particular $S\ge(1/2-o(1))\log_2\log_2\log_2(q/\gcd(q,h))$
as the order tends to infinity. The proof of the order bound
uses only an upper bound on the number of possible scales.

## 1. A local estimate for consecutive segments

Take $2n$ odd steps on positive integers,
$$
             2^{e_i}X_{i+1}=3X_i+1,\qquad e_i\ge1,\quad 0\le i<2n ,
$$
with all $X_i$ odd. Assume the inputs $X_i$, $0\le i<n$, are
distinct, and the inputs $X_{n+i}$, $0\le i<n$, are distinct.
Also assume $X_i\ne X_{n+i}$ at every $0\le i<n$. Cross-row
coincidences at different indices are allowed.

**Lemma.** Among all such segments with
$$
   \#\{0\le i<n:e_i\ne e_{n+i}\}\le s,\qquad
                           \log_2 X_0\le n/256,                \tag{3}
$$
the number of distinct $\lfloor\log_2 n\rfloor$ is at most $D_4(s)$.

**Proof.** Suppose $n\ge n_0$. Write $H_i=\log_2 X_i$ and
$P_i=\sum_{k<i}e_k$, with $P_0=0$. For $0\le i<j\le2n$,
$$
       H_j-H_i=\alpha(j-i)-P_j+P_i+
                       \sum_{k=i}^{j-1}\log_2(1+1/(3X_k))
                 \le\beta(j-i)+4\log_2(n+1).                 \tag{4}
$$
The correction is bounded separately in the two rows by distinctness.
In particular $H_i\le2n$ and $P_i\le4n$ throughout.

### Choosing times on a circle

There are at most $r$ maximal nonempty matching runs $[a_i,f_i)$
in $[0,n)$. Discard runs of length less than $32r\omega n$.
The omitted length including mismatches is at most $33r^2\omega n$.
For each remaining run put
$$
  \sigma_i=a_i-v_3(X_{n+a_i}-X_{a_i}),\qquad
             v_3(X_{n+t}-X_t)=t-\sigma_i\quad(a_i\le t<f_i).
                                                               \tag{5}
$$
This follows by subtraction at each matching step. Project
$[\sigma_i,f_i)$ to the circle of circumference $n$. The images
cover a set of length at least $n-33r^2\omega n$, since each
contains the original run.

Join indices when their $\sigma$ values have circular distance at
most $\omega n$. In each connected component keep one index maximizing
$f_i-\sigma_i$. Every start in the component lies within circular
distance $r\omega n$ of the retained start. On lifting to the line
with these starts that close, the union in this component lies in
the retained interval enlarged by $r\omega n$ at both ends, then
projected back to the circle. Hence the total loss of covered length
is at most $2r^2\omega n$.

Choose an integer $t_i$ in the final $\lfloor16r\omega n\rfloor$
positions of each retained run, with circular distance at least
$\omega n$ from every retained $\sigma_j$, from zero and from each
previous choice. Each forbidden arc removes at most $2\omega n+2$
integers and there are at most $2r$ such arcs at any step.
List the chosen times as $t_1<\cdots<t_m$. All $2m$ numbers
$t_i,\sigma_i$ are pairwise separated modulo $n$ by at least
$\omega n$. In particular $t_i\ge1$ and $3\nmid X_{t_i}X_{n+t_i}$.
The sum of lengths is at least the length of the union of the
projected intervals. Subtracting the unused tails gives
$$
                   \sum_{i=1}^m(t_i-\sigma_i)
                                    \ge(1-51r^2\omega)n .      \tag{6}
$$

### The vector and the three systems

Use the powers of two from §3 of the two-row argument with
$d_i=P_{n+t_i}-P_{t_i}>0$ padded by zeros to $r$ entries, and $b=4$.
In particular we have $a,A$ with $A=2^{5N}a\le A_*$, and a set
$U$ of at most $4^r$ representatives of classes of diameter at most
$a$ and separation greater than $A$. For each $i$ at least
$3|U|/4$ representatives $u$ have a partner $u'\in U$ with
$|u+d_i-u'|\le a$. The exponent $u+d_i-u'$ is an integer combination
of the $d_j$ with coefficients of absolute value at most $4$.

Put $K=128$. For $k=2,\ldots,K+1$, $u\in U$ and
$T=t_1,\ldots,t_m,n+t_1,\ldots,n+t_m$, take
$$
                     W_{k,T,u}=3^{kn-T}2^{P_T+u}X_T .
                                                               \tag{7}
$$
The dimension $2mK|U|$ is at most $N$. At 2 use coordinates. At
infinity, for each fixed $k,u$, take the first coordinate in time
order and then each current coordinate minus the preceding one.
At 3, for $2\le k\le K$ and each $u$ having a partner for $i$,
replace the indicated second-row coordinate by
$$
          W_{k+1,n+t_i,u}-2^{u+d_i-u'}W_{k,t_i,u'} .            \tag{8}
$$
Keep the other coordinates. The power of 3 is the same in both
terms because $(k+1)n-(n+t_i)=kn-t_i$. All systems have determinant
$\pm1$, by time order at infinity and by retaining the first row
at 3.

With coordinate forms each entry contributes $X_T$ to the three-place
product. For successive selected times $T'<T$ the real difference
divided by the current coordinate is
$$
  1-\prod_{T'\le j<T}(1+1/(3X_j))^{-1}
      \le 2n\,2^{-m_T},\qquad
      m_T=\min_{T'\le j<T}H_j .
$$
The ratio is positive and (4) gives
$H_T-m_T\le\beta(T-T')+4\log_2(n+1)$.
After summing, the base-two log cost per $k,u$ before (8) is at most
$H_0+2\beta n+12r\log_2(n+1)$. The replacement (8) at 3 gains
$3^{-(t_i-\sigma_i)}$ by (5). Thus for the final product $\Pi$,
$$
 \begin{aligned}
 \frac{\log_2\Pi}{nK|U|}
 &\le\frac1{256}+2\beta+\frac{12r\log_2(n+1)}n
      -\frac{127}{128}\frac34\alpha(1-51r^2\omega)\\
 &<-1/512 .                                                   \tag{9}
 \end{aligned}
$$
Indeed $\frac{381}{512}\alpha-2\beta=2-\frac{643}{512}\alpha
>1/128$ by $\alpha<1.585$, and the sum of the two error terms
$12r\log_2(n+1)/n$ and $51\alpha r^2\omega$ is below $1/1024$.

All the form values are nonzero integers, including (8) by factoring
out the common powers. Their absolute values are below $2^{3Nn}$
since $u\le12rn$, $P_T\le4n$, $H_T\le2n$ and $k\le129$.
Consequently (6) of the two-row argument holds, and (7) there
bounds the number of indices outside the distinguished subspaces
of the interval theorem.

### Excluding the distinguished spaces up to a second count

Inside such a subspace take the equation of height at most
$B=(\sqrt N\,2^{2a})^{4^N}$ supplied by §1 of the two-row argument.
Group first-row coordinates at level $k$ under $j=k$ and second-row
coordinates at level $k$ under $j=k-1$. Write
$X_{n+t_i}=X_{t_i}+(X_{n+t_i}-X_{t_i})$. The equation then reads
$$
  \sum_{j=1}^{K+1}\sum_i3^{jn-t_i}
      \left(U_{j,i}X_{t_i}+V_{j,i}(X_{n+t_i}-X_{t_i})\right)=0 . \tag{10}
$$
At $j=1$ the first-row contribution is absent, and at $j=K+1$
the second-row contribution is absent. Both cases fit (10).

For fixed $j,i$ the powers of two in the coefficients have exponents
in $P_{t_i}+V^+$ with $V^+$ as in §3 of the two-row argument.
Thus §5 there applies unchanged to each pair of lists. Group by
the translated classes, extract a least power in each class and
discard zero coefficients. The resulting lists have terms $b_l2^{e_l}$
with $0<|b_l|\le NB2^a<2^{A-1}$, $e_l\le(12r+4)n$ and
$|e_l-e_{l'}|>A$ for distinct entries of one list. Each nonempty
subsum has a unique least 2-adic order. At least one list is
nonempty by looking first for a nonzero coefficient in the second
row and then, if necessary, in the first.

The base orders $jn-t_i$ and $jn-\sigma_i$ in (10) are pairwise
separated by at least $\omega n$. For different residues use the
circular separation. For the same residue the distinct levels
differ by at least $n$. By (5), cancellation in (10) therefore
requires a nonempty list with 3-adic order at least $\omega n/2$.
This is precisely the situation of (18) in the two-row proof.
The same second application of the interval theorem works with
the bound $(12r+4)n$ for $e_l$, since $12r+4<N$. Its distinguished
space is impossible by the nonvanishing of every nonempty subsum.
The two counts together with the $24Nr$ small indices are bounded
by $D_4(s)$ as in that proof. This proves the lemma.

## 2. Inducing the rotation on shorter prefixes

Start the cycle at its least odd input $X_0$. Write $M=\log_2 X_0$.
By the [uniform logarithm bound](approximations.md) and the cycle
product, $M\le18+16\log_2 q$, as in §6 of the two-row argument.
Let $0<h<q$ be a shift at distance at most $S$.

For $a,b\ge1$ with $a+b\le q$ put
$$
                  M(a,b)=\#\{0\le i<b:e_i\ne e_{i+a}\}.
$$
The initial sum $M(h,q-h)+M(q-h,h)$ is the cyclic mismatch
count. Whenever $b>a$,
$$
           M(a,b-a)+M(b-a,a)\le M(a,b)+M(b,a).                \tag{11}
$$
Indeed, for $0\le i<a$ compare $e_i$ to $e_{i+b-a}$ through
$e_{i+b}$. The two comparisons use $M(b,a)$ and the part of
$M(a,b)$ at indices $b-a\le j<b$. The other part is $M(a,b-a)$.
Thus the sum never increases during the subtractive Euclidean
algorithm, including swaps. In particular for every sorted pair
$a\le b$ reached, the adjacent segments of length $a$ have at most
$S$ mismatches, since $M(a,a)\le M(a,b)$.

There is a useful elementary bound for each such pair,
$$
                           b\le2^{S+1}(a+M).                  \tag{12}
$$
In fact each odd step increases the ordinary binary logarithm by
at most one. In the two segments compared by $M(a,b)$, cut just
after each mismatch. A piece of length $l$ starting at offset $v$
has matching exponents except possibly the last one. The two
affine expansions have the same additive term even at the last
step. Hence $X_{a+v}-X_v$ is divisible by $2^l$, by subtraction
and coprimality with $3^l$. It is nonzero by primitivity, so
$l\le M+a+v$. Iterating $v'\le2v+a+M$ from zero through at most
$S+1$ pieces gives (12).

## 3. Period scales and the order of the shift

For the period count use the initial sorted pair with
$a=\min(h,q-h)$. With the parameters (1) at $s=S$, for
$q\ge n_0$ we have
$$
          a\ge q/2^{S+2}-M\ge256M,\qquad
          a\ge q/2^{S+2}.
$$
For the second inequality on $a$ use
$q\le(2^{S+1}+1)a+2^{S+1}M$ and $a\ge256M$.
The first line uses $M\le18+16\log_2 q\le50\sqrt q$ and
$\sqrt q\ge2^{12Nr}$. Thus the local lemma applies to $n=a$.
Each index of $a$ gives at most $S+3$ indices of $q$. Adding
$24Nr$ indices below $n_0$ proves (2). For $h=q/2$ the two
parts of the cyclic mismatch count are equal. Use the local
lemma with $s=\lfloor S/2\rfloor$ and its corresponding $n_0$.
For $q\ge n_0$, $q/2\ge256M$ and the index of $q$ is the
index of $q/2$ plus one. This proves the half-turn assertion.
The rarity estimate follows from $\log_2 D_4(S)=O((S+1)^4 4^{S+1})$.

For the order estimate keep the initial shorter length and then
the successive positive remainders of the division algorithm,
ending at $g=\gcd(q,h)$. Each occurs as the smaller member of
a pair reached in (11). Every consecutive pair of different
lengths in this list occurs together in sorted order after the
appropriate subtractions. If a division is exact, the smaller
length before that division is already $g$.

Write $R=q/g$. Retain just the distinct dyadic indices of list
members at least $256M$. There are at most $D_4(S)$ by the local
lemma, since both segments lie inside the lap. With $a\le b$,
(12) gives $b+M\le 2^{S+2}(a+M)$ and for the initial pair
$q+M\le2^{S+2}(a+M)$. Within each retained index the ratio of
largest to smallest value of length plus $M$ is at most two.
After the final retained index either the list ends at $g$ or
the next length is less than $256M$. These statements also
cover an empty retained list. Consequently
$$
        q\le 2^{(S+3)(D_4(S)+1)}(g+257M).                    \tag{13}
$$
Since $\log_2 g\le g$ for integral $g\ge1$,
$M/g\le34+16\log_2 R$. On dividing (13) by $g$ and writing
$z=\log_2 R\ge1$ we get
$$
                  z\le (S+3)(D_4(S)+1)+14+\log_2 z .
$$
Use $\log_2 z\le z/2+1$ for $z\ge1$. This proves the stated order
bound, including its asymptotic consequence.

## Sources

* [The two-row interval estimate](two-row-scales.md) gives (6),
  (7) and the subspace argument invoked in §1. The published
  input is J.-H. Evertse and R. G. Ferretti,
  [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4),
  Annals of Mathematics **177** (2013), Theorem 2.3, Lemma 15.3
  and Proposition 17.5.
* The [adjacent-segment argument](rotation-finiteness.md) gives
  a qualitative estimate using the Subspace Theorem. The
  [two-logarithm inequality](approximations.md) controls $M$.
* The [rotation-distance question](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/questions/rotation-distance-growth.md)
  in the AI-assisted Armstrong notebook asks for growth in the
  period even at bounded order. The effective statement here is
  in terms of the order of the particular shift. This is a paper
  proof pending independent review.

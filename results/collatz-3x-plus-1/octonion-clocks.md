# Two bracketings of an octonion product along a Collatz orbit

The map is $T(2a)=a$, $T(2a+1)=3a+2$. Write $w_i=T^i x\bmod2$.
For a first visit to 1 after $t$ shortcuts, put $d=\sum_{i<t}w_i$.
Both integers are observed throughout. The ordinary time is $t+d$.
The argument below uses the elementary cancellation part of
[Ordered products](ordered-products.md), abbreviated OP.
It does not use the adjacent synchronization theorem.

## 1. An observable that detects parentheses

Index the seven imaginary unit vectors of a standard octonion basis
by $0,\ldots,6$, in any order. Denote them by $e_0,\ldots,e_6$,
with **1** reserved for the real unit. At an odd input at time $i$
record $e_{i\bmod 7}$, omitting even inputs. For the resulting list
$q_1,\dots,q_d$, form
$$
 R=q_1(q_2(\cdots(q_d\,1)\cdots)),\qquad
 L=((\cdots((1\,q_1)q_2)\cdots)q_d).
$$
Both are signed basis units. A rule using just two fixed octonions
could not distinguish the two bracketings, by alternativity and
Artin's theorem. Here the time modulo seven supplies several generators.

**Theorem.** Let $\nu$ be the following law on ordered pairs $(R,L)$.

* Each of $(1,1)$ and $(-1,-1)$ has mass $1/16$.
* For each imaginary unit $e_i$, each of the four pairs
  $(\pm e_i,\pm e_i)$ has mass $1/32$.
* All other pairs have mass zero.

Thus both marginal distributions are uniform on the sixteen signed units,
and $\nu(R\ne L)=7/16$. For any interval $I$ of $N$ positive integers,
let $n_{t,d,r}$ count first visits with the indicated clocks and input
residue $r\bmod h$ in $I$, and let $\mu_{t,d,r}$ be counting measure
on the corresponding pairs $(R,L)$. There are absolute $c,\delta>0$ with
$$
 \sum_{t,d,r}\|\mu_{t,d,r}-n_{t,d,r}\nu\|_1
      \ll N^{1-\delta},\qquad 1\le h\le N^c . \tag{1}
$$
Here $\|\cdot\|_1$ sums absolute masses. In particular if the number of
successes in the interval is $\gg N$, their proportion of disagreements
is $7/16+O(N^{-\delta})$. Equation (1) itself holds with no assumption
on the number of successes.

For each $\epsilon>0$ there are $c_\epsilon,\delta_\epsilon>0$ such
that on any **single** pair $t\ge(\log_2 3+\epsilon)d$, each interval
and each input class with $h\le e^{c_\epsilon d}$,
$$
 \|\mu_{t,d,r}-n_{t,d,r}\nu\|_1
       \ll_\epsilon \frac{2^t}{h\,3^d}e^{-\delta_\epsilon d}.
       \tag{2}
$$
One obtains an exponentially small error after normalization on the
full central sets $\mathcal D_d(b)$ of [Full clock law](full-clock-law.md),
including its small odd moduli, using the count (1) of that manuscript.
A very sparse individual pair need not have the limiting proportions.

## 2. A finite group consequence of OP

Suppose a finite group $G=\langle U,V\rangle$ has no irreducible
representation of dimension greater than one satisfying OP (1).
Use the chronological product with $U$ for zero and $V$ for one.
The analogues of (1) and (2) hold for the product, with reference
probability the uniform law on $U^{t-d}V^dG'$ and constants allowed
to depend on the fixed group and generators. They hold also after any
map depending on $t,d$ is applied to both laws.

Indeed decompose the regular representation into unitary irreducibles.
One-dimensional terms agree exactly on a coset. In higher dimension
averaging on $G'$ is zero, since its invariant subspace is $G$-invariant
and a representation factoring through the abelian quotient would have
dimension one. Apply OP (3) to each matrix entry, using a scalar test
that aligns its sums separately for each triple $(t,d,r)$. Finite Fourier
inversion proves the first assertion. Apply OP (16) for the second.
Pushing forward cannot increase the error.

Here are three sufficient conditions for exclusion of OP (1).

1. $G'$ has order divisible only by 2 and 3. The exceptional commutator
   $D=(VU)^{-1}UV$ in the representation would have nontrivial order
   prime to 6.
2. $G$ is nilpotent. In an exceptional image
   $D^{-1}U^{-1}DU=D^{-1/2}$ still generates $\langle D\rangle$.
   Inductively the nontrivial subgroup $\langle D\rangle$ survives
   every term of the lower central series, impossible in a quotient
   of a nilpotent group.
3. The two generators act by the same conjugation on an abelian
   normal subgroup containing $G'$. The required equality
   $D^{1/2}=D^{3/2}$ would imply $D=1$.

All powers with a half exponent in this paragraph refer to the cyclic
group of odd order in OP (1).

## 3. From the group to a nonassociative product

Let $P$ have elements $(s,v)\in\mathbb F_2\times\mathbb F_2^7$
with multiplication
$$
 (s,v)(t,w)=\left(s+t+\sum_{i\ge j}v_iw_j,\ v+w\right).
$$
Bilinearity makes this associative. Write $z=(1,0)$ and $a_i=(0,f_i)$
with $f_i$ the coordinate vectors. The relations
$z^2=1$, $z$ central, $a_i^2=z$ and $a_i a_j=z a_j a_i$ for $i\ne j$
are a presentation, since sorting gives at most the displayed number
of normal forms. Hence $a_i\mapsto a_{i+1\bmod 7}$ and $z\mapsto z$
define an automorphism of order seven. It includes the sign required
to put a permuted monomial back in order.

Adjoin an element $S$ of order seven implementing this automorphism
by $S a_i S^{-1}=a_{i+1\bmod7}$, forming $G=P\rtimes C_7$.
Take $U=S$, $V=a_0 S$. They generate $G$. The commutator subgroup is
$$
 G'=\{(s,v)\in P:\textstyle\sum_i v_i=0\text{ in }\mathbb F_2\}.
$$
Indeed the quotient by this subgroup is abelian. Conversely commutators
give $z$ and $a_{i+1}a_i^{-1}$, whose vector coordinates span the even
subspace. The product along the word is
$$
  \left(\prod_{0\le i<t:\,w_i=1} a_{i\bmod7}\right)S^t.
$$
Removing $S^t$ on the right leaves a signed monomial. By §2 its reference
law has $v$ uniform with $\sum_i v_i=d\bmod2$ and an independent uniform
sign. We need no octonion action of the shift $S$.

Represent $a_i$ by the real linear operator $A_i:x\mapsto e_i x$
on the octonions and $z$ by $-I$. Alternativity gives $A_i^2=-I$.
Polarizing the same identity gives $A_iA_j+A_jA_i=0$ for $i\ne j$.
The representation need not be faithful. Applying the ordered operator
product to 1 gives exactly $R$ with the stated parentheses.

Assign to $e_i$ its distinct nonzero index $u_i\in\mathbb F_2^3$ in
a Cayley–Dickson table. Unsigned multiplication adds these indices,
with 0 for the real unit. Thus the unsigned result has index
$u=\sum_i v_i u_i$ for either bracketing. The map
$v\mapsto(\sum_i v_i,u)$ has rank four. Indeed no nonzero linear
functional on $\mathbb F_2^3$ is constant on all seven nonzero vectors.
For each prescribed parity, $u$ is uniform and has eight preimages.
The sign of $R$ is fair conditional on $v$.

## 4. When do the two answers disagree?

Let $k$ be the number of ones of $v$, and let $R_{\rm rev}$ denote the
right-associated answer for the reversed list. Reversing the operator
product costs one minus sign for each pair of distinct generators.
With $n_i$ occurrences of $e_i$ the parity of that number is
$\sum_{i<j}n_i n_j\equiv\binom k2\bmod2$. Octonion conjugation
reverses a product, preserving the indicated reversed bracketing.
It follows that
$$
 L=(-1)^d\overline{R_{\rm rev}}
   =(-1)^{\,d+\binom k2+{\bf1}_{u\ne0}}R . \tag{3}
$$
This exhibits $(R,L)$ as a function of the group product and the clocks.

For $k=0,7$ we have $u=0$, since the sum of all seven nonzero vectors
is zero. For $k=1,2,5,6$ we have $u\ne0$. In all six cases (3) gives
agreement. At $k=3,4$ the answers disagree exactly for $u\ne0$.
Among the 35 triples exactly seven sum to zero, since each pair belongs
to one such triple and each triple contains three pairs. Taking complements
does not change $u$. For either parity of $d$ this gives 28 disagreements
out of 64 vectors, equally divided among the seven nonzero indices by
the transitivity of $\mathrm{GL}(3,2)$. Consequently for each nonzero
$u$ exactly four of its eight preimages give disagreement. Together with
the independent sign this proves the stated joint law and (1)–(2).
The use of parentheses is essential to the statistic in (3).

## 5. Other finite observables

The same bounds apply in the following examples, always relative to
the indicated finite law at fixed counts.

* For $U=i,V=j$ in the quaternion group, sorting the product into
  $i^{t-d}j^d$ costs the sign $(-1)^{\#10}$, where $\#10$ counts
  all ordered pairs of positions with a one before a zero. The
  commutator subgroup is $\{1,-1\}$, so that sign is fair.
* For fixed $m,r\ge1$ the counts of odd inputs in the $r$ position
  classes modulo $r$, reduced modulo $m$, are uniform over the vectors
  with sum $d\bmod m$. Use a cyclic shift $P$ on
  $A=(\mathbb Z/m)^r$ with $U=(0,P)$, $V=(f_0,P)$ in
  $A\rtimes\langle P\rangle$. The conjugations agree on $A$.
  The commutator subgroup $(P-I)A$ consists of the vectors with zero
  sum, generated by successive differences.
* On $A=(\mathbb Z/m)^{r+1}$ instead use $P=I+J$, where
  $J f_i=f_{i+1}$ for $i<r$ and $J f_r=0$. The vectors $P^i f_0$
  generate $A$ by triangularity. Here $(P-I)A$ consists of all vectors
  with zero initial coordinate. Since $P^i f_0=\sum_{j=0}^r\binom ij f_j$,
  the $r$ quantities $\sum_{i<t}\binom ij w_i\bmod m$, $1\le j\le r$,
  are jointly uniform. This proof treats fixed moduli. For varying
  moduli see [Polynomial positions](polynomial-positions.md).
* In the noncommutative polynomial ring over $\mathbb Z/m$, truncate
  at degrees greater than $r$ and let $\mathfrak a$ be the ideal of
  positive-degree terms. The group generated by $1+X_0,1+X_1$
  inside $1+\mathfrak a$ is finite nilpotent, since commutators of
  degrees at least $a,b$ have degree at least $a+b$ after subtracting
  1. Coefficients of the product count subsequences, with gaps allowed,
  of each type of length at most $r$ modulo $m$. Their reference law
  is the image of the uniform coset law. Relations among the counts
  may prevent independence.

These are word statistics. They do not decide whether any given orbit
terminates. For the algebraic obstruction to representing the affine
branches themselves in a small algebra see [Algebraic rank](algebra-rank.md).
For linearly many simultaneous binary tests see [Hidden parities](hidden-parities.md).

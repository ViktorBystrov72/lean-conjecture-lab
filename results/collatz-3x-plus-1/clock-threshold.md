# The threshold for congruences of the two Collatz clocks

For the shortcut map $T(2i)=i$, $T(2i+1)=3i+2$, a successful input $x$
reaches 1 for the first time after $t$ shortcuts including $d$ odd inputs.
The ordinary first-arrival time is $t+d$. We count all $1\le x\le N$,
giving a contribution of zero to unsuccessful starts. Write $\mu_N(A)$ for
the number with $(t,d)\in A$ divided by $N$, and $p_N=\mu_N(\mathbb N^2)$.

Use
$$
 \ell=\log_2 N,\qquad K=\sqrt{\ell},\qquad \gamma=\log_2 3,\qquad
 \alpha=\gamma^{-1}=\log_3 2,\qquad \lambda=2-\gamma .
$$
Take $N\ge2$. Let $\Gamma\subseteq\mathbb Z^2$ be any sublattice of finite index
$M$, allowed to change with $N$. It represents any finite set of simultaneous
linear congruences, with a cell for each attainable joint value.
Let $\pi_{N,\Gamma}$ be the measure of mass $p_N$ on $\mathbb Z^2/\Gamma$
given by the two clocks. Let $U_\Gamma$ denote uniform probability there.
Write $\Gamma^*=\{\xi\in\mathbb R^2:\xi\cdot v\in\mathbb Z\ \forall v\in\Gamma\}$.

Define the scale
$$
 s=s(N,\Gamma)=
 \min_{0\ne\xi\in\Gamma^*}
 \sqrt{K^2(\xi_1+\alpha\xi_2)^2+\xi_2^2}.
 \tag{1}
$$
The minimum includes nonzero integer vectors. Their minimum length in (1)
tends to infinity.

## 1. Results and proof dependencies

**Finite upper bounds.** Uniformly over $\Gamma$ and over lower sets $L$
of clock pairs,
$$
 \max_{c\in\mathbb Z^2/\Gamma}|M\mu_N(L\cap c)-\mu_N(L)|\ll 1/s
 \qquad(s\ge100), \tag{2}
$$
$$
 \max_c\mu_N(c)\ll \frac1M+\frac1{Ms}+\frac1K
 \qquad(s>0). \tag{3}
$$
A lower set retains membership when either nonnegative coordinate decreases.
The constants are absolute. Sections 2 and 3 use elementary planar geometry
and the finite [packing and transfer inequalities](clock-packing.md).
The latter and the synchronization input have Lean proofs.
The lattice arguments here are paper proofs. No statistical limit theorem
or lower density hypothesis enters (2) or (3).

**Sharpness and converse.** With the analytic inputs stated in §4, the
right side in (3) also gives a lower bound up to an absolute factor.
For every sequence of lattices the following three statements are equivalent.

1. $s(N,\Gamma)\to\infty$.
2. $\sup_L\max_c|M\mu_N(L\cap c)-\mu_N(L)|\to0$.
3. $\|\pi_{N,\Gamma}-p_N U_\Gamma\|_{\rm TV}\to0$.

Total variation for measures of equal mass is half the $\ell^1$ distance.
Only the implication from 3 to 1 needs the analytic inputs. The necessity
argument at the transition uses singularity of the terminal correction law.
If $s\to0$, total variation is $p_N-o(1)$. Section 6 gives a uniform
limiting formula valid also when $s$ remains of constant order. It need
not depend only on $s$.

These analytic inputs are from research manuscripts in this project.
We state exactly where each enters. The argument does not establish those
inputs anew and does not assert universal convergence of Collatz orbits.

### Two examples

For $\Gamma=m\mathbb Z^2$ put
$$
 D_K=\min_{q\ge1,\ a\in\mathbb Z}\big(q+K|q\alpha-a|\big).
$$
Then $s\asymp D_K/m$ and the criterion is precisely $m=o(D_K)$.
In particular the maximum mass of a single pair satisfies
$$
 \max_{r,u}\mu_N\{t\equiv r,\ d\equiv u\pmod m\}
 \asymp \frac1{m^2}+\frac1{mD_K}+\frac1K. \tag{4}
$$
The upper side of (4) is unconditional on the analytic inputs.

For the ordinary time alone, $t+d\bmod m$, the criterion is
$$
 \frac K m\to\infty,\qquad
 \frac K m\left\|\frac{hm}{1+\gamma}\right\|_{\mathbb R/\mathbb Z}
      \to\infty\quad\text{for every fixed integer }h\ge1. \tag{5}
$$
For $t$ replace $1/(1+\gamma)$ by $1/\gamma$. For $d$ replace it by
$\gamma$. The distinction between typical moduli and exceptional resonant
ones is described in §7.

## 2. A planar lattice in clock coordinates

Use the linear map
$$
 B(p,q)=(p/K,\alpha p-q),\quad
 \Lambda=B\Gamma,\qquad d_\Lambda=\operatorname{covol}(\Lambda)=M/K .
$$
The Euclidean length of a shortest nonzero vector of $\Lambda^*=B^{-T}\Gamma^*$
is (1), since $B^{-T}\xi=(K(\xi_1+\alpha\xi_2),-\xi_2)$.
In dimension two rotation through a right angle followed by division by
$d_\Lambda$ takes a lattice onto its dual. This follows by applying the
operation to a basis and pairing with the old basis. Thus the shortest
length of $\Lambda$ is $a=d_\Lambda s$.

Choose a shortest vector $v$ of $\Lambda$ and extend it to an integer
basis $v,w$ of $\Lambda$. This is possible because a shortest vector is
primitive, so its coefficients in any basis have greatest common divisor one.
Subtract a multiple of $v$ from $w$ so that the parallel component of $w$
has length at most $a/2$. Its perpendicular component has length
$d_\Lambda/a=1/s$. Since $|w|\ge a$,
$$
 a\le 2/(\sqrt3\,s),\qquad |w|\le 2/(\sqrt3\,s).
$$
Every point of a centered half-open fundamental parallelogram has norm at
most $(|v|+|w|)/2<2/s$. In particular every translate of $\Lambda$
has a point within $2/s$ of any specified point of the plane.

Here are two counting consequences.

* In a rectangle of sides $u,v'$ the number of points of a translate of
  $\Lambda$ is at most $(u+4/s)(v'+4/s)/d_\Lambda$, by disjoint translated
  fundamental cells.
* The number in a unit square is at most
  $(1+2s)(1+2/a)$. Indeed the rows parallel to a shortest vector
  are separated by $1/s$, and on each row successive lattice points
  are separated by $a$. In particular the count is
  $\ll1+1/d_\Lambda+1/(d_\Lambda s)$. In expanding the product use
  $a s\le2/\sqrt3$ to absorb the term $s$ into a constant times $1/a$.

## 3. Finite estimates

Write $q_j=\lfloor\alpha j\rfloor$ and
$A[j]=\{(t,d):(t+j,d+q_j)\in A\}$.
For any clock test $A$ suppose that
$$
 \#\{0\le j\le P:(t+j,d+q_j)\in A\}\le R
 \qquad(t,d\ge0).
$$
By [the integer-copy transfer](clock-packing.md#3-keeping-the-mass-that-survives-a-finite-translation),
$$
 \mu_N(A)\le 3^{\alpha P-q_P}\mu_N(A[P])+12 R E_N/N,
 \qquad E_N/N\ll1/K. \tag{6}
$$
Here $E_N$ is the number of adjacent changes of the first-arrival label
including nonarrival. The same bound holds at every shorter horizon.
Averaging them and using $\sum_{j=0}^P\mu_N(A[j])\le R$ gives
$$
 \mu_N(A)\le3R/(P+1)+12R E_N/N . \tag{7}
$$

For (2), fix two cells $c,c'$ and take $A=L\cap c$.
Find a point $B(P,Q)$ of the translate $B(c-c')$ within $2/s$ of
$(3/s,3/s)$. Its coordinates obey
$$
 0<P/K\le5/s,\qquad 0<\alpha P-Q\le5/s<1.
$$
Thus $P,Q$ are nonnegative integers and $Q=q_P$.
Since $L$ is lower, $A[P]\subseteq L\cap c'$.
For each pair $t,d$, the relevant points $B(j,q_j)$ in (6)
are in one translate of $\Lambda$ and the rectangle $[0,5/s]\times[0,1]$.
The first counting bound gives $R\ll K/(Ms)$. Also
$3^{\alpha P-Q}\le1+C/s$. Hence
$$
 \mu_N(L\cap c)\le(1+C/s)\mu_N(L\cap c')+C/(Ms).
$$
Averaging in $c'$ gives the upper side of (2). Average the reversed
inequality and use $\mu_N(L)\le1$ for the lower side.

For (3), take $P=\lfloor K\rfloor$ and $A=c$.
The relevant points lie in the unit square, so the second counting bound
allows $R\ll1+K/M+K/(Ms)$. Formula (7) proves (3).
Summing (2) over any subset of the cells proves implication 1 to 3,
also with any lower-set restriction.

## 4. The analytic input and the limiting law on the plane

The rest of the argument uses the following parts of the companion
research manuscripts. They are stated as inputs here to separate the
scope of the converse from the finite estimates.

* [Integer clocks](integer-clocks.md), abbreviated IC, Theorem 1 with
  target 4 and no congruences, gives a positive coefficient $h(4)$
  and an atomless law $F_4$ for the normalized terminal correction,
  uniformly for $|t-2d|=O(\sqrt d)$. The first-visit reduction is
  $A(t-2,d,4)$ in IC. Its final two shortcuts are $4,2,1$.
* [Carry graph](carry-graph.md), abbreviated CG, (1) and §6,
  gives tightness of $(t-2\ell/\lambda)/K$ on successful inputs,
  with exceptional mass divided by $N$. To switch from bit length to
  $\ell$, discard $x<2^{-A}N$ at cost at most $2^{-A}$, and then let
  $A$ grow.
* [All dates](all-dates.md), §15.2, proves that $F_4$ is singular.
  This last property is only used to exclude exact cancellation of
  all harmonics in §5. See also the conditional results of
  [rStation 175](https://rstation.ai/problems/collatz/papers/175).

The [finite first-visit bound](residue.md) in the project gives
$1/2<x3^d/2^t\le1$. Let $B_4$ have law $F_4$ and put $V=1-B_4/4$.
Thus $V\in[1/2,1]$ in the limiting law. Define
$$
 t_*=2\ell/\lambda,\quad z=(t-t_*)/K,\quad
 r=t-\gamma d-\ell,\quad y=\alpha r,\quad
 W(r)=2^r\Pr(V\le2^{-r}).
$$
The function $W$ is continuous, equal to $2^r$ for $r\le0$, and zero for
$r\ge1$. Define the integrable density of a finite measure
$$
 f(z,y)=\frac{h(4)\sqrt\lambda}{4\sqrt\pi}
    \exp\!\left(-\frac{\lambda^3 z^2}{4\gamma^2}\right)W(y/\alpha).
 \tag{8}
$$

**Local calculation.** Uniformly for $(z,y)$ in a fixed compact set, the mass
of a single pair $(t,d)$ among all $x\le N$ is
$$
 \frac{1}{K}\big(f(z,y)+o(1)\big). \tag{9}
$$
Indeed, $d=\ell/\lambda+K z/\gamma-r/\gamma$, and
$t-2d=-(\lambda/\gamma)Kz+2r/\gamma$. For a path ending at 4 at time $t-2$
the normalized real correction is $4-4x3^d/2^t$. The cutoff $x\le N$
is exactly $x3^d/2^t\le2^{-r}$. By IC the mass is
$$
 \frac{h(4)}{N3^d}\binom{t-2}{d}\big(\Pr(V\le2^{-r})+o(1)\big).
$$
Stirling's formula on the central band gives (9), since
$2^{t-2}/(N3^d)=2^r/4$ and the exponent is
$-(t-2-2d)^2/(4d)+o(1)$.

**Passage from lattice points to a density.**
The points $(z,y)$ form the translated lattice
$B\mathbb Z^2-(t_*/K,\alpha\ell)$.
Its fundamental area is $1/K$, and it admits centered fundamental
parallelograms with diameter tending to zero. Indeed, the minimum in (1)
for $\Gamma=\mathbb Z^2$ tends to infinity. A bounded sequence of
nonzero integer vectors in these scaled dual coordinates would have
bounded second coordinates and then bounded first coordinates in the
original lattice. A constant subsequence would contradict irrationality
of $\alpha$. Apply §2.

Spread each point mass uniformly over its translated fundamental cell
and give zero mass to pairs with negative coordinates. Denote the resulting
density by $f_N$. On compact sets (9) and uniform continuity give
uniform convergence to $f$. The mass with $r<-A$ is at most $2^{-A}$,
since it requires $x<2^{-A}N$. The mass with $r\ge1$ is zero, and
tightness in $z$ is precisely the CG input. The vanishing diameters
preserve tightness after spreading. Consequently
$$
 \|f_N-f\|_{L^1(\mathbb R^2)}\to0,\qquad
 p_N\longrightarrow p=\iint f=
 \frac{h(4)}{2\log(4/3)}\mathbb E(V^{-1})>0. \tag{10}
$$
This agrees with IC (35). The point masses themselves converge weakly
to $f(z,y)\,dz\,dy$ because the displacement in spreading tends uniformly
to zero.

**Independent coordinates.** Normalize (8) by $p$. Its first coordinate
$Z$ is a nondegenerate centered Gaussian. Its second coordinate is
$$
 Y=\alpha(\log_2 U-\log_2 V_*),
$$
where $U$ is uniform on $(0,1)$, $V_*$ has law
$v^{-1}\Pr(V\in dv)/\mathbb E(V^{-1})$, and $U,V_*,Z$ are independent.
Indeed conditional on $V_*=v$, $\log_2(U/v)$ has density
$(\log2)\,v\,2^r{\bf1}_{v\le2^{-r}}$. Averaging gives $W$ up to normalization.

## 5. The converse, including the transition scale

### The largest cell and collapse for small s

Here it suffices that a bounded square in $(z,y)$ carries a fixed positive
mass for all large $N$. This already follows from the local estimate (9)
near $(0,0)$ and the small fundamental cells. It does not require the
tightness or singularity inputs.

Fix such a square. It contains $O(K)$ points of the translated base
lattice. This follows by counting disjoint cells of area $1/K$ in a fixed
enlargement, or by allowing $O(K)$ values of $t$ and $O(1)$ values of
$d$ for each. It also covers at most $M$ residue cells.

For a further bound, choose a shortest nonzero vector $\eta\in\Lambda^*$
of length $s$ and write $\xi=B^T\eta\in\Gamma^*$.
The character $w\mapsto e^{2\pi i\xi\cdot w}$ on
$\mathbb Z^2/\Gamma$ has a finite order $b$, possibly one.
Its values are exactly the $b$th roots of unity, each on $M/b$ cells.
On our square the phase in turns varies by $O(s)$, including only a
constant translation of the origin. Hence at most $O(1+bs)$ roots occur.
Moreover $b\eta$ is a nonzero vector of the base dual lattice
$B^{-T}\mathbb Z^2$, of minimum length at least one for $K\ge1$.
This gives $bs\ge1$, even for an order-one character. Thus the square
meets $O(Ms)$ cells. Dividing its mass by the smallest of the three
upper bounds on the number of cells gives the lower side of (3).

If $s\to0$, fix any $\epsilon>0$ and use tightness from §4 to take a
fixed square carrying at least $p_N-\epsilon$ for all sufficiently large
$N$. Its uniform mass tends to zero by the same character count. Thus
the variation distance is $p_N-o(1)$.

### Why a bounded dual vector always obstructs uniformity

Suppose $s$ does not tend to infinity. Choose a subsequence on which it is
bounded and take shortest nonzero vectors $\eta_N$ there. On a further
subsequence $\eta_N\to(v,w)$, where either or both coordinates may vanish.
For each fixed integer $k\ne0$, the character
$$
 (t,d)\longmapsto \exp(2\pi i k\,\xi_N\cdot(t,d)),\qquad
 \xi_N=B^T\eta_N,
$$
is nontrivial on $\mathbb Z^2/\Gamma$ for all sufficiently large indices
of this subsequence. Otherwise $k\eta_N$ would be a nonzero bounded vector
of $B^{-T}\mathbb Z^2$, whose minimum length tends to infinity by §4.
This checks that the character survives reduction to the finite quotient.

Centering at $(t_*/K,\alpha\ell)$ changes the expectation by a unit complex
factor. Tightness and uniform convergence of the characters on compacta
give the following limit for its absolute value on the successful inputs,
with denominator $N$,
$$
 p\,\big|\mathbb E e^{2\pi i k v Z}\big|\,
    \big|\mathbb E e^{2\pi i k w Y}\big| . \tag{11}
$$
The Gaussian factor is strictly positive. If $w=0$, take $k=1$.
Otherwise the contribution from $U$ to the second factor is
$|1+2\pi i k w\alpha/\log2|^{-1}>0$.
The law of $-w\alpha\log_2 V_*$ is singular. Weighting by $V^{-1}$
does not change the carrying null set, and the displayed map is Lipschitz
on $[1/2,1]$. Reduction modulo one still carries a null set to a null set,
by splitting into integer translates of the unit interval.
This circle law cannot be Haar. Some nonzero integer Fourier coefficient
is therefore nonzero, by uniform approximation with trigonometric polynomials.
Choose that **fixed** $k$ for the subsequence. It has the nontriviality
property just proved. Thus (11) is positive while the uniform expectation
of the same character is zero. Their difference is at most twice the
variation distance, proving the necessity of $s\to\infty$.

In particular this argument covers every sequence on which $s$ stays
bounded, without assuming that it converges to a strictly positive limit.
On any such sequence the lower limit of the variation distance is positive,
since a subsequence tending to zero would contradict the argument.
The integer $k$ may depend on the limiting dual vector. A common choice
for all directions is unnecessary.

## 6. A formula valid at all lattice shapes

For any fundamental region $F$ of $\Lambda=B\Gamma$,
$$
 \boxed{\displaystyle
 \|\pi_{N,\Gamma}-p_N U_\Gamma\|_{\rm TV}
 =\frac12\int_F
 \left|\sum_{w\in\Lambda}f(x+w)-\frac p{d_\Lambda}\right|\,dx+o(1).
 } \tag{12}
$$
The error is uniform over all finite-index sublattices, including lattices
whose shortest dual vector oscillates or changes direction. This formula
uses the local and tightness inputs in §4. Singularity is unnecessary.

Indeed the fundamental cells used to spread the base lattice in §4
tile the plane. Under reduction modulo $\Lambda$ there is exactly one
such cell, up to null boundaries, for each element of
$B\mathbb Z^2/\Lambda$, with the same centering translation for all.
The periodization of $f_N$ is constant on each of these cells and its
integral on the cell is the corresponding residue mass. The constant
$p_N/d_\Lambda$ gives exactly $p_N/M$ there. Thus the formula with
$f_N,p_N$ is an identity. The $L^1$ norm cannot increase under
periodization. The difference of the two right sides is bounded by
$(\|f_N-f\|_1+|p_N-p|)/2$, which tends to zero independently of $\Gamma$.

If the dual lattices have bases converging to a nonsingular real basis,
the right side converges to the same integral for the limiting lattice.
This follows first for compactly supported continuous densities by pulling
back to a fixed unit square and using finitely many translates, then for $f$
by $L^1$ approximation. When the shortest dual vectors converge to a
nonzero vector $\eta$ and the shortest lengths of independent dual vectors
tend to infinity, the limit is the variation distance of the law of
$\eta\cdot(Z,Y)\bmod1$ from uniform probability, multiplied by $p$.
To see this, take a primitive shortest vector as the first vector of a dual
basis. In the corresponding unit-square coordinates the Fourier coefficients
of a periodized density are its Euclidean Fourier transform on dual vectors.
Approximate $f$ in $L^1$ by Schwartz functions with compactly supported
Fourier transform, using a smooth approximate identity with compactly
supported transform and a compact cutoff of $f$ before convolution.
For each such approximation only boundedly many multiples of the first
vector remain for all large $N$. Its coefficients converge to the corresponding
ones at the multiples of $\eta$. The resulting polynomial on the square
depends only on the first coordinate, with the same integral of the absolute
deviation as on the circle. The $L^1$ contraction for both periodization
and projection gives the claim by approximation.

## 7. Consequences for clock questions

### Both clocks

For $\Gamma=m\mathbb Z^2$, the vectors in (1) have the form
$(K(q\alpha-a),-q)/m$, $a,q\in\mathbb Z$. The option $q=0$ has least
nonzero length $K/m$, and the other vectors have least length between
$D_K/(\sqrt2\,m)$ and $D_K/m$. Since $D_K\le1+K/2\le3K/2$,
this proves $s\asymp D_K/m$ for every $K\ge1$. The infimum defining $D_K$
is attained, and the minimizing $a,q$ are relatively prime, since division
by a common factor would give a smaller value. At the transition, the
character $k(qd-at)/m$ is consequently nonconstant whenever $m\nmid k$.
This is also a direct check of the finite-quotient argument in §5.

For a sequence $m=m_N$, the following statements cover subsequences as well.

* If $m/D_K\to0$ then the error in (2) is $O(m/D_K)$.
* If $m/D_K$ is bounded away from zero, the variation distance has positive
  lower limit, using the analytic inputs. This includes every fixed positive
  limiting ratio, however small. Formula (12) also applies if the lattice
  shapes vary at that ratio.
* If $m/D_K\to\infty$ the distance tends to $p$. Equivalently, on successful
  starts the conditional distance from uniform tends to one.
* For a sequence with several accumulation points, convergence of the
  distance to zero holds exactly when $m/D_K\to0$. A subsequence with
  $m/D_K\ge\epsilon>0$ suffices to disprove convergence to zero.

By Dirichlet approximation, $D_K\le\lceil\sqrt K\rceil+\sqrt K$.
Indeed, among the fractional parts of $j\alpha$ for $0\le j\le\lceil\sqrt K\rceil$
two belong to the same one of $\lceil\sqrt K\rceil$ equal intervals.
Also $D_K\to\infty$ by irrationality. A bound
$|q\alpha-a|\gg q^{-\nu}$ gives $D_K\gg K^{1/(\nu+1)}$
by considering $q$ above and below $K^{1/(\nu+1)}$.

For this special lattice the sufficient direction follows directly from the
[Lean single-cell bound](../../ConjectureLab/CollatzDigitRelative.lean),
without planar geometry. For large $K$ choose $n=\lfloor D_K/4\rfloor$,
$H=\lceil 4K/D_K\rceil$. If $0<q<2n$ then
$|q\alpha-a|\ge D_K/(2K)$, which gives (6) of
[the packing note](clock-packing.md#4-a-relative-error-per-residue-pair)
since $\log 3>1$. When $m=o(D_K)$ the requirement $4m\le n$ holds
eventually. The resulting relative error is $O(m/D_K)$.

### A single primitive linear clock

Take $j=A t+B_0d$ with relatively prime integers $A,B_0$.
Let $\Gamma$ be its kernel modulo $m$. Choose integers $u,v$ with
$Au+B_0v=1$ and set
$$
 L=A\gamma+B_0,\qquad \beta=(u-\gamma v)/L.
$$
Then $L\ne0$ and $\beta$ is irrational, since a rational value would give
$u=\beta B_0,\ -v=\beta A$, contradicting $Au+B_0v=1$.
Changing the choice adds an integer to $\beta$.
The two vectors $(u,v),(B_0,-A)$ form a unimodular basis.
Writing $(t,d)=j(u,v)+i(B_0,-A)$ gives
$i=(t-\gamma d)/L-\beta j$. A dual phase therefore has the form
$$
 \frac{k}{m}j+h i
 = (k/m-h\beta)j + (h/L)(t-\gamma d),\qquad k,h\in\mathbb Z .
$$
In the coordinates of §2 we have
$j=\alpha L t-B_0(\alpha t-d)$ and $t-\gamma d=\gamma(\alpha t-d)$.
It follows that the scaled dual length is comparable to
$$
 K|k/m-h\beta|+|h|,
$$
with constants depending only on the fixed form. Explicitly the two
coordinates are $K\alpha L(k/m-h\beta)$ and
$-B_0(k/m-h\beta)+\gamma h/L$, and $K\ge1$ controls the off-diagonal term.

At $h=0$ the least nonzero value is $K/m$. At $h\ne0$ minimize over $k$.
Since $|h|$ is itself a lower bound up to a fixed factor, the exact
divergence criterion is
$$
 K/m\to\infty,\qquad (K/m)\|hm\beta\|_{\mathbb R/\mathbb Z}\to\infty
       \quad\text{for each fixed }h\ge1 .
$$
This gives (5) and its analogues for $t,d$.

For example suppose $M_0\to\infty$ and $M_0=o(K)$.
For every fixed tolerance, the fraction of moduli in $[M_0,2M_0]$
for which (2) fails to meet that tolerance tends to zero.
Indeed a bounded scaled dual length would require one of finitely many
nonzero $h$ and $\|hm\beta\|\ll M_0/K$. For each such $h$, equidistribution
of $hm\beta$ on these intervals makes the proportion tend to zero, by first
using a fixed neighborhood of zero and then shrinking it. In contrast, if
$m$ runs through denominators of convergents of $\beta$ and $K\asymp m^2$,
the $h=1$ condition fails even though $m=o(K)$.
For the pair of clocks all moduli much larger than $\sqrt K$ already
satisfy $m/D_K\to\infty$.

## 8. Context

The finite arguments use [synchronization](synchronization.md),
[clock packing](clock-packing.md) and elementary geometry of numbers.
The analytic inputs in §4 use the estimates in
[Tao's published work](https://doi.org/10.1017/fmp.2022.8).
Manuscripts on closely related inputs include
[David Leen's local histograms](https://doi.org/10.5281/zenodo.23252397),
[the synthesis](https://doi.org/10.5281/zenodo.23652463) and
[rStation 175](https://rstation.ai/problems/collatz/papers/175) on terminal
measures. Those references and IC, CG and *All dates* have distinct
hypotheses and review status. None is being cited as a published proof
of this lattice threshold. The estimates here concern residue statistics
over intervals of inputs. They supply no deterministic first-arrival time
for an arbitrary starting value.

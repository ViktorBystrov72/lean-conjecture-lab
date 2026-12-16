# How large is the minimal recurrence order for OEIS A250351?

Let $T(n,k)$ count integer arrays of length $n$ with $i\le x_i\le i+k$ and at most two occurrences of each value. Set $T(0,k)=1$. For a fixed $k$, write $L_k$ for the least order of a linear recurrence over $\mathbb Q$ with constant coefficients valid from its first possible index.

The [original paper](../../results/oeis-a250351/A250351.pdf) gives an upper bound $d=3\cdot 2^{k-2}$ for $k\ge2$. The [finite certificates](../../results/oeis-a250351/#certified-minimal-orders) give equality through width 24. **Whether $L_k=d$ at every width remains open.**

The [count of zeros](Disk.pdf) and a [bound on small eigenvalues](Reverse.pdf) give an explicit lower bound. Put $w=k+1$ and let $\kappa=3.393361\ldots$ be the positive solution of $2\sqrt{\sqrt2-1}\sinh(\kappa/2)=\kappa$. Then

$$
L_k\ge \frac{8w}{5\kappa}\big(\log w-\log\log w\big)-O(w).
$$

Write $F_k(z)=\sum_{n\ge0}T(n,k)z^n$ and let $1/\Lambda_k$ be its radius of convergence. In lowest terms the numerator has degree $L_k-3(k-1)$. The disk of convergence contains $N=w(\log w-\log\log w)/\kappa+O(w)$ zeros. Jensen's formula at infinity forces at least $3N/5-O(w)$ more outside. This explains the factor $8/5$.

## The unweighted order problem

Let $M_k$ be the column transfer in the square-zero polynomial model. Full order is equivalent to every nonzero eigenvector at a nonzero eigenvalue having a nonzero constant coefficient. The following two notes work with all weights equal to one.

- **[Local multiplication and the stable image](Stable.pdf)** · [Source](Stable.tex). Compress multiplication by each variable to the stable image of the transfer. The first nonzero commutator occurs at distance $\lceil k/2\rceil$. It detects the obstruction to full order and has rank one at even widths and two at odd widths. For $k\ge6$, deleting any two positions at this distance is injective on each eigenspace with nonzero eigenvalue.
- **[Boundary equations](Boundary.pdf)** · [Source](Boundary.tex). At a fixed nonzero eigenvalue, elimination reduces the test to a square system of size at most $(1507/7680)2^{k-3}+O(2^{k/3})$. The note also relates linear combinations of coefficients at opposite ends of the window. Replace each monomial of an eigenvector by the product of the variables it omits, and let $D$ be the degree of the resulting polynomial. Its degree $p$ under common translation satisfies $p\le D\le k$. We prove $4D\ge k+6$ for $k\ge7$ and $p\ge5$ for $k\ge12$. The missing step is to prove $p=k$ for every such eigenvector.

## Zeros of the columns

- **[Zeros in the disk of convergence](Disk.pdf)** · [Source](Disk.tex) · [Difference checks](verify/disk.py) · [Finite test](verify/zerofree.py). The count includes an oscillating term of order $w$, also for radii $e^{u/w}/\Lambda_k$ with bounded $u$. All but $O(w)$ of the zeros in the disk are simple. The note describes their joint distribution by radius and angle.
- **[Small eigenvalues and distant zeros](Reverse.pdf)** · [Source](Reverse.tex) · [Checks](verify/reverse.py). Every nonzero eigenvalue of the transfer has modulus at least $c k^{-5/3}$. Eliminating the two ends of the window also bounds a scalar entry of the resolvent, which controls the zeros beyond that scale.
- **[The innermost zeros](Inner.pdf)** · [Source](Inner.tex) · [Checks](verify/inner.py). Every width has a zero-free disk $|wz|\le1$. For large $w$ the closest conjugate pair satisfies $\log(wz)=(1.04786713\ldots\pm3.11621524\ldots\,i)w^{-2/3}+O(w^{-1})$. The constants come from the Scorer function $\operatorname{Hi}$. The first $\lfloor cw\rfloor$ pairs are simple with increasing moduli for an absolute $c>0$.
- **[The first zeros in the disk of convergence](Threshold.pdf)** · [Source](Threshold.tex) · [Certificate](verify/threshold.py) · [Transfer](verify/tensor.py) · [Cross-check](verify/check_tensor.py). Through width 37 there are no zeros in the closed disk of convergence. Width 38 has exactly two, both simple, within $10^{-4}$ of $0.978105516\pm0.201029358\,i$ in the coordinate $t=\Lambda_k z$. This is a finite result and makes no monotonicity claim.

## Galois groups, products and shifts

**[Galois groups of the column denominators](Galois.pdf)** · [Source](Galois.tex) · [Pencil checks](verify/pencil.py) · [Finite certificates](verify/groups.py) · [Joint actions](verify/signs.py).

Give offset $j=x_i-i$ a weight $w_j$. For every $k\ge2$ the denominator with independent weights has geometric Galois group $S_d$. This remains true on a generic line in any prescribed nonzero direction or through any fixed nonzero point, including the all-ones point. For $k\ge3$ it also holds under any one linear relation with every coefficient nonzero. It takes a separate argument to specialize to the point itself.

**[The weighted column numerators](Numerator.pdf)** · [Source](Numerator.tex) · [Newton polygons](verify/numerator.py) · [Edge checks](verify/edges.py) · [Directional derivatives](verify/directions.py).

The numerator is irreducible of degree $m=d-3(k-1)$ for every $k\ge4$ over the rational function field in the weights. This works in every characteristic, even with one linear relation involving all weights. In either case its geometric Galois group in characteristic zero is cyclic at width four and $S_m$ at every larger width. At each width the two groups act independently. The note determines the groups on generic lines in every prescribed direction and through every prescribed point.

Use the same weights at every width, taking the first $k+1$ of them at width $k$. The joint Galois group is the direct product of all the groups above, so each factor can permute its roots while fixing every other root set. This still holds when only $w_0$ varies and the other weights are generic constants, or on a generic line through the all-ones point.

Write $C_k(n)=[z^n]\,1/F_k(z)$. The first $d$ shifts of each weighted column for $k\ge2$ and the first $m$ shifts of each $C_k$ for $k\ge5$ are jointly algebraically independent over the rational functions of $n$ with algebraic functions of the weights as coefficients. The result includes $w_0^n$, $(w_0+w_1)^n$ and $C_4(n)$, and holds on any arithmetic progression.

### All weights equal to one

For the original counts, the groups over $\mathbb Q$ are symmetric for the denominators at $3\le k\le16$ and the numerators at $5\le k\le16$. The denominator at width two has cyclic group of order three. The [sign certificate](verify/signs.py) gives a direct product of all these groups and the group of order two for $U_4=1+z^3$. For example, for every $2\le k\le16$ the sequence $T(n,k)^2$ has exact recurrence order $d(d+1)/2$, and $T(n,k)T(n+2,k)-T(n+1,k)^2$ has order $d(d-1)/2$. The note also gives exact orders for products across widths. The first $d-1$ shifts in each of these columns, the first $m-1$ shifts of each $C_k$ in the certified numerator range and $2^n$ are jointly algebraically independent over $\mathbb C(n)$. At an odd width in that range, all $m$ shifts of $C_k$ alone are independent.

## Earlier notes

- **[A superlinear lower bound](Superlinear.pdf)** · [Source](Superlinear.tex) · [Checks](verify/expand.py). A switching argument controls the differences. Their first contribution from the left boundary gives a triangular matrix with a small error. A second argument locates zeros of the generating function inside its disk of convergence.
- **[Four tests for cancellation](Transfer.pdf)** · [Source](Transfer.tex) · [Checks](verify/transfer.py). A loss of order is equivalent to a nonzero eigenvector at a nonzero eigenvalue with zero constant coefficient. Four formulations use deletion of a position, a determinant on partitions, a three-valued grid and a quadratic matrix polynomial on $2^{k-2}$ coordinates.
- **[A determinant correction for assignments with capacity two](Capacity.pdf)** · [Source](Capacity.tex) · [Checks](verify/free_correction.py). If each of $N$ rows has $w$ choices and each column is offered to at most $w$ rows, a convex minimum and a determinant approximate the logarithm of the count with uniform error $O(N/w^2)$. For A250351 the growth constant satisfies
  $$
  \Lambda_k=\lim_{n\to\infty}\frac{T(n+1,k)}{T(n,k)}
     =\frac{1+\sqrt{2}}{e}(k+1+C)+O(k^{-1}),\qquad C=0.244754474171874434\ldots
  $$
- **[Visibility of the second eigenvalue](Second.pdf)** · [Source](Second.tex) · [Checks](verify/path_matrix.py). At every width $k\ge2$ the two eigenvalues of largest modulus are positive and simple. Their reciprocals are poles of $\sum_{n\ge0}T(n,k)z^n$. The proof uses a marked path in two assignments. The asymptotic formula for their gap also uses the growth constant above.
- **[Limiting spectrum](Spectrum.pdf)** · [Source](Spectrum.tex) · [Interval certificate](verify/surface_cert.py). The uniform estimate in the capacity note gives the limiting spectrum near the spectral radius. For all sufficiently large $k$, the seven eigenvalues of largest modulus are simple and their reciprocals are poles. This controls part of the spectrum. Full minimality requires ruling out every cancellation, including any loss of multiplicity.

The original superlinear bound and the four cancellation tests can each be read independently of the spectral notes. The research notes in this directory are outside the scope of the [Lean formalization](../../results/oeis-a250351/#lean).

## Reproducing the checks

Run from the repository root with Python 3.13. The following versions were used for the checks.

~~~sh
python3.13 -m venv .venv
. .venv/bin/activate
python -m pip install numpy==2.5.5 python-flint==0.9.0
export PYTHONPATH="$PWD/results/oeis-a250351"
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
checks=research/oeis-a250351/verify
for name in expand transfer free_correction path_matrix surface_cert \
    disk reverse inner check_tensor pencil numerator edges directions; do
    python -B "$checks/$name.py" || exit 1
done
~~~

- `expand.py` uses exact arithmetic to check the difference rules, the first boundary contributions through depth seven and three small counts.
- `transfer.py` compares the representations with the [subset transfer](../../results/oeis-a250351/arrays.py) for $2\le k\le5$ over $\mathbb F_{65521}$. The deletion, partition and quadratic tests also detect an invisible direction at $k=4$, $\lambda=24$ over $\mathbb F_{79}$. This example concerns reduction modulo a prime. The order over $\mathbb Q$ at width four is 12.
- `free_correction.py` bounds $C$ between consecutive multiples of $10^{-18}$ by a positive series and a tail estimate.
- `path_matrix.py` checks boundary minors exactly at widths two through five and compares eigenvalues numerically. The floating-point comparison serves as a consistency check.
- `surface_cert.py` uses integer bounds and Arb interval arithmetic to certify the inequalities for three boundary transforms in the spectrum note.
- `disk.py` checks the insertion identities, cumulants, movement of marks and grouping of pairs at widths three through five.
- `reverse.py` checks the elimination on every basis vector at widths three through eight, compares the scalar formula with the stored fractions and includes the singular example modulo 79.
- `inner.py` checks the first terms of the row expansion and uses Arb to enclose the first scaled Scorer zero and its first correction.
- `check_tensor.py` compares the compressed computation with explicit vectors through width seven.
- `pencil.py` checks the derivatives at double roots, the leading polynomial at a vanishing endpoint and sample pencils with simple roots.
- `numerator.py` compares the two sloping edges of the Newton polygon with the full transfer and checks the top coefficient in characteristics two and three.
- `edges.py` checks the permanent formula and simplicity for both signs of the pencil. It recovers the binary specialization by interpolation over the integers.
- `directions.py` uses polynomial arithmetic over the integers and rationals to verify a width-five identity, six independent derivatives and the leading vectors in the formula for every larger offset.

The finite examples do not establish the asymptotic theorems. All checks require assertions to be enabled. Run the following longer certificates in the same environment.

~~~sh
python -B "$checks/zerofree.py" 1 25
python -B "$checks/threshold.py" 26 38
python -B "$checks/groups.py" 3 16
python -B "$checks/signs.py" 16
~~~

The first command uses two arrays of $2^k$ unsigned 64-bit entries, about 512 MiB in total at width 25. The second uses tensor trains to avoid materializing the vectors at larger widths. Floating-point decompositions and an FFT supply candidates. Integer and rational inequalities certify the residuals, the growth constant, the omitted tail and the zero counts. The third command reconstructs and checks the two polynomials modulo small primes and uses their factor degrees as cycle lengths. The last one verifies the independence of the 27 discriminant classes by binary elimination. The largest cases can take hours on one CPU core.

## Building the PDFs

From the repository root, with Tectonic 0.17.0 and its standard bundle available, run

~~~sh
cd research/oeis-a250351
export SOURCE_DATE_EPOCH=1797120000
for name in Superlinear Transfer Capacity Second Spectrum Disk Reverse Inner Threshold \
    Galois Numerator Stable Boundary; do
    tectonic --outdir . "$name.tex" || exit 1
done
~~~

[OEIS A250351](https://oeis.org/A250351) · [Original results and verification](../../results/oeis-a250351/)

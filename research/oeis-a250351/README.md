# How large is the minimal recurrence order for OEIS A250351?

Let $T(n,k)$ count integer arrays of length $n$ with $i\le x_i\le i+k$ and at most two occurrences of each value. Set $T(0,k)=1$. For a fixed $k$, write $L_k$ for the least order of a linear recurrence over $\mathbb Q$ with constant coefficients valid from its first possible index.

The [original paper](../../results/oeis-a250351/A250351.pdf) gives an upper bound $d=3\cdot 2^{k-2}$ for $k\ge2$. The [finite certificates](../../results/oeis-a250351/#certified-minimal-orders) give equality through width 24. **Whether $L_k=d$ at every width remains open.**

The main result of these notes is a superlinear lower bound. For absolute constants $c>0$ and $k_0$,

$$
L_k\ge c\,k\log k\qquad (k\ge k_0).
$$

In particular $L_k/k$ tends to infinity. This improves the earlier asymptotic lower bound $9k-O(1)$. The proof uses high finite differences of the counts near lengths $hk$ for a growing range of $h$. It does not require a new finite-width certificate.

## Reading guide

- **[A superlinear lower bound](Superlinear.pdf)** · [Source](Superlinear.tex) · [Checks](verify/expand.py). A switching argument controls the differences. Their first contribution from the left boundary gives a triangular matrix with a small error. A second argument locates zeros of the generating function inside its disk of convergence.
- **[Four tests for cancellation](Transfer.pdf)** · [Source](Transfer.tex) · [Checks](verify/transfer.py). A loss of order is equivalent to a nonzero eigenvector at a nonzero eigenvalue with zero constant coefficient. Four formulations use deletion of a position, a determinant on partitions, a three-valued grid and a quadratic matrix polynomial on $2^{k-2}$ coordinates.
- **[A determinant correction for assignments with capacity two](Capacity.pdf)** · [Source](Capacity.tex) · [Checks](verify/free_correction.py). If each of $N$ rows has $w$ choices and each column is offered to at most $w$ rows, a convex minimum and a determinant approximate the logarithm of the count with uniform error $O(N/w^2)$. For A250351 the growth constant satisfies
  $$
  \Lambda_k=\lim_{n\to\infty}\frac{T(n+1,k)}{T(n,k)}
     =\frac{1+\sqrt{2}}{e}(k+1+C)+O(k^{-1}),\qquad C=0.244754474171874434\ldots
  $$
- **[Visibility of the second eigenvalue](Second.pdf)** · [Source](Second.tex) · [Checks](verify/path_matrix.py). At every width $k\ge2$ the two eigenvalues of largest modulus are positive and simple. Their reciprocals are poles of $\sum_{n\ge0}T(n,k)z^n$. The proof uses a marked path in two assignments. The asymptotic formula for their gap also uses the growth constant above.
- **[Limiting spectrum](Spectrum.pdf)** · [Source](Spectrum.tex) · [Interval certificate](verify/surface_cert.py). The uniform estimate in the capacity note gives the limiting spectrum near the spectral radius. For all sufficiently large $k$, the seven eigenvalues of largest modulus are simple and their reciprocals are poles. This controls part of the spectrum. Full minimality requires ruling out every cancellation, including any loss of multiplicity.

The lower bound and the four cancellation tests can each be read independently of the spectral notes. These five research notes are outside the scope of the [Lean formalization](../../results/oeis-a250351/#lean).

## Reproducing the checks

Run from the repository root with Python 3.13. The following versions were used for the checks.

~~~sh
python3.13 -m venv .venv
. .venv/bin/activate
python -m pip install numpy==2.5.5 python-flint==0.9.0
export PYTHONPATH="$PWD/results/oeis-a250351"
for name in expand transfer free_correction path_matrix surface_cert; do
    python -B "research/oeis-a250351/verify/$name.py" || exit 1
done
~~~

- `expand.py` uses exact arithmetic to check the difference rules, the first boundary contributions through depth seven and three small counts.
- `transfer.py` compares the representations with the [subset transfer](../../results/oeis-a250351/arrays.py) for $2\le k\le5$ over $\mathbb F_{65521}$. The deletion, partition and quadratic tests also detect an invisible direction at $k=4$, $\lambda=24$ over $\mathbb F_{79}$. This example concerns reduction modulo a prime. The order over $\mathbb Q$ at width four is 12.
- `free_correction.py` bounds $C$ between consecutive multiples of $10^{-18}$ by a positive series and a tail estimate.
- `path_matrix.py` checks boundary minors exactly at widths two through five and compares eigenvalues numerically. The floating-point comparison serves as a consistency check.
- `surface_cert.py` uses integer bounds and Arb interval arithmetic to certify the inequalities for three boundary transforms in the spectrum note.

Only the last check supplies interval bounds used in the spectral proof. The finite examples do not establish the asymptotic theorems. All scripts require assertions to be enabled.

## Building the PDFs

From the repository root, with Tectonic 0.17.0 and its standard bundle available, run

~~~sh
cd research/oeis-a250351
export SOURCE_DATE_EPOCH=1797120000
for name in Superlinear Transfer Capacity Second Spectrum; do
    tectonic --outdir . "$name.tex" || exit 1
done
~~~

[OEIS A250351](https://oeis.org/A250351) · [Original results and verification](../../results/oeis-a250351/)

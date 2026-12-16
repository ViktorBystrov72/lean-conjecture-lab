# Refinement by arbitrary integer factors

For all positive integers $k,n$, the [distant-turn counts](REMOTE_GRID.md)
and the [counts at a given positive rational gap](REMOTE_ENCLOSURES.md)
satisfy
$$
       A_{kn}\le k^3 A_n,\qquad B_{kn}(M)\le k^3 B_n(M).            \tag{1}
$$
This permits mixing the new [third coefficient](REMOTE_THIRD.md) with
any of the even levels. The order on indices here is divisibility.
There is no comparison in (1) between the normalized counts at 3 and 4.

## Projecting the two graphs

Let $g=1/n-1/(kn)$. Send each material index $i$ to
$\lfloor i/k\rfloor$ in each coordinate. In each quaternion facet
keep the fixed coordinate and its sign, and apply the same map to
the free interval indices, counted from the negative end.
The child intervals are contained in their parents. Consecutive
vertices retain a point of intersection, and the pole still belongs
to the initial cell. The same argument for material cubes preserves
connectedness. Each parent has at most $k^3$ selected children,
distinguished by the three remainders modulo $k$.

The material centers at unit scale move by at most $g/2$ per coordinate.
On the normalized quaternion facet the center moves by at most $g/80$
in each free coordinate and its fixed coordinate stays put. Thus the
Euclidean displacement of these quaternions is at most $g\sqrt3/80$.

Choose one selected child of each selected parent for the tests.
The [rotation estimate](REMOTE_GRID.md#the-geometric-estimate-behind-both-directions)
bounds the change of each rotated material difference by $2g$ per
coordinate. In particular the old allowance $1+2/(kn)$ becomes
$1+2/n$. Every label and the terminal width test descend. For the
padded graph, compare each material center to the origin and double
the material. The translation in a placement can be kept fixed.
The change of any coordinate is at most $4g$ and
$4/(kn)+4g=4/n$. This covers the corridor, the inlet and the outlet.
It applies to the same gap at both resolutions. These walk projections
prove (1) on taking maxima.

## Two series with variable factors

Take any positive starting resolution $r_0$ and positive integer factors
$k_i$ such that $r_{i+1}=k_i r_i$ tends to infinity. Write
$$
        D_i(c)=k_i^3c_{r_i}-c_{r_{i+1}}\ \ge0.
$$
Then
$$
 \begin{aligned}
 V &= \frac{A_{r_0}}{r_0^3} -
                \sum_{i\ge0}\frac{D_i(A)}{r_{i+1}^3},\\
 W(M) &= \frac{8B_{r_0}(M)}{r_0^3} -
                \sum_{i\ge0}\frac{8D_i(B(M))}{r_{i+1}^3}.
 \end{aligned}                                                     \tag{2}
$$
Indeed the term without a factor of eight is the difference between
two consecutive normalized counts. The first $j$ subtractions leave
exactly the normalized count at $r_j$, with the same factor of eight
in the second line. The two limits are the
[distant enclosure](REMOTE_GRID.md#refinement-the-series-and-equality)
at six and the [left limit](REMOTE_ENCLOSURES.md#direct-limits-and-the-nonnegative-series)
at $M$. The remainder in the first line is between zero and $72/r_j$.
The second line gives convergence at every positive rational gap,
including any exceptional gap. It makes no claim about a pointwise
error bound there.

For example, taking the first factor to be three and all later factors
two gives
$$
          V=6-\frac{42}{27}
                -\sum_{j\ge0}
                    \frac{8A_{3\cdot2^j}-A_{3\cdot2^{j+1}}}{(3\cdot2^{j+1})^3}.
$$
The first subtraction uses $A_1=6$ and $A_3=120$. Its partial upper
bound $40/9$ is much weaker than [the direct upper bound](REMOTE_EXPOSURE.md).
A certified estimate at any level can also be combined with any other
by taking the better endpoint, including for incomparable indices.

## Verification

The [joint export](verify_exposure.py) includes [RemoteDivisor](RemoteDivisor.lean)
for the interval projections, cardinality bound, walk descent and
the first inequality, [RemoteGapDivisor](RemoteGapDivisor.lean) for
the second, and [RemoteMixed](RemoteMixed.lean) for the telescoping
identity, both series and the first remainder bound. The computation
of $A_3$ uses the separate integer enumeration.

# Independent whole-cell replay of the lower bound

The [double-screw construction](DOUBLE_SCREW.md) has three computational
parts. The first checks the enclosures for a curve of rational rigid
motions. The second certifies a list of whole material cubes throughout
the motion. The third checks that the cubes have disjoint interiors, are
connected and support the extra triangular fillings. Here we replace
the middle part by a separate verifier that takes **only** a list of
keys and the audited affine controls. It never computes a displacement
budget, carves a candidate cube, or uses any time prefix from the
original verifier.

The input has 48,897,159 cells, eight dyadic sizes, 7,304 time intervals
and four rational Bernstein control maps per interval. The
[replay](double_screw_replay.cpp) checks all cells and intervals,
including every point inside every cell. The coverage proof below
allows a single test to settle many cells and intervals.

## Signed wall distances

Let $(X,Y,Z)$ be the world coordinates. All intervals require
$1-X,Y,6-Y,Z$ nonnegative. The fifth wall and the disjunction of the
two remaining walls are as follows.

| Zero-based interval | Fifth wall | $f$ | $g$ | Gate |
| --- | --- | --- | --- | --- |
| $0,\ldots,3599$ | $1-Z$ | $X$ | $1-Y$ | $f\ge0$ or $g\ge0$ |
| $3600,\ldots,7303$ | $X$ | $1-Z$ | $Y-5$ | $f\ge0$ or $g\ge0$ |

At knot 3600 the two adjacent closed intervals give both transverse
slabs. This is the hypothesis used to insert a straight translation
for each $M\ge4$.

Work with nonnegative material coordinates $(u,v,w)=(-x,y,z)$.
For each signed distance and each control, form a plane
$a u+b v+c w+d$ by negating the first material coefficient, applying
the signed wall, then subtracting four units of $2^{-36}$ from its
constant. The independent [control audit](double_screw_audit.py)
checks nearest rounding of all coefficients. Since $u+v+w+1\le7$,
the error is at most $7\cdot 2^{-37}$. The lowered planes bound the
true signed distances from below at every control. The actual moving
distances are convex combinations of those true controls.

## Covering space and time together

Make two binary trees by bisecting the two ranges of time intervals
in the table. At a node take the **coefficientwise minima** of its
planes, separately for each of the seven walls. Nonnegativity of all
three material coordinates makes this another valid lower bound.
Evaluate its minimum on a spatial cube by using the upper endpoint
for each negative coefficient and the lower endpoint otherwise.

A nonnegative bound discharges an individual wall or, for either of
the last two planes, the whole gate. Unresolved tests are passed to
both time children, or deferred to the next material subdivision.
The choice depends only on the numbers of finest spatial steps and
time intervals in the node. At a requested material cell no further
deferral is allowed. Its remaining tests reach individual time intervals
unless an ancestor already certifies them. The spatial cache is indexed
by exact level and three integer coordinates. Thus a reused list of
unresolved tests came from the identical spatial box. The algorithm
processes every input key, in any order. It does not deduce volume or
connectivity from the lack of collisions.

At an individual time interval the verifier tests any remaining one-wall
conditions on each of its four controls separately. For the gate it
evaluates both lowered planes on all eight cube corners under all four
controls, a total of 32 pairs $(f_i,g_i)$. It checks
$$
\begin{split}
& f_i\ge0\ \text{or}\ g_i\ge0 \quad\text{for all }i,\\
& g_i f_j\ge f_i g_j\quad
   \text{whenever } f_i<0,\ g_j<0 .
\end{split} \tag{1}
$$
If $f_i\ge0$ everywhere, that wall suffices. Otherwise choose $i$
maximizing $-f_i/(g_i-f_i)$ among the negative $f_i$. Then
$g_i f_j-f_i g_j\ge0$ for every $j$. For $f_j<0$ this follows by
cross multiplication of the two ratios. For $g_j<0$ use (1),
and for the remaining pairs it follows from the signs.
Thus $g_i,-f_i$ are common nonnegative weights, with positive sum,
for a nonnegative wall combination. It survives any convex combination
of the 32 pairs and any increase in either coordinate. The weights of
a moving point are products of its cube corner weights and the positive
denominator Bernstein weights. Conversely, if an opposite-deficiency
pair violates the determinant test, weights $f_j-g_j,g_i-f_i$ on those
two entries give a strictly negative value in both coordinates, before
normalization. This shows precisely what the test checks on the control
hull. A rejected hull need not mean a collision on the curve.

[ReplaySeparator.lean](ReplaySeparator.lean) proves the failed-pair
witness, existence of the separating combination and preservation under
nonnegative weighted sums and outward improvements. It takes (1) as
hypotheses. Reading the data and testing the inequalities remain separate
integer computations.

The verifier rejects an input coefficient of magnitude above
$12\cdot 2^{36}$. Including offsets and rounding, each signed evaluation in units
of $2^{-47}$ has magnitude at most $(12\cdot7+6)2^{47}+4\cdot2048<2^{54}$.
This also bounds partial sums and coordinatewise lower planes. All
determinant products fit in signed 128 bits. The key count is capped at
50 million, and the largest cell has $2^{21}$ finest volume units.
Even counting every time node on every spatial level of every key takes
fewer than $50\,000\,000\cdot8\cdot 2\cdot7304$ visits. The totals fit
in unsigned 64 bits.

## Reproduction and scope

Use the generated `controls.txt` and `keys.bin` from the
[offline commands](DOUBLE_SCREW.md#reproduction). The input key format is
the original native-endian unsigned 64-bit word. The checksum below is
for the little-endian stream. Run from the repository root, retaining the
two shell variables from those commands.

```sh
c++ -std=c++17 -pthread -O3 -Wall -Wextra -Werror \
  "$sofa_dir/double_screw_replay.cpp" -o "$sofa_tmp/replay"
"$sofa_tmp/replay" "$sofa_tmp/keys.bin" 4 < "$sofa_tmp/controls.txt"
python3 "$sofa_dir/test_double_screw_replay.py" -v
lake env lean -DwarningAsError=true "$sofa_dir/ReplaySeparator.lean"
```

The replay takes the depth-seven key stream and the freshly generated
controls. The following SHA-256 values identify the inputs.

| Input | SHA-256 |
| --- | --- |
| Rational knots | `bfb925a18056a587ef8509cd7dca0c030b4c6853265a8f211d5e5626ecf81dcf` |
| Rounded controls | `9641fb0de99f984a5577ce103b0ea4dd2cbd6475d5214ddd8e25eb79424446d6` |
| Cell keys | `1fd2fe941347b56b5ce091dc307f9f9c5c6bd8753f865cb94fac60633277661e` |

The four-thread run reported

```text
verified 48897159 entries over 7304 segments
time ranges 36505424905, direct gate hulls 656617850
sum of cell volumes 16535597123/8589934592
```

Cache counts can depend on the number of threads. A separate
AddressSanitizer and UndefinedBehaviorSanitizer run on 1,048,576 entries
from 2,048 shuffled blocks agreed with a plain build on the same input.
The [synthetic tests](test_double_screw_replay.py) include failed wall
and determinant tests, both sides of the slab change, a corner violation
with a feasible center, changes of cached parent and malformed keys.

The component check, original diagonal filling, rational direction
audits and both independent slope-union counters were also rerun.
There was one component, 3,649,777 original triangular prisms and
4,531,178 cross-fill locations. The two tables agreed on all 28 bands,
and the resulting exact volume was
$82249929726018575/42717469848109056$. This supplies a numerical lower
bound independently of the [series proof](../upper/REMOTE_LEAN.md).

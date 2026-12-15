# One row with both a low and an outer interval suffices

This strengthens [the varying-axis theorem](TILTED_ROWS.md).
Here and below a positive length means positive one-dimensional
measure. The sets of heights need not contain open intervals.

Keep the coordinates, maximizer, trace and common inward directions
of that theorem. We can replace the line assumptions there by the
following ones.

1. In each row there are constants $\alpha_i,\kappa_i$ as in that
   theorem. The differences $Y_o-Y_h$ between its outer and high
   inner line contacts have both strict signs. The weaker input
   that suffices instead of these signs is (4) of that theorem
   for **all** sufficiently close rotations of the trace, including
   both signs of the parameter.
2. Keep the almost everywhere strictness conditions on every line
   set. They are vacuous on a set of length zero.
3. For **at least one row**, $|J_o|>0$ and $|J_l|>0$.

Then $p$ is not an accumulation of switches in $S$. In particular
no positivity of $|J_h|$ is needed. There is also a useful estimate
in the remaining case of outer contacts of length zero.

## Proof

Suppose there are switches of positive slope converging to zero,
reversing the chart variable if needed. For a row with both positive
lengths in item 3 all the arguments giving the growth and spacing
estimates work unaltered. The high line was used for the signs in
the proof of (4) and, away from the threshold, for nonnegativity
in (11) of [the growth proof](TILTED_ROWS.md#quadratic-growth-and-spacing).
For the latter one uses only the limiting material point. There
is no integration requiring a positive length on that line.
If item 3 applies to both rows, the
[limit comparison](TILTED_COMPARISON.md) works unchanged with the
zero $L^2$ spaces omitted. The [finite scale argument](SCALE_IDENTITY.md#a-finite-comparison-for-the-wall-profiles)
gives a contradiction.

Call the row satisfying item 3 the first one for the rest of the
proof, allowing a relabeling. Suppose the second has either
$|J_l|=0$ or $|J_o|=0$. In the first case we can simply **omit**
the low profile on that row. We describe the change in the proof
of the comparison below. In the second case, if $|J_l|>0$, set
up the same low envelope $b_Y$ as before. We claim
$$
              0\le b_Y(s)=o(s^2)\quad (Y\in J_l),\qquad
          \sup_{Y\in[0,H]} b_Y(s)=o(s^2).                        \tag{1}
$$
Use the fixed low cutoff from (6) there. Indeed in the test for
(7) an outer loss has $|q|\le Cr$ in the limit as the displacement
goes to zero, and $|X-1|\le Cr^2$. The possible heights tend
uniformly to $J_o$ as $r\downarrow0$, by compactness. If $J_o$
is empty no such losses are possible for small $r$. Otherwise they
lie in sets of height length tending to zero, by the zero-length
hypothesis. Dividing the volume loss by the displacement gives
$o(r)$ uniformly over fields. The rest of the proof of (7) and
the height concavity bound (6) give (1). The same bound holds on
each good low patch with its own cutoff by cutoff independence.

In this second case the high profile on every good high patch
also satisfies $0\le u_Y(s)=o(s^2)$. Reduce to a common small
cutoff, using that the full data are nonnegative on both inner
height sets and strictly positive away from zero on good patches.
Now $u_Y\le b_Y$ by inclusion of data. Equivalently apply the
same inner expansion on a compact high patch, whose height window
is fixed for sufficiently small angles. Thus every positive-length
profile on this second row has zero limit. In particular for the
trial inequalities the second row can be required fully at no
cost: take $h=0$ there. If instead $|J_l|=0$, requiring that row
fully is also free in the limiting inequalities, since only the
outer and high profiles can occur.

To cover the case with no spacing estimate on the second row,
take scales $r_j$ to be the original **first chart slopes $t$**
at switches converging to zero. This convention does not depend
on which row was relabeled first above. The other full slope
at that switch is $v=r_j+O(r_j^2)$. Take profile limits just as
in [the comparison](TILTED_COMPARISON.md#taking-limits).
The profiles retained on the second row are bounded by (4) or
(1) here. No compactness under further dilation is needed.
Use the comparison only for alterations compactly supported in
$(0,1/2)$. For localization of all losses use the unchanged switch
at $r_j$ to bracket the altered slopes on **both** rows from above.
For example choose an alteration interval $[a,d]$ inside $(0,1/2)$.
The upper bracket is separated from every altered slope by at
least $r_j/3$ for large $j$. Thus (4) of
[the volume argument](TILTED_COMPARISON.md#localization-and-discarded-heights)
holds without a spacing estimate for that second row. A line set
of length zero costs $o(r_j^3)$ there, including any new full
requirements. This proves exactly the needed comparison for the
retained coordinates.

The limiting full set of the first row has arbitrarily small
positive points by its spacing estimate. Choose two such points
$a_0,d_0$ in $(0,1/2)$ with $b^*$ non-affine as an $L^2(J_l)$
curve between them. Otherwise affinity between all such points
would give an affine function on a positive interval starting
at zero, contrary to the two quadratic bounds on a positive-length
patch. Require the second row fully throughout $[a_0,d_0]$,
release the first in its interior, and use the chord of its low
profile there. Keep all other profiles unchanged. This satisfies
the limiting inequalities by the preceding paragraph, including
both full requirements at the two ends. The chord strictly reduces
the energy, contradicting the comparison. This proves the assertion.

## A consequence when the outer line has zero length

Even if neither row meets item 3, for a row with $|J_l|>0$ and
$|J_o|=0$ equation (1) gives
$$
     0\le \max_B(-X-sq)=o(s^2)
$$
on the accumulating side. The lower bound uses a point of $J_l$,
and the upper bound uses interpolation of all full data.
This is an estimate for the actual body at the centered row
$k=-\kappa_i s$. The estimate on this one side of the slab does
not show that the whole width is below one.

The argument still needs either the strict signs or the quadratic
tube estimate, inward directions, and the specified strictness on
positive-length contact sets. In particular it does not rule out
all possible accumulating switches.

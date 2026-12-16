# Solid bodies of prescribed volume

For every $M>0$ let $O(M)$ be the supremum of volumes with strictly
positive clearance. **The exact volume set with clearance for finite
unions of closed cubes with connected dense interior is**
$$
                           (0,O(M)).
$$
The cubes are parallel to the material axes and may have different
side lengths. Each has nonempty interior. At $M\ge16/3$ the upper
endpoint is the [exact series](REMOTE_GRID.md), by
[transfer](REMOTE_SEPARATION.md) and the [right limit](REMOTE_LIMITS.md).
The restriction to positive clearance matters at the upper endpoint.

The following stronger assertion includes two-way approximation.
Given any nonempty compact connected $B\subset\mathbb R^3$, a closed
$Z\subset B$, a volume $|Z|<v\le |B|$ and $\epsilon>0$, there is a
finite union $K$ of such cubes with
$$
 \begin{gathered}
 |K|=v,\quad Z\subset\operatorname{int}K,\quad
 K=\overline{\operatorname{int}K},\quad
 \operatorname{int}K\ \text{connected},\\
 K\subset B+(-\epsilon,\epsilon)^3,\qquad
 B\subset (B\cap\operatorname{int}K)+(-\epsilon,\epsilon)^3 .
 \end{gathered}                                                   \tag{1}
$$
In particular one may prescribe any finite list of marks, such as
the tips of the [sharp diameter example](REMOTE_PINCH.md). No path
connectedness or boundary regularity of $B$ is needed.

## Construction

Use the sup metric so closed balls are cubes. Cover $B$ by a finite
family of open balls of radius $\rho=\epsilon/2$ centered on a set
$F\subset B$. Their union is connected since it contains $B$ and
each open ball meets $B$. The union $C$ of the corresponding closed
balls is its closure and lies in the open $\epsilon$-neighborhood $U$
of $B$. In particular $\operatorname{int}C$ is connected. The boundary
of $C$ has measure zero since it lies in finitely many cube boundaries.

Apply the [protected subset theorem](REMOTE_VOLUME_SETS.md) to $C$
with protected set $Z\cup F$. It gives a compact connected subset
$T\subset C$ containing these marks with $|T|=|Z|<v$. Choose an open
neighborhood of $T$ in $U$ of volume less than $v$ by outer regularity.
Cover $T$ there by finitely many open balls centered on $T$ whose
closures still lie in that neighborhood. As before, the closed union
$K_0$ has connected dense interior. It contains $Z\cup F$ in its
interior and has volume less than $v$.

Now add the closed cubes of $C$ one by one. Each has its center in
$\operatorname{int}K_0$, so a cube of **any** positive intermediate
radius preserves connected dense interior. The final union would
have volume at least $|B|$. For the first addition reaching $v$,
vary the radius from zero. The increase between radii $s,t$ with
$0\le s\le t$ is at most $(2t)^3-(2s)^3$. Stop at equality by
continuity. This proves (1) since the marked centers are still
present in the interior.

## Keeping the motions

Suppose $B$ has a passage with coordinate allowance $r>0$, including
the protected end cuts of the [clearance test](REMOTE_MARGINS.md).
Choose $\epsilon\le r/4$. Each new point is at Euclidean distance
less than $\sqrt3\,\epsilon$ from some old point. Under every
rotation this costs less than $r/2$ in each world coordinate. Thus
the **same poses** work for $K$ with allowance $r/2$. A single
approximation preserves all such motions at all lengths.

For $0<v<O(M)$ choose a body with clearance and volume $v$ by the
[open volume interval](REMOTE_VOLUME_SETS.md). Use $Z=\varnothing$
in (1). Conversely, nonempty interior gives strictly positive volume
and any positive clearance gives volume strictly below $O(M)$.

[RemoteSolid.lean](RemoteSolid.lean) checks the construction,
including the preliminary thin set and the last partial cube.
[RemoteSolidPass.lean](RemoteSolidPass.lean) proves (1), the passage
statement, the volume interval and the application to diameter.
Both files are part of the [combined export](verify_exposure.py).

## Rational boxes at rational volume

Here is a written refinement for exact input data. When $v$ is
rational, (1) also holds with finitely many closed axis-parallel
**boxes with rational endpoints**. The marks may still be irrational.

To keep the last inclusion in (1), first choose a finite
$\epsilon/2$-net $E\subset B$ for the open balls. Cover $B$ by
finitely many open rational cubes that meet $B$ and have closures
in $U$. This is possible by density and compactness. The same
connectedness argument applies. Protect $Z$, the net $E$ and
the cube centers in the preceding construction. The small open
neighborhood of $T$ likewise admits a finite cover by rational
cubes meeting $T$ with closures in the neighborhood.

Add each remaining cube as two half boxes, split by its central
plane perpendicular to the first axis. Sweep from that plane to
the corresponding face, keeping the other two coordinates at
full extent. For every positive travel distance the added open
box meets the old interior near the protected center. Along this
sweep the volume is continuous piecewise affine with rational
coefficients. Indeed partition at the first coordinates of all
old faces and use the rational rectangular subdivision in the
other two coordinates. A rational target in the range therefore
has a rational stopping position, including on a constant piece.
Omit additions of zero extent.

For rational $M>0$ this gives finite certificates of every rational
$v$ strictly between zero and $O(M)$. A protected motion can be
approximated uniformly by linearly interpolating rational translations
and nonzero rational quaternion vectors, using normalized quaternion
rotations. Lift the original rotation path to unit quaternions on the
time interval, subdivide by uniform continuity and approximate all
samples closely. The interpolants then stay away from zero. Uniform
closeness on the compact body, with the original positive allowance,
preserves a smaller positive rational allowance including the end cuts.
On each segment the motion is rational in time with positive denominator.
The wall tests on the whole boxes and the full time intervals are
decidable by real quantifier elimination. Checking just the eight
vertices of a box at a reentrant corner would not suffice.

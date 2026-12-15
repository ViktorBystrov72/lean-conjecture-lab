# The limit comparison for varying axes

We finish the [theorem on accumulating switches](TILTED_ROWS.md).
All coordinates, hypotheses and plane inequalities are those of
that note. In particular a positive slope denoted by $s$ in a
material chart is $t$ for the first row and $v=t+O(t^2)$ for the
second. Denote its rescaled value by $\sigma=s/r$.

## Taking limits

Use any sequence $r\downarrow0$. In each row rescale the profiles
from (5) of the preceding note, writing
$$
       G_{r,Y}(\sigma)=r^{-2}G_Y(r\sigma),\qquad G=c,u,b .
$$
Work on the countable exhaustion by good height patches there.
One can use a common cutoff on each finite collection for each
profile. The choice does not affect the functions near zero.
For each patch the rescaled profiles are locally uniformly bounded
and equicontinuous in $(\sigma,Y)$ including $\sigma=0$. Indeed
convexity and the quadratic bounds give the Lipschitz bound $C L$
in $\sigma$ on $[0,L]$ by comparison to $2L$. The constant $C$
is independent of the patch for sufficiently small scales on that
patch. In height use concavity and the bounds on a larger interval
around the patch, with the height Lipschitz constant allowed to
depend on the patch.

Pass to a diagonal subsequence. The profiles converge locally
uniformly on these patches to $G^*_Y(\sigma)$, convex in $\sigma$,
with $0\le G^*_Y(\sigma)\le C\sigma^2$. On each patch the
$\sigma$ derivatives converge in $L^2$ over bounded intervals and
heights. For each height use convexity and convergence at every
point to obtain convergence of derivatives at differentiability
points of the limit, ignoring the null sets for the sequence.
Then use the slope bounds and dominated convergence. For $b$ on
the fixed patch $K_l$ of positive length there is also the lower
bound $b^*_Y(\sigma)\ge c\sigma^2$, with $c>0$. This follows from
(12) and the interior comparisons in [the growth proof](TILTED_ROWS.md#quadratic-growth-and-spacing).

Let $E_i$ be the closed limiting sets of full slopes after rescaling
for each row $i$. Use a subsequence with locally uniform convergence
of distance functions, possible since zero is in both sets before
taking the limit. Every bounded limit of full slopes belongs to the
respective set, and every member can be approximated along the
subsequence. The sets cover the positive half-line. Indeed the first
slope covers a neighborhood of zero on the right, each pose has
at least one label, and $v/r-t/r\to0$ on bounded rescaled intervals.
On complementary intervals of $E_i$ the respective $b^*_Y$ are
affine by passage to the limit on compact subintervals.

Use the Hilbert space
$$
       \mathcal H=\bigoplus_{i=1,2}
        \big(L^2(J_o)\oplus L^2(J_h)\oplus L^2(J_l)\big)_i
$$
with ordinary height measure. Denote the six profiles together
by $w(\sigma)$, and the vector constant $\gamma_i$ on each of
the three coordinates of row $i$ by $e$. Then $w$ is locally
absolutely continuous with the bounds of the
[scale identity](SCALE_IDENTITY.md). This follows also by integrating
the pointwise derivative in $\sigma$ and using Fubini.
The set of such limits over **all** subsequences is nonempty,
dilation invariant and compact in local $H^1$. More explicitly,
for a sequence of limits, use the bounds on the patches to take
a further subsequence converging on all patches, with derivative
convergence as before. Approximate its successive members by
original rescalings with $r<1/j$ and uniform errors below $1/j$
on the first $j$ patches up to time $j$, and the same accuracy
on the distance functions. This gives an actual limiting tuple.
For convergence in local $H^1$ of the limit curves use the common
quadratic and derivative bounds on the discarded heights as their
lengths go to zero. This argument does not require simultaneous
estimates on the original rescalings on all the discarded heights.

At every $\sigma>0$ and for each row there is an affine function
$h(Y)$ such that on all the corresponding good patches
$$
 \begin{array}{ll}
 c^*_Y(\sigma)\le h(Y),&
 u^*_Y(\sigma)\le\gamma_i\sigma^2-h(Y),\\
 b^*_Y(\sigma)\le\gamma_i\sigma^2-h(Y)
                   &\text{if }\sigma\in E_i .
 \end{array}                                                     \tag{1}
$$
Indeed choose original poses with slopes approaching the rescaled
time, full for that row if required. Pass to a limit of
$r^{-2}h_R(Y)$ using (4) of the preceding note and use the
defining inequalities of the envelopes. The affine coefficients
are bounded uniformly on compact time intervals. These choices
can use different original rotations for the two rows. The
following comparison explains why they can be combined.

## The comparison

Take trial profiles $\tilde G_Y$ and closed full-width sets
$\tilde E_i$ covering the positive half-line, all equal to the
limiting ones outside a compact subset of an interval $(a,d)$
with $0<a<d$. Assume the profiles are continuous on each good
patch times the time interval, uniformly Lipschitz in time over
all good heights on compact time intervals and uniformly bounded
there. Assume (1) holds for these profiles and sets, with at least
one affine choice on each row having coefficients bounded uniformly
on $[a,d]$. We require the inequalities on every good patch, not
at the omitted heights. Write $\tilde w$ for the trial curve.
Then
$$
           \int_a^d \|\tilde w'\|^2\,d\sigma
                \ \ge\ \int_a^d\|w'\|^2\,d\sigma .                \tag{2}
$$
The profiles need not be convex. We prove (2) by constructing
connected competitors at the original scale.

### Joining the rotations

For each $\sigma\in[a,d]$ allow all pairs of affine functions
$h_1,h_2$ with coefficients in a fixed large closed box satisfying
the first two trial inequalities of (1) on each row. Require also
the third inequality on a row $i$ with $\sigma\in\tilde E_i$,
choosing **one** such row as the full one at this pose. Impose
the corresponding label. If both choices are possible use the
union of these two families. For a fixed choice the fiber is
convex. When both choices occur they have a common point by
combining the two full affine choices, one for each row. Take
the box large enough to include these witnesses. The union,
forgetting the discrete label, is compact and connected over
$[a,d]$: the two labeled graphs are closed, and a separation
would project to disjoint compact sets covering that interval
because each fiber is connected. Both labels are kept at all
common points.

Implement each pair at scale $r$ with $t=r\sigma$. Write
$h_i(Y)=H_i-D_iY$ and prescribe $d_i=r^2D_i$ in the coordinates
of (2)–(4) of the preceding note. Solve exactly
$$
       c=d_1-\kappa_1 t,\qquad
       v=\frac{t+d_2 c}{1+\kappa_2 c},\qquad
       a_{\rm row}=d_2-\kappa_2 v .
$$
Here $a_{\rm row}$ denotes the coefficient called $a$ in the
rotation chart. Thus $v=t+a_{\rm row}c$ and the two rows are
perpendicular. The normalized frame is a continuous choice.
Use the prescribed right side $1+r^2 h_i(Y)$ in the outer
inequality (3) and $F_R-r^2 h_i(Y)$ for the inner one where
required. The coefficients of $Y$ have exactly the required
values for this to be a pair of parallel planes of unit separation.
Uniformly on the box,
$$
     s/r=\sigma+O(r),\qquad F_R/r^2=\gamma_i\sigma^2+O(r) .        \tag{3}
$$
Only the second slope needs a time correction.

Remove the original local part with $ra<t<rd$, keeping the boundary
poses and the rest of $S$. The replacement graph need not contain
those exact boundary poses. At each end join every old boundary
pose to a chosen new pair at that end as follows. Use a pair
satisfying the full inequalities on every row required by
$\tilde E_i$ there. At each end, for all sufficiently late $r$,
every label occurring on the old boundary belongs to this list:
otherwise a subsequence would put the corresponding endpoint in
$E_i=\tilde E_i$ there, a contradiction. Interpolate linearly
from the rescaled old affine data to the chosen pair, holding
$\sigma$ fixed, using the rotation formula above and keeping the
old label along the interpolation. The zero end of this interpolation
recovers the old rotation and old transverse positions exactly.
If both labels were present, use both.

The union of all these joins with the replacement is compact and
connected in rotation and wall parameters. For compactness take
the old boundary sets separately for each label. The old rotation
trace with its original affine wall data was a continuous graph
over $S$. Each point of its retained boundary meets the inserted
connected set. The resulting total trace is connected: a clopen
part disjoint from the inserted set would give a clopen part of
the original $S$ away from the boundary, since the removed open
band has no other boundary there. The original supports can be
described globally by continuous transverse wall positions in
unit-normal coordinates, using the displayed chart only within
the modified band. This avoids assigning chart coordinates outside
it. Equivalently the same connectedness proof applies just to
rotations, with all requested tests imposed at repeated rotations.

### Height bounds and the actual body

Keep $0\le y\le H$ as a fixed bound. On the inserted part including
joins use the inner test for a partial row whenever
$Y>1-C_0 r$ in its material chart. Indeed the corresponding new
height coordinate differs from $Y$ by at most $C_0r/2$ up to a
constant on a bounded neighborhood of the body. So the alternative
$Y\le1-C_0r$ guarantees distance from the new minimum in that
coordinate at most one. Keep all original height support bounds
as additional fixed tests. Retain all clauses at the untouched
poses, including the original tests at the two ends. For new poses
the prescribed transverse outer walls may be looser than actual
supports. Replacing them by actual supports for the normalization
can only improve the differences in the tests. The specified
labels therefore suffice for the original relaxed problem.
They give a closed cover of the resulting rotation set, and
at any shared rotation both full widths hold on the resulting
material. The two support placements are joined by a translation
interval there. The marked slides are unchanged as requirements.

Use the compact material component from the
[inward displacement argument](MOVING_SLABS.md#local-changes-preserve-the-material-component).
All altered clauses limit to original ones at $p$, including the
partial disjunctions and the two full planes. Every possible lost
old point limits to one of the four transverse faces. On the
strict patches below all indicated gains attach in the same
component. To see why a change in indexing is harmless, the old
and new compact families of clauses approach each other since
only clauses tending to those retained at zero have been changed,
added or erased. In the inward boxes both intersections are
epigraphs with a common strict top disk. The fixed small inward
displacement sends the old body into the new intersection, and
the segment from each surviving point stays in that intersection.
Thus we can count all retained old material plus local gains in
a single compact connected competitor. This argument includes
the extra partial threshold clauses, explaining their inclusion
at $p$ in the inward hypothesis.

### Localization and discarded heights

Every loss from the old body has, for at least one row,
$$
           |q|\le C_1 r,\qquad |X-1|\le C_1 r^2
                         \quad\text{or}\quad
           |q|\le C_1 r,\qquad |X|\le C_1 r^2.                  \tag{4}
$$
Indeed an outer or inner failing inequality has slope between
$ra/2$ and $2rd$ for small $r$ and centered datum $O(r^2)$.
Compare with the unchanged full tests at zero and at a later
full slope between $(2d+1)r$ and $C_2 r$, available by the
[spacing bound](TILTED_ROWS.md#quadratic-growth-and-spacing).
It is outside the changed band also in the first time coordinate.
Subtracting the two inequalities from the failing one bounds
$q$ on both sides, and then bounds $X$ as claimed.
A failed disjunction requires a failed inner inequality, so this
estimate includes all height effects.

Consequently losses cost at most $C_3r^3$ per height and endpoint,
uniformly in all heights. At a fixed height outside the corresponding
line set in (1) of the preceding note there are eventually no such
losses by closedness, aside from the single threshold height.
Thus if finitely many compact good patches cover each of the six
sets up to length $\epsilon$, the limsup of the discarded losses
divided by $r^3$ is at most $6 C_3\epsilon$ by dominated convergence.
One may count a loss more than once in this upper bound. On the
chosen patches the four endpoint neighborhoods in (4) are disjoint
for sufficiently small $r$ since the other transverse pair is
strict at $p$. This remains true if $C_1$ is increased by any
fixed amount. Treat overlapping patches for a given endpoint by
their union.

### Volume on a good patch

Take a common sufficiently small fixed cutoff for each chosen
family of patches. Work with the corresponding profiles $G_Y$
in (5) of the preceding note. On the compact positive rescaled
interval of the alterations, set
$$
  \widehat G_Y(s)=G_Y(s)+r^2\big(
       (\tilde G_Y-G_Y^*)(s/r)-\eta_r\chi(s/r)\big).               \tag{5}
$$
Extend this formula by zero change off the support. The smooth
nonnegative cutoff $\chi$ is compactly supported in $(0,\infty)$
and equals one on a neighborhood of $[a,d]$. We can take
$\eta_r\downarrow0$ along the sequence so that (5) gives
**sufficient bounds** for the outer or inner endpoints in the
respective height windows. For the outer bound we mean
$X+s q\le 1+\widehat c_Y(s)$, and for the inner one
$-X-s q\le\widehat G_Y(s)$ with the appropriate $u$ or $b$.

For the inserted poses use (1) with the new profiles, uniform
convergence on the chosen patches, (3) and the uniform Lipschitz
bounds of the trial profiles in time. For the joins each old
endpoint datum satisfies the same trial inequalities up to $o(1)$
in rescaled units for its own label, since trial profiles agree
with the old limits near the ends. Each new endpoint satisfies
them exactly at the rescaled time of the join. The interpolated
data satisfy them with $o(1)$ error by linearity, again using
(3). This is uniform even when there are infinitely many boundary
poses. For retained poses the trial differences vanish at their
rescaled slopes for small $r$, since their support is compact
in $(a,d)$ and the two time coordinates differ by $O(r)$ there.
Decreasing the original sufficient bounds is harmless. These
facts give the required $\eta_r$ for any finite collection of
patches. For small $r$ all patches are separated from the enlarged
threshold strip, so there is no window error on them.

Use $Q=q$ for outer, $Q=-q$ for inner profiles, with the proper
additive constant for $X$ or $-X$. Let
$\phi_G(Q)=\min_{s\ge0}(G(s)-sQ)$ on the fixed compact profile
domain. The difference $\phi_{\widehat G}-\phi_G$ has magnitude
$O(r^2)$ and is supported in $|Q|\le C_4 r$. Indeed, when it
is nonzero at least one minimizing slope is in the compact
rescaled support of the changes. Compare it to two bracketing
unchanged profile values at fixed rescaled distances from that
support, of size $O(r^2)$ by the growth estimates. The bounds at
zero and either bracket also show that the two endpoints involved
are within $O(r^2)$ of the appropriate face in that range.
Increase $C_4$ if necessary to cover (4).

For $Q\ge0$ in this range the old endpoint is precisely the one
calculated by $\phi_G$. The other tests are strict in the
neighborhood, and the small negative slopes give bounds at
least zero by their signs at these heights. The datum at zero
bounds both minima above by zero. Filling of the old intersection
there and attachment to the new component show that the signed
endpoint change computed by the two minima is a lower bound on
the volume change per $(Y,Q)$. For $Q<0$ the old positive-slope
minimum equals zero. The new one is at most zero. Here unchanged
negative slopes can cut off some of the interval, but this can
only *reduce* the loss estimated by the positive-slope minima.
In particular no gain on the negative side is needed. The
neighborhoods cover all losses at the chosen heights by (4).

Finally the [one-dimensional area formula](ROLL_LIMIT.md#a-one-dimensional-area-formula)
gives
$$
 \int_{\mathbb R}(\phi_{\widehat G_Y}-\phi_{G_Y})\,dQ
 \ \ge\ \frac12\int\big((G_Y')^2-(\widehat G_Y')^2\big)\,ds.     \tag{6}
$$
It suffices to restrict both profiles to a common shorter interval
with endpoints unchanged and bracketing the changes at fixed
rescaled distances. Alternatively use the full domains; if slopes
at the distant endpoint are unbounded, truncate after a fixed
positive interior slope and before the end. For precision in the
truncation argument, when $|Q|\le C_4 r$, the omitted positive
data on a fixed compact region away from zero have a uniform
strict margin on the chosen patches. The same holds for the
convex envelope there, since its values are strictly positive
at every positive argument by the compact interpolation formula,
strictness and the zero datum at zero. Hence this fixed truncation
does not affect the minima for such $Q$. Outside that range both
differences vanish by the two-bracket argument, increasing $C_4$
if necessary. The truncated old profiles are Lipschitz by
convexity and the zero initial derivative. Equation (5) preserves
the endpoint values. This justifies the use of (6) without any
regularity of the far end of a slope set.

Divide by $r^3$ and use $L^2$ convergence of rescaled derivatives
on the compact time and height patches, including the vanishing
cutoff in (5). The resulting lower bound for the signed volume
change is half the old minus the trial squared derivative integrals
on those patches, up to the discarded loss bound. The constants
in (4) are independent of the patches. Let $\epsilon\downarrow0$
and use the uniform time derivative bounds of the limits and
the trials. Maximality implies (2).

## Finishing the proof

Both changes of $v=\sigma^2e/2-w$ in the
[scale identity](SCALE_IDENTITY.md#statement) meet the hypotheses
of (2). For the first, multiply $h(Y)-\gamma_i\sigma^2/2$ by
the same positive factor as $v$, preserving (1). For the second,
transport this centered affine function and both closed sets
by the same change of time as the profiles. Use an interval a
little wider than the support of each smooth test. These choices
have uniformly bounded coefficients on the interval, and the
profile derivative bounds give the trial regularity.

If both $E_i$ contain $[a_0,d_0]\subset(0,\infty)$, remove the
first requirement on $(a_0,d_0)$, using the second throughout.
Replace just $b^*_Y$ of the first row by its chord there. This
satisfies the same comparison hypotheses on a slightly larger
time interval, using the original affine choices. All four
conditions of the [scale identity](SCALE_IDENTITY.md) would
now hold, which is impossible. This excludes the assumed
accumulating switches.

The result does not show that every candidate switch has the
line contacts, two strict height signs and common inward directions
used here. It also does not address a non-path-connected component
of an individual rotation label.

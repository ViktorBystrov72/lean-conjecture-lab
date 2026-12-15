# A switch cannot release a free patch of a supporting face

Let $B$ be a relaxed maximizer and $S$ a marked compact connected
rotation trace as in [the varying-axis calculation](TILTED_ROWS.md).
Let $p$ be an unmarked switch, normalized there by $0\le x,z\le1$,
$0\le y\le H$, with both transverse widths one. Keep the two
material row charts of that note. Write $\mathcal O_i$ and
$\mathcal I_i$ for the actual contacts of $B$ with $X=1$ and
$X=0$ respectively. For clarity, height and transverse position
in a row chart are denoted by $Y,Z$.

In this note use the following **local** direction hypothesis.
At each point of $B$ on either of the segments $X=0,\ Y=1$
in the two charts, a direction strictly improves all active
material wall branches, including both at a tie. Use the original
normalized wall system, with both height supports and the two
redundant partial clauses at $p$. No such direction is required
at the rest of the transverse faces. There is an exception:
one need not require the direction hypothesis at all if the
particular angular velocity used below fixes the middle row to
first order at $p$.

Call a contact free here if it is strict for every test from
rotations other than $p$, lies in $0<Y<H$ and is strict for the
other transverse pair at $p$. Omit the threshold $Y=1$ from this
definition as it has zero face area. The strictness is pointwise.
The free contacts form a Borel set by exhaustion away from $p$.

## The area test

Take any limiting direction of switches at $p$, in smooth
rotation coordinates. Let $L_i(Y,Z)$ be the derivative of the
normalized outer linear form of row $i$ in this direction. We
use coordinates with the row form equal to $X$ at $p$ and ignore
additive constants by absorbing them in the wall positions.
The derivative is linear in $Y,Z$ up to a constant, since the
unit row has zero derivative along itself. We have
$$
            \max_{\mathcal O_i} L_i\le
            \min_{\mathcal I_i} L_i .                            \tag{1}
$$
Indeed every pair of these contacts satisfies the full unit
width test at the approaching switches. Differentiate along
the sequence. Choose any $m_i$ between the two sides of (1).

**Area test.** Almost every free outer and inner contact, in
planar area on the corresponding face, satisfies $L_i=m_i$.
In particular if the row derivative is nonzero, both free contact
sets have zero area.

**Proof.** Suppose a compact subset $E$ of the free contacts of
one face has positive area and a strict improvement bounded below
by $4b>0$. For an outer contact the improvement is $m_i-L_i$,
and for an inner contact it is $L_i-m_i$. Such a set exists in
case of failure by regularity of area. All statements below can
use this same $E$ and $b$.

Use unit-normal test coefficients in material coordinates. In
each row the tests are an upper support bound $C_R$ for a form
$N_R$, an inner bound $N_R\ge C_R-1$ where required, and for a
partial row the alternative that the corresponding height form
is at most one above its old minimum. Keep the height support
bound too. These forms can be written locally with fixed origins
in either material chart. At $p$ they use $X$ for the transverse
form and $Y$ for the height. The bounds away from the small
rotation neighborhood and the marked tests stay unchanged.

Take a sequence of neighborhoods of $p$ in $S$ shrinking to
$p$, missing the marks. Use a continuous cutoff $\chi$ supported
in the current one, equal to one in a smaller neighborhood.
Change the rotations by a smooth angular flow in the given
direction for time $\delta\chi(R)$, with $\delta>0$, and the
outer positions to $C_R+\delta\chi(R)m_i$ in the corresponding
charts, using the same positions for the opposite unit walls.
Keep the old material height support inequalities as additional
fixed bounds. We first allow a common error $o(\delta)$ on all
tests, as made precise below.

On an old material point satisfying a given transverse branch,
its new violation of that branch is at most $\lambda\delta$,
where $\lambda$ can be made arbitrarily small by shrinking the
rotation neighborhood and then taking $\delta$ sufficiently small.
Indeed a contrary sequence would have a limiting point on the
corresponding face with strictly adverse derivative, forbidden
by (1). This works for an inner inequality whenever it was
satisfied, independently of the height. For a partial clause
whose inner inequality originally failed, an adverse change of
height of order $\delta$ is possible. We describe a correction
for precisely this case.

Let $K$ be the compact subset of $B$ on the two indicated threshold
segments. For any sufficiently small $\epsilon>0$ use a smooth
material vector field $U_\epsilon$ supported in the $\epsilon$
neighborhood of $K$, disjoint from $E$. It has uniformly bounded
size and derivative at most $C/\epsilon$. On $B$, its pairing
with the inward normal of any active original branch is
nonnegative. On the $\epsilon/3$ neighborhood of $K$ it improves
the active branches by a fixed large amount. More precisely
we can require this last improvement for branches converging to
an active branch at $K$, for points and indices sufficiently close
to the corresponding active data and in this smaller neighborhood.
To construct the fields, take a fixed finite cover of $K$ by
strict improving directions and use a smooth partition of unity
with supports inside the corresponding open sets. Closedness of
the active data and compactness allow a common strictly positive
margin before multiplying by a fixed large constant. Multiply
by a smooth cutoff between the indicated tubes. For example
mollify the indicator of the $2\epsilon/3$ tube at scale
$\epsilon/6$. This gives the stated derivative bound. If $K$
is empty use zero. In particular
$$
                  \left|\int_B\operatorname{div}U_\epsilon\right|
                            =O(\epsilon)                        \tag{2}
$$
since the two segments have tube volume $O(\epsilon^2)$.

Use the deformed body $(\mathrm{id}+\delta U_\epsilon)(B)$.
The height branch in the changed partial clauses can use the
old height form and its old threshold reduced by $C_0\delta\chi$.
Indeed on the bounded material neighborhood the change from
old to new height form is at most $C_0\delta\chi/2$ for a
uniform constant, and the old height support bound still applies
up to its permitted error. Choose the large constant in the
field construction to dominate $C_0+1$. If the middle row is
stationary to first order at $p$, take $U_\epsilon=0$ instead
and use a constant in place of $C_0$ tending to zero with the
rotation neighborhood and the maximum time.

Here is the uniform error argument for the deformed material.
For fixed $\epsilon$, take the neighborhoods sufficiently small
and then $\delta$ sufficiently small, allowing an arbitrarily
small fixed multiple $\lambda\delta$ of error, with the constant
multiplied by two if necessary.
At unchanged clauses a sequence with adverse first derivative
would limit to an active original branch with adverse pairing
with $U_\epsilon$, impossible. For a disjunction use a branch
initially satisfied and pass to a limit where the companion is
weakly failing. At a changed transverse inequality the same
argument adds the non-adverse flow derivative in (1) times the
nonnegative cutoff. If only the height branch of a partial test
was initially satisfied and the new clause fails beyond the
permitted error, then in a contrary sequence with neighborhoods
shrinking and times tending to zero the original point limits to
$X=0,\ Y=1$. This uses the full width at $p$ and the old failure
of the inner inequality. At this limit the height branch is active
in the redundant disjunction. The strictly improving field therefore
covers the threshold reduction, a contradiction. In the stationary
middle-row case the reduction itself is arbitrarily small. The
argument establishes the error claim, including old support bounds.
It only needs compactness of the original indexed families. The
cutoffs may vary with the neighborhood.

Attach to $E$ the segments of length $b\delta$ in the outward
face direction. These points are feasible up to the same errors.
Indeed on a fixed small rotation neighborhood every changed
transverse inequality for this face at cutoff one improves by
at least $2b\delta$ on $E$ for small $\delta$, by continuity.
The other row and the height supports have room. For an inner
contact we may use the full improved inner plane when originally
required. If it was not satisfied at a partial pose and $Y<1$,
the height branch is uniformly strict near $p$ after taking
a compact subset separated from the threshold. For $Y>1$ the
inner plane was required there. Outside the smaller neighborhood
where $\chi=1$, use the uniform strictness on $E$ for the remaining
compact family away from $p$, taking $\delta$ small for the fixed
neighborhood. We use the strict branch of each disjunction.
These segments meet the deformed body at their bases and add
$b\delta |E|$ in volume. They lie outside the old supporting
plane, and the field is supported a positive distance from $E$,
so their open parts miss the deformed body for small $\delta$.

For fixed $\epsilon$ the deformation is injective for small times,
and by (2) the resulting compact connected material has volume
at least
$$
                V+b\delta |E|-C\epsilon\delta-O_\epsilon(\delta^2).
$$
The actual normalized pair differences and disjunctions now
have error at most $C_1\lambda\delta$, since each is formed from
an outer bound and an opposing bound. This also holds for the
changed height forms by the threshold correction. Scaling by
$(1+C_1\lambda\delta)^{-1}$ gives a legal relaxed competitor:
the rotations and old labels on the connected source trace,
with the usual translations and intervals at switches, supply
the passage. Choose first $\epsilon$ and then $\lambda$ so small
that the strict volume gain survives this last correction for
all sufficiently small $\delta$. The diameter margin also persists.
This contradicts maximality and proves the area test. Scaling is
used solely in this contradiction with a strict gain.

## When the contact lines follow from the geometry

Assume in addition that in each row the **full** differences of
outer and inner heights have both strict signs, and that in each
row at least one inner contact is free and strictly low ($Y<1$).
For this conclusion it suffices to have one nonconstant limiting
direction of switches, with the direction hypothesis for it as
above. We prove that all the outer and inner contacts of a row
lie on a common projected line
$$
                           Z=\alpha_i+\kappa_i Y .                \tag{3}
$$
Here the projections are onto the $(Y,Z)$ plane. No prior
length assumption is used.

Write a nearby row in the [slope coordinates](TILTED_ROWS.md#statement-and-coordinates)
as $X+kY+sZ$ before normalization. At every full pose of that row
one has $|k|\le C|s|$, by applying the two fixed differences of
opposite strict height signs and absorbing the quadratic error
$(k^2+s^2)/2$. At switches both estimates hold, so by the
orthogonality equation $v=t+ac$ the slope $s$ in either row is
comparable in absolute value to the rotation displacement. In
particular the limiting switch direction changes both rows.
The area test applies to each.

There must be full poses on $S$ approaching $p$ with each sign
of the slope in the row in question. Otherwise take the strictly
low free inner point. At any different sufficiently close full
pose the slope is nonzero: if it vanished, the row would be the
same and the inner contact would not be free. Suppose for example
all these slopes are positive. In the plane $X=0$ move the point
a little by $\Delta Z>0$ with $|\Delta Y|\le\Delta Z/(2C+2)$.
Every such full inner inequality becomes strict, since
$s\Delta Z+k\Delta Y>0$. The nearby partial tests are strict
there by the low height, and the other row and height supports
are strict. All remaining tests are strict by compactness away
from $p$, using a sufficiently small sector. The whole sector is
therefore in the feasible intersection and, apart from the vertex,
free as regards those tests. It belongs to $B$: every point of
a smaller sector has an inward half-neighborhood of feasible
points, using $X$ as inward coordinate for nearby full planes.
Such points attach to the original contact along the sector, so
a missing point would allow a positive-volume connected enlargement
by closedness. This gives positive free area, impossible. Negative
slopes use $\Delta Z<0$.

Pass to subsequences with $k/s\to k_+$ and $k/s\to k_-$ for the two
signs, still using full poses, not necessarily switches. Every
contact difference satisfies
$$
        \Delta Z+k_+\Delta Y\le0,\qquad
        \Delta Z+k_-\Delta Y\ge0.
$$
The two strict height signs imply $k_+=k_-$ and thus equality
for every difference. This is exactly (3).

Finally, if there is an inner contact at height at least one in
the same row, its strictly low free point gives **positive length**
on $J_l$. Move a short distance from that point towards the other
along (3). Every full plane is satisfied by convexity, nearby
partial clauses by low height, and other tests strictly by
compactness off the small neighborhood. The same attachment
argument puts this short interval in the body. Similarly if there
are two distinct outer heights and at least one of their contacts
is free, the outer segment near it lies in $J_o$ and has positive
length: the outer plane is imposed at every nearby pose.

In particular, under the common inward and almost everywhere
strictness conditions of [the one-row theorem](ONE_ROW.md),
strict straddling by the high contacts in each row, a free strictly
low contact in each, and two distinct outer heights including a
free contact on at least one row, an accumulation of switches
is impossible. This last application uses (3) to obtain the
line data and the preceding segment argument to supply the
positive lengths. The area test alone does not exclude contacts
simultaneously constrained at other rotations.

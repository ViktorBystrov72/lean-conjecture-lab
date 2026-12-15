# Changing a switch in the limiting roll profiles

This extends [the axial transfer result](AXIAL_TRANSFERS.md).
Keep the pure roll arc, common inward directions and the
positive-length contact lines with almost everywhere strict
remaining tests. **Drop both restrictions on the means** in
conditions 2 and 3 of that result. Then the conclusion still holds:
one of the two labels works on a whole sufficiently small one-sided
interval. This includes equality of the outer and low contact means,
where a tilt alone need not give a contradiction.

The proof uses two scales of change. First we vary wall translations
and tilts infinitesimally. We then take a limit on shrinking roll
intervals, where changing a switch has an explicit energy cost.
The comparison is with compact connected traces and bodies at unit
width throughout.

## Estimates before rescaling

Suppose to the contrary that $I_x,I_z$ both accumulate at $0+$.
Use the notation of [the first-row argument](AXIAL_TRANSFERS.md#three-convex-functions-for-the-first-row).
Work separately with each transverse row, exchanging the two labels
for the second row as there. Subtract the common tangent data:
$$
   c(t)=C(t)-1-vt,\qquad u(t)=U(t)+vt,\qquad
   b(t)=V(t)+vt,\qquad \omega(t)=\sqrt{1+t^2}-1 .
$$
These are local scalar functions. The first three are convex,
nonnegative and vanish at zero with zero right derivative.
Their second derivative measures are $\mu_o,\mu_h,\mu_l$.
In the formulas for a single row write $E$ for the closed set
of slopes where its **full** slab is required ($D$ for the first
row and $A$ for the second). All equations below hold on a small
positive half interval. We have
$$
    u\le b,\quad c+u\le\omega,\quad
    E=\{c+b\le\omega\},\quad
    \operatorname{supp}\mu_h\subset\{c+u=\omega\},\quad
    \operatorname{supp}\mu_l\subset E.                         \tag{1}
$$

The proof of the [two test estimate](AXIAL_TRANSFERS.md#two-independent-tests-from-the-same-tilt)
did not use the restrictions on means. In its translation test
$g=0$ there is **no** height-threshold cost. Thus, with
$\tau=\mu_o+\mu_h+\mu_l$, we have on $(0,r)$ for small switch $r$
$$
       |l_o\mu_o-l_h\mu_h-l_l\mu_l|\le\epsilon(r)\tau
                   \quad\text{as measures},\qquad \epsilon(r)\to0 .
                                                                    \tag{2}
$$
Indeed test with arbitrary compactly supported continuous $f$ and
then approximate the sign on a Borel set in $L^1(\tau)$.
Since all lengths are positive there are constants $0<k<K$ such that
$$
      k(\mu_h+\mu_l)\le\mu_o\le K(\mu_h+\mu_l),\qquad
      k b\le c\le 2K b .                                       \tag{3}
$$
For the second pair integrate twice with the initial conditions at
zero and use $0\le u\le b$.

In fact $c+b\ge\omega$ everywhere sufficiently near zero. On an
open interval where $c+b<\omega$, both inner measures vanish by
the envelope construction (the low envelope has no contact with its
data). The outer one vanishes by (2). An affine sum cannot be strictly
below the strictly convex $\omega$ between two points of equality.
Use zero as a left endpoint if needed, and first restrict to the
interval up to any small slope with $c+b>\omega$, available by
the accumulation assumption. Consequently
$$
 c+b=\omega\ \text{on }E,\qquad
        c_0 t^2\le b(t)\le C_0t^2                              \tag{4}
$$
for positive constants. The bounds follow from (3), $c\le\omega$,
and $\omega(t)\asymp t^2$.

On a component gap $(a,d)$ of $E$ the function $b$ is affine.
In particular the ratios $d/a$ are bounded for gaps sufficiently
near zero. For $d\ge 2a$ use
$b(2a)\ge a b(d)/(d-a)\ge c_0 a d$ and $b(2a)\le 4 C_0 a^2$.
The gap endpoints are switches. Thus for every small $t>0$ there
is a switch in $[t,C_1t]$ for a uniform $C_1$. Indeed if $t$ is
not a switch use the right end of the gap of the appropriate row.
The same argument toward the left gives switches on both sides at
comparable scales.

## Limits on the whole positive half-line

Take any sequence $r_n\downarrow0$. In each row rescale
$$
             c_n(s)=c(r_n s)/r_n^2
$$
and similarly $u_n,b_n,\omega_n$. The functions are defined on
increasing intervals. The bounds, convexity and zero right derivatives
give local uniform bounds on the functions and their slopes, also
at zero. Along a subsequence they converge locally uniformly to
$c_*,u_*,b_*$ and $f(s)=s^2/2$, with derivatives converging almost
everywhere and in $L^2$ on each bounded interval. Use the same
subsequence for both rows and for convergence of the two closed
sets $r_n^{-1}E$ by local convergence of distance functions. Such a
subsequence exists by the common point zero and the 1-Lipschitz
bound on the distances. Denote the limits by $E_x,E_z$. They are
closed, cover the half-line and have arbitrarily large points by
the bounded gap ratios. Convergence means that every bounded
limit of members belongs to the limit set and every point of the
limit set is approximated by members.

For one row write $E_*$ for its limiting full-width set. We have
$$
 \begin{gathered}
 0\le u_*\le b_*,\qquad c_*+u_*\le f,\qquad
 c_*+b_*=f\text{ on }E_*,\qquad c_*+b_*\ge f,\\
 \operatorname{supp} b_*''\subset E_*,\qquad
 \operatorname{supp} u_*''\subset\{c_*+u_*=f\},\qquad
 c_0s^2\le b_*(s)\le C_0s^2 .                                  \tag{5}
 \end{gathered}
$$
For the support assertions use local affinity on compact intervals
away from the indicated sets before passing to the limit.

Both first variation tests become exact:
$$
       l_o c_*=l_h u_*+l_l b_* ,\qquad
       l_o m_o c_*=l_h m_h u_*+l_l m_l b_* .                    \tag{6}
$$
Indeed on every bounded interval in the rescaled variable the
second derivative measures are the pushed-forward original measures
divided by $r_n$. They have uniformly bounded mass there by the
slope bounds. Use (2) and the tilt test with a switch between
$(L+1)r_n$ and $C_1(L+1)r_n$ to cover the interval $[0,L]$.
The error from protrusions after division by $r_n$ is $O_L(r_n^2)$
since $M(r)\le r$. Thus both relations hold for the second derivative
measures on the open half-line, and the zero initial values and
derivatives give (6).

If $E_*$ has a gap, then
$$
                u_*=0,\qquad m_o=m_l.                           \tag{7}
$$
To see this, $m_l<1<m_h$ in the coordinates of the row. Since $b_*>0$
away from zero, (6) forces either $u_*=0$ or $u_*=\alpha b_*$
for a constant $0<\alpha\le1$. In the second case the common
support of $u_*''$ and $b_*''$ contains a positive point, since the
quadratic bounds exclude global affinity. At such a point both
sums in (5) equal $f$, so $\alpha=1$. This forces $c_*+b_*=f$
everywhere and (6) makes $b_*$ a positive multiple of $f$. It
cannot be affine on a gap. This gives (7).

For a closed set $F$ containing zero and unbounded to the right,
write $Q_F$ for $f$ on $F$ extended by chords on its complementary
intervals. Equations (5)–(7) give on a row with gaps
$$
      c_*=\beta Q_{E_*},\qquad b_*=(1-\beta)Q_{E_*},
      \qquad\beta=\frac{l_l}{l_o+l_l}\in(0,1),\qquad
      \beta Q_{E_*}\le f.                                      \tag{8}
$$
No gap starts at zero by the quadratic bounds. If a row has no gaps
we still have (5) and the quadratic bounds for that row.

## The energy comparison in the limit

Here we prove the local comparison used below. In each row take
continuous locally Lipschitz trial profiles
$\tilde c,\tilde u,\tilde b$ differing from their limits only in a
compact subinterval of $(0,\infty)$. They need not be convex.
On a closed interval $[a,d]$ with $0<a<d$ require just one label,
with both labels allowed as requirements at the endpoints. Thus
the newly enforced full-width set for one row includes the whole
interval and the other one loses its requirements in the open
interval. In either row keep the old limiting set elsewhere,
and for definiteness require both full widths at the two endpoints.
Write $\tilde E$ for each resulting full-width set. The required
profile inequalities are
$$
           \tilde c+\tilde u\le f,\qquad
           \tilde c+\tilde b\le f\ \text{on }\tilde E .          \tag{9}
$$
Then the following sum over the two rows is nonnegative:
$$
 \sum_{\rm rows}\frac12\int_0^\infty
   \big[l_o(\tilde c'^2-c_*'^2)+l_h(\tilde u'^2-u_*'^2)
                 +l_l(\tilde b'^2-b_*'^2)\big]\,ds\ \ge0.       \tag{10}
$$
Only differences of squared derivatives on a bounded interval are
integrated. The comparison permits an entire interval to change its
label. It does not assume that the finite-scale switches at its ends
are in the desired positions.

### A one-dimensional area formula

For a Lipschitz function $P$ on $[a_0,d_0]$ let
$\phi_P(z)=\min_t(P(t)-tz)$. For convex $P$,
$$
      \phi_P(z)=P(a_0)-a_0z-\int_{a_0}^{d_0}(z-P'(t))_+\,dt .
$$
This follows by integrating the negative part of the derivative
up to a minimizer. If $P_0$ is convex and $P_1$ Lipschitz with the
same endpoint values, then
$$
 \int_{\mathbb R}(\phi_{P_1}-\phi_{P_0})\,dz
       \ \ge\ \tfrac12\int_{a_0}^{d_0}(P_0'^2-P_1'^2)\,dt.     \tag{11}
$$
First take $P_1$ convex. Integrate the displayed formula for both on
a symmetric interval containing all slopes in its interior. The
integral of $(z-p)_+$ is $(R-p)^2/2$ for radius $R>|p|$.
The linear terms cancel by equality at both endpoints and there is
no difference outside. For general $P_1$, its convex envelope gives
the same minimum, retains endpoint values and has no larger squared
derivative integral. Indeed it replaces disjoint open intervals by
chords, and agrees together with the derivative almost everywhere
on the remaining contact set. This proves (11). The same result
holds with $+tz$ by reflection. The profiles used before rescaling
are Lipschitz on their compact domains, since the data are Lipschitz
and linear interpolation over gaps preserves the bound.

### Imposing trial profiles before passage to the limit

Keep the original rotations and change the required labels on
$[r_n a,r_n d]$ exactly as in the comparison. Keep the old labels
outside this interval, and both at the ends. This gives a closed cover
of the arc by the two required sets, and the rest of the compact trace
is unchanged. In each row use the new outer plane positions specified
by
$$
 \hat c(t)=c(t)+r_n^2(\tilde c-c_*)(t/r_n)
$$
with the old affine part restored. Impose the corresponding full
unit slab where required and the usual inner test for heights in
the high window everywhere. There is no change in the middle row or
the height thresholds. For calculations write $z-v$ for the transverse
coordinate in the first row chart. The two bounds, including this
change, are then
$$
     x+t(z-v)\le1+\hat c(t),\qquad
     -x-t(z-v)\le\omega(t)-\hat c(t).
$$
The second bound is used on the appropriate angles and heights.
Use the analogous formulas in the second row chart.

For the high and low windows respectively take the following
**sufficient** inner bounds in place of the right side of the second
inequality:
$$
 \begin{split}
 \hat u(t)&=u(t)+r_n^2\big((\tilde u-u_*)(t/r_n)-\eta_n\chi(t/r_n)\big),\\
 \hat b(t)&=b(t)+r_n^2\big((\tilde b-b_*)(t/r_n)-\eta_n\chi(t/r_n)\big).
 \end{split}                                                    \tag{12}
$$
Use these bounds throughout the old convex-envelope domains of
$u,b$ to estimate volumes. These domains contain all the new
requirements for large $n$, since each has positive right endpoint.
The cutoff $\chi$ is nonnegative, smooth and compactly supported
in the positive half-line and is one on an interval containing
$[a,d]$ and all the changes of the trial profiles in its interior.
There is a choice $\eta_n\ge0$, $\eta_n\to0$, for which (12) is
sufficient. On that compact interval use local uniform convergence
and (9). For the low window, each bounded limit of rescaled required
full-width points lies in $\tilde E$, including possible limits
at the two ends of the interval. Thus the maximum positive error
on the new required points, in rescaled units, tends to zero.
Off the changes, decreasing a sufficient old inner bound preserves
sufficiency. The use of this error cutoff leaves all derivatives
converging in $L^2$ on the fixed rescaled interval.

The assumptions about the two contact lines let us apply (11) with
the three length weights. We give some details to track possible
losses of material and the order of the remainder.

* Before the changes the two endpoint functions in each window are
  exactly the minima from $c$ and either $u$ or $b$, including
  the indicated constant and signs. The first-row endpoint changes
  using the trial bounds are supported in $|z-v|\le C_2 r_n$
  and are at most $C_2r_n^2$ in magnitude. For the latter use
  the sup norm of the changes in the three profiles. For the
  former, a minimizing label of the old or new profile must be
  in the fixed rescaled compact interval of the changes. Compare
  with two unchanged labels bracketing that interval at rescaled
  distances at least a fixed positive constant from it. All the
  tangent-subtracted values are $O(r_n^2)$ there by the quadratic
  bounds. The two affine comparisons give $|z-v|=O(r_n)$.
  At a changed endpoint $x$ is within $O(r_n^2)$ of the relevant
  end $1$ or $0$. The same estimates hold in the other row
  chart. The four resulting neighborhoods in the transverse square
  are disjoint for large $n$ because $v,v'$ are interior values.
* At almost every height of each of the three contact sets the
  whole trial signed change in the indicated window counts toward
  a lower bound on the volume difference. Indeed the other tests
  are strict at the limiting point, the opposite endpoint is
  separated, and the local old feasible set is filled by $B$.
  At a height outside the corresponding closed line contact there
  is eventually no loss there, by closedness of $B$. A separating
  threshold height has zero length. Equivalently one can first
  choose compact subsets of the strict heights and use outer
  neighborhoods of the old line contacts, as in the
  [tilt argument](AXIAL_TRANSFERS.md#volume-for-the-auxiliary-tests).
  The bound per height is $O(r_n^3)$, so the error in this lower
  bound after multiplication by the lengths is $o(r_n^3)$ by
  dominated convergence. Possible gains elsewhere can be ignored.
* The actual competitors use the changed roll clauses, with the
  sufficient inner bounds used only in the volume comparisons.
  They can be taken in a single compact component by the
  [inward displacement argument](MOVING_SLABS.md#local-changes-preserve-the-material-component).
  Indeed new and erased clauses have limiting slopes zero, with
  both labels still imposed at zero. The outer positions converge
  uniformly, and the changed half-spaces and disjunctions limit
  to old clauses. The common inward directions at the possible
  limiting contacts give local boxes and a shifted connected core
  as in that argument. The portion retained from $B$ and the local
  gains above lie in this component. The full tests satisfy the
  two-row requirements with the unchanged axial height bounds.
  Connecting the prescribed labels at their overlap gives a
  relaxed passage with the old marks.

Finally apply (11) to each of the three profiles. The additive
constant in the first bound cancels. Subtracting the linear
tangents has already been accommodated by translating or reflecting
the transverse coordinate in the integral. After division by $r_n^3$
the right hand sides converge by the $L^2$ derivative convergence
on the rescaled compact interval, including the vanishing cutoff
in (12). Thus if (10) were negative the connected competitors would
have a strict volume gain. This proves the comparison.

## Both limiting rows have gaps

If one full-width set were the whole half-line, require its label
throughout an interval $[a,d]$ with endpoints in the other full-width
set. Erase the other full-width requirements in its interior.
On the other row replace just $b_*$ there by the chord joining
its endpoint values. This satisfies (9). It strictly decreases the
squared derivative integral if $b_*$ was not affine there.
Such endpoints exist: that set is unbounded, has positive points
and $b_*$ grows between two positive multiples of $s^2$. Affinity
on every such interval is impossible. This contradicts (10).

Hence (8) applies to both rows. For either row let
$$
                         W=\frac{l_o l_l}{l_o+l_l}>0 .
$$
The energy of the three profiles on a finite interval is then
$\tfrac12 W\int (Q_{E_*}')^2$. On a gap of length $L$ the
chord of $f$ saves
$$
                            W L^3/24                            \tag{13}
$$
compared with $f$ itself. This follows by integrating the squared
difference of $f'(s)=s$ from its interval average. The formula is
additive over gaps by absolute convergence on compact intervals.

## Moving the right end of a gap

Take any gap $(a,d)$ of the first row with $0<a<d$ and
$L=d-a$. The second row is fully required throughout $[a,d]$.
A second gap of the first row cannot start at $d$. If it did,
remove just the requirement between the outside endpoints and
replace $b_*$ over the combined interval by one chord. The second
row already holds there. As before this improves (10) strictly,
because the two old chord slopes differ.

Thus $d+\delta$ belongs to the first full-width set for arbitrarily
small $\delta>0$. On $[a,d+\delta]$ require the second row fully,
and release the first except at the two ends. In each row first
propose (8) with its new full-width set in place of the old one.
Adding requirements in the second row only lowers its chord function,
so its upper profile still satisfies $\tilde c\le f$. The extended
first gap may require a correction to this last inequality. We
compute its cost next.

### Correction at a possible tangency

Write $Q(s)=((a+d)s-ad)/2$ on the old gap. If $\beta Q<f$
throughout $[a,d]$, no correction is needed for small extensions.
Otherwise $\beta Q-f$ has a unique maximum zero at
$$
                s_0=\beta(a+d)/2=\sqrt{ad}\in(a,d).
$$
Indeed the quadratic has second derivative $-1$ and is negative at
both positive endpoints. On the extended interval the new chord
exceeds the old affine formula by $\delta(s-a)/2$.
Let $T_\delta$ be the piecewise linear tent on $[a,d+\delta]$,
zero at the endpoints and one at $s_0$. Subtract $p_\delta T_\delta$
from the proposed upper profile, where $p_\delta$ is the smallest
nonnegative number making it at most $f$. This leaves all of (9)
valid with $\tilde u=0$. We have
$$
            p_\delta=\tfrac{\beta}2(s_0-a)\delta+o(\delta).
$$
In fact the excess at $s_0$ gives the lower bound. All positive
excesses occur at points approaching $s_0$, where the tents converge
uniformly to one as the points approach $s_0$. Dividing the excess
by the tent there proves the matching upper bound.

The new chord is affine, so the cross term with the tent derivative
integrates to zero. The extra energy is
$$
 \begin{split}
 \frac{l_o}2 p_\delta^2
       \left(\frac{1}{s_0-a}+\frac1{d+\delta-s_0}\right)
 &=\frac{W}{8}\beta L\frac{s_0-a}{d-s_0}\delta^2+o(\delta^2)\\
 &=\frac{W}{8}\beta L\sqrt{a/d}\,\delta^2+o(\delta^2).
 \end{split}                                                     \tag{14}
$$
The coefficient is strictly below $WL/8$ since $\beta<1$.
For a small extension at the **left** end of a gap with positive
endpoints the same tent argument gives cost $O(\delta^2)$. We
only need the order at a left extension.


### The first and second variations of the endpoint

The first row gains the saving
$$
       \frac{W_x}{24}\big((L+\delta)^3-L^3\big)
         =\frac{W_x L^2}{8}\delta+
             \frac{W_x L}{8}\delta^2+O(\delta^3)                \tag{15}
$$
before (14), up to $O(\delta^3)$ for any old first-row gaps in
$[d,d+\delta]$, since their lengths sum to at most $\delta$.
The notation $W_x,W_z$ denotes the two values of $W$.

If no second-row gap starts at $d$, the loss of savings on that
row is $o(\delta)$. Indeed the maximum length of second-row gaps
meeting $(d,d+\delta)$ tends to zero. Distinct disjoint gaps of
length bounded below cannot keep meeting shrinking intervals at $d$
and no single such gap can persist by hypothesis. The reduction
of the sum of cubes is bounded by three times the square of this
maximum length times $\delta$, counting also a partially cut gap.
All changes are supported on a compact interval in the positive
half-line. The first-order gain in (15) contradicts (10).

Thus a second-row gap of length $N>0$ starts at $d$. A switch can
be moved a small distance in either direction. To move right do
as above. To move left extend the second gap at its left endpoint,
requiring the first row on $[d-\delta,d+N]$ and shortening its
gap by $\delta$. In either direction the correction costs only
$O(\delta^2)$. Equation (13) and the two signs of the variation
therefore require
$$
                         W_x L^2=W_z N^2 .
$$
Now use the right extension again. The loss on the second row is
$W_z(N^3-(N-\delta)^3)/24$. The first-order terms cancel, and
the remaining saving before correction is
$(W_x L+W_z N)\delta^2/8$. By (14) the correction costs strictly
less for small $\delta$. This final contradiction proves the theorem.

The proof for the other side uses slope $-t$ and the opposite
transverse chart coordinate; the tangent subtraction and the
quadratic limit are unchanged. The two one-sided choices give the
local lift at zero.

## Scope

The scaled comparison uses a single straight axis, with all orientations
of the local arc specified by its roll. The first variation uses
additional tilt directions allowed by the original problem.
Positive material lengths and the strictness conditions on the
limiting contact lines enter the reduction from three-dimensional
volume to the three one-dimensional energies. In particular a
face touching the body at a single point does not supply those
weights. This addresses one type of accumulating transfer; other
rolls, varying axes, and the single-label alternative remain open.

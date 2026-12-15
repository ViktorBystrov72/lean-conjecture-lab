# An area estimate on a gap between contacts

This estimate is for the two isolated outer points in
[the switch calculation](SWITCH_TORQUE.md). It is used in
[the exclusion proof](NO_ISOLATED_PAIR.md). In particular, its two
length parameters need not be comparable. The estimate is for actual
material, independently of any choice of a probability on packets.

## Hypotheses and statement

Let $B$ be a relaxed maximizer with a compact connected marked
rotation trace $S$ and an unmarked switch $p$. Use the following
hypotheses.

1. In the frame at $p$, the sharp ranges of $x,z,y$ are $[0,1]$,
   $[0,1]$, $[0,H]$. In the charts
   $(X,Y,Z)=(x,y,z),(1-z,H-y,x)$, all contacts of $B$ with either
   transverse plane $X=0,1$ satisfy $q_i=Z-\alpha_i-\kappa_i Y=0$.
   In each chart there is a unique outer point $o_i$ on $X=1$,
   at height $Y_{0i}$ strictly between two inner contact heights
   that are both strictly above one.
2. Each $o_i$ and at least one strictly low inner contact per row
   are free. That is, they are strictly between the height extremes,
   strict for the other transverse pair at $p$, and strict for all
   other rotations in the normalized tests, including the marks.
   For a disjunction one strict alternative suffices. Each row
   has full poses of both slope signs approaching $p$ on $S$.
3. $B$ misses $\{z=1,y=H\}$. It also misses at least one of
   $\{x=0,y=0\}$ and $\{x=0,y=1\}$.
4. At each material point of $\{z=1,y=H-1\}$ a direction goes
   strictly inward for all active material tests, using both
   branches of a tied gate. Include the redundant partial tests
   at $p$ and the height support bounds. This condition is local
   to the indicated threshold. By the line equation there is
   at most one such point.

Use all available labels on the original trace. The normalized
clauses and their closed index families are those in
[the row charts](TILTED_ROWS.md#statement-and-coordinates).
We will use fewer labels on a modified trace.

Write $s_1=t,s_2=v=t+ac$ with unnormalized rows $(1,c,t)$ and
$(-v,a,1)$. Set $k_1=c,k_2=a$, $d_i=k_i+\kappa_i s_i$,
$F_i=\sqrt{1+k_i^2+s_i^2}-1$ and $\gamma_i=(1+\kappa_i^2)/2$.
The two profiles in a row and the actual pose data are
$$
 \begin{aligned}
 \Phi_i(s)&=\max_B(X-1+s q_i),& \Psi_i(s)&=\max_B(-X-s q_i),\\
 A_i&=\max_B(X-1+s_i q_i+d_i(Y-Y_{0i})),&
 \Delta_i&=F_i-A_i,\qquad P_i(Y)=\Delta_i+d_i(Y-Y_{0i}).
 \end{aligned}
$$
Thus the inner test is $-X-s_i q_i\le P_i(Y)$ when required.
By [the isolated point estimates](SINGLE_OUTER.md) and the
straddling high witnesses, as the slopes tend to zero,
$$
 \begin{gathered}
 \Psi_i(s)=o(s^2),\qquad 0\le\Phi_i(s)\le\gamma_i s^2+o(s^2),\\
 A_i=\Phi_i(s_i)+o(s_i^2),\qquad
 \Delta_i\ge c_0|d_i|,\qquad d_i=O(s_i^2),\qquad v=t+O(t^2).
                                                               \tag{1}
 \end{gathered}
$$
Here and below $c_0>0$ may be decreased. The support estimates
hold on both sides for all small slopes. The estimates on poses
hold uniformly on a fixed small closed part of $S$ about $p$.
Both slopes vanish there only at $p$, and their absolute values
are bounded away from zero on the relative boundary. The part
contains all sufficiently small slopes of either sign by the
[interval argument](TILTED_ROWS.md#statement-and-coordinates).

Fix a sign $\epsilon\in\{1,-1\}$, constants $0<a_0<b_0<B_0$
and $0<\beta<1$. Take $T\downarrow0$ and $0<r\le a_0 T/16$.
Assume
$$
     \Phi_1(\epsilon s)\le \beta\gamma_1 s^2
                          \quad(r\le s\le B_0T).                 \tag{2}
$$
On a fixed small box about $o_1$, the material upper boundary is
the graph over $(Y,q_1)$ of the minimum of the outer planes of
the local trace. This follows by freeness and local filling as in
[the oscillation argument](OSCILLATING_SUPPORT.md#exposing-the-two-signs-of-tilt).
At almost every point of the base the boundary is differentiable
and all its active planes have the same slope $t$ and tilt $d_1$.

**Area estimate.** In a smaller fixed box, the planar measure
of the differentiability points of this graph with
$a_0T\le\epsilon t\le b_0T$ is at most
$$
                              C T r^2 .                          \tag{3}
$$
The constant is independent of $r,T$. The factor $r^2$ will
matter when $r/T$ tends to zero.

## Using the upper label alone inside the gap

Put $u=\epsilon v$. Throughout $2r\le u\le B_1T$, where
$b_0<B_1<B_0$, (2) applies to the first slope, with room.
Complete the third row as in
[the centered completion](SINGLE_OUTER.md#a-change-with-no-loss-of-material).
Keeping $a,v$ fixed, interpolate $(c,t)$ to
$$
             t_*=\frac{v}{1-\kappa_1 a},\qquad c_*=-\kappa_1t_* .
$$
At this end the full first width of $B$ has margin at least
$c_0 t^2$, by (1), (2) and $t_*=t+O(|t|^3)$. Use the midpoint
of the available interval of outer wall positions there. At weight
$\theta$ interpolate the unnormalized outer position linearly
from its actual support value to the new one. The outer plane
continues to hold on $B$. The inner plane continues to hold at
every old point where it held originally. Both have strict margin
at least $c_0\theta t^2$ on the respective sets for $\theta>0$.
Indeed the loss on the inner side from the convex normalizing
factor is $O(\theta t^4)$ by the Hessian bound. Centered or
interpolated forms may include constants. Interpolate in the
original material coordinates, or subtract the corresponding
affine combination of the constants.

When the old label is lower ($A$), the third row is full and
unchanged. The first gate stays valid throughout. For $d_1\le0$
the first row was already full, since at any possible transverse
failure $Y\le1+O(|t|)$ and $P_1(Y)\ge\Delta_1\ge c_0 t^2$
by (1), (2). For $d_1>0$ the change decreases $c$. An inner
failure persists back to the old pose. The only possible adverse
height change limiting to equality has the gate point on
$x=0,y=1$ and a lower witness on $y=0$. Either this is impossible,
or all lower witnesses have $x$ bounded away from zero. In the
latter case the derivative in $c$ of the height difference, with
$a,v$ fixed, tends to the lower witness's $x$ coordinate, strictly
positive. This follows from the middle row $n_z\times n_x$ at
zero. Decreasing $c$ works, uniformly by the compactness argument
in [the height test](SINGLE_OUTER.md#a-change-with-no-loss-of-material).
At weight one the resulting pose has both rows full.
At an old switch both rows remain full throughout the interpolation.

Choose $b_0<B_3<B_2<B_1$. Use a continuous weight $\theta(u)$
supported in $(2r,B_1T)$ and equal to one on $[3r,B_2T]$.
For points of $A$ use the changed pose at this weight. Keep
points of the upper label $D$ unchanged. At a switch insert
the interpolation interval of weights from zero to $\theta$.
The source carrying the poses is compact and connected. Indeed
over $S$ take the two closed graphs and the intervening closed
intervals at common points. The fibers are connected, so a
separation would project to a separation. Use weight zero
outside the chart. Retain the label $D$ on all the inserted
switch intervals. Use **only** $D$ on $3r<u<B_2T$, including
the images of $A$ there. Elsewhere keep $A$ at its changed
endpoint and $D$ at its unchanged points. Include $D$ also at
the centered endpoints at $3r,B_2T$ so the two required label
sets are closed.

This is a legitimate relaxed trace for $B$. In particular the
second full width can now be dropped as a requirement on the
open band, even where it happens to hold. Throughout this proof
the normalized tests on a compact connected source are sufficient.
At shared labels both full widths hold, so the corresponding
translation intervals and the marked slides give a relaxed passage.
We are free to impose the tests at several copies of one rotation.

## Size of the opposite inner support

For the original second row write $b_Y(w)$ for the convex
envelope in $w=\epsilon v\ge0$ of the full data $P_2(Y)$,
including zero, using a fixed small local cutoff. Work on a
compact interval $K$ of free strictly low line contacts of
positive length, interior to a longer such interval. It exists
by moving from the free contact toward a high witness. On this
interval the estimates from
[the inner expansion](SINGLE_OUTER.md#a-centered-width-estimate-without-a-global-inward-hypothesis)
give
$$
      b_Y(0)=b'_{Y,+}(0)=0,\qquad
             \int_K b_Y''((0,h))\,dY\le C h                     \tag{4}
$$
for all small $h>0$. A common cutoff works on these compact
intervals. Nonnegativity on the longer interval and concavity
in $Y$ give $\sup_{0\le Y\le H}b_Y(w)\le C\int_K b_Y(w)\,dY$.
The envelope outside the free intervals denotes the same
interpolation formula.

In fact on $K$ the measure $b_Y''$ vanishes in $(3r,B_2T)$
for small $T$. Otherwise there is a value of $Q=-\epsilon q_2$
whose minimizing slope for $b_Y(w)-wQ$ is unique and in the
open band. This is the
[one-dimensional subgradient formula](TILTED_ROWS.md#convex-envelopes-at-a-height).
The selected $Q$ tends to zero uniformly on $K$ as the slope
goes to zero. At the corresponding old inner boundary all other
tests are strict, except for full planes at that slope. In
particular the datum at zero is strict by uniqueness, and
opposite slopes give bounds at least as large as the zero datum.
In the changed trace the third row and its outer support do not
change, and there is no full second requirement at the selected
slope. All nearby partial second tests are strict by low height.
The other changed tests stay strict by separation on $K$.
At this fixed boundary point the new compact family thus has
strict slack. Attaching a small ball would increase the volume,
contrary to maximality. This proves the assertion. Equivalently
one can apply the formula on each compact subinterval of the
open band to avoid either end.

Integrate (4) with $h=4r$ and use the vanishing just proved.
For $3r\le w\le B_3T$ this yields
$$
       \Psi_2(\epsilon w)\le \sup_{0\le Y\le H}b_Y(w)
                            \le C r w .                         \tag{5}
$$
The first inequality is interpolation of the **original** full
planes on $B$. It does not require any new full tests in the gap.

## Improving the first row and controlling the gate

Work on the changed source. Let $\chi$ be continuous in $u$,
equal to one on a slightly enlarged $[a_0T,b_0T]$ and supported
in $[a_1T,b_1T]$ with $a_0/2<a_1<a_0<b_0<b_1<B_3$.
The small enlargement ensures $\chi=1$ at all the original
target slopes since $v=t+O(t^2)$. Here all required labels
are $D$. The first row of a changed pose still satisfies
$d_1=O(t^2)$ and has the same centered completion. The second
row is unchanged, so all its estimates in (1) still hold.

We make an additional change with parameter $\delta>0$,
taking $\delta\downarrow0$ for each fixed pair $r,T$. First
move $c$ by
$$
              \delta\chi\, (c_*-c)/t^2
$$
and set $t=v-ac$ with the changed $c$. This is bounded speed
and preserves the third row. It increases the available first
width margin on $B$ by at least $c_2\delta\chi$ wherever that
margin was sufficiently small, with $c_2>0$ independent of
$r,T$. More precisely let $m=1-\operatorname{width}_B(n_x)$
for the current first row and $m'$ for the new one. In
unnormalized coordinates the segment of weight
$\lambda=\delta\chi/t^2$ gives
$$
  w' m'\ \ge\ (1-\lambda)w m+\lambda c_0t^2-O(\lambda t^4),
               \qquad w=\sqrt{1+c^2+t^2}.
$$
This uses convexity of the unnormalized width. Since
$w'-w=O(\lambda t^2)$, we have $m'\ge m+c_2\delta\chi$
for $m\le c_3t^2$ with sufficiently small fixed $c_3>0$.
For larger $m$, $m'\ge 3m/4$ for all sufficiently small
$\delta$ at fixed $T$.

For the first outer wall at a $D$ pose, let $e$ be its old
excess over the true unit-normal support in the interpolated
placement, clipped above by $m/2$. Thus $e=0$ on the original
$D$ graph and $e>0$ at positive interpolation weights there
and on the centered part of $A$ in the band. Use the **new**
true support of $B$ plus $e+c_4\delta\chi$ with $0<c_4<c_2$.
The preceding inequalities show that the full first width
holds in this placement on $B$. Outside the change the old
interpolated positions can be kept. On overlaps with $A$ one
can use both systems, with the original interpolated positions
on the $A$ copy. The clipping on $D$ gives a continuous
choice there. It does not affect the old $D$ graph, and a
positive interpolation weight still gives positive outer slack.
The height supports and the second outer position are taken at
the actual extrema of $B$ in the final frames.

A second adjustment, preserving the new first row, decreases $a$
by $\delta\chi L \zeta$ and updates $v=t+ac$. Here $L$ is a
fixed large constant and $\zeta$ is a continuous cutoff in
the **old** $d_2$ equal to zero for $d_2\le K_0 T r$, one for
$d_2\ge 2K_0 T r$, and between zero and one otherwise.
The constant $K_0$ is also large and fixed. The following
checks explain these choices.

* At any old active second transverse inequality in the band
  with $d_2\ge K_0 T r$, the inner endpoint $b$ satisfies
  $P_2(Y_b)\le\Psi_2(v)\le CTr$. By (1),
  $Y_b\le Y_{02}-c_0/2$ for $K_0$ large enough.
  All outer witnesses approach $o_2$. The derivative with
  respect to $a$, holding $c,t$ fixed and using $v=t+ac$,
  of each outer-minus-inner unit-normal difference tends
  uniformly to the corresponding $Y$ difference up to $o(1)$.
  Thus decreasing $a$ strictly improves every such comparison.
  The first adjustment alone leaves these transverse tests
  unchanged.
* For an active upper height comparison, the gate point
  approaches $\{z=1,y=H-1\}$ and its outer witness approaches
  the top. The derivative in $a$ of their height difference
  (top minus gate point) is $z_b-z_{\rm top}+o(1)$, uniformly
  positive by hypothesis 3. This follows by differentiating
  $n_z\times n_x$. The first adjustment has bounded speed.
  Choose $L$ large enough that the combined change strictly
  improves the height comparison whenever $\zeta=1$.
* If $d_2\le-2K_0Tr$, at a limiting height equality in this
  band we have $Y_b=1+O(T)$ and
  $P_2(Y_b)\ge (Y_{02}-1)|d_2|/2>CTr$ for $K_0$ large.
  This excludes a weak failure of the transverse branch by
  (5).

Consequently, for all sufficiently small $\delta$ every lost
old point fails a changed upper gate with $|d_2|\le 2K_0 T r$,
having satisfied the old height bound and failed the old
transverse bound. Here are the uniformity details. At fixed
$r,T$ a contrary sequence of lost points and poses as
$\delta\to0$ has a convergent subsequence. If the old transverse
bound held, the final failure requires $\zeta\chi>0$ and an
active transverse comparison in the limit. Take the final
extremizer as witness. It limits to an old extremizer. Along
the second adjustment the derivative has the stated strict
sign by compactness, even if the length of that adjustment
tends to zero faster than $\delta$. This contradicts the
failure. Otherwise the old height bound held. Its limiting
equality, with the transverse branch weakly failing, is
subject to the second and third checks above. For $\zeta=1$
divide by the common time $\delta\chi$, using the bounded
speeds and a final height extremizer. These arguments use the
closed label copies of the compact source and require no
smoothness of the support functions.

### Frame derivatives used in the comparison

For a check of the signs, set $w=\sqrt{1+c^2+t^2}$,
$j=\sqrt{1+a^2+v^2}$ and
$N=(at-c,1+vt,-vc-a)$ in the original $(x,y,z)$ frame.
Then $n_y=N/(jw)$. At fixed $(a,v)$ and fixed $(c,t)$,
respectively, its derivatives are
$$
 \begin{aligned}
 (n_y)_c&=\frac{(-1-a^2,-av,-v)}{jw}
             -\frac{N(c-at)}{jw^3},\\
 (n_y)_a&=\frac{(t,ct,-1-c^2)}{jw}
             -\frac{N(a+vc)}{j^3w}.
 \end{aligned}
$$
At fixed $(c,t)$ the derivative of the second outer normal is
$$
         (-n_z)_a=\frac{(c,-1,0)}{j}
                     -\frac{(v,-a,-1)(a+vc)}{j^3}.
$$
The limits are $-e_x,-e_z,-e_y$ in that order. In particular
the last formula applied to the physical difference of an outer
and an inner point tends to the corresponding **positive**
difference of $Y=H-y$ coordinates. The second material chart
is used to write scalar inequalities. Cross products defining
the proper rotation are taken in the original right-handed frame.

## The volume cost

At a lost point use the second chart of $p$ and the old
slope $u$ of a failing comparison. The old height test and
new failure give $Y=1+O(T)$ for small $\delta$. Also
$$
             -X-u(\epsilon q_2)\ \ge -CTr .
$$
Indeed $P_2(Y)=\Delta_2+d_2(Y-Y_{02})\ge-CTr$.
Since $X\ge0$ and $u\ge a_1T$, this bounds $\epsilon q_2$
above by $Cr$. Use (5) at $w=(1+\eta)u$ with a fixed
$\eta>0$ small enough that $w\le B_3T$. Subtracting the
last two support bounds gives the opposite bound, hence
$$
                      |q_2|\le Cr,\qquad 0\le X\le CTr .         \tag{6}
$$
Increasing $K_0$ only changes the constants.

Count on lines with $q_2$ and $X+C_5Tr\,Y$ fixed. This
change of coordinates has absolute Jacobian one. As $Y$
decreases at speed one the new inner inequality of every
changed gate with $|d_2|\le 2K_0Tr$ improves at positive
speed if $C_5>2K_0+2$. Indeed its inward rate before
normalization is $C_5Tr-d_2^{\rm new}$ and
$d_2^{\rm new}=d_2+O(\delta)$ at fixed $r,T$. The height
alternative improves at speed at least $1/2$ by continuity
at $p$. Every old point satisfies the new height bound
up to $C\delta$ if the old height branch was used. For
any one old point, every failed new gate is among the
specified gates and had that old height branch. Moving
$C_6\delta$ in this direction therefore satisfies all these
gates, including those already satisfied, for a fixed $C_6$.
Their intersection on a line is a ray or empty or the whole
line. Thus the total length of lost old points on that
line is at most $C_6\delta$, even if unchanged clauses cut
the line in several pieces. The projection in (6) has
area $O(Tr^2)$, so the total volume loss is at most
$$
                               C\delta T r^2 .                   \tag{7}
$$

All possible losses tend to the second threshold at $p$.
The [local inward argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
applies by hypothesis 4. For clarity, the changed families as
$T\to0$ and $\delta$ sufficiently small have no new limits of
clauses except the original ones at $p$, including both gates
and both full requirements. The original tests at $p$ are
retained. A continuous displacement supported in a small box
about that threshold, in the common inward direction and cut
off on a larger box, puts $B$ in the new intersection and
joins every surviving point to that displaced copy. This
works uniformly for all sufficiently small $T$ and then
sufficiently small $\delta$. Thus a component contains all
survivors. No inward condition away from the possible losses
is needed for this step.

## Counting the gain

In the small box about $o_1$ all tests except the local
outer family have room, uniformly for these changes.
At a differentiability point in the target slope range,
every original active plane has $\chi=1$. At $\delta=0$
every added outer plane from a strictly positive interpolation
weight has strict slack on $B$. Consequently all of the
newly indexed outer planes with zero slack there at
$\delta=0$ have $\chi=1$. This includes weight zero
endpoints of the joins. At positive $\delta$ the outer
slack on every old point of $B$ on a $D$ copy is at
least $c_4\delta\chi$. By compactness, at the specified
graph point the lower limit of the upper endpoint gain
divided by $\delta$ is at least $c_4$ in the $X$ coordinate.
Indeed a sequence of minimizing planes giving smaller
gain has to tend to one with zero slack at $\delta=0$,
and the unit coefficient of $X$ before normalization
is one. The statement also holds if the old endpoint
already has strictly positive slack after the first change.

The new feasible part of the box fills inward from the
new upper graph and attaches to the surviving material.
We may cut off the gain inside a fixed larger box.
All these endpoint changes are nonnegative. Fatou's lemma
on the base of the graph now gives a volume gain divided
by $\delta$ of at least $c_4$ times the target area in
the limit inferior. Maximality and (7) prove (3).
All these local changes stay within the strict diameter
margin $M-\operatorname{diam} B$ by choice of the boxes
and displacement. The old marks remain fixed.

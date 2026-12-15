# Closing a change of label where the width margin is small

**Theorem.** Hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md),
with the inward directions of hypothesis 4 at both thresholds, are
incompatible with relaxed maximality. Both line slopes may vanish.
No condition is imposed on the top or bottom support sets.

In particular the two isolated outer points and the two free low
contacts, strict high straddling, the contact line equations and both
slope signs are still hypotheses. This is an exclusion at a switch.
It does not establish ordinary attainment.

The idea is to continue the change of label well past the slopes
where a gain is wanted. The first return to a small width margin
gives a place to undo the change. At this end the height cost is
quadratic in the small margin, even when the threshold and the
corner are vertically aligned. A single chord controls the opposite
support, including when the end of the change is many scales away.

## The two profiles

Use the [row coordinates and estimates](GAP_AREA.md#hypotheses-and-statement)
on a fixed small compact patch of the marked trace about the
unmarked switch $p$. The marks lie outside. Put
$$
 s_1=t,\quad s_2=v=t+ac,\quad k_1=c,\quad k_2=a,\qquad
 d_i=k_i+\kappa_i s_i .
$$
In row $i$ write $q=Z-\alpha_i-\kappa_iY$ and $l=Y-Y_{0i}$.
The transverse tests in unnormalized coordinates are
$$
 X-1+s_iq+d_i l\le A_i,\qquad
 -X-s_iq\le \Delta_i+d_i l,\qquad
 \Delta_i=\sqrt{1+s_i^2+k_i^2}-1-A_i .
$$
The inner inequality is required either everywhere or as an
alternative to the height bound. Use the actual outer support $A_i$
of $B$ in the original poses. Use the original height extrema or,
after a change, those of $B$ in the new frame. In particular all
support bounds used to check the gates are imposed on any added
material.

Fix a sign $\sigma$ and use $u=\sigma s_i>0$ in each row.
We have $v=t+O(t^2)$, so these positive coordinates have ratio
tending to one. Define
$$
 \begin{aligned}
 W_i(u)&=\sqrt{1+(1+\kappa_i^2)u^2}-1-\Phi_i(\sigma u),\\
 \psi_i(u)&=\Psi_i(\sigma u).
 \end{aligned}
$$
The original estimates and uniqueness of the outer point give
$$
 |W_i(u)-\Delta_i|=o(1)|d_i|,\qquad
 \Delta_i\ge c_* |d_i|,\qquad
 0\le W_i(u)\le C u^2,\qquad \psi_i(u)=o(u^2).                 \tag{1}
$$
Indeed the change of outer support from the centered slope to
the tilted one is bounded by $|d_i|\max |l|$ on their extremizers,
which tend to the singleton. The change of the square root is
$O(u|d_i|)$. Every sufficiently small slope occurs. In particular
$W_i$ is nonnegative on a whole interval, and $|d_i|\le C W_i$.

For comparable small $x,u>0$,
$$
 W_i(x)\le C\big(W_i(u)+(x-u)^2\big).                          \tag{2}
$$
The function $W_i$ minus a fixed quadratic is concave. Its
supergradients with this quadratic error at $u$ have magnitude
$O(\sqrt{W_i(u)})$ by testing nonnegativity at distance
$\sqrt{W_i(u)}$ in the direction of decrease. When this distance
exceeds $u/2$ use the $O(u)$ bound by convexity of $\Phi_i$ and
the quadratic bounds. For zero value take arbitrarily short tests.

In each row take a fixed compact interval $K_i$ of free low
contact heights, of positive length strictly between two inner
contact heights. Write $b_Y(u)$ for the lower convex envelope of
the **full** inner data at that height, including zero and using
the common small cutoff of [the low segment argument](INNER_CHORDS.md#support-on-the-free-segment).
Use $Q=-\sigma q$ as its dual variable. Write
$$
 B_i(u)=\int_{K_i} b_Y(u)\,dY,\qquad N_i(u)=B'_{i,+}(u).
$$
By that argument, uniformly for small $u$,
$$
 \begin{gathered}
 b_Y(u)=\max_{b\in B,\ Y_i(b)=Y}(-X_i(b)-\sigma u q_i(b))
               \quad (Y\in K_i),\\
 0\le \psi_i(u)\le C B_i(u),\qquad B_i(u)\le C u^2,\qquad
                       0\le N_i(u)\le C u .                    \tag{3}
 \end{gathered}
$$

At every small positive point of the support of the measure
$B_i''$ one has
$$
                            W_i(u)\le C B_i(u).                 \tag{4}
$$
In fact some full datum is tight for $b_Y$ there at a height in
$K_i$. Off the contact set each envelope is locally affine.
Equivalently, on each compact subinterval with positive measure
there must be a contact, and one can take limits using compactness
of the full data and continuity in (3). For continuity in height
one can also use the envelope formula as an infimum of affine
functions of height with uniformly bounded slopes. At contact
the affine inner position is nonnegative at the two bracketing
inner heights and at $Y_{0i}$, by fullness and the high witnesses.
Its value on $K_i$ is at least a fixed positive multiple of
$\Delta_i$ by interpolation, taking the bracketing witnesses to
include a high one above $Y_{0i}$. The value there is at most
$\psi_i(u)$. Equations (1) and (3) give (4).
Also $\operatorname{supp}B_i''$ has positive points arbitrarily
near zero. Indeed $b_Y(u)>0$ for $u>0$ sufficiently small, since
every nonzero full datum is strictly positive by freeness and a
minimizing convex combination exists by compactness. Thus $B_i$
cannot be affine on any interval starting at zero, by (3).

## Extending an interval

Suppose $r/T\to0$, $T\to0$ and $N_i(bT)\le C_0 r$ for a fixed
$b>0$. Take $L$ sufficiently large in terms of $C_0$ and the
constants in (1), (3), (4). There exists $h\ge bT$, $h\to0$, with
$$
 \psi_i(u)\le C_1 r u\quad(0\le u\le h),\qquad
 W_i(h)\le L r h,\qquad W_i(u)\ge L r u\quad(bT\le u<h).         \tag{5}
$$
Here $C_1$ can be fixed before $L$. If $W_i(bT)\le LrbT$, take
$h=bT$. Otherwise stop at the first equality with $Lru$ above
$bT$. Up to the first point of $\operatorname{supp}B_i''$ above
$bT$, $B_i$ has slope at most $C_0 r$, so $B_i(u)\le C_0ru$
including this first point. Equation (4) forces the stop by then.
There is no support at $bT$ in this case, and the first support
point tends to zero by accumulation at zero. This proves (5).
We may require $C_1/L$ arbitrarily small.

## Centering one row

Here and below a motion toward the center in row $i$ holds the
other transverse row fixed. Interpolate the unnormalized row to
$d_i=0$, preserving orthogonality throughout. In row one the end
slope is $t_*=v/(1-\kappa_1 a)$, in row two it is
$v_*=t/(1+\kappa_2 c)$. The slope change is $O(u|d_i|)$ and the
change of $k_i$ is $O(|d_i|)$. At all poses where
$$
                       \psi_i(u)\le W_i(u)/4,\qquad W_i(u)>0,    \tag{6}
$$
the centered end has full width with unnormalized margin at least
$W_i(u)/2$ on $B$ for small $u$. Indeed the support functions
are uniformly Lipschitz, so the change of slope costs $o(W_i)$.
Place the walls at the midpoint of this margin and interpolate
the outer position linearly in the expression above. At weight
$\theta\in[0,1]$ each originally satisfied transverse inequality
on $B$ has new slack at least
$$
             (1-\theta)\,(\text{old slack})+c\theta W_i(u).     \tag{7}
$$
The square root costs at most $C\theta(1-\theta)d_i^2$ by its
Hessian bound, absorbed by (1). At weight one the same positive
margin holds even on previously omitted points.

We need an estimate for a **partial** row whose height branch
may fail during this interpolation. Suppose a material point $b$
is lost through its gate. Its transverse test failed previously
by (7), so it used the old height branch. Write $m$ for any
height witness, $N$ for the current outer unit normal of this
row in the material frame, and $J$ for the unit height direction
in the row chart (increasing from its own low end). At the
original pose and for a true outer extremizer $o$,
$$
 N\cdot(o-b)>1,\qquad N\cdot(o-m)\le1+C W_i(u).
$$
The second inequality uses (1), (6) and bounded heights.
Consequently $N\cdot(b-m)\le C W_i(u)$. The bound persists
along the interpolation since the normals change by $O(W_i)$.

A loss tending to the threshold requires $d_i>0$. For $d_i\le0$
the old inner bound there is at least $\Delta_i$, strictly
larger than $\psi_i(u)$ by (1), (6) and $Y_{0i}>1$. When $d_i>0$
the proper frame rotates toward decreasing $k_i$. In the moving
plane of $N,J$, the derivative of $J$ with respect to $k_i$ is
a **negative** bounded multiple of $N$. Indeed the other transverse
row is fixed, and $J\cdot\partial_{k_i}N$ tends to one at $p$
in the row chart. This follows also by differentiating
$J\cdot N=0$ and $|J|=1$, with the slope change included.
Thus the increase of the height difference $J\cdot(b-m)$ is
at most $C W_i(u)^2$. The estimate is uniform in $m$.

For later use the second row may be centered **after** a change
of the first row of size at most $C\delta$ at fixed second row.
Its original transverse data and the bound on $N\cdot(b-m)$
are unchanged. The preliminary height cost is at most $C\delta$,
so the total increase is at most
$$
                              C(W_2(u)^2+\delta).               \tag{8}
$$
In all applications a loss tends to the threshold. The original
transverse failure puts its limit on $X=0$ and the old height
test and new failure give $Y=1$ there. These statements use
the original full widths at $p$.

## Cost of returning to the old poses

Here is the estimate used at either row. Assume (5) and put
$\ell=\sqrt{rh}$. Suppose all gates in a family that can lose
material have
$$
 r\le u\le h-\ell,\qquad W_i(u)\le C r u,
$$
and undergo only the centering change in that row under (6).
Allow weight zero if there is a preliminary change as in (8).
For now take $\delta=0$. The volume lost through the family is
at most
$$
                              C h^4 r^3 .                       \tag{9}
$$
In fact the old transverse failure and (5) give, with $q'=\sigma q$,
$$
         -X-u q'\ge-Cru,\qquad -X-(u+\ell)q'\le C r h .
$$
Using $X\ge0$ in the first and subtracting the two bounds gives
$-C\ell\le q'\le Cr$ and $0\le X\le Ch\ell$.
Count on lines with $q'$ and $X+C_2 rhY$ fixed for a large
constant $C_2$. Every changed gate in this family improves in
both alternatives moving toward smaller $Y$, because the new
tilt is bounded by $Crh$ and the height direction tends to
the coordinate direction. Its feasible set on the line is a
ray, the whole line or empty. Any old material point can move
into their common feasible set by a displacement $C_3(rh)^2$
in $Y$. For a gate it fails, use the height estimate just proved.
Already satisfied gates remain satisfied. Hence the length of
lost old material on a line is at most $C_3(rh)^2$ even if other
tests cut the line into many intervals. The area of the projected
box is $O(h\ell^2)=O(h^2 r)$ with absolute Jacobian one. This
proves (9).

If the preliminary change is used only at $u\asymp T$ separated
from $h$ by at least a fixed multiple of $T$, and $\delta=Tr$,
count that subfamily separately. Compare at $(1+\eta)u\le h$
for a fixed $\eta>0$ instead of $u+\ell$. Then $|q|\le Cr$ and
$X\le CTr$. The new tilt is $O(Tr)$ and the same line count with
$X+C_2TrY$ uses length $O(Tr)$ by (8). The additional cost is
$$
                              C T^2 r^3 .                       \tag{10}
$$
For gates with no second centering at all one needs only the
preliminary height cost and the old transverse failure for this
last bound. In particular (6) is unnecessary at such gates.

## One chord across the whole band

Suppose that for fixed $B_0>0$ and $0<\beta<1$,
$$
 \Phi_1(\sigma u)\le\beta\gamma_1 u^2
          \qquad(r\le u\le B_0T),\qquad
       r/T\to0,\quad T\to0,\quad \gamma_1=(1+\kappa_1^2)/2 .     \tag{11}
$$
For each fixed $b<B_0$, $b>0$, we claim
$$
                  N_2(bT)\le Cr .                              \tag{12}
$$
Choose $b<b'<b''<B_0$. The first profile has no support of
$B_1''$ in $[r,b''T]$. Indeed $W_1(u)\ge c u^2$ there, whereas
$B_1(u)=o(u^2)$ by the first equality in (3) and (1).
Thus $N_1(b''T)\le Cr$ by (3). Apply (5) at $b''T$ with $L$
large, getting $h_1\ge b''T$ and $\ell_1=\sqrt{r h_1}$.

Let $\theta_1$ be a continuous function of $\sigma t$, zero up
to $r$ and from $h_1-\ell_1$ on, one on
$[2r,h_1-2\ell_1]$, linear between. Use zero on the other sign
and outside the local patch. These prescriptions fit for small
$T$, since the boundary of the patch has slopes bounded away
from zero. All its positive weights satisfy (6), by (11) up to
$b''T$ and (5) above. On the two transition intervals
$W_1(u)\le Cru$ by (1) at the small end and (2), (5) at the
large end.

Apply this first centering to the $A$ copies of the original
trace and keep $D$ unchanged. At every switch insert the interval
of first centerings from weight zero to $\theta_1$. Both rows
stay full there by (7), and we label this interval $D$.
As in [the label construction](GAP_AREA.md#using-the-upper-label-alone-inside-the-gap)
the source is compact and connected. One can take the two
graphs over closed label sets and the intervening intervals over
switches, with the original rotation retained as a coordinate.
Use both graphs at a switch, assigning their respective labels.
The projection to the old source has connected fibers. A separation
would project to disjoint compact sets covering the old source.

On the $A$ graph where $4r<\sigma v<b'T$ in the local patch use
only label $D$. Indeed $\theta_1=1$ there by $v=t+O(t^2)$,
$h_1\ge b''T$ and $\ell_1/h_1\to0$. For the upper endpoint,
$h_1-2\sqrt{r h_1}\ge b''T-2\sqrt{r b''T}$ by monotonicity.
Include both labels on this graph at the two ends of the open
interval, so the label sets are closed. The third row and its
walls are original throughout. Only the first gate at intermediate
weights on $A$ can cost material, at most $C h_1^4 r^3$ by (9).

The new source has no full second requirement in the open
interval. In the free low box on $K_2$ raise $b_Y$ to its chord
on $[4r,b'T]$. Every retained full plane has data at least this
high at its own slope. The other local second clauses have
strict height slack, and the remaining tests stay strict.
The gains attach to surviving points by transverse segments.
By the [dual integral formula](INNER_CHORDS.md#a-comparison-at-a-selected-upper-cut)
and Cauchy–Schwarz in $Y$, maximality gives
$$
 \int_{4r}^{b'T}|B'_2(u)-m|^2\,du\le C h_1^4 r^3,\qquad
            m=\frac{B_2(b'T)-B_2(4r)}{b'T-4r}.                 \tag{13}
$$
Here and in the final comparison, all possible losses approach
one or both thresholds. The [inward displacement](MOVING_SLABS.md#local-changes-preserve-the-material-component)
there retains the surviving material in one component. The
original tests at $p$ stay in force and every limit of changed
clauses as $T\to0$ is an original one there, including the
redundant partial gates and height supports. The compact free
boxes for gains are disjoint from the possible losses and can
be kept inside the strict diameter margin. Thus a gain exceeding
the losses would give a connected relaxed competitor of larger
volume. These comparisons use the original maximizer each time.

On $[4r,5r]$ the derivative is bounded by $Cr$ by (3).
Comparing the mean on this interval with $m$ in (13) gives
$m\le Cr+C h_1^2 r$. By monotonicity, $N_2(bT)$ is at most the
mean of $B_2'$ on $[bT,b'T]$, bounded by $m+C h_1^2 r^{3/2}/\sqrt T$.
This proves (12) with constants independent of the ratio $r/T$.

## The final change of the two labels

Use the [two-scale outer patch](FINITE_PATCH.md#a-patch-at-two-scales)
on a sign $\sigma$ given by [oscillation](OSCILLATING_SUPPORT.md).
Only the [weak area estimate](BOTH_SIGNS.md#a-weaker-area-bound-without-end-separation)
is needed for that construction, as explained there. Its proof
uses the signed coordinate $\sigma q_1$ and makes no use of
the line slopes being nonzero. We obtain (11) with $\beta=1/4$,
a patch of base area at least $c r^2/T$ at the first outer
point, and constants $0<a_0<b_1<B_0$. At almost every point of
the patch write $X_1=1-f$, and use $l=Y_1-Y_{01}$. Then
$$
 |q_1|\le Cr,\qquad |l|\le Cr/T,\qquad f\ge cTr .               \tag{14}
$$
Every original local first outer plane with $\sigma t$ outside
$[a_0T,b_1T]$ has slack at least $cTr$ at this graph point.
This last assertion uses the horizontal segments in the patch
and the bounds on the slopes there.

Choose $0<a_1<a_0<b_1<b_2<b<b'<b''<B_0$ and use the
previous choices of $h_1,\theta_1$. Apply (5) to the second
profile using (12) at $bT$, with its own sufficiently large $L$.
Denote the result by $h_2\ge bT$, and put $\ell_2=\sqrt{r h_2}$.
For $u=\sigma v$ let $\theta_2$ be the product of two cutoffs.

* Use the same piecewise linear rule as for $\theta_1$, now
  with $h_2,\ell_2$.
* Multiply by a continuous function of $W_2(u)/(ru)$ equal to
  zero up to $L$, one from $2L$ on and linear between. Use
  zero outside the positive band.

The product is continuous and satisfies (6) wherever positive.
In the band $a_1T\le u\le b_2T$ it can be less than one only
when $W_2(u)\le 2Lru$. Elsewhere at strictly intermediate weights
$W_2(u)\le Cru$ as well, by (1), (2), (5) on the two transition
intervals of the first factor.

Return to the **original** source with its original labels.
On $A$ apply just the first centering with weight $\theta_1$.
On $D$ first use a first-row centering at weight
$$
                  \lambda=\chi(\sigma t/T)\,Tr/t^2 ,
$$
where $\chi$ is continuous, one on $[a_0,b_1]$ and zero off
a compact subinterval of $(a_1,b_2)$, with values in $[0,1]$.
Set $\lambda=0$ outside this local band. Then
$0\le\lambda\le\theta_1$ and $\lambda=o(1)$ uniformly.
This change keeps the second row fixed. It has size $O(Tr)$
and its support has $a_1T\le\sigma v\le b_2T$ for small $T$.
The first row on $D$ stays full on $B$ by (7).
Next center the second row with weight $\theta_2$, keeping this
new first row fixed. In applying (7) to row two the original
slope and tilt of that row are still $v,d_2$. The first row
has only changed by $O(Tr)$ on the indicated band. The formula
$v_*=t/(1+\kappa_2 c)$ uses the current $t,c$, and the same
$O(u|d_2|)$ bound for the shift holds because $v=t+ac$ still
holds before this second centering.

At switches connect the $A$ endpoint to the $D$ endpoint by
running the first weight from $\theta_1$ to $\lambda$, then the
second weight from zero to $\theta_2$ at this fixed first row.
All these interpolations have both rows full on $B$. Use $D$
on the joining arcs, retaining $A$ on its own graph. This is
again a compact connected source with closed labels. More
explicitly, use two copies of the label graphs and two closed
intervals over each switch, with the common ends identified.
Their rotations and wall positions agree at the identifications,
including the height extrema. The fibers of the projection onto
the original trace are points or joined intervals. The marks and
their slides are unchanged.

On $A$ the same loss estimate (9) applies. On $D$ the second
centering at weight one gives full width. At weight zero without
a preliminary change there is no loss. All remaining possible
losses outside the preliminary change satisfy (9) for $i=2$.
On the support of the preliminary change, all possible losses
have $W_2(u)\le 2Lru$ and are covered by (10), including weight
zero of the second change. Thus the total loss is at most
$$
                     C(h_1^4+h_2^4+T^2)r^3=o(r^3).             \tag{15}
$$

At a graph point of (14) all new first outer planes have slack
at least $c' Tr$. In detail, the first weights used at a target
slope belong to $[\lambda,1]$ where $\lambda=Tr/t^2$ and
$W_1(\sigma t)\ge c t^2$. Apply (7). Off the target slopes the
old slack is at least $cTr$. For $\sigma t\ge a'T$, with any
fixed sufficiently small $a'>0$, all applied first centerings
have $W_1(\sigma t)\ge c_{a'} Tr$ by (11) and (5), so (7)
again suffices. For $0<\sigma t<a'T$, the new first outer
position is nonnegative by interpolation and the centered
margin at $o_1$. Its slope has size $O(|t|)$ and its tilt
$O(t^2)$. At the graph point the expression above $X_1-1$
is bounded by $C(a'+(a')^2)Tr$ by (14). Choose $a'$ small
using the lower bound on $f$ there. Negative and zero signed
slopes are unchanged. No second centering changes a first
plane. Away from these local first outer planes all tests have
uniform room in the free box.

We may therefore add segments in increasing $X_1$ of length
$c''Tr$ at almost every point of this patch. They attach to
survivors. Their gain is at least $c''' r^3$, contradicting
(15) by the same connected material argument as in (13).
This proves the theorem.

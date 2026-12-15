# Exclusion for two isolated outer points with nonzero line slopes

**Theorem.** A relaxed maximizer cannot have a marked connected
rotation trace with an unmarked switch satisfying hypotheses
1 and 2 of [the gap estimate](GAP_AREA.md), hypothesis 4 there
at both thresholds, and $\kappa_1\kappa_2\ne0$.

The two outer contacts are thus required to be single free
points. The contacts on the two faces of each row have to lie
on the stated lines, with strict straddling by high inner points,
a free strictly low inner point and full approaches of both
signs. There is no separation requirement on the top or bottom.
The conclusion concerns this local configuration. It leaves
other obstructions to ordinary attainment open.

## A patch at two scales

Suppose such a switch exists. By [the two signs argument](BOTH_SIGNS.md),
$\kappa_1\kappa_2<0$ and on the **positive** side of the first row
the limit set of $\Phi_1(t)/(\gamma_1t^2)$ is $[0,1]$ at zero.
Use $\beta=1/4$. We recall the precise consequences of the
[patch construction](NO_ISOLATED_PAIR.md#finding-a-larger-slope-with-a-small-intercept)
that are needed here.

In a free box at the first outer point write $q=q_1$,
$l=Y_1-Y_{01}$. The boundary is $X_1=1-f(q,l)$ with
$$
                  f(q,l)=\max_R(t q+d l-A_1),\qquad d=d_1.
$$
There are sequences $T\downarrow0$, $r>0$, $r/T\to0$, constants
$B_0>b_0>1/2$ and patches shrinking to the origin such that
$$
 \begin{gathered}
        \Phi_1(u)\le\beta\gamma_1u^2\qquad (r\le u\le B_0T),\\
        q\asymp r,\qquad |l|\le Cr/T,\qquad
        f(q,l)\ge cTr,\qquad
        T/2\le f_q(q,l)\le b_0T\quad\text{a.e. on the patch}.    \tag{1}
 \end{gathered}
$$
The patch is the region (5) in
[the forced patch argument](NO_ISOLATED_PAIR.md#a-forced-patch-of-surface).
It contains a smaller region of area at least $c r^2/T$
whose horizontal segments $[q-c' r,q+c' r]$ at fixed $l$
lie in the original region for some fixed $c'>0$. This follows
by shrinking the fixed trapezoid in the variables $q/q_*$ and
$Tl/q_*$, where $q_*\asymp r$.

For clarity about using that earlier construction, it uses
the stronger area bound before its final contradiction only on
the rectangle of sides $\nu R,2R^2$ at the upward crossing $R$,
at fixed $\nu$. On the relevant fixed band $[a_\nu R,bR]$
the [weaker area estimate](BOTH_SIGNS.md#a-weaker-area-bound-without-end-separation)
already gives $o_\nu(R^3)$, sufficient for the same diagonal
choice of $T$ with $T/R\to\infty$ and $A_1(T)/T=o(R)$.
The last crossing $r$ between $R$ and $T$, the forced patch and
the extension of the gap beyond the essential supremum of its
slopes use only the graph, the support estimates and the
[contact distribution](FORCES.md#surface-area-and-force-transmission).
In the slope bound one may use almost every differentiability
point and the essential supremum in place of the supremum.
This proves (1) without using the end separation hypothesis of
the earlier area estimate.

At almost every point of the smaller patch, **every** original
first outer plane with slope outside
$[a_0T,b_1T]$, where $0<a_0<1/2<b_0<b_1<B_0$, has slack at
least $c_7 Tr$ at the old graph point. Indeed by Fubini on almost
every horizontal line the bounds in (1) integrate along both
segments of length $c'r$, since $f$ is Lipschitz. A plane below
$f$ with smaller slope is tested at the left end, and one with
larger slope at the right end. The minimum separation follows
from the fixed differences in slopes. This estimate for all
planes, including ones arbitrarily close to active, is needed
because we will make a finite change.

## Removing the band and making a finite change

Choose constants $b_1<b_2<B_3<B_0$ and use the first upper cut
$s>B_3T$ from [the inner chord estimate](INNER_CHORDS.md),
at scale $T$. Apply [band removal](ANGULAR_CUTS.md) with this
cut. Then
$$
       \Psi_2(v)\le Crv\quad(0\le v\le s),\qquad
       E=\Psi_2(s)+r^2=O(Tr).
$$
The volume cost so far is at most $C(r^4+(Tr)^3)=o(r^3)$.
Take a continuous $\chi$ of $v/T$, equal to one on a small
enlargement of $[a_0,b_1]$, supported inside $[a_1,b_2]$
for some $0<a_1<a_0$. Thus it equals one at every original
target slope $a_0T\le t\le b_1T$, by $v=t+O(t^2)$. Its support
lies strictly inside the band, separated from the two cuts.
Only $D$ is required on this support.

Set $\delta=Tr$. For each current pose there, interpolate the
first row and outer position at fixed $a,v$ toward its centered
end with weight
$$
                        \lambda=\delta\chi/t^2=o(1).
$$
Here $t$ is the current first slope, still $v+O(v^2)$.
The current first row is full on $B$, and by (2) of band
removal each of the new first slacks on $B$ is at least
$(1-\lambda)$ times its previous value plus $c\delta\chi$.
The change in $c$ is $u\delta\chi$, where
$u=(c_*-c)/t^2$ is bounded by a fixed $M_0$. This includes
the inserted interpolation copies, whose third row and second
outer position are original.

Next make the [simultaneous end correction](END_CORRECTION.md#a-simultaneous-correction-at-the-upper-end)
in independent coordinates $(c,t,a)$ by adding
$$
                \delta\chi\zeta(C,R,-L),\qquad R=-C/\kappa_1 ,
$$
and updating $v=t+ac$. Choose $C$ so
$C\kappa_2<-(M_0+1)|\kappa_2|$, and $L$ sufficiently large as
in that correction. Take $\zeta$ continuous in the original
$e=d_2$, zero for $e\le K_0\delta$, one for $e\ge2K_0\delta$
and between zero and one elsewhere. Choose the fixed $K_0$
after $C,R,L$. Keep the interpolated first outer position
in the expression $X_1-1+tq_1+d l$. Use the new actual second
outer support of $B$ and the corresponding height extremum.
At zero change these agree with the prior choices on the
changing copies.

The first slacks on $B$ are still at least
$$
        \tfrac12\,(\text{slack before the finite change})
                          +c_8\delta\chi.                       \tag{2}
$$
In fact $d$ does not change in the correction. Its effects
on the first planes, apart from the $O(T\delta\chi)$ change
of normalization, are just $\pm R\delta\chi\zeta q_1$.
Where a first plane approaches equality the point limits
to a contact of that side at $p$, so $q_1=o(1)$ there.
Where its slack stays bounded below the estimate follows
by $\lambda=o(1)$ and $\delta\to0$. These arguments give
(2) uniformly by subsequences.

## Cost of the upper gates

We give the details for a finite displacement, keeping all
constants independent of $r,T$. Only the upper gates on the
support of $\chi$ need checking. Their second rows before
the finite change are original.

Suppose a point passing the old second transverse branch now
fails it. Then $\chi\zeta>0$, since the first adjustment
preserves that row. Comparing with a final outer extremizer
shows that the old slack was at most $C'\delta$ and
$$
           P_2(Y_b)\le\Psi_2(v)+C'\delta\le C''\delta .
$$
The constants here are independent of $K_0$. Since
$\Delta_2\ge c_0|e|$ and $e>K_0\delta$, choose $K_0$ so that
$Y_{02}-Y_b\ge c_0/2$. At the limit the outer witness tends
to $o_2$, the inner point lies on the second inner line,
and their physical differences in $x,y$ are $(\kappa_2 h,-h)$
with $h=Y_{02}-Y_b$ at the limit. The derivative of the
unit outer normal along the correction tends to $(R,L,0)$.
The limiting rate of the difference is $(\kappa_2 R-L)h<0$.
It is strictly negative along the whole shrinking segment,
a contradiction even if $\chi\zeta$ is arbitrarily small.

Thus every loss through a changed gate had its old height
branch true and its old transverse branch false. It satisfies
$Y_2=1+O(T)$ by the old and new height comparisons. For
$e\le-2K_0\delta$ the old transverse branch must hold, since
$P_2(Y_2)\ge (Y_{02}-1)|e|/2>\Psi_2(v)$ for large $K_0$.
For $e\ge2K_0\delta$ we have $\zeta=1$. Comparing top minus
gate at a final height extremizer gives limiting rate, per
unit of $\delta\chi$,
$$
              (u+C)(x_b-x_{\rm top})-L(1-z_{\rm top}) .
$$
Here $z_b=1$, $x_b=\alpha_2+\kappa_2$ in the limit.
At $z_{\rm top}=1$ the first term is at most $-|\kappa_2|$
because $x_{\rm top}=\alpha_2$. Near that set it stays
strictly negative. Elsewhere increase $L$ to dominate the
bounded first term. This only strengthens the transverse
comparison. These rates are the derivatives at $p$ of the
two successive changes. Smoothness yields the sum of the
rates up to $o(1)$ after division by $\delta\chi$ along
any sequence of failures, using the bounded speeds.
This rules out such a height loss.

It remains to count failures with $|e|\le 2K_0\delta$.
In the second chart at a lost point,
$$
         -X_2-v q_2\ge-C\delta,\qquad
                    0\le X_2\le C\delta,\qquad |q_2|\le Cr .
$$
The first inequality follows from the old transverse failure.
For the last two use $X_2\ge0$, $v\asymp T$ and the support
bound at $(1+\eta)v\le B_3T$ for small fixed $\eta>0$.
Count on lines with $q_2$ and $X_2+C_5\delta Y_2$ fixed,
as in [the gate volume argument](GAP_AREA.md#the-volume-cost).
Take $C_5$ larger than $2K_0$ plus a bound for the change
of $d_2$ divided by $\delta$, plus one. Moving in decreasing
$Y_2$ improves the inner branch of every such new gate
and improves its height branch at speed at least $1/2$.
The set satisfying all these gates on the line is a ray
or a degenerate alternative. Every old point can be moved
into it by a displacement in $Y_2$ of at most $C_6\delta$,
since each failing gate used its old height branch and the
height changes are uniformly bounded by $C\delta$. Thus
the total lost length on a line is at most $C_6\delta$.
The projected area is $O(\delta r)$ and the Jacobian is one.
The cost is $O(\delta^2r)=O(T^2r^3)=o(r^3)$.

## Net gain and connectedness

At an old graph point of the smaller patch with the horizontal
segment estimate, all new first outer slacks are at least
$c_9 Tr$. To check this, consider each source of planes.

* An original plane at a target slope has $\chi=1$ and the
  copy at that slope is changed or replaced. A centered copy
  or a partial interpolation there has the same $v$ and is
  subject to (2). For an original plane outside the target
  slopes use the horizontal segment estimate.
* Before (2), any interpolation from an original plane has
  slack at least its old slack times $1-\theta$ plus
  $c\theta v^2$, by (2) of band removal. On the corrected
  upper joins the same holds with a smaller $c$ by the
  $O(h^2\ell)$ bound there. For $v\ge a_1 T$ this suffices
  whenever the original plane was outside the target.
* At small positive $v$ the centered margin alone might be
  much smaller than $Tr$. More explicitly choose a fixed
  $a'>0$ sufficiently small. For $a'T\le v\le a_1T$
  the previous margin argument still works. At $v<a'T$
  in the changed band, including the lower joins, any
  interpolated plane has graph expression bounded above
  by $C(vr+v^2r/T)$ because its outer position is nonnegative,
  its slope has size $O(v)$ and its tilt is $O(v^2)$.
  Choose $a'$ so that this is at most half the lower bound
  for $f$ in (1). These copies do not undergo (2).
* All other tests in the outer box have room by freeness
  and compactness. No changes are made away from the local
  rotation chart.

Consequently a segment of length at least $c_{10}Tr$ in
increasing $X_1$ can be adjoined at almost every point of the
smaller patch. The segments are disjoint along distinct base
coordinates, and they start at surviving old graph points.
The gain is at least $c_{11}Tr\cdot r^2/T=c_{11}r^3$.

The source remains compact and connected under the finite
change, with closed label copies and fixed marks. All losses
tend to the two thresholds and $o_2$, with the required
inward directions there. The [local displacement argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
therefore puts all survivors and the added segments in a
single component of the closed feasible material in a small
closed neighborhood of $B$. All moving clauses have limits
among the original tests at $p$, including the redundant
partial tests. The neighborhood is chosen to preserve the
strict diameter margin. This gives a compact connected relaxed
competitor. Its losses are $o(r^3)$, contrary to maximality.
This proves the theorem.

# Removing a band of full second rows

This is the first part of the [finite comparison](FINITE_PATCH.md).
It controls the cost of changing labels when the bottom corner
can interfere with a lower gate. The upper end of the removed
interval is selected as part of the construction.

## Hypotheses and conclusion

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md),
and hypothesis 4 there at both thresholds. Assume also
$\kappa_1\kappa_2<0$. We use the positive slopes. Retain all
old labels until a change is specified. Let $0<\beta<1$ and
suppose
$$
        \Phi_1(u)\le\beta\gamma_1u^2\qquad (r\le u\le b h),       \tag{1}
$$
where $h>0$ is small and $0<r\le \epsilon_0 h$. Fix any
$0<l<u_0<b$ and take $\epsilon_0$ small enough in terms of these
constants. We use only the local trace at $p$ and keep the
marks unchanged.

**Band removal.** There exists a number $s$ in $[lh,u_0h]$ and
a compact connected source of rotations with two closed label
sets covering it, with the following properties. Put
$$
                         E=\Psi_2(s)+r^2 .
$$

* In the local trace no full second row is **required** for
  $2r<v<s$. Every new full second inner plane holds on all
  of $B$. The old predicates at $p$ remain.
* The old material satisfies the changed tests except for sets of
  total volume at most $C(r^4+E^3)$ near the first threshold and
  the second outer point. These sets shrink to those points
  as $h\to0$. A missing threshold contributes no loss.
* At slopes strictly between the cuts, away from the upper
  window, only label $D$ is used. The third row and the second
  outer position are original. The first row and outer position
  are either original at a $D$ pose, centered at an $A$ pose, or
  interpolated from an old switch to its center, as specified below.
  These copies pass their tests on all of $B$.

All constants can be chosen uniformly for the given window,
$\beta$ and geometry. In particular the estimate uses the value
of $\Psi_2$ **at** the upper endpoint of the interval where the
full requirement disappears. This matters in
[the iteration](INNER_CHORDS.md).

## Coordinates and the source

Use $d=d_1$, $e=d_2$ and the notation of
[the gap estimate](GAP_AREA.md#hypotheses-and-statement).
The independent variables $(v,d,e)$ give
$$
 a=e-\kappa_2v,\qquad c=\frac{d-\kappa_1v}{1-\kappa_1a},
                  \qquad t=v-ac .
$$
Write $w=\sqrt{1+c^2+t^2}$, $j=\sqrt{1+a^2+v^2}$,
$n_x=(1,c,t)/w$, $n_z=(-v,a,1)/j$, $n_y=n_z\times n_x$.
The second outer normal is $-n_z$. Positions are prescribed
in unnormalized coordinates. In row $i$ the expression
$X-1+s_iq_i+d_i(Y-Y_{0i})$ is bounded above by an outer
position and below by that position minus $1+F_i$ where full.
At a partial row the lower inequality is an alternative to
the height test. Use the actual height extrema of $B$ and keep
the corresponding support bounds. These tests on a competitor
imply the [normalized labels](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md)
for it, since taking its true extrema only helps.

Recall the uniform estimates (1) of the gap estimate, in particular
$|d|+|e|=O(v^2)$, $t=v+O(v^2)$ and $\Psi_i(x)=o(x^2)$ on
both sides. At fixed $(v,a)$ interpolate from $(c,t)$ to
$$
           (c_*,t_*)=(-\kappa_1 t_*,v/(1-\kappa_1a))
$$
where $t_*=v/(1-\kappa_1a)$. At this end choose the midpoint
of the interval of feasible outer positions on $B$.
For $2r\le v\le u_0h$ with a little room at the upper end,
(1) applies to both $t$ and $t_*$. Both first planes have
margin at least $c_0v^2$ at the centered end, for a constant
$c_0>0$. Interpolate the outer position linearly. At weight
$\theta$ every originally satisfied first transverse test has
slack at least
$$
       (1-\theta)\,(\text{old slack})+c_1\theta v^2 .            \tag{2}
$$
Indeed the possible loss on the inner side from the convex
normalization is $O(\theta(1-\theta)v^4)$, by the bounded
Hessian and $|c_*-c|=O(v^2)$. Decrease $c_1>0$ as needed.
The centered pose has both rows full if the old pose has
label $A$. An old switch retains both full rows throughout.

Keep the $D$ copies. Between the cuts, replace every $A$ copy
by its centered end labeled $D$, inserting the above interpolation
under $D$ at each old switch. Outside both cuts keep the original
copies. On each cut keep both constructions, inserting a join
under $A$ from the old pose to its centered end. At switches on
the cuts retain also the interpolation under $D$. We construct
the joins below. Their ends are the prescribed rotations and
wall positions, with both labels at the centered end. All
copies at which both labels are used impose both full tests.
No label need be used solely because the associated inequalities
happen to hold.

For precision the source may be taken in the product of $S$
with the space of rotations and wall positions, including the
height bounds. Use closed graphs over the closed regions including
their cuts, and the closed families of intervals or arcs just
described. In using separate bounds for the two labels one can
keep both height extrema as coordinates, requiring only the
applicable bounds for each label. At each old pose the fiber is
nonempty and connected. A separation of this compact source
would project to two disjoint closed sets covering $S$.
Both label sets are closed. When there are overlapping choices
for a join we include the two arcs with the same endpoints.
The changed band has no boundary on the sphere of the rotation
chart by [the interval argument](TILTED_ROWS.md#statement-and-coordinates).
The marked rotations are outside it.

## The lower cut

At $v=2r$ use the uncorrected interpolation as the $A$ join.
Only the first height test can lose old points. They have
$Y=1+O(r)$ and $-X-t q_1\ge-Cr^2$ in the first chart, by
(2) and the old height test. Comparing with $\Psi_1(\pm Kr)$
for a large fixed $K$ gives $|q_1|\le Cr$, $0\le X\le Cr^2$,
as in [the small box estimate](BOTH_SIGNS.md#a-weaker-area-bound-without-end-separation).
This is a box of volume $O(r^4)$ in coordinates of absolute
Jacobian one.

## Choosing the upper cut

If some level $v=s$ of the window has no local $A$ copy, cut
there, with no $A$ joins required. Otherwise every level of
$[lh,u_0h]$ has such a copy. For fixed large positive $K,L$
use
$$
            P=-v-Kh^2d,\qquad Q=d+Lhv .
$$
On the compact set of local $A$ copies in this window, define
$$
         M(P)=\max\{Q(\widehat R):P(\widehat R)\ge P\}.
$$
In the interior of the reflected window, with a fixed fraction
removed at each end, this is defined and nonincreasing. It
has variation $O(h^2)$ since $|Q|\le Ch^2$. There exists $P_0$
in the middle third of the reflected window such that
$$
         |M(P)-M(P_0)|\le C_M h|P-P_0|                          \tag{3}
$$
for every $P$ in a slightly larger interior interval. Indeed
use the variation measure of the monotone function. Differences
on a closed interval are bounded by its measure, including
possible jumps at its endpoints. The set of centers of intervals
of radius $x$ having mass greater than $C_M h x$ for some $x$
has length at most a constant times the total mass divided by
$C_M h$, by taking disjoint intervals whose fivefold dilates
cover the centers. Choose $C_M$ large. One can restrict to the
interior interval and extend constantly at the ends. For other
defined $P$ in the window the same bound with an increased
constant follows from the range bound and separation from $P_0$.

Write $M_0=M(P_0)$ and set
$$
      s=-\frac{P_0+Kh^2 M_0}{1-KLh^3}.
$$
This lies in the interior of the window with distance at least
a fixed multiple of $h$ from its ends. Remove the $A$ label
between the lower cut and $P=P_0$, on the side $P>P_0$.
Use the rule on the whole changing band, extending up to the
window and keeping all poses above the window. Since $P=-v+O(h^4)$
there, these prescriptions agree across both edges of the
window. For $P\le P_0$ within it we have $Q\le M(P)$, and
$$
 v-s=\frac{P_0-P+Kh^2(M_0-Q)}{1-KLh^3}\ \ge 0                 \tag{4}
$$
by (3). This holds in particular at the cut. All the upper
joins below either keep $v$ fixed or increase it.

Define
$$
 W(v)=\sqrt{1+(1+\kappa_2^2)v^2}-1-\Phi_2(v),
                \qquad D_0=W(v)+E .
$$
At each old pose of the window,
$$
        W(v)\ge c_2|e|,\qquad 0<D_0\le C h^2 .                   \tag{5}
$$
Indeed $\Delta_2\ge c_0|e|$, $A_2-\Phi_2(v)=o(|e|)$ by
uniqueness of $o_2$ (zero difference when $e=0$), and replacing
$a$ by $-\kappa_2v$ in $F_2$ costs $O(h|e|)$. The Lipschitz
constant of $W$ on this window is $O(h)$ by convexity and
the quadratic bound for $\Phi_2$.

## When the direct upper join can fail

For $d\le c_3 h^2$ with sufficiently small fixed $c_3>0$
the old first row is full on $B$. In fact (1) and the pose
estimates give $\Delta_1\ge c h^2$ throughout the window.
A missing inner inequality would have $Y\le1+O(h)$, where
$P_1(Y)\ge c h^2/2>\Psi_1(t)$ for this range of $d$, since
$Y_{01}>1$. In this case (2) suffices for the direct join.

Take $d\ge c_3 h^2$ on $P=P_0$. Put
$$
    c_\theta=c-\ell,\qquad
    \ell=\theta d/(1-\kappa_1 a)\asymp\theta h^2 .
$$
Denote the middle row at $(c_\theta,a,v)$ by $n_y^\theta$.
Let $o$ be any old first outer maximizer. We prove the following
test with a small fixed $c_4>0$. Suppose $\ell>0$ and $b,m\in B$
satisfy
$$
         n_x\cdot(o-b)\ge1+c_4\ell,\qquad
                   n_y^\theta\cdot(b-m)>1 .                    \tag{6}
$$
The first test uses the **old** unit normal. Then
$$
            \ell\le C_* hD_0,\qquad 0\le M_0-Q\le C_* hD_0 .    \tag{7}
$$
By (2), a first inner failure on the direct join implies the
first inequality of (6) for some such fixed $c_4$. The same
will hold after a perturbation of size $O(h^2\ell)$.

To prove the test, the original $A$ condition gives
$n_y\cdot(b-m)\le1$ for every $m\in B$. In a limiting failure
$b$ has $x=0,y=1$ and $m$ has $y=0$. At fixed $(a,v)$,
$$
                       \partial_c n_y=-\frac{j}{w^2} n_x .     \tag{8}
$$
Indeed the cross product of $(1,c,v-ac)$ with $(0,1,-a)$
is $(-v,a,1)$. Thus $n_x\cdot(b-m)>0$ somewhere on the
interpolation by (6). Its old value is at most $C h^2$ since
the actual first width is at most $1+Ch^2$, by the bounds on
both supports and $d$. It follows that its absolute value is
$O(h^2)$ throughout, even if $c$ is varied another $O(h^2)$.
In particular $m$ tends to $x=y=0$, $b-m\to(0,1,\kappa_1)$,
and
$$
                   n_y\cdot(b-m)\ge1-C h^2\ell .               \tag{9}
$$
Also $|q_1(b)|+|q_1(o)|\le Ch$. For $b$ compare the inner
failure with the two centered inner supports at $\pm K' h$,
$K'$ sufficiently large and fixed. For $o$ use
$x_o-1+t q_1(o)\ge-Ch^2$ and the analogous outer bounds.

Take $\rho=C_0(D_0+h^2\ell)$ with a large fixed $C_0$.
This is $O(h^2)$, so choose an old $A$ pose realizing
$M(P_0+\rho)$. Use primes for its coefficients and put
$U=v-v'$, $J=d'-d$, $g=M_0-Q\ge0$. Then
$$
      U-Kh^2J\ge\rho,\qquad
      J-LhU\ge g-C_M h\rho .                                   \tag{10}
$$
In particular $U\ge\rho/2$ for small $h$,
$h^2|J|\le U/K+C_M h^3\rho$, and (5) gives
$|e'-e|\le C(D_0+hU)$. Here and below constants in geometric
derivative bounds can be fixed before $K,L,C_0$. The constant
$C_M$ may depend on $K,L$.

Compare the two old poses, varying $d$ first, then $v$, then
$e$ in the independent coordinates. The limiting derivatives
of the middle and first normals are
$$
 \begin{array}{c|ccc}
       &d&v&e\\ \hline
 n_y&(-1,0,0)&(\kappa_1,0,\kappa_2)&(0,0,-1)\\
 n_x&(0,1,0)&(0,-\kappa_1,1)&(0,0,0).
 \end{array}
$$
For the height difference the $d$ derivative on the first
step is $O(h^2)$ by (8). Its $v$ derivative tends to
$\kappa_1\kappa_2<0$. Thus for a fixed $c_5>0$,
$$
 n_y'\cdot(b-m)\ge
    1+c_5U-C(h^2\ell+h^2|J|+D_0+hU)>1 .
$$
Take $K,C_0$ sufficiently large, and then $h$ sufficiently small.
For the first transverse difference the $d$ derivative is
bounded above and strictly positive since $Y_{01}>1$.
The $v,e$ derivatives are $O(h)$, since
$q_1(o)-q_1(b)=O(h)$ and the derivatives of the normals
are smooth. Hence by (10)
$$
 n_x'\cdot(o-b)\ \ge\
  1+c_4\ell+c_6 g+(c_6L-C)hU-C C_Mh\rho-C hD_0
$$
for some $c_6>0$. Here a possible negative part of $J$ is
bounded by $C_M h\rho$ and uses the upper derivative bound.
Fix $L$ with $c_6L>C$ before taking $h$ small. The height
failure just proved forces this last transverse difference to
be at most one. Substitute $\rho$ and absorb the term in
$h^3\ell$. This proves (7) with $C_*$ fixed after those
choices. All strict limiting signs used in this proof are
uniform by taking subsequences in the compact material set.

## A short change of third row

We now define the $A$ join on $P=P_0$ when $d\ge c_3 h^2$.
When $g\ge 2C_*hD_0$ take the direct join. Otherwise, including
equality, we have
$$
          0\le v-s\le C h^3D_0,\qquad
          \Psi_2(v)\le E+C h^3D_0                              \tag{11}
$$
by (4) and the bounded Lipschitz constant of $\Psi_2$.
We will give a chord in the $(v,a)$ plane starting at the
old third row, with positive $v$ increment at least $cD_0$
and slope $da/dv$ within a prescribed small tolerance of
$-\kappa_2$. Use this chord at weight making the actual
$v$ increment
$$
           J_0 h^2\ell\,\xi(\ell/(C_*hD_0)) ,
$$
where $\xi$ is one up to one, zero from two onwards, and
linear between. This fits inside the chord since the increment
is $O(h^3 D_0)$ on its support. The join returns to the original
third row at $\theta=1$ because then $\ell\ge c h^2$. Keep
$c_\theta$, update $t=v-ac_\theta$ with the changed third row,
and keep the interpolated first outer position in the coordinates
of the first section. This changes the two first plane slacks
by $O(J_0 h^2\ell)$, absorbed in (2) for fixed $J_0$ and small
$h$. Thus a new first inner failure still implies the first
inequality of (6), decreasing $c_4$ at the outset.

Here is the height check, which uses only the slope tolerance.
At a putative loss take a failing lower witness $m$ for $b$.
Again $b$ tends to the first threshold and $m$ to the bottom,
and the old height difference is at most one. If the limit
of $x_m$ is positive, (8) gives strict improvement of order
$\ell$, dominating the correction. If the limit is zero,
the derivative of the height difference along the chord at
fixed $c_\theta$ is bounded above by a negative constant.
Indeed at the limit with $da/dv=-\kappa_2$ its value is
$\kappa_1\kappa_2$ on $(0,1,\kappa_1)$. Fix the slope tolerance
accordingly. The direct join can increase this difference by
at most $Ch^2\ell$ by (8), the first inequality of (6) and
the old width estimate. If the direct height difference exceeds
one, (7) applies and the correction is used at full strength.
Choose $J_0$ large enough to prevent failure. If it does not
exceed one, even a partial correction is favorable. This
argument also covers a direct join chosen on the overlap.
Thus the upper $A$ joins have no losses through the first gate.

## Choosing the chords and counting the losses

Choose a large fixed $C_1$. At $W(v)\ge C_1E$ take the other
end of the chord at
$$
                 v_+=v+W(v),\qquad e_+=(1-\eta)e ,
$$
using $a_+=e_+-\kappa_2v_+$. Choose $\eta>0$ small and fixed.
The slope tolerance follows from (5). At fixed $v$, setting
$e=0$ gives full unnormalized width margin $W(v)-\Psi_2(v)$,
at least $W(v)/2$ by (11). Interpolating $e$ toward zero
at weight $\eta$ gives margin at least $\eta W(v)/2-O(W(v)^2)$
by convexity of the width and the Hessian bound. Changing $v$
by $W(v)$ at fixed $e_+$ then costs $o(W(v))$. Indeed the
coefficient of that change is $q_2$ at each endpoint extremizer,
tending uniformly to zero by the contact line equations on
both faces. The normalization changes by $O(hW(v))$.
Place the new walls at the midpoint of this strict margin.
Interpolate the **inner** second position affinely in the
unnormalized coordinates along the chord. The inner test holds
on $B$ throughout. The outer test uses the actual normalization
and any convexity error $O(\lambda(1-\lambda) W(v)^2)$ at
chord weight $\lambda$ is absorbed by the new endpoint margin.
There is no loss.

At $W(v)\le2 C_1E$ we have $|v-s|\le Ch^3E$ and
$|e|\le CE$. Choose one common old $A$ pose with
$v_+=s+J_1 E$ as the other end, using the old positions.
Such a pose exists by the window assumption for each fixed
large $J_1$ and small $h$. By (5) and the Lipschitz bound
on $W$, $|e_+|\le CE+O(h J_1 E)$, with the first constant
independent of $J_1$. Thus choosing $J_1$ sufficiently large
ensures the slope tolerance. Again interpolate the inner
position affinely. The second outer loss in slack is at most
$C\lambda(1-\lambda)E^2$ relative to the affine combination.
Consequently a lost point must have **both** old outer slacks,
one at the common end and one at some start, in $[0,CE^2]$.

In coordinates $(Y_2,Z_2)$ and the common outer slack, the
absolute Jacobian is one. At fixed $Y_2$ and common slack
the slack at any start is affine in $Z_2$ with derivative
$v_+-v\ge cE$. Its infimum over all these starts increases
at least at the same rate. On $B$ this infimum is nonnegative.
At lost points it is at most $CE^2$. The length in $Z_2$
is therefore at most $CE$, and the common slack interval has
length $O(E^2)$. This proves a volume bound $CE^3$ for the
entire family, including continua of joins. These losses
approach $o_2$ by uniqueness.

Use both choices on the closed overlap of the two rules.
All parameters vary continuously within each closed piece,
the common end being chosen once per cut. The other overlaps
can be handled with both rules as well. This proves the
stated source and estimates. To retain all surviving material
in one component, use the
[local inward displacement](MOVING_SLABS.md#local-changes-preserve-the-material-component)
at the first threshold and at the free point $o_2$. All
added clauses have limits among the original tests at $p$.
All retained tests and all the joins use closed families.
The displacement can be supported in disjoint small boxes
about the possible losses. We will use the same argument
with one more threshold in the finite comparison.

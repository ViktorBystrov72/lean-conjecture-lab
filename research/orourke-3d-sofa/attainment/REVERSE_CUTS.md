# Removing a band in the horizontal row

Use hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement),
with $\kappa_1=k\ne0$ and $\kappa_2=0$. No inward direction at either
threshold is assumed. Write $t=\sigma u$ with $u>0$, $\sigma=\pm1$,
$d=c+kt$, $e=a$, $v=t+ec$. Thus $u$ is the magnitude of the **first**
slope. All height calculations are in the original right-handed frame.

**Proposition.** Fix $0<\beta<1$ and $0<B_3<B_0$. Suppose $T\to0$,
$r=o(T)$ positive, and
$$
      \Phi_2(\sigma s)\le\beta s^2/2\qquad(r\le s\le B_0T).
$$
Then uniformly for $0\le u\le B_3T$,
$$
                \Psi_1(\sigma u)\le C u r\omega_1(C_* r).       \tag{1}
$$
Here $\omega_i$ is the singleton modulus of
[the height comparison](HEIGHT_WINDOWS.md). Moreover, for any
fixed $0<a<b<B_3$ we can keep just the lower label $A$ over an
open band containing $aT\le u\le bT$ with room on both sides.
All changed tests hold on the old material except for possible
losses at the free first outer point of total volume at most
$$
                   C R^3,\qquad R=T r\omega_1(C_* r).           \tag{2}
$$
In the interior of the band the first planes are original. The second
planes there are original full planes, centered ones or interpolations
at old switches. The old switch $p$ and the marks are retained.

The cut for [the other order](CURVATURE_CUTS.md) corrects the
height by decreasing a slope. In this order we can increase $u$.
Keeping the first tilt nearly fixed during the correction gives a
negative derivative even at the upper corner. This puts the additional
full first planes of the upper join on the far side of the cut.

## Direct change and correction

Choose a fixed window $[l h,l'h]$ strictly inside the gap, with
room for $O(h^3)$ changes of the argument. Here $0<l<l'$ are fixed
and $h$ tends to zero. The lower cut will use $2r\le u\le5r/2$.
At an upper-label pose the first row is full. Throughout the window
$\Delta_2\ge c_0h^2$ by the gap, $v=t+O(h^3)$ and
[the centered support estimates](SMALL_MARGIN.md#the-two-profiles).
At fixed $t,d$ interpolate $e$ to zero, so $v$ varies affinely
to $t$. Interpolate the unnormalized second outer position to
the midpoint of the permitted full interval there. At weight
$\theta$ either second transverse slack on the body is at least
$$
             (1-\theta)\,\text{old slack}+c_1\theta h^2.        \tag{3}
$$
Indeed the centered width margin is at least a fixed multiple of
$h^2$ and the normalization error is $O(\theta(1-\theta)h^4)$.
All old slacks are at least $-Ch^2$, so past a fixed $\theta_0<1$
both slacks are at least $c_2 h^2$. If $e\le c_3 h^2$ with $c_3>0$
sufficiently small, the old second row is full already. A violated
inner test would have $Y_2\le1+O(h)$ and
$\Delta_2+e(Y_2-Y_{02})\ge c_0h^2/2$, contrary to
$\Psi_2(v)=o(h^2)$. In this case use (3) alone.

For $e\ge c_3 h^2$ put $\ell=\theta e$ and $e_\theta=e-\ell$.
Allow both rules at equality. Following the direct interpolation at
each weight, hold $e_\theta$ fixed and move along a straight chord in
$(u,d)$ by an increase $D$ of $u$, with
$$
              0\le D\le J_0 h\ell,\qquad |d' - d|\le\epsilon D. \tag{4}
$$
Here $J_0$ is a large fixed constant and $\epsilon>0$ is sufficiently
small. Recompute $c,t,v$ and keep the interpolated second position.
This costs $O(D)=o(\ell)$ in the two second slacks for $\ell>0$.
By (3) any second inner failure at positive weight occurs before
$\theta_0$ and at a point $b'$ with
$$
           (-n_z)\cdot(o-b')\ge1+c_4\ell                       \tag{5}
$$
in the old frame, for any old second outer witness $o$. Here
$n_x=(1,c,t)/w$, $n_z=(-v,e,1)/j$, with unit normalization,
and $n_y=n_z\times n_x$. The old $D$ label (upper turn) gives
$n_y\cdot(m-b')\le1$ for every $m\in B$. We use $D$ as a number
only for the length in (4).

## The size of the height change

Write $p'=m-b'$, $\zeta=1-z_m$ and $\xi=x_m-\alpha_2$. Condition
(5) gives $1-z_{b'}=O(h^2)$ and $q_2(b')=o(h)$. Indeed
$-X_2(b')-v q_2(b')\ge-Ch^2$. Compare with
$\Psi_2(\pm K h)=o_K(h^2)$ for arbitrarily large fixed $K$.
For the top witness use
$$
                  K h|\xi|\le\zeta+o_K(h^2).                  \tag{6}
$$
At fixed $t,d$ we have $\partial_e n_y=-w n_z/j^2$. Thus the
direct height increase is at most $(Ch^2-c_5\zeta)\ell$.
Indeed $j n_z\cdot p'=-\zeta+O(h^2)+O(h|\xi|)$ uniformly during
the interpolation, and (6) absorbs the last term. The correction
in (4) costs at most $C J_0 h\ell(|\xi|+h)$ since the two
$u,d$ derivatives of $n_y$ have only a first component at zero.
Consequently if **either** the direct or corrected height is above
one, then $\zeta=O_{J_0}(h^2)$ by (6), and $\xi=o(h)$ by using
(6) again. Also $p'_y\to1$ since the old height is at most one.

For any such pair we have, uniformly at comparable positive $u$
with $d,e=O(h^2)$,
$$
  \partial_u(n_y\cdot p')=-k^2u+o(h),\qquad
  \partial_d(n_y\cdot p')=O(h),\qquad
  \partial_e(n_y\cdot p')=O(h^2).                              \tag{7}
$$
In fact $p'_x=o(h)$, $p'_z=O(h^2)$ and at fixed $d,e$ the derivative
of $n_y$ is $(\sigma k,-k^2u,2ku)+O(h^2)$ by its formula in
[the original frame](FrameRates.lean). At fixed $u,e$ its $d$
derivative is $(-1,kt,-t)+O(h^2)$. The constant in the middle
bound in (7) may be chosen independently of $J_0$ for sufficiently
small $h$. It follows that the correction decreases height by at least
$c_6hD$ for small $\epsilon$. Use a fixed large $J_0$ so that taking
$D=J_0h\ell$ suffices whenever the direct height exceeds one. Any
smaller correction is safe when the direct height is at most one.
All failure tests here use arbitrary final witnesses, without requiring
that they maximized the old height.

## Choosing the level

If a level in the middle part of the window has no old upper copy,
use that cut without joins. Otherwise restrict the window to that
middle part, still with fixed relative length, and use all its old
upper copies. Put $x=-u$ and, with fixed large $K_1,L_1$, set
$$
   P=x-K_1 h e,\qquad Q=e-L_1 h x,\qquad
   M(P)=\max\{Q':P'\ge P\} .
$$
In the interior of the reflected window the monotone function $M$ has
variation $O(h^2)$. The [level selection](ANGULAR_CUTS.md#choosing-the-upper-cut)
gives $P_0$ in its middle third with
$|M(P)-M(P_0)|\le C_M h|P-P_0|$ throughout a slightly larger interior
interval. Take the level
$$
              -u_0=\frac{P_0+K_1h M(P_0)}{1-K_1L_1h^2} .
$$
At any old upper copy there $g=M(P_0)-Q\ge0$. In fact
$P-P_0=K_1h g$ and $Q\le M(P)$, so $g<0$ would imply
$1\le C_M K_1 h^2$.
Write
$$
          W=W_1(u_0)=\sqrt{1+(1+k^2)u_0^2}-1-\Phi_1(\sigma u_0).
$$

We claim that at this cut, if (5) holds and the direct height at
$\ell>0$ exceeds one, then
$$
                              \ell\le C_*' h W.                 \tag{8}
$$
Set $\rho=C_0(W+h\ell)$ with fixed large $C_0$. This is $O(h^2)$,
so $P+\rho$ lies in the selection interval. Take a copy realizing
$M(P+\rho)$. With $U=u_0-u'$ and $J=e'-e$ we have
$$
 U-K_1hJ\ge\rho,\qquad J\ge L_1 h U+(1-C_M K_1h^2)g-C_M h\rho . \tag{9}
$$
By [the scalar comparison](CutBounds.lean), $U\ge\rho/2$ and
$K_1h|J|\le U$ for small $h$.
The [quadratic upper bound](SMALL_MARGIN.md#the-two-profiles)
for $W_1$, with $u'$ comparable to $u_0$, gives
$|d'-d|\le C(W+U^2)$. Here the old tilt is bounded by $C W_1$
at either copy.

Use the same witnesses $m,b',o$ in the comparison copy. By (7)
its height difference is at least
$$
        1+c_7hU-C\big(h^2\ell+h^2|J|+h(W+U^2)\big)>1.
$$
Choose $K_1$ and $C_0$ large, then take $h$ small. The constants
in the error use only the geometry and the fixed window, since the
direct excess alone gave (7). On the other hand the transverse
difference $(-n_z)\cdot(o-b')$ has strictly positive $e$ derivative
bounded away from zero, and $u,d$ derivatives bounded by $Ch$.
Indeed $Y_2(o)-Y_2(b')\to Y_{02}-1>0$, $q_2(o)=O(h)$ by the
outer probes, and $q_2(b')=o(h)$. Use $v=t+ec$ on the segment
between the two triples of parameters. By (9) we can keep the favorable term proportional to $L_1hU$
even when the selected copy is far from the cut. The second transverse
difference in the comparison copy is at least
$$
       1+c_4\ell+(c_8L_1-C)hU-C C_M h\rho-Ch(W+U^2).
$$
Choose $L_1$ using only geometric constants to absorb the $hU$ and
$hU^2$ errors, before fixing $C_M$. The upper gate forces this
difference to be at most one. Thus $\ell\le C h(W+h\ell)$, which
proves (8).

## Joining while protecting the full first row

Use $D=J_0 h\ell$ times a continuous cutoff equal to one through
$\theta_0$ and decreasing to zero at one. Multiply also by a cutoff
equal to one up to $\ell=C_*' h W$ and decreasing to zero at twice
that value. At $W=0$ use $D=0$ by (8). We have $D\le C h^2 W$.
The height argument above proves the upper gate along the join.
Both endpoints have zero correction.

For $W>0$ choose the far end of the chord at $u_+=u_0+J_1W$.
Interpolate the first **inner** position $\Delta_1$ affinely, so
that all its inequalities on $B$ persist. Use the following choices
of $d_+$ and of the far wall positions.

* When $W\ge4\Psi_1(\sigma u_0)$ use $d_+=0$. The centered full
  interval at $u_0$ has length at least $3W/4$. It still has length
  at least $W/2$ at $u_+$ since both centered supports and the
  normalization have Lipschitz constant $O(h)$ in this window.
  Use the midpoint positions. The convexity error of the normalization
  on the chord is at most $C\lambda(1-\lambda)W^2$ at fraction
  $\lambda$, absorbed by the far outer margin times $\lambda$.
* When $W\le4\Psi_1(\sigma u_0)$ use one common old upper copy at
  $u_+$ and its original first walls. Such a copy exists inside the
  window. The same Lipschitz estimate gives $|d_+|\le C W$.
  At a lost first outer point the old and common far outer slacks
  are both at most $C W^2$, by the same convexity error with
  nonnegative endpoint slacks. In coordinates $Y_1,q_1$ and the
  common far slack the Jacobian has absolute value one. At fixed
  height and far slack, the infimum of starting slacks has constant
  slope $\sigma J_1 W$ in $q_1$. It belongs to $[0,C W^2]$ on the
  lost set, so the length in $q_1$ is at most $C W$. The total loss
  is at most $C W^3$. All such points tend to the first singleton.

In both rules $|d_+-d|\le C W$ with $C$ independent of $J_1$ for
small enough $h$ after fixing $J_1$. Choose $J_1$ sufficiently large
to ensure (4). Only a fraction $O(h^2)$ of the chord is used.

## The comparison of volumes

Between two such cuts retain old lower copies and replace each upper
copy by the centered endpoint of (3), labeled $A$. At each old
switch insert (3) under $A$ with both widths full. At the two cuts
also keep the old copies, joining the upper ones under their old
label to the centered endpoints as above. The
[compact source argument](ANGULAR_CUTS.md#coordinates-and-the-source)
applies with the two labels interchanged. All added first inner
planes hold throughout $B$. Only first outer planes can lose
material, in the free box, so the
[local displacement argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
keeps all survivors in a single connected competitor.

Every new full first plane at the lower cut has $u\le3r$ and
at the upper cut has $u\ge s=u_0$. The comparison of
[the free inner profile with its chord](INNER_CHORDS.md#a-comparison-at-a-selected-upper-cut)
therefore works on $[3r,s]$ for the first integrated low profile
$B_1$ on this sign. The only losses give
$$
  \int_{3r}^s |B'_1-\overline{B'_1}|^2
   \le C\left(r^6+B_1(s)^3\right),                              \tag{10}
$$
since $\Psi_1(\sigma s)\le C B_1(s)$. The free low interval is
disjoint from the lost box. Here $s$ can be selected in any fixed
window $[lh,l'h]$ with $B_3<l<l'<B_0$, $C_2r\le h\le T$, for
fixed sufficiently large $C_2$.

For completeness let $m(s)=B_1(s)/s$. Comparing the chord at
$s'$ with $6r\le s'$ and $s'/s$ in a compact subinterval of $(0,1)$
gives, as in [the iteration](INNER_CHORDS.md#iteration),
$$
       m(s)\le (1+C r/s)m(s')+C r^3/\sqrt{s}+C s\,m(s)^{3/2}.
$$
Use $m(s)\le Cs$ to absorb the last term. Choose consecutive windows
at scales $h=T,\tau T,\tau^2 T,\ldots$ with $0<\tau<l/l'$, ending
at the last scale $h\ge C_2 r$. The products of $1+C(r/s+s^{3/2})$
are bounded and the errors sum to $O(r^{5/2})$. At the last scale
the [single-row translation estimate](ORDERED_PRESSURE.md#keeping-the-small-factor-in-the-opposite-support)
gives $m(s)\le B'_{1,+}(s)\le Cr\omega_1(C_*r)$. As $\omega_1(z)\ge z$,
monotonicity of $m$ gives (1) through the first selected cut. This
also controls losses at that very cut. To bound the lower loss in (2),
**reapply (1) at the lower cut**. The crude $O(r^6)$ in (10) by
itself need not be $O(R^3)$. At any cut with a loss the second chord
rule gives $W\le4\Psi_1(\sigma u_0)$. At the lower level this is
$O(r^2\omega_1(C_*r))=O(R)$, so the two cubic losses give (2).

[ReverseCuts.lean](ReverseCuts.lean) checks the derivative identities,
the comparisons at the chosen level and the scale estimates. The
joins, integration and attachment are written arguments.

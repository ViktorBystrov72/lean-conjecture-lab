# A tilted cutoff and the two end corners

Use hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
with both contact lines horizontal. Use the original body and the
[common law](END_PRESSURE.md). In the switch frame put
$$
           C_-=(0,0,\alpha_1),\qquad C_+=(\alpha_2,H,1).
$$

**Theorem.** At least one of the following holds.

* Both $C_-$ and $C_+$ are material.
* The entire bottom consists of $C_-$.
* The entire top consists of $C_+$.

In fact if the upper corner is missing the bottom must be the single
lower corner. The [proper reversal](END_CORRECTION.md#statement)
gives the other implication. The issue in the proof is the possible
positive area of a plane with one prescribed slope. A cut along a
tilted line on the opposite graph keeps that plane intact.

## Packets on a first gap

Suppose that $C_+$ is missing and some bottom point has $x>0$.
By the two [end projections](HORIZONTAL_ENDS.md) all top points
have $x=\alpha_2$, and $z=\alpha_1$ throughout the bottom. Put
$$
                 \beta=\min_{y_p=H}(1-z_p)>0 .
$$
Use $t,d,v,e$ and the weights and moments of
[the power estimate](HORIZONTAL_POWER.md). In particular
$v=t+ed$, $d,e=O(t^2)$ and
$$
    w=\sqrt{1+t^2+d^2},\qquad j=\sqrt{1+v^2+e^2},\qquad
    \nu=(n_y)_x=(te-d)/(jw).
$$
At all sufficiently small nonzero slopes with $\Delta_1\ge c t^2$
for fixed $c>0$, every balanced packet has
$$
          t_L=0,\qquad Z_y=-U_z\ge(\beta-o(1))t_U,\qquad
                           \Delta_2\le 2\Psi_2(v).               \tag{1}
$$
Indeed a lower pair would force $d\ge c' t^2$, exclude the upper
label and give mean bottom abscissa $O(t^2)$ by
[the lower weight estimate](HORIZONTAL_POWER.md#the-packets-with-small-mass-at-an-end).
But a bottom minimizer in this pose must tend to the set of original
bottom points maximizing $x$. Compare its height with that at any
such point using $(te-d,1+vt,-vd-e)$, drop the nonnegative height
term and use $z\to\alpha_1$ at either point before dividing by $d$.
This contradicts the mean estimate. The bound on $Z_y$ follows by
compactness at the top and the upper gate. If the last assertion
failed, a positive upper weight would be impossible by the
[upper weight estimate](HORIZONTAL_POWER.md#the-packets-with-small-mass-at-an-end).
Without height weight both transverse height moments vanish. In
each row all contributing differences have height of a common sign
bounded away from zero, since $\Delta_i>2\Psi_i$ and
$|d_i|\le C\Delta_i$. Thus both transverse weights vanish as well.

## The opposite height

Take $P,r,L=r/P$ as in [the paired selection](HORIZONTAL_PAIRS.md).
For every fixed $J$ we claim
$$
                   \omega_2(Jr)\le C_J L.                       \tag{2}
$$
Use the [height rectangle](HORIZONTAL_POWER.md#selecting-a-whole-height-interval)
in row two with $B=L_2(\eta P)$. The selection through (8) there
uses only $f_2(0,B)\le (\eta P)^2 B$, after reflecting the height if
needed. It does not use (5) there or the choice of the largest row.
Choose $c_*$ so small that $2 C_2 c_*<c_0$ in (2) of the paired
selection, then fix $\eta$. There is a rectangle of area $c T B^2$
with $0<T\le c_*P$, $c_1 T\le |v|\le C_2 T$ and $\Delta_2\ge v^2/4$
almost everywhere. If $T/r$ were unbounded, along a subsequence
$r<|t|<c_0P$ for all contributing packets. Then $\Delta_1\ge c t^2$,
contradicting (1) since $\Psi_2=o(v^2)$. Hence $T=O(r)$.

In the reverse order apply (3) of the
[projected area estimate](HORIZONTAL_POWER.md#projected-area-with-one-large-margin)
with $M=\omega_1(CT)\le C'L$ and $n=TM$. This gives
$T B^2\le C(T^2+TM)M$, hence $B\le C L$ because $T=O(r)=o(L)$.
The [inverse comparison](HEIGHT_WINDOWS.md#comparing-opposite-heights-at-a-prescribed-slope)
at $\eta P$ proves (2).

## A band ending at an occupied slope

Use the positive slope strip in (3) of the paired selection, with a
fixed sufficiently small displacement fraction. Write $h$ for the
essential supremum of its slopes. Thus $aP\le h\le bP$ and
$\Phi_1(h)=o(P^2)$ by continuity. Take a limiting realizing plane
with an inner endpoint there, passing from differentiability points
charged by transverse pairs. Its tilt is denoted by $d_h$. It
contains a graph point $(q_h,l_h)$ with $|q_h|\le Cr$, $|l_h|\le CL$.
All these statements are for each fixed index of the sequence.
The limits in the plane selection preserve the transverse equality
whether or not its packet weight stays positive.

For the next estimates take a fixed enlargement of $[aP/2,bP]$
inside the positive gap, bounded away from zero. It is valid in
both $t$ and $v$ with room to spare. By (1), (2) and the
[chord estimate](END_TRANSFER.md#extending-the-chord), throughout
this band on balanced packets
$$
 \rho=r L=o(P^2),\qquad \Delta_2+|e|\le CP\rho,\qquad
          |q_2(b')|\le C\rho,\quad X_2(b')\le CP\rho             \tag{3}
$$
for all second inner and upper gate endpoints. For the last two
bounds compare at $v$ and $(1+\xi)v$ with $\xi>0$ small and fixed.
Here $rL=o(P^2)$ follows from (1) of the paired selection.

If $t_X>0$, then $|d|\ge cP^2$ and $t_U>0$. By
[the signed comparison](HORIZONTAL_POWER.md#a-signed-version-of-the-upper-comparison)
we must have $d<0$. Indeed $t>0$ and $\beta>0$. The first row is
full and has width exactly one. Its inner endpoints approach the
maximum $M_1$ of $y$ on $x=0$, by the
[full width argument](SWITCH_TORQUE.md#the-full-moment-equations).
The same conditions hold at the limiting plane chosen above, in
particular $d_h<0$ and its full width is one.

For any of these first planes,
$$
                            |d-d_h|\le CP|t-h|.                  \tag{4}
$$
To see this, test the pair of outer and inner witnesses for $(t,d)$
in the full width at $(h,d_h)$. With $D$ their material difference,
$$
         (h-t)D_z+(d_h-d)D_y\le w(h,d_h)-w(t,d).
$$
Here $D_y\to Y_{01}-M_1<0$, $|D_z|\le CP$ by the support probes,
and the right side is bounded above by
$CP|h-t|+CP^2|d_h-d|$. If $d_h\le d$ absorb the last term.
Otherwise exchange the two pairs. In particular the tilt at $h$
is unique among these contributing planes.

Use the following **closed** cut in the second gradient on the local
patch, and let $I$ be the selected packets:
$$
                 k=v-d_h e,\qquad aP/2\le k\le h.              \tag{5}
$$
All such packets lie in the enlargement above since $|e|\le Cv^2$,
$v=t+O(t^4)$ locally and $d_h=O(P^2)$. For packets with $t_X>0$,
$$
                k-h=t-h+e(d-d_h).
$$
By (4) the signs agree, including equality. Thus all first weight
on the strip is selected, up to null sets, and no contributing
first plane in $I$ has $t>h$. In particular
$$
             \int_I t_X\,d\mu\ge c\rho,\qquad
             \int_I t_Z\,d\mu\le CP\omega_2(CP)                 \tag{6}
$$
by [projection](HEIGHT_CHARGE.md#how-much-area-the-other-row-can-supply).

## Bounding the signed moment from above

Put $F(s)=\sqrt{1+s^2}-1$. For each packet in $I$ define
$$
          E=\sum_Z w_b\big(F'(v)-q_2(o)\big),
$$
where $w_b$ denotes the individual pair weight and $o$ its outer
endpoint. The [material projection identity](FLAT_CHARGE.md#a-gap-in-the-possible-margins)
and $Z_x=-X_z$ give
$$
                    E=X_z/w-\nu Z_y+O(\rho)t_Z .               \tag{7}
$$
Indeed the discarded terms are the inner abscissae from (3) and
$F'(v)-v/j=O(Pe^2)$.

First suppose $t_X=0$. Then $U_x=0$. If $t_U=0$ or $d-te\le0$,
$-\nu Z_y\le0$ by (1). Otherwise sum (11) of the
[signed upper comparison](HORIZONTAL_POWER.md#a-signed-version-of-the-upper-comparison)
with $Z_0=\beta$. Its right side is at most
$[-cP(d-te)+C|e|]t_U$, using (3). Thus $d-te\le C\rho$ and
$E\le C\rho t_Z$ since $|Z_y|\le C t_Z$.

For $t_X>0$ we have $\Phi_1(t)\le\Phi_1(h)=o(P^2)$ and
$A_1=o(P^2)$. Put $D_*=M_1-Y_{01}>0$. Fullness at $M_1$ and the
inner equality at an endpoint tending there give
$$
       |d|D_*=(1/2+o(1))t^2,\qquad -U_x=-X_y=(D_*+o(1))t_X.
$$
In the same upper comparison divide by $|d-te|$ to get
$-U_x\le(\beta+o(1))t\,t_U$. Here $|e|/|d-te|=O(\rho/P)=o(P)$.
Combining with (1) gives $\nu Z_y\ge(1/2-o(1))t\,t_X$.
At every first inner endpoint $q_1=o(P)$ by the probes at $\pm KP$
for arbitrarily large fixed $K$. Thus the third projection of a
first difference is $q_1(o)-t+o(P)$, using $v=t+O(P^4)$.
Together with the case of zero first weight this proves
$$
        E\le \sum_X w_b\big(q_1(o)-3t/2\big)+o(P)t_X+C\rho t_Z.  \tag{8}
$$

If $t<h$, monotonicity of the two graph subgradients gives
$$
      (h-t)(q_1(o)-q_h)\le(d_h-d)(l_h-l_o).
$$
Hence $q_1(o)\le o(P)$ by (4) and convergence to the singleton.
At $t=h$ this division is unavailable. Consider the contact set of
that plane in a small closed convex base box about the singleton.
It is convex since $f$ is convex and the plane lies below it.
It contains $(q_h,l_h)$. All its points are material on the outer
graph, tend uniformly to the singleton, and have
$$
             q\le 2h+o(P)
$$
by testing at $2h$ in the centered support and using
$1-X=hq+d_h l-A_1$, $A_1\ge0$. All outer endpoints from this plane
are in the box, by uniqueness. Conversely at almost every base
point of this set the gradient equals $(h,d_h)$, so the entire
projected weight of the set is counted in (5).

If the set has positive area, its mean $q$ is at most $4h/3+o(P)$.
Indeed for a convex planar set of area $A$ containing an anchor of
coordinate $q_h$, let $b_*$ be its largest coordinate. Contraction
about the anchor by $\lambda\in[0,1]$ puts area $\lambda^2 A$ below
$q_h+\lambda(b_*-q_h)$. Integrate the complementary tail to bound
the mean by $q_h+2(b_*-q_h)/3$. The same bound applies to the
endpoint average since the projection factor $1/w$ is constant on
this plane. A zero-area set carries zero endpoint mass. This step
keeps the strict difference $3/2-4/3=1/6$ even on a facet.
All first abscissae in (8) are $O(P)$ in absolute value by the
outer probes. Replacing $1/j$ by one in the first sum therefore
costs $O(P^3)t_X$. Integrating gives
$$
     \int_I E/j\,d\mu\le -cP\int_I t_X\,d\mu+C\rho\int_I t_Z\,d\mu .  \tag{9}
$$

## Integrating on tilted lines of the second graph

On the second graph use $Q=q_2$, $l=Y_2-Y_{02}$ and
$(v,e)=\nabla f_2(Q,l)$ at differentiability points. Write
$\chi=\mathbf 1_{[aP/2,h]}$. Projection gives exactly
$$
        3V\int_I E/j\,d\mu
             =\int \chi(v-d_h e)\big(F'(v)-Q\big)\,dQ\,dl .    \tag{10}
$$
Indeed every contributing endpoint has the same two gradient
components at the given graph point, and the plane normal projects
with factor $1/j$. As in [the horizontal line integral](FLAT_FLUX.md#the-graph-integral),
the integrand vanishes almost everywhere outside a rectangle
$|Q|\le CP$, $|l|\le\omega_2(CP)$. Its nonzero part has (3).
The bound (3) also holds almost everywhere on the selected set by
projection, including points where the integrand happens to vanish.

Put $H_2=f_2-F^*(Q)$, with $F^*$ the local Legendre transform.
Then $H_2\ge0$ on this rectangle. For each small slope $s$ there
is a pose, and the graph plane there dominates $sQ-F(s)$ since
$\Delta_2\ge c|e|$, $|l|=o(1)$ and the normalization correction is
$O(e^2)$. On the selected set $H_2\le CP\rho$ almost everywhere
by the active plane and (3). Truncate above at a larger constant
times $P\rho$, writing $H_c$ for the resulting Lipschitz function.

Integrate on $l=b'-d_h Q$ with parameter $Q$. The Jacobian in
$(Q,b')$ has absolute value one. By convexity the right derivative
of $f_2$ along each segment is monotone. On almost every line it
agrees almost everywhere with $k=v-d_h e$. Thus $\chi(k)$ has
variation at most two, even when $k=h$ on an interval. In (10)
replace $F'(v)$ by $F'(k)$ with pointwise error $O(P^3\rho)$ on
the selected set by (3). For $F'(s_0)=Q$ the new integrand equals
almost everywhere on the line
$$
   \chi(k)\left(\int_0^1 F''(s_0+u(k-s_0))\,du\right)
                        \frac{d}{dQ}H_c(Q,b'-d_h Q).
$$
The multiplier has uniformly bounded variation since $k,s_0$ are
bounded monotone functions and $F''$ is Lipschitz on the relevant
compact interval. Integration by parts costs $O(P\rho)$ per line,
including both endpoint terms. The range of $b'$ has length
$O(\omega_2(CP)+P|d_h|)=O(\omega_2(CP))$. Including the replacement
error gives
$$
                   \left|\int_I E/j\,d\mu\right|
                              \le CP\rho\,\omega_2(CP) .        \tag{11}
$$
Combining (6), (9) and (11) gives $cP\rho\le CP\rho\,\omega_2(CP)$,
impossible as $P\to0$. This proves the theorem. The argument uses no
power lower bound for the ratio $r/P$.

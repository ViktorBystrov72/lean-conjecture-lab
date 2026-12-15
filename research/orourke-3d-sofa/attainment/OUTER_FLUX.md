# A finite comparison with a signed change on the other outer graph

Use hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md), with
$\kappa_1\kappa_2\ne0$. Write
$$
 G=\kappa_1 x+\kappa_2 z,\qquad
 k=(\alpha_2+\kappa_2,H-1,1),\qquad
 \Lambda=\max_{m\in B,\ y_m=H}\sigma(G(m)-G(k)).
$$
For the sign $\sigma=\pm1$ assume only $\Lambda\ne0$ in addition
to the stated hypotheses. No projection separation of the selected
top points from $k$, bottom condition or inward direction at either
threshold is needed.

**Proposition.** The area bound (2) of
[the ordered estimate](ORDERED_PRESSURE.md) holds. In particular
the [outer height argument](OUTER_HEIGHTS.md) gives the following
necessary condition for the two singletons. In at least one of
the two orders of the rows and for at least one sign, the threshold
and the selected top support must have the **same value of $G$**.

We use the signed cuts to retain just the upper label on a band.
A further change improves the first outer graph while preserving
all the required inner tests on the old body. The second outer
graph can lose material. Accounting for its gains as well as its
losses gives a smaller cost than integrating the positive loss alone.

## The scale and the two graphs

Take $0<a<b<B_0$, $T\to0$, $r=o(T)$ positive, with
$$
             \Phi_1(\sigma s)\le\gamma_1 s^2/4
                                      \quad(r\le s\le B_0 T).
$$
Use $\omega$ from the ordered estimate and set
$$
           \rho=r\omega(C_* r),\qquad R=T\rho,\qquad \delta=R^2 .
$$
In particular $\rho=o(T)$ and $R=o(T^2)$. On a slightly larger
band and up to and beyond the upper cut we have
$\Psi_2(\sigma s)\le C\rho s$, by
[retaining the small factor](ORDERED_PRESSURE.md#keeping-the-small-factor-in-the-opposite-support).
This proof does not use either end condition of the ordered
estimate. Use [two cubic-cost cuts](PARTIAL_PLANES.md#a-cut-at-each-end-with-a-cubic-cost),
the upper one above the target band with room for a cutoff.
The cost at the joins is at most $C R^3=C\delta R$.

Between the cuts, off the joins, the only label we require is $D$.
Every second row there is original, with its true outer support.
This includes the copies inserted at old switches and the
centered copies replacing lower poses. The first row is full
in its prescribed position with $|d_1|\le CT^2$ on the enlarged
target band. Both rows have the same limits at the switch as
before. The original body satisfies the first outer planes even
at the joins.

Use the free boxes at the singletons. The original first graph
is $X_1=1-f_1(q_1,l_1)$, $l_1=Y_1-Y_{01}$. For the second put
$$
 x=\sigma\operatorname{sign}(\Lambda)v,\qquad
 Q=\sigma\operatorname{sign}(\Lambda)q_2,\qquad
 e=d_2,\qquad l=Y_2-Y_{02}.
$$
Here $x$ is an angular coordinate. Use the independent parameters
$(x,d_1,e)$ of the [row calculation](PRESSURE_STRIPS.md#coordinates-and-labels).
Write
$$
 F(x,e)=\sqrt{1+v^2+(e-\kappa_2v)^2}-1,\qquad F_0(x)=F(x,0),
                 \qquad \Delta=F-A_2.
$$
The second graph $X_2=1-f(Q,l)$ is the maximum in $f$ of
the original affine expressions
$$
              f_i=xQ+el-F(x,e)+\Delta .
$$
For the two graphs take small fixed rectangular bases in the
corresponding free boxes, with room to enlarge them slightly.
By freeness the graphs describe the entire outer boundary in
these boxes and are filled up to that boundary. This follows by
[local attachment](OSCILLATING_SUPPORT.md#exposing-the-two-signs-of-tilt).
The same description by planes applies to the new feasible
region in the boxes, because all other tests there stay strict.
The switch plane remains. The graphs have a common Lipschitz
bound and stay inside the boxes on the chosen bases.

Let $F_0^*(Q)$ be the Legendre transform near zero. The maximizing
abscissa $x_0$ is small and $F_0'(x_0)=Q$. We have
$$
                       f(Q,l)\ge F_0^*(Q)\ge c Q^2.              \tag{1}
$$
Indeed the original trace covers every sufficiently small $x$,
and at these poses $\Delta\ge c_*|e|$. The change
$F(x,e)-F_0(x)$ is $o(1)|e|$, so for sufficiently small $|l|$
each plane dominates $xQ-F_0(x)$. Use the pose at $x_0$.
The last bound follows from uniform positive upper and lower
bounds on $F_0''$ near zero.

## Changing the orientations and the wall positions

Choose $\chi(x)\in[0,1]$ a fixed piecewise linear cutoff in
$\sigma v/T$, one on an enlargement of $[a,b]$ in that
coordinate, supported on a larger interval with room between
the two cuts and inside the gap. Its Lipschitz constant is
$O(1/T)$. All parameters on its support refer to the
post-cut poses before this additional change. Set $w=\delta\chi$.

First interpolate the first row towards its centered completion
at fixed $x,e$, with weight $w/t^2$, including its unnormalized
position. Use midpoint walls at the centered end. The
[centering argument](GAP_AREA.md#improving-the-first-row-and-controlling-the-gate)
gives new slacks on $B$ in the first row at least
$$
                    (1-w/t^2)\,(\text{old slack})+c w .
$$
Indeed the centered end has margin at least $c_1T^2$ by the
gap, and the normalizing error is $O((w/t^2)T^4)$.
The change in $d_1$ has magnitude at most $Cw$.

Next keep this new $d_1$ and replace
$$
 \begin{aligned}
 x'&=x-J w,\\
 e'&=e-L T w\,\xi\,\phi(e/R),\\
 \Delta'&=\Delta+w(C_1\rho-C_2T\xi).
 \end{aligned}                                                   \tag{2}
$$
Here $\phi(s)=\max(-1,\min(1,s))$. The cutoff $\xi$ in
$\Delta/R$ is zero up to $K$, one above $2K$ and linear
between. All capital constants are fixed before taking $T$
small. Prescribe the unnormalized second outer position by
$A_2'=F(x',e')-\Delta'$. Keep the first interpolated position
in the centered expression $X_1-1+tq_1+d_1 l_1$. Use the
actual height extrema of $B$ in the final frames. The changes
are continuous on the closed copies where they are made,
agree with the old data at $w=0$ and leave the marked poses
and the joins fixed.

We check the inequalities on $B$ in the order needed for
choosing the constants.

1. After (2), on the support of the change both first slacks
   are at least half their original post-cut values plus $c'w$
   with a fixed $c'>0$. The change at fixed $d_1$ has size
   $O(w)$ for fixed $J,L$. At points approaching either first
   plane $q_1\to0$ by the line equation, and the derivatives of
   normalization tend to zero. Thus its cost at those points is
   $o(w)$. At points separated from the planes the loss of
   half the old slack suffices. This proof by compactness
   also works if $\chi$ tends to zero. The lower bound $c'$
   may be fixed independently of $J,L$ by taking $T$ small.
2. Choose $J$ sufficiently large. Every old point which needs
   the second height alternative will retain it. More precisely,
   suppose the old transverse test failed and the old height
   bound held, but the height bound now fails. Use a final
   top witness from $B$. A contrary sequence with $w>0$
   must limit to a gate point at $k$ and a top maximizer of
   $\sigma G$, by [end selection](END_CORRECTION.md#selecting-the-ends).
   Indeed the old transverse failure gives $X_2\to0$ and
   the height limit gives $Y_2=1$. The final rotation differs
   by $O(\delta)=o(T)$. At these pairs the derivative of the
   top-minus-gate height difference in increasing $x$ tends
   to $|\Lambda|>0$. The $d_1$ change costs at most $Cw$
   with $C$ independent of $J,L$, and the $e$ change costs
   $O(LTw)$. Thus a fixed large $J$ makes the change strictly
   favorable, contradicting failure.
3. For the transverse branch use
   $$
               -X_2-xQ\le\Delta+e l.
   $$
   Its slack changes by
   $$
         w\big(-J Q+C_1\rho-C_2 T\xi-LT\xi\phi(e/R) l\big).
                                                                    \tag{3}
   $$
   At any hypothetical loss the old slack was nonnegative
   and $O(w)$. Hence
   $\Delta+e l\le C R+O(w)$ by the opposite support bound,
   with the coefficient of $R$ independent of the constants
   in (2). Also $|Q|\le C_3T$ there, independently of those
   constants for small $T$. In fact $-X_2-xQ\ge-CT^2$
   since $\Delta,|e|\le CT^2$. Use $X_2\ge0$ and the
   centered inner supports at slopes of both signs of size
   a sufficiently large fixed multiple of $T$.

   Fix $K$ so large that for $\xi>0$ the upper bound on
   $\Delta+e l$ forces $|e|\ge R$ and
   $\operatorname{sign}(e) l\le-c_*/2$, using
   $\Delta\ge c_*|e|$ and bounded heights. If $\xi<1$,
   $|e|+\Delta\le C_K R$ gives the sharper $|Q|\le C'_K\rho$.
   Use $X_2\ge0$ and the opposite support at $(1+\epsilon)v$
   for a small fixed $\epsilon>0$, exactly as in the
   [threshold box estimate](PRESSURE_STRIPS.md#rates-and-the-opposite-margin).
   Choose $C_1>JC'_K+1$. For any fixed $C_2$ choose $L$
   with $Lc_*/2>C_2+JC_3+1$. Then (3) is positive both for
   $\xi<1$ and for $\xi=1$, a contradiction.

Thus all required inner and height alternatives hold together
on the old material. Only the second outer planes can remove
old points. We next specify $C_2$ and estimate their net cost.


## A signed estimate on horizontal lines

Write $g$ for the new second graph function. Let $E(Q,l)$
be the positive excess over $f$ of the maximum of the planes
at the cut joins, or zero if that maximum is smaller.
The cubic-cost bound gives $\int E\le C\delta R$ on a slightly
enlarged base as well. Indeed the old graph is filled there
and the excess tends uniformly to zero, so these segments
are losses at the joins. All other unchanged second planes
are original. For a changed second plane the increment of its
affine expression is
$$
 w\left(J(F_x(x,e)-Q)+C_1\rho-C_2 T\xi
                -LT\xi\phi(e/R)(l-F_e(x,e))\right)+O(w^2).
                                                                    \tag{4}
$$
Work on $|Q|\le C_4T$ for large fixed $C_4$. Outside this
strip a changed plane cannot exceed $f$, by (1), its original
$O(T)$ slope, $O(T^2)$ intercept and the $O(\delta)=o(T^2)$
perturbation. Here $C_4$ can be chosen before $C_2,L$ using
a fixed upper bound on the initial box size.

Choose $C_2$ large enough to dominate $J|F_x-Q|/T$ by a factor
of four in the strip. Then take $L$ as above, and shrink the
fixed height interval so $L|l|\le C_2/8$. Since $F_e=O(T)$,
(4) is nonpositive for $\xi=1$. At all planes in the change
it is bounded above by
$$
          \delta B(Q,x)+C\delta\rho,\qquad
          B(Q,x)=J\chi(x)(F_0'(x)-Q).                            \tag{5}
$$
In fact $|F_x-F_0'|\le C|e|\le C_K R$ for $\xi<1$,
and for $\xi=1$ the $O(|e|)=O(T^2)$ error is absorbed by
the remaining negative term. Also $\delta=o(\rho)$.

Set $H=f-F_0^*(Q)\ge0$. For $\xi<1$, before the change
$f_i\le F_0^*(Q)+C_K'R$, since $\Delta+|e|\le C_K R$.
The increment is $o(R)$. Consequently for $H>M R$, with
$M$ a large fixed constant, $g-f\le E$. This $M$ denotes
only a truncation level.

On the horizontal line of fixed $l$, at a differentiability
point let $s=f_Q$. The map $x\mapsto B(Q,x)$ has Lipschitz
constant bounded independently of $T$ in the strip. Its
cutoff has Lipschitz constant $O(1/T)$ only where
$|F_0'(x)-Q|\le CT$. Choose $D_0$ larger than this uniform
bound on the Lipschitz constant of $B$ and write $a_0=D_0\delta$.
At $H\le MR$, using all the planes in (5) gives
$$
 \begin{aligned}
 g-f \le {}& \delta B(Q,s)+C\delta\rho\\
     &+ f(Q+a_0,l)+f(Q-a_0,l)-2f(Q,l)\\
     &+ E(Q+a_0,l)+E(Q-a_0,l).
 \end{aligned}                                                    \tag{6}
$$
Indeed for each plane of original slope $x$ use the increment
bound with $B(Q,s)$ and the error $a_0|x-s|$. Evaluate its
original expression at $Q+a_0$ if $x\ge s$ and at $Q-a_0$
otherwise. The switched argument cancels that error leaving
the corresponding one-sided remainder of $f$, which is
nonnegative by convexity. The same reasoning works for an
unchanged plane with zero cutoff, including a join plane,
allowing its excess $E$ at the shifted argument. No derivative
of a selected plane with respect to its index is required.

The integral of the second difference in (6) on the strip
at fixed $l$ is $O(\delta^2)$ by the Lipschitz bound on $f$,
by canceling the translated interiors of the integrals.
The other error terms integrated on the base cost at most
$C(\delta\rho T+\delta R)=O(\delta R)$. For the signed
term put $H_c=\min(H,MR)$. Almost everywhere on the line
$$
  \mathbf 1_{\{H\le MR\}} B(Q,s)
    =J\chi(s)\left(\int_0^1 F_0''(x_0+t(s-x_0))\,dt\right)
                                             \partial_Q H_c .    \tag{7}
$$
The derivative at the truncation level causes no term, since
a Lipschitz function has derivative zero almost everywhere
on a level set. To check (7), use $F_0'(x_0)=Q$ and
$\partial_Q H=s-x_0$. The multiplier of $\partial_Q H_c$
has bounded variation with a uniform bound. Indeed both
$x_0$ and the right derivative representing $s$ are bounded
nondecreasing functions of $Q$, the integral is Lipschitz in
these two arguments, and the total variation of the fixed
rescaled cutoff along a monotone function is bounded.
Integration by parts on the strip, including both endpoint
values, therefore costs $O(R)$ since $0\le H_c\le MR$.

Combining the estimates and integrating in $l$ gives
$$
                         \int(g-f)\le C\delta R .                 \tag{8}
$$
In this integral the part where $g<f$ counts added volume.
The width of the height interval need not shrink with $T$.


## Gain from the first graph

Write $g_1$ for the new first graph function. Take a cutoff
$\chi_1(t)$, one for $aT\le\sigma t\le bT$, zero outside
a slightly larger interval and piecewise linear with Lipschitz
constant $O(1/T)$. Make its support small enough that every
post-cut plane with slope there has $\chi(x)=1$. This follows
from $v=t+O(t^2)$ with room in the enlargement. Planes from
the two joins and off the local patch are not needed near this
band. More precisely the join slopes are outside the support,
and all fixed tests from outside the local rotation patch are
strict on the box.

Every post-cut first plane $p_i$ before (2), including the
interpolation and centered copies, satisfies $p_i\le f_1$
on the whole enlarged base. Here $p_i$ denotes its affine
graph expression *before either* of the two additional changes.
At each base point the first slack estimate gives for its
final expression
$$
          p_i'-f_1\le \tfrac12(p_i-f_1)-c'\delta\chi_1(t_i).
$$
This holds also for unchanged planes. Apply the same shifted
argument as in (6) at a differentiability point of $f_1$,
now with step $a_1=C\delta/T$ and a sufficiently large
constant. With the height coordinate suppressed this gives
$$
 g_1-f_1\le -c'\delta\chi_1(\partial_{q_1} f_1)
      +\tfrac12(f_1(q_1+a_1)+f_1(q_1-a_1)-2f_1(q_1)).
$$
The integral of the error is $O(\delta^2/T^2)=o(\delta R)$
because $R=o(T^2)$. Thus if $P$ is the target base area, the
gain is at least $c'\delta P-o(\delta R)$.

All losses approach the free second singleton. The original
clauses at the switch remain, and the added ones have limits
among those clauses. The [local displacement](MOVING_SLABS.md#local-changes-preserve-the-material-component)
near the second singleton therefore keeps all survivors in
one component. The feasible columns in both boxes join it
on the inside, where there is uniform room. In particular the
signed estimate (8) can use all its negative contributions.
The component can be taken in a small closed neighborhood of
the original body to retain the diameter margin. The connected
source from the cuts still carries the required closed labels
and the two unchanged marks. Its prescribed placements work
on this enlarged component. Maximality now gives
$c'\delta P\le C\delta R$, as claimed.


## Restricting the integral to the opposite heights

For this refinement use only the second outer point in the
modulus, as in [the height comparison](HEIGHT_WINDOWS.md#an-estimate-with-one-height-sign).
Keep $\rho=r\omega_2(C_*r)$ and $R=T\rho$.
For a sufficiently large fixed $C_5$, let $0<m\le1$ satisfy
$$
                 m\ge\omega_2(C_5 T),\qquad R\le T^2 m^2 .
$$
Then the same target area is at most
$$
                                  C R m .                        \tag{9}
$$
The constant is independent of $m$. In particular one may take
the larger of $\omega_2(C_5 T)$ and $\sqrt R/T$.

Use $\delta=R^2/m$ in the proof. The two join losses together
are $O(R^3)=O(\delta Rm)$. Since $R/m\le T^2m$, we have
$\delta=o(R)$ and $\delta=o(\rho)$. These are sufficient in
the checks of the changes of position and the expansion (4).
By the [scale inequalities](OuterFlux.lean),
$$
          \delta^2\le\delta Rm,\qquad
                \delta^2/T^2\le\delta Rm .
$$
Thus even the probes on the whole fixed bases give acceptable
errors. On the second graph we used (6) only at $|Q|\le C_4T$
and $H\le M R$, with the fixed truncation constant $M$ used
there. At any such point,
$$
              0\le f(Q,l)\le F_0^*(Q)+M R\le C_5^2 T^2 .
$$
That graph point belongs to the original body. Consequently
$|l|\le m$. The term $C\delta\rho$ in (6) integrates to
$O(\delta\rho T m)=O(\delta Rm)$. For each height the entire
signed estimate (7), including both endpoints, costs $O(R)$
before multiplication by $\delta$. It is needed only for
$|l|\le m$. For any other height the indicator on the left in
(7) is zero throughout the strip. No derivative of a cutoff in
height is introduced. This gives (8) with right side $C\delta Rm$.
All remaining losses are bounded by the join excess or its two
translates, already covered above. The first graph probe now
gives a gain of at least $c'\delta P-C\delta Rm$. The same
connected component comparison proves (9).

If the sign is favorable in the sense of
[the height comparison](HEIGHT_WINDOWS.md#an-estimate-with-one-height-sign),
the estimate there for the selected tilt sign on a fixed box is
$O(R^{3/2}/T)$. This is also $O(Rm)$ under $R\le T^2m^2$.
The favorable estimate does not require $\Lambda\ne0$.

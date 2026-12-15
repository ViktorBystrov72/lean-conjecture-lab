# Paying for a change of one row at the end of the tube

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement).
Both line coefficients may be zero. We use the two rows, the partial
labels, the functions $W_i,\psi_i,B_i,N_i$ and the centering of
[the small margin comparison](SMALL_MARGIN.md#the-two-profiles).
No inward direction at a height threshold is assumed.

**Claim.** Fix $0<\beta<1$, $0<b<B_0$ and $\sigma\in\{-1,1\}$.
Suppose $T\downarrow0$, $0<r=o(T)$ and
$$
          \Phi_1(\sigma u)\le\beta\gamma_1 u^2
                                \quad(r\le u\le B_0 T).
$$
Write
$$
 \omega_i(s)=s+\max_{b'\in B,\ 1-X_i(b')\le s^2}|Y_i(b')-Y_{0i}|,
 \qquad \rho=r\max_i\omega_i(C_*r).
$$
For a sufficiently large fixed $C_*$ we have
$$
 N_i(bT)\le C\rho,\qquad \psi_i(u)\le C u\rho
                  \quad(0\le u\le bT,\ i=1,2).                  \tag{1}
$$
The roles can be reversed, changing the slope sign under
[proper reversal](END_CORRECTION.md#statement). The second estimate
uses the maximum of the two moduli. The proof also bounds the volume
cost of moving just the partial row. A change of the full row which
affects the other height test is outside this comparison.

## Choosing the height support

In one row write $X,Y,Z$, $q=Z-\alpha-\kappa Y$, $Q=\sigma q$,
$l=Y-Y_0$ and $u=\sigma s>0$. At a partial pose use the
[centering interpolation](SMALL_MARGIN.md#centering-one-row)
with $0<\theta\le1$, $0<W=W_i(u)$ and $\psi_i(u)\le W/4$.
Keep the other row fixed. Let $N_\theta$ point toward this row's
outer wall and $J_\theta$ measure height from its low end, both
unit vectors in the material frame. Use $J_\theta(b')$ for the
linear form at a point, ignoring translations. Write $F_\theta$
for the points of the original $B$ strictly failing the new
transverse inner inequality in its prescribed position. Set
$$
 H_\theta=\max\left\{\min_{m\in B}J_\theta(m),
              \sup_{b'\in F_\theta}(J_\theta(b')-1)\right\},     \tag{2}
$$
with the empty supremum omitted. Impose the unconditional half-space
$J_\theta\ge H_\theta$ and use $J_\theta\le H_\theta+1$ as the
height alternative. Thus every old point passes the new gate.
The only possible losses are points $m$ violating the unconditional
half-space. Each has a witness $b'\in F_\theta$ with
$$
 J_0(b'-m)\le1<J_\theta(b'-m).                                 \tag{3}
$$
Indeed the transverse failure persists back to the original pose by
the interpolation slack estimate (7) of the cited calculation.

The witness tends uniformly to $X=0,Y=1$ as $u\to0$, and $m$ to
$Y=0$. This follows by taking limits in the old transverse failure,
the old height alternative against all of $B$, and (3). Necessarily
$d>0$ for small $u$. Otherwise $\Delta+dl\ge\Delta>\psi_i(u)$ at
$b'$ since $Y_0>1$ and $\Delta=(1+o(1))W$. This precludes the old
transverse failure.

For $d>0$ the changing coefficient $k$ decreases by $O(\theta W)$.
With the other transverse row fixed, $\partial_k J$ is a scalar
multiple of $N$, with coefficient tending to $-1$. In fact $J$ is
unit and perpendicular to that fixed row and differentiating
$J\cdot N=0$ gives the multiplier $-J\cdot\partial_k N$. The same
formula holds with the two reversed normals in the upper row.
All normals along the interpolation differ from the originals by
$O(\theta W)$. For an old outer extremizer $o$,
$$
 N_0(o-b')>1,\qquad N_0(o-m)\le1+CW .
$$
The latter uses $\psi_i(u)\le W/4$ and $|d|+\Delta\le CW$. Thus
$N_0(b'-m)\le CW$. By (3) the projection $N(b'-m)$ must also be
positive somewhere along the interpolation. This gives the lower
bound $N_0(b'-m)\ge-C\theta W$. In particular
$$
 \begin{aligned}
  -X(m)-uQ(m)&\ge-C W,\\
  J_\theta(b'-m)-1&\le C\theta W^2,\qquad
  0\le H_\theta-\min_B J_\theta\le C\theta W^2 .               \tag{4}
 \end{aligned}
$$
For the first inequality use $N_0(o-m)=N_0(o-b')+N_0(b'-m)$ and
expand the original outer support. For the second integrate the
rate bound along the interpolation. For the third use a minimizing
$m$ in (3) and take the supremum. The lower projection bound is
needed to locate the **end** point, in addition to the usual upper
bound for the height cost.

## Counting losses and retaining the material

Suppose a family of such changes in this row has
$$
 0<u\le h-\ell,\quad W_i(u)\le C a u,\quad
 \psi_i(x)\le C a h\quad(0\le x\le h),\qquad
                 0<a\le h,\quad \ell=\sqrt{ah} .                \tag{5}
$$
By (4), $-X(m)-uQ(m)\ge-Cau$. Compare at $u+\ell\le h$.
As $X(m)\ge0$, the [two probes](SmallMargin.lean) give
$$
         -C\ell\le Q(m)\le Ca,\qquad 0\le X(m)\le Ch\ell .
$$
Count on lines of fixed $X,Q$, with coordinate $Y$. The Jacobian
has absolute value one. Every new unconditional height inequality
improves at rate at least $1/2$ along increasing $Y$ on such a line,
since the direction in the chart is $(0,1,\kappa)$. Every old point
can satisfy **all** these half-spaces by a shift of at most
$C(ah)^2$ by (4). Their intersection on the line is an upper ray
or the whole line whenever it contains a shifted point. The lost
old material thus has length at most $C(ah)^2$, regardless of any
other restrictions. The total volume cost is at most
$$
                    C\ell(h\ell)(ah)^2=C h^4 a^3 .             \tag{6}
$$
For $r\le u\le 2r$ the bound $Cr^7$ follows with $a=r,h=4r$
from the ordinary quadratic estimates. Separate families can be
counted by addition.

Here are details about connectedness. Apply the cuts to an
[inclusion-minimal](LINE_DIRECTIONS.md#removing-a-terminal-segment)
compact connected subset $B'\subset B$ of volume $V$. Keep all
supports, labels and witnesses of $B$ in the original tests and in
(2). All possible losses on $B'$ approach the low end of the tube.
At each such end point of $B'$ there is a common strictly inward
direction for the original active branches, by the
[end-plane argument](END_PRESSURE.md#directions-on-the-end-plane).
The added unconditional support in the limit is just the original
height support at $p$. The original switch tests, including both
partial gates, can be retained. Every other limit of a changed
clause as $h\to0$ is one of those tests. Thus the
[inward displacement](MOVING_SLABS.md#local-changes-preserve-the-material-component)
near the end joins every surviving point of $B'$ to the continuous
image of $B'$ inside the new constraints. For changes at both ends
use disjoint neighborhoods. The cuts do not require any displacement
near a threshold. Filled free boxes strictly between the ends remain
available for attaching gains, since $B'$ is closed and contains the
closure of every open subset of $B$. All changes can be taken within
the strict diameter margin.

No continuity of the supremum over $F_\theta$ is needed. These
inequalities just define a closed intersection in material space.
For a connected competitor in this intersection use its **actual**
extrema, continuous in the rotation, in the
[normalized labels](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
They only relax the prescribed tests. At a joining arc with both
widths full on $B$, (2) uses the ordinary minimum. Changes on
separate closed label copies can use separate prescriptions, even
at an identified rotation, since the competitor satisfies all of
them. The marked poses and their slides are unchanged.

## Extending the chord

Use $b<b'<b''<B_0$. On $[r,b''T]$ we have $W_1(u)\ge c u^2$,
so the curvature measure $B_1''$ vanishes there by (4) of
[the profile calculation](SMALL_MARGIN.md#the-two-profiles).
The [single-row translation bound](ORDERED_PRESSURE.md#keeping-the-small-factor-in-the-opposite-support)
$N_i(x)\le Cx\omega_i(Cx)$ uses no sign or slope condition on the
other row. It gives $N_1(b''T)\le C\rho$ and $N_2(5r)\le C\rho$.
In particular $\rho=o(r)$ and $\rho\ge r^2$ for $C_*\ge1$.

Apply [the stopping rule](SMALL_MARGIN.md#extending-an-interval)
with $\rho$ in place of the small scale and initial point $b''T$.
It gives $h\ge b''T$ tending to zero, $\psi_1(u)\le C\rho u$
through $h$, $W_1(h)\le L\rho h$ and $W_1(u)\ge L\rho u$ for
$b''T\le u<h$. Here $L$ can be taken sufficiently large for
$\psi_1\le W_1/4$ on that last interval. On $[r,b''T]$ the same
inequality holds by the gap. Put $\ell=\sqrt{\rho h}$ and choose a
continuous weight in $\sigma t$ which is zero up to $r$ and from
$h-\ell$ on, one on $[2r,h-2\ell]$ and linear on the two transitions.
Use zero on the other sign and outside the rotation patch.
On the last transition $W_1(u)\le C\rho u$ by the quadratic upper
comparison (2) of the profile calculation at $h$.

Use [the two copies of the trace](SMALL_MARGIN.md#one-chord-across-the-whole-band).
Center on $A$ with this weight, keep $D$ unchanged and insert the
interpolation intervals over old switches with label $D$. In the
open interval $4r<\sigma v<b'T$ on the local $A$ copy the weight
is one, since $v=t+O(t^2)$ and $\ell/h\to0$. Require only $D$
there, retaining both labels at the two ends. Both transverse rows
are full on $B$ at every such replacement. This is a compact
connected source with closed labels by projection onto the old
trace with connected fibers. Only the two transitions on $A$ can
lose material. Formula (6) with $a=\rho$ on the last transition
and the small-end estimate give total loss at most
$$
                          C(r^7+h^4\rho^3).                     \tag{7}
$$

In the free low box of row two use the chord on $[4r,b'T]$ as in
[the dual integral formula](INNER_CHORDS.md#a-comparison-at-a-selected-upper-cut).
There is no full second test in its interior, all retained full
planes have their original data and all local partial second tests
have strict height slack in this box. The counted additions attach
to the old graph. With $m$ the mean of $B_2'$ over the chord,
maximality and Cauchy–Schwarz give
$$
          \int_{4r}^{b'T}|B_2'-m|^2\le C(r^7+h^4\rho^3).
$$
Compare the means over $[4r,5r]$ and $[bT,b'T]$ with $m$. Their
errors are bounded by $C(r^3+h^2\rho\sqrt{\rho/r})\le C'\rho$,
since the shorter length is at least a fixed multiple of $r$.
The first mean is at most $N_2(5r)$ and the second is at least
$N_2(bT)$. This proves (1) by convexity and $\psi_i\le C B_i$.

[EndTransfer.lean](EndTransfer.lean) checks the scalar implications
for the two projections, the end cut, the line count and the two
means. The family of constraints, connectedness and the volume
integrations are written arguments.

# Replacing the lower edge of a strip by its upper crossing

Under the [smooth two-contact hypotheses](SECOND_PLANES.md)
on the shortened patch of [the material comparison](MATERIAL_STRIPS.md),
we prove a stronger restriction on the approaching components.
As before $h=t-s$, $x=(t+s)/2$ and all nearby allowed normals
satisfy $h\ge0$. Both contact speeds and the frame coefficient
$\omega$ are strictly positive. Assume that at each base parameter
there are forbidden points at arbitrarily small positive heights.

**Theorem.** Fix $A<2$, $A>0$. If the graph of a positive
$A$-Lipschitz function $u$ over an interval $I$ is allowed and
$U=\max_I u$ is sufficiently small, then
$$
                    |I|\le C\sqrt U (1+|\log U|)^2.             \tag{1}
$$
The bound is uniform over closed subintervals of the patch.
In particular such graphs cannot approach the diagonal over
an interval of fixed positive length. No estimate on the rate
of convergence of a sequence of crossings or on the support
growth in the intervening forbidden regions is assumed.

We first improve the estimate for a band of strict allowedness.
We then prove a cost bound for a side **without** a strict band.
We give the cost estimate in a form which also works for some
endpoints on a general continuum.

## Removing the diagonal

Use a continuous positive allowed upper graph on $[a,b]$.
Erase all the moving tests at
$$
                        a<x<b,\qquad 0\le h<u(x).
$$
In particular remove the diagonal in this interval. The set
of erased normals is relatively open among used normals since
nearby $h<0$ is forbidden. Keep both true supports along the
upper graph and put the pair (2) of
[the averaging argument](AVERAGED_CUTS.md#the-upper-graph)
on the two vertical sides, including their endpoints. All old
boundary planes may be kept. The two sides are joined **by the
upper graph**. They and that graph form a connected network
containing every used boundary normal. The usual replacement
of each affected source rotation by the whole network with
its sign and free angle preserves a compact connected trace.
This includes all source rotations over the erased diagonal.
The gate is strict with a uniform margin, and every removed
plane is uniformly close to a new plane as $\max u\to0$.
For the latter assertion use the upper graph at the same
abscissa and continuity of support values. Thus
[the material component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
applies to this replacement.

Here the new material can extend beyond the old diagonal planes.
Use the $P$ coordinates $z=P(\tau)-B U(\tau)-D_z N(\tau)$ of
[the material comparison](MATERIAL_STRIPS.md#material-coordinates),
where $U(\tau)$ denotes the frame vector. On the shortened
patch all fixed tests are strict. Moving supports outside the
small cap hold whenever $B\ge0$ is small and $|D_z|\le c B$
for sufficiently small fixed $c$. Indeed every active normal
outside the cap at the chosen central parameter has strictly
positive $U$ component, bounded away from zero by compactness.
Shrink the interval at this step. All other normals outside
the cap either have that same uniform positive component or
a uniform support margin. This argument works with either
sign of $D_z$. For positive depths beyond this small wedge
we only need the old graph, which is feasible. Each addition
in the wedge satisfying all the new near planes joins the
surviving material in the local component argument. One can
also increase depth at fixed $\tau,B$ to the old graph when
the two new side tests are harmless there.

Write $m'=M(t',s')$, $h'=t'-s'$ and $q'=t'-\tau$. For the
new points of depth $D_z=-d<0$ a sufficient condition for a
true upper support test in the cap is
$$
       C B(h'+|q'|)+d\le X(t',s')+c_1(q')^2.                    \tag{2}
$$
This follows from $-m'\cdot U(\tau)\le C(h'+|q'|)$ and the
uniform strict maximum on the curve at $t'$. For the cut
planes use (2) with $X$ replaced by zero. We can absorb the
term $CB|q'|$ into $c_1(q')^2/2+C' B^2$ throughout.

## A quantitative density of obstructions

There is a constant $C$ such that, for each sufficiently small
$R>0$, every interval of length $C R(1+|\log R|)$ in the patch
contains a point $(x,h)$ with
$$
                         R/(1+\eta)<h\le R,\qquad g(x,h)\ge0     \tag{3}
$$
where any fixed $0<\eta<1/2$ can be used.

In fact suppose (1) of [the band comparison](AVERAGED_CUTS.md)
holds for $d$, and take the same majorant $u=(1+\eta)v$
and scales $r_P,r_Q$ as there. For cuts at $a,b$ use the
replacement above. For any $\tau$ with room $K u(\tau)$ in
$(a,b)$ let $r=r_P(\tau)>0$. Add the points with
$$
        \epsilon r^2\le B\le 2\epsilon r^2,\qquad
        \epsilon^2 u(\tau) r^2\le d\le 2\epsilon^2 u(\tau)r^2   \tag{4}
$$
for a sufficiently small fixed $\epsilon>0$. They lie outside
the old plane at $N(\tau)$ and have $d/B\le2\epsilon u(\tau)$.
We verify (2) for the remaining tests. As in
[the previous gain argument](AVERAGED_CUTS.md#lower-bounds-for-the-released-volume),
any test failing (2), even with zero excess, must have
$$
             |q'|\le C(\sqrt{h' B}+B+\sqrt d).
$$
If $h'\le u(x')$ use $u(x')\le u(\tau)+A(|q'|+h'/2)$,
$A=1+\eta<2$, and $r\le C u(\tau)$ to get $h'\le C u(\tau)$
and $|x'-\tau|\le C u(\tau)$. Such a test therefore cannot be
on the cuts or outside the horizontal interval. Only tests
with $h'\ge u(x')$ remain to check. The same estimate for
$|q'|$ gives $h'\ge c u(\tau)$ for any such potential failure,
since $u(\tau)\le h'+A(|q'|+h'/2)$. Definition (3) of the
scales gives $X+(q')^2\ge h' r^2$. After absorption in (2)
the terms on the left are bounded by
$C(B h'+B^2+d)\le C'\epsilon h' r^2$, which is sufficient.
Reflection gives the same additions on the other side.

The volume from (4) on both sides per unit base length is
bounded below by a fixed positive multiple of
$$
                        F=u(r_P^4+r_Q^4).
$$
Use integration on any closed interior interval with the
specified room. The two parametrizations have bounded positive
absolute Jacobian and disjoint images. The old losses are
still bounded by (9) of [the cut estimate](AVERAGED_CUTS.md#the-cost-of-a-vertical-side),
and (11) there holds for this new $F$.

We recall the trimming argument to specify its scale. In a
subinterval of maximum $U_0$ of $u$, trim by $w=D U_0$ at
both ends for a fixed large $D$. In the outer thirds of
these margins, at distances between $w/3$ and $2w/3$ from
each end, average the cuts. Their total cost is bounded by
$$
              \frac Cw\int (r_P^6+r_Q^6)
                      \le \frac{C' U_0}w\int F
$$
by (4) of that estimate, over parameters with the required
room in the subinterval. Thus the integral of $F$ on the
trimmed interval is at most half that on the original one.
First trim once so as to start with integral $O(U_0^5)$.
After $\lceil 10\log_2(1/U_0)\rceil$ further trimmings of
the same width the integral is $O(U_0^{15})$. Trim once
more. Each remaining point has a center of height $v(y)$
at least its own $v$, within distance $U_0$, as in
[the repeated trimming argument](AVERAGED_CUTS.md#repeated-trimming).
By (8), (5) and (4) of that argument, the preceding interval
has integral at least $c v(y)^{6.5}$. Indeed one scale is
at least $c v(y)$ on an interval of length $c v(y)^{3/2}$
and $u$ is at least a constant times that scale. Hence the
new maximum is at most $U_0^2$ for small $U_0$. A failure
for lack of room gives the same total length bound.
Summing at the successive maxima proves
$$
                 |I|\le C d_*(1+|\log d_*|).
$$
Applying this with constant $d=R$ proves (3). This proof
of (3) uses only the scale and loss estimates of the band
comparison. It is independent of the signed integral and
the horizontal translation in the proof retaining the diagonal.

## Bounding a cut from a pair of old contacts

Consider the vertical side at $v$ of height $r\le R$. We
assume the point $(v,r)$ is allowed. Fix constants $C_0,c_0>0$.
For every $0<h<r$ put
$$
       t=v+h/2,\qquad s=v-h/2,\qquad \delta=r-h,\qquad l=R^{3/2}.
$$
Suppose there are allowed points with the following coordinates
and with heights at most $C_0R$:
$$
 \begin{array}{c|c}
         t' & s' \\ \hline
      t & \le s-c_0\delta\\
      t-l & \le s-c_0 l\\
      \ge t+c_0\delta & s\\
      \ge t+c_0 l & s+l .
 \end{array}                                                    \tag{5}
$$
Then the whole cost in **old material** of imposing (2) of
[the averaging argument](AVERAGED_CUTS.md#the-upper-graph)
on this cut is at most
$$
                           C R^6 (1+|\log R|).                  \tag{6}
$$
The four points need only be allowed for the old material.

Here are two ways to supply (5).

* On an allowed $A$-Lipschitz graph of height $r$ at $v$ take
  $R=r$ with room $K r$ on both sides. The two maps
  $x\mapsto x\pm u(x)/2$ are increasing with increments
  between $1-A/2$ and $1+A/2$ times the base increment.
  Solving for the four specified coordinates gives (5), with
  the graph heights bounded by $C_0r$ on the part used.
* Suppose a connected allowed set crosses the interval, in
  $0<h\le R$, contains $(v,r)$, and lies above the cone
  $h\ge r-A|x-v|$ with $A<2$. Use room $K R$ on both sides.
  Its $t$ and $s$ projections are intervals covering the
  four target values. For $t'\le t$ as in the first two
  lines the associated base satisfies $x'<v$ by the cone.
  We have $s-s'=2(v-x')-(t-t')$ and
  $t-t'+\delta/2\le(1+A/2)(v-x')$. Thus
  $s-s'\ge c(\delta+t-t')$. Reflection supplies the last
  two lines. No differentiability of the crossing is needed.

To prove (6), let $z$ be lost at the upper plane for height
$h$. Choose $z'$ in the reflected old material attaining the
lower support there. With $m=M(t,s)$ write
$$
 \begin{aligned}
     w&=z-P(t),& p&=w\cdot T(t),& B_1&=-w\cdot U(t),\\
     w'&=z'-Q(s),& q&=w'\cdot U(s),& B_2&=w'\cdot T(s).
 \end{aligned}
$$
The allocation to the two sides implies
$$
                 m\cdot w\ge0,\qquad m\cdot w'\ge0,\qquad
                            m\cdot(z+z')>1 .                   \tag{7}
$$
Indeed an upper cut is paid only when its assigned excess
is at least $\Phi-Y$ and is smaller than $X$. The endpoint
$h=r$ is allowed and zero height costs nothing. The containing
balls at the two curve points give $|w|+|w'|\le Ch$.
Both $B_i$ are nonnegative by (7), since the old diagonal
support bounds give $w\cdot N(t),w'\cdot N(s)\le0$.

The first and third tests of (5) give
$$
         \delta B_1+\delta B_2\le C R^3,\qquad
                         0\le X,Y\le C R^3 .                   \tag{8}
$$
Indeed at fixed $t$ divide the normal by its $N(t)$ component
to obtain $N(t)-\rho(h)U(t)$. The height derivative of $\rho$
is bounded below by a positive constant, and at the higher
allowed point the normalized excess is at most $C R^3$.
Use $B_1\ge0$ and (7). The same comparison bounds the old
excess $X$ by taking an old maximizer, whose $B_1$ is also
nonnegative. The proof at fixed $s$ is the reflected one.

The second and fourth tests give
$$
                p\ge c B_1-C l,\qquad q\le -c B_2+C l .          \tag{9}
$$
For the first inequality compare at $m'=M(t-l,s')$.
Stationarity at the curve maximum and the allowed support
give $m'\cdot w\le C(R^3+l^2)$. Subtract $m\cdot w\ge0$.
Along the segment between the two parameter pairs,
$M_t$ is a positive multiple of $T(t)$ up to $O(R)$,
and $M_s$ a positive multiple of $U(t)$ up to $O(R)$.
The multipliers are bounded above and below by positive
constants. Indeed $M_t$ is orthogonal to $M$ and $U$ at
the second argument and $M_s$ to $M$ and $T$ at the first
argument. The unit directions thus vary by $O(R)$ from their
values on the diagonal by the $C^1$ frame. The magnitudes
need only be continuous and nonzero. Consequently
$$
        -a_* l p+b_*(s-s')B_1\le C(R^3+l^2)
$$
with those bounds on $a_*,b_*$. The error uses a parameter
distance $O(R)$ and $|w|\le CR$. Since $s-s'\ge c_0 l$
and $l^2=R^3$ this proves the first inequality. Reflection
gives the second.

Now test the **same pair** $z,z'$ on the allowed top normal
$m_1=M(v+r/2,v-r/2)$. We have
$$
        (m_1-m)\cdot(z+z')<0,\qquad
        z+z'=m+w+w'+O(R^2)
$$
by (7) and the frame equations. The first term in the
pairing is $(m_1-m)\cdot m=-|m_1-m|^2/2\ge-C\delta^2$.
Resolve $m_1-m$ along $T(t)$ and $U(s)$ as before. Its
pairing with $w+w'$ is
$$
          \delta\big(a_{**}(p+B_2)+b_{**}(B_1-q)+O(R^2)\big),
$$
again with both coefficients bounded above and below by
positive constants. Changing $T(t)$ to $T(s)$ or $U(s)$
to $U(t)$ in a pairing with these displacements costs $O(R^2)$.
We obtain from (9)
$$
                  B_1+B_2+|p|+|q|\le C(\delta+l).               \tag{10}
$$
In particular a pair with a large transverse displacement
cannot cause a loss arbitrarily close to the top. The sign
in (9) is essential here.

Use material coordinates $\tau,B,D_z$ for $z$. The bounds
$|w|\le CR$ and $|p|\le C(\delta+l)$ give
$|\tau-t|\le C(\delta+l)$, since
$p=a(t)(\tau-t)+O(R^2)$ and $a(t)$ is bounded below.
Likewise $B=B_1+O(R^2)$, with $B\ge0$ by the extra support.
At any fixed $\tau,B$ a point lost in the upper comparison
satisfies
$$
                D(\tau,B)\le D_z\le D(\tau,B)+C R^3 .            \tag{11}
$$
In fact the upper plane with the true excess gives a lower
bound on the old depth. The stronger bound with the assigned
excess differs by at most $C R^3$ by (8). This is a bound
on thickness even in the union over all possible normals.

In $\delta\le l$, (10) confines $\tau$ to an interval of
length $O(l)$ and $B$ to one of length $O(l)$. In
$J<\delta\le2J$ with $J\ge l$, (8), (10) confine them to
intervals of lengths $O(J)$ and $O(R^3/J)$ respectively,
since $t=v+r/2-\delta/2$ and $R^2\le R^3/J$.
Each range costs at most $C R^6$ by (11). There are
$O(1+|\log R|)$ dyadic ranges. Repeat on the reflected side
to prove (6).

## Gain at a scale below the upper crossing

The next estimate uses a point $(x,h)$ with $g(x,h)\ge0$.
Assume all the tests with $0\le h'<u(x')$ in the horizontal
interval between the cuts are removed, for some positive
$A$-Lipschitz lower bound $u$ on the upper crossing,
$A<2$. The actual upper crossing can be higher. We need
$$
               h\le c_2 R,\quad h\ge c_3 R,\quad u(x)\ge R/2     \tag{12}
$$
and room $K R$ from both cuts. Here $c_2$ is sufficiently small
depending on the patch and $A$, and $c_3$ is fixed positive
and smaller than $c_2$. Then the surviving gain is at least
$c R^{6.5}$ in a neighborhood within $O(R)$ of either selected
curve point over $x$.

Indeed one side, say $P$, has a witness of (6) of
[the cost estimate](AVERAGED_CUTS.md#the-cost-of-a-vertical-side).
Use the first part of its proof, which requires no test at
a higher level, to obtain for that witness
$$
             B_*\ge c h^2,\qquad |\tau_*-x|\le C h,\qquad
                     0\le D_*\le C h B_* .
$$
For any nearby normal $m'$ with $h'\ge c_4 R$ we have
$$
                   X(t',s')+(t'-\tau_*)^2\ge c_5 h' R^2,       \tag{13}
$$
where $c_4>0$ is a small fixed constant chosen before $c_2$.
In fact if $|t'-\tau_*|\ge\sqrt{h'}R$ the assertion holds.
Otherwise the coefficient of $-U(\tau_*)$ at $m'$ is at
least $c h'$ since $\sqrt{h'}R=o(h')$ in this range.
The actual support bound on the witness gives
$$
 X(t',s')+C(t'-\tau_*)^2\ge c h' B_*-C h B_* \ge c' h' B_*,
$$
by choosing $c_2$ small relative to $c_4$.
The square root of the left side in (13) is $1$-Lipschitz
in the curve parameter. Hence (13), with a smaller constant,
persists for $|\tau-\tau_*|\le c_6 R^{3/2}$.

For all these $\tau$ take
$$
                  \epsilon R^2\le B\le2\epsilon R^2,\qquad
          \epsilon^2 R^3\le d=-D_z\le2\epsilon^2 R^3 .
$$
For $h'\ge c_4 R$ use (13) in (2). For $h'<c_4 R$ a
failure of (2) even with zero excess would give
$|t'-\tau|\le C R^{3/2}$, so
$|x'-x|\le C c_2 R+c_4 R/2+O(R^{3/2})$. Such a plane
was erased by (12) and the Lipschitz bound on $u$, for the
stated choices of constants. A new cut plane at any height
cannot interfere either. For the latter assertion one needs
to account for the full heights of the cuts. If these are
bounded by $C_7R$, increase $K$ and use
$|t'-\tau|\le C(\sqrt{h'B}+B+\sqrt d)$ to exclude a failure
of (2). We use the estimate with this bound on the cuts.
Thus the box survives and gives the claimed gain, since
$3/2+2+3=6.5$. The same argument in reflected coordinates
applies when $Y$ supplies the witness.

## Trimming at dyadic levels

For the graph of the theorem set aside a margin $K U$ at
both ends of $I$ for the tests (5). If there is no interval
left the result follows. On the remaining interval $I_0$ set
$$
     I_R=[\min\{x\in I_0:u(x)\le R\},\ \max\{x\in I_0:u(x)\le R\}]
$$
for $R=2^{-j}U,\ j\ge0$. Take the empty interval when the
set is empty. These intervals are nested, $I_U=I_0$, and
eventually they are empty since $u>0$ on the compact interval.

Use the two ends of $I_R$ for the cuts when these are distinct.
Their heights are at most $R$. The graph case of (5) and
(6) bound the loss by $C R^6(1+|\log R|)$, since the bound
is increasing at small heights. The difference
$I_R\setminus I_{R/2}$ consists of at most two intervals and
on them $u\ge R/2$. Ignore a margin $K R$ at the cuts.
In each remaining interval take subintervals of length
$D R(1+|\log R|)$ with gaps of the same length, for large
fixed $D$. Choose them consecutively, so their number $n$
satisfies
$$
       |I_R\setminus I_{R/2}|\le C(n+1)R(1+|\log R|).
$$
The bound includes degenerate and empty cases. In each
subinterval (3) at scale $c_2 R$ supplies (12) with
$c_3=c_2/(1+\eta)$. We get at least $c R^{6.5}$ gain per
subinterval. These boxes are disjoint by their $O(R)$
localization in the two disjoint material charts.
Maximality gives
$$
       n R^{6.5}\le C R^6(1+|\log R|),\qquad
       |I_R\setminus I_{R/2}|\le C'\sqrt R(1+|\log R|)^2 .
$$
Summing the dyadic series and restoring the two margins
proves (1). The use of the two outermost low values is
important. There is no charge for every local oscillation
of the graph.

For an arbitrary approaching continuum the base projection
need not have an allowed Lipschitz section. The
[oblique connections](SMOOTH_CROSSINGS.md) handle this case.

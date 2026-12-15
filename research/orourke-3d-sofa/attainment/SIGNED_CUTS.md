# Removing a band without an inward field at either threshold

Use hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md) alone.
Assume $\kappa_1\kappa_2\ne 0$. Both thresholds and both corners
are allowed, with no regularity hypothesis there. Fix either sign
$\sigma=\pm1$ and use $u=\sigma v>0$.

**Claim.** Suppose $r/T\to0$, $T\to0$ and
$$
       \Phi_1(\sigma x)\le\beta\gamma_1 x^2
          \qquad(r\le x\le B_0T)
$$
for constants $B_0>0$, $0<\beta<1$. Then for any $0<b<B_0$
$$
          \Psi_2(\sigma x)\le C r x,\qquad
          B'_{2,+}(x)\le C r\quad(0\le x\le bT).                 \tag{1}
$$
Here $B_2$ is the integrated inner profile in
[the two profiles](SMALL_MARGIN.md#the-two-profiles).
This proves a bound needed for comparing a change at the **other**
gate. It does not justify losses at that gate when changing the
first outer surface.

We give the proof because even a small volume lost near a threshold
could disconnect material. Both cuts below keep the first gate on the
entire old body. We only use a local displacement at the free second
outer point.

## Setting the two levels

Use $(v,d,e)=(v,d_1,d_2)$ and the planes of
[the angular construction](ANGULAR_CUTS.md#coordinates-and-the-source).
At an old $A$ pose interpolate the first row, at fixed $v,a$,
toward $d=0$, using the prescribed midpoint position at the far
end. On the band in question with a little room on either side,
$\sigma t=u+O(u^2)$ and this end has full first width with
margin at least $cu^2$. Thus with interpolation weight $\theta$
each old first transverse slack on $B$ changes to at least
$$
               (1-\theta)\,(\text{old slack})+c\theta u^2 .     \tag{2}
$$
This holds even for negative old slacks by the affine interpolation
and the $O(\theta u^4)$ normalizing error. Old slacks are bounded
below by $-Cu^2$. Both first transverse inequalities therefore
hold on $B$ with margin $c'u^2$ for $\theta_0\le\theta\le 1$
with a fixed $\theta_0<1$ sufficiently close to one.

Keep the old $D$ copies. Between two level cuts replace each $A$
copy by its centered endpoint labeled $D$. At old switches insert
the interpolation under $D$, with both widths full. On a cut keep
both versions and join the old $A$ copy to its centered endpoint
under $A$, as specified below. At that endpoint use both labels.
This is the connected source construction of the angular argument.
In particular one can use the union of all join graphs with the old
rotation retained as a coordinate. The projections have connected
fibers, even when two joins with the same endpoints are used at a
common boundary of the rules. Outside the band keep both old graphs
as applicable. The joins are compact families, the required labels
are closed, and the marks are unchanged.

For the lower level use $u\in[2r,5r/2]$. For the upper level use
$u\in[lh,l'h]$ at scale $h$ with $r/h$ sufficiently small,
where $0<l<l'<B_0$ are fixed, $h\le T$. The two windows are in
the gap with room for the slope error. When a window has a level
with no old local $A$ copy, cut there and omit its joins. In the
rest of the proof of each cut assume that all levels in its
window have old $A$ copies.

Write
$$
 W(u)=\sqrt{1+(1+\kappa_2^2)u^2}-1-\Phi_2(\sigma u),\qquad
 \psi(u)=\Psi_2(\sigma u).
$$
Then $|e|\le C W(u)$ at every old pose, $0\le W(u)\le C u^2$,
and the Lipschitz constant of $W$ on a fixed multiple of $[0,h]$
is $O(h)$. These facts use the high witnesses and uniqueness
of the outer point as in (1) of the two profiles. No threshold
direction is needed.

## Height correction and the lower cut

Put $\eta=\operatorname{sign}(\sigma\kappa_1\kappa_2)$.
In a window at scale $h$ (take $h=r$ for the lower cut),
the direct join works if $d\le c_0h^2$ with $c_0>0$ small
and fixed. Indeed a previously omitted inner inequality could
only have $Y_1\le 1+O(h)$, where its bound
$\Delta_1+d(Y_1-Y_{01})$ is at least $c_1 h^2$ by the gap
and $Y_{01}>1$. This contradicts $\Psi_1(t)=o(h^2)$.

Otherwise write
$$
                  c_\theta=c-\ell,\qquad
             \ell=\theta d/(1-\kappa_1a)\asymp\theta h^2 .
$$
Fix a small overlap by allowing either rule at $d=c_0 h^2$.
The correction will keep $c_\theta$, change $(u,a)$ along a
chord in direction $-\eta$ in $u$, recompute $v=\sigma u$
and $t=v-a c_\theta$, and retain the interpolated first outer
position in $X_1-1+tq_1+d_1(Y_1-Y_{01})$. The chord satisfies
$$
       |da/du+\sigma\kappa_2|\le \epsilon
$$
with $\epsilon>0$ sufficiently small. A change of size at most
$J_0 h^2\ell$ in $u$ costs $O(J_0h^2\ell)$ in the two first
plane slacks, absorbed by (2) for fixed $J_0$ and small $h$.
In particular a new first transverse inner failure implies
$$
                    n_x\cdot(o-b)\ge 1+c_2\ell                 \tag{3}
$$
in the **old** frame for every old first outer maximizer $o$,
where $b$ is the point in question and $\ell>0$.
The case $\ell=0$ has no change.

Here is the height check. The old $A$ clause at such a point
gives $n_y\cdot(b-m)\le 1$ for every $m\in B$. If the new
height difference exceeds one, the limiting pair has
$x_b=0,\ y_b=1,\ y_m=0$. At fixed $(v,a)$,
$\partial_c n_y=-j n_x/w^2$, where $j,w$ are the lengths of
the unnormalized third and first rows. By (3) and the old
first width bound $1+Ch^2$, the initial $n_x\cdot(b-m)$ is at
most $Ch^2$, and this upper bound persists on the interpolation.
Thus its direct height cost is at most $Ch^2\ell$. If the
limit of $x_m$ is positive there is strict improvement of order
$\ell$, which dominates the correction. Otherwise $b-m$ tends
to $(0,1,\kappa_1)$ by the line equation. At fixed $c_\theta$
the limiting derivative of $n_y\cdot(b-m)$ in increasing $u$
on a chord of slope $-\sigma\kappa_2$ is
$\sigma\kappa_1\kappa_2$, by the middle row formula.
Thus the correction decreases the difference at a uniform
positive rate, for small $\epsilon$. A shift of $J_0 h^2\ell$
in the specified direction suffices for large fixed $J_0$.
If the direct height already works, any smaller such shift also
works in this limiting case. All these checks are uniform by
subsequences. One may taper the shift continuously to zero
between $\theta_0$ and one by (2).

For the lower cut choose $u_0=9r/4$. Use one common old $A$
copy at $u_+=u_0-\eta J_1 r^2$ as the other end of the chords.
For large fixed $J_1$ the tolerance holds by $|e|\le Cr^2$
at both ends, and this level is inside the window for small
$r$. The shift just described is $O(r^4)$, inside every chord.
In particular no lower join reaches $u=3r$.

Interpolate the **inner** second position affinely in the
unnormalized planes. Every inner second plane holds on $B$.
The second outer slack at chord weight $\lambda$ is at least
the interpolation of the two old slacks minus
$C\lambda(1-\lambda)r^4$, by the Hessian bound on normalization.
A lost point has old outer slacks at both ends in $[0,Cr^4]$.
Use $Y_2,Z_2$ and the common end slack as coordinates, of
absolute Jacobian one. At fixed $Y_2$ and common slack, every
starting slack has the same derivative $v_+-v_0$ in $Z_2$,
of magnitude $J_1r^2$. Their infimum has this same slope, is
nonnegative on $B$, and is at most $Cr^4$ on the lost set.
Its allowed length in $Z_2$ is $O(r^2)$. Hence all lower joins
together cost at most $Cr^6$ in volume. All losses approach
the free point $o_2$ by uniqueness.

## Choosing a level for the upper cut

At the upper cut we need a finer cost. On the compact old $A$
copies of the window use
$$
    x=\eta u,\qquad P=x-Kh^2d,\quad Q=d-Lhx,\qquad
    M(P)=\max_{P'\ge P}Q'
$$
for fixed large positive $K,L$. Choose $P_0$ in the middle third
of the signed window with
$$
           |M(P)-M(P_0)|\le C_M h|P-P_0|
$$
throughout a slightly larger interior interval. This is the
[monotone function selection](ANGULAR_CUTS.md#choosing-the-upper-cut),
using variation $O(h^2)$ and a window of length comparable to $h$.
Both signed windows have the required interior domain because
$P=x+O(h^4)$ and every level occurs. Set
$$
          M_0=M(P_0),\qquad
          \eta u_0=(P_0+Kh^2M_0)/(1-KLh^3).
$$
Use the ordinary cut at **constant** $u=u_0$. At every starting
copy there $P-P_0=Kh^2g$ with $g=M_0-Q\ge 0$. Indeed $Q\le M(P)$
and a negative $g$ would imply $-g\le C_MKh^3(-g)$.

Put $W_0=W(u_0)$. We claim that if (3) holds and the height
difference on the direct interpolation exceeds one, then
$$
                              \ell\le C_* h W_0 .               \tag{4}
$$
Here $d\ge c_0h^2$. A direct failure forces
$n_x\cdot(b-m)>0$ somewhere on that interpolation by the
derivative formula. Thus $n_x\cdot(b-m)=O(h^2)$ even in absolute
value on any first step changing $d$ by $O(h^2)$ at fixed
$(u,e)$. Consequently $b-m\to(0,1,\kappa_1)$ and the old height
difference is at least $1-Ch^2\ell$. Also
$|q_1(o)|+|q_1(b)|\le Ch$ by the two centered support bounds
at $\pm C'h$ for sufficiently large fixed $C'$ and (3).

Take $\rho=C_0(W_0+h^2\ell)>0$ and an old copy attaining
$M(P+\rho)$. This argument is inside the selection interval
since $\rho=O(h^2)$. With primes for this copy put
$U=x'-x$, $J=d'-d$. Then
$$
 U-Kh^2J\ge \rho,\qquad
 J-LhU\ge (1-C_MKh^3)g-C_M h\rho .
$$
In particular $U\ge \rho/2$, $Kh^2|J|\le U$ for small $h$,
and $|e'-e|\le C(W_0+h U)$ by the bounds on $W$.
Compare at the fixed points $b,m,o$, changing $d$ first,
then $x$, then $e$ in the independent coordinates. The middle
row paired with $b-m$ has $d$ derivative $O(h^2)$ on the first
step, $x$ derivative tending to $|\kappa_1\kappa_2|$ on the
second, and bounded $e$ derivative. Its new value is at least
$$
        1+c U-C(h^2\ell+h^2|J|+W_0+hU)>1 .
$$
Take $K,C_0$ sufficiently large and then $h$ sufficiently small.
For $n_x\cdot(o-b)$ the $d$ derivative is bounded above and
strictly positive since $Y_{01}>1$. Its $x,e$ derivatives are
$O(h)$ by the bounds on $q_1$ and smoothness of the rows.
The negative part of $J$ is at most $C_M h\rho$. Thus
$$
  n_x'\cdot(o-b)\ge 1+c_2\ell+(c'L-C)hU-C C_Mh\rho-C h W_0 .
$$
Here $L$ is chosen with $c'L>C$ using just geometric constants,
before $h$ is taken small depending on $C_M$. The old $A$ test
at the comparison copy bounds this difference by one.
Substitution of $\rho$ and absorption of $O(h^3\ell)$ give (4).

## Upper chords and the remaining open interval

At $W_0=0$ use the direct join by (4). For $W_0>0$ use a shift
of size
$$
                  J_0h^2\ell\,\xi(\ell/(C_*hW_0))
$$
in direction $-\eta$ in $u$, where $\xi$ equals one up to one,
zero from two onward and is linear between. This is $O(h^3W_0)$
and returns to zero at the centered end. By (4) and the height
check it suffices. A chord length at least $cW_0$ is enough.

If $W_0\ge 4\psi(u_0)$, the full centered second row at $u_0$
has margin at least $3W_0/4$. At fixed $u_0$ move $e$ to
$(1-\nu)e$ for small fixed $\nu>0$. The old row is full and
convex interpolation gives margin at least $\nu W_0/2$, absorbing
$O(W_0^2)$ from normalization. Now change $u$ by $-\eta W_0$
at this new tilt. This costs $o(W_0)$ because the coefficients
$q_2$ at all extremizers tend to zero and the normalizing
change is $O(h W_0)$. Take this new end with midpoint walls.
The slope tolerance on the chord from the original pose follows
from $\nu |e|/W_0\le C\nu$. Interpolate the inner position as
at the lower cut. The far end margin absorbs the convexity
error $O(\lambda(1-\lambda) W_0^2)$ in the outer test. There
is no loss.

If $W_0\le 4\psi(u_0)$, take a common old $A$ end at
$u_+=u_0-\eta J_1W_0$. The tolerance holds for large fixed $J_1$
because $|e_+|\le C W_0+O(hJ_1W_0)$.
This level lies in the window. The lower cut calculation,
with $W_0$ in place of $r^2$, bounds the total loss by
$C W_0^3$, all near $o_2$. Either rule works at equality.
All choices used over the joins are continuous on closed pieces
at the fixed levels.

Choose $s=u_0-C_3h^3W_0$ for sufficiently large fixed $C_3$,
or the selected empty level if no upper join was needed.
All retained and inserted full second planes have slopes outside
the open interval $(3r,s)$ in signed coordinates, and their
inner tests hold on $B$. The cut levels are in the local patch,
and the assertion about slopes concerns this patch only.
In the case with an upper loss, Lipschitz continuity gives
$W_0\le 4\psi(s)+O(h^3 W_0)$, hence $W_0\le 8\psi(s)$.
The two cuts together cost at most
$$
                           C(r^6+\psi(s)^3).                   \tag{5}
$$
The compact changed families have limits among the old tests
at $p$. The local displacement at $o_2$ in
[the material argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
therefore retains all survivors in one component. Its support
can be disjoint from the free second inner box. The first
threshold requires no displacement.

## Consequence for the integrated profile

Apply the [inner chord comparison](INNER_CHORDS.md#a-comparison-at-a-selected-upper-cut)
on $[3r,s]$. The added segments join the unchanged graph on
the free second inner heights. Their area integral and (5) give
$$
     \int_{3r}^s |B'_2(x)-\overline{B'_2}|^2\,dx
             \le C(r^6+B_2(s)^3).
$$
Here $\psi(s)\le C B_2(s)$ and the mean is over $[3r,s]$.
Choose the fixed upper window strictly above $b$ and below $B_0$
in units of $T$, leaving room on both sides. Repeat at fixed
geometric ratios down to $h\asymp r$. The
[iteration](INNER_CHORDS.md#iteration) applies with $3r$ instead
of $2r$ and the weaker upper bound $C(r^4+B_2(s)^3)$.
It gives $B_2(s)/s\le Cr$ at the largest level, with $s-bT\ge cT$
there. Convexity bounds $B'_{2,+}(bT)$ by $B_2(s)/(s-bT)$.
This proves (1) on both signs, without any constant depending
on the number of windows.

The scalar coordinate, level and signed increment tests used
above are checked in [CutBounds.lean](CutBounds.lean) with
factors $Kh^2,Lh,C_M h$. The geometric and volume arguments
are written proofs.

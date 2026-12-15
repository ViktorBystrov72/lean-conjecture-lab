# Cuts near a change in the inner slope

Assume only hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md).
Neither threshold needs an inward direction. Here
$\kappa_1=k\ne0$ and $\kappa_2=0$. Suppose on one sign
$\sigma=\pm1$ that
$$
   \Phi_1(\sigma u)\le\beta\gamma_1 u^2
             \qquad(r\le u\le B_0T),\qquad r/T\to0,\quad T\to0 .
$$
Fix $0<\beta<1$ and use the modulus of the second singleton
$$
 \omega_2(x)=x+\max_{b\in B,\ 1-X_2(b)\le x^2}|Y_2(b)-Y_{02}|.
$$
For each $0<B_3<B_0$ we will prove
$$
                    \Psi_2(\sigma u)\le C r\omega_2(Cr)u
                            \quad(0\le u\le B_3T).               \tag{1}
$$
We also bound the right derivative of the integrated low profile
by $C r\omega_2(Cr)$ on this interval. The first order height
derivative used for [band removal](ANGULAR_CUTS.md) vanishes
here. The lower join uses a small change of the second wall
positions. We select the upper join only near slopes where the
low profile can have curvature.

## Where to use a cut

Use $u=\sigma v>0$ and write $W(u)=\sqrt{1+u^2}-1-\Phi_2(\sigma u)$.
Here $e=a$, $d=c+kt$, $t=v-ac$. Use the interval of free low
heights $K$ and the integrated profile $B_*(u)$ of
[the support on that interval](INNER_CHORDS.md#support-on-the-free-segment),
with $Q=-\sigma q_2$ in its definition. All assertions (2), (3)
there hold with signed arguments. The estimates for $W$ in (5)
of band removal hold in the form
$$
              0\le c_2 |e|\le W(u)\le C u^2 .                  \tag{2}
$$
Every sufficiently small $u$ occurs on the trace.
The function $W(u)-u^2/2$ is concave. Hence for $u,x$
comparable and small,
$$
           W(x)\le C(W(u)+(x-u)^2).                              \tag{3}
$$
In detail a supergradient $p$ with quadratic upper error
$(x-u)^2/2$ satisfies $|p|\le C\sqrt{W(u)}$ by nonnegativity
and testing on the side of decrease at distance $\sqrt{W(u)}$,
or by the $O(u)$ slope bound if that distance exceeds $u/2$.
At $W(u)=0$ use both sides and let the distance tend to zero.

Fix a scale $h$ with $C_2 r\le h\le B_3T$ where the constant
$C_2$ will be large. Suppose the measure $B_*''$ charges
$[h/2,h]$. Then there is a full second datum at some
$u_*\in[h/2,h]$ active on $K$. Indeed a nonzero second
derivative measure at a height requires contact with the
compact data on that interval, since the envelope is affine
locally off the data contact set. Integration in height gives
the assertion. By (3) of the chord argument its value at the
chosen height is at most $\Psi_2(\sigma u_*)=o(h^2)$.
The full inner position is affine in height, nonnegative at
the two bracketing inner witnesses on either side of $K$ and
at $Y_{02}$. Thus $|e|=o(h^2)$ and $\Delta_2=o(h^2)$ at this
pose, and $W(u_*)=o(h^2)$ by (2) and the support estimates.

We may need cuts just above $h$ even if $u_*=h/2$.
To ensure a small $W$ on that upper window, in the proof
below use a **shorter** interval $[(1-\tau)h,h]$ for the
charge condition instead of $[h/2,h]$, with fixed small
$\tau>0$. We use the window
$$
                         [(1+\tau)h,(1+2\tau)h].
$$
Choose $\tau$ so that $(1+3\tau) B_3<B_0$. Throughout the
window (3) gives $W(u)\le C\tau^2 h^2$ for all sufficiently
small $h$. The constant is independent of $\tau$. We will
prove that when this shorter interval is charged there exists
$s\in[(1+\tau/2)h,(1+3\tau)h]$ such that
$$
 \int_{2r}^s |B_*'(x)-\overline{B_*'}|^2\,dx
                \le C\big(r^5+B_*(s)^3/h\big).                 \tag{4}
$$
The bar denotes the mean over this integration interval.
The constants in (4) can depend on $\tau$.

## The lower join at fixed second tilt

Use [the compact source and centered interpolations](ANGULAR_CUTS.md#coordinates-and-the-source)
with the signed variable $u$. All first-row margins on the band
have the same bounds since the gap has room on either side.
Keep the lower cut at $u=2r$. A direct join may damage the first
height test there. Instead we put all possible losses at the
free second outer point, with total volume $O(r^5\omega_2(Cr))$.

For $d\le c_3r^2$ use the direct join, with a small fixed
$c_3>0$. Indeed a failed old first inner inequality would require
$Y_1\le1+O(r)$ by the height test. Here
$\Delta_1+d(Y_1-Y_{01})\ge c r^2$ by the gap, $Y_{01}>1$ and
the choice of $c_3$, contradicting $\Psi_1(t)=o(r^2)$. Thus the
first row starts full and stays full by (2) of band removal.

For $d\ge c_3r^2$ use the direct interpolation at weight
$\theta\in[0,1]$ with
$$
  \ell=\theta d/(1-ka)\asymp\theta r^2,\qquad c_\theta=c-\ell.
$$
At equality include both joins. Fix $\theta_0<1$ sufficiently
close to one so the direct first inner planes hold on all of
$B$ with margin $c r^2$ at $\theta\ge\theta_0$. This follows
from the centered margin and the uniform lower bound $-C r^2$
on the initial slacks. Let $\chi$ be one through $\theta_0$ and
decrease linearly to zero at one. With large fixed $J$ set
$$
  D=Jr\ell\chi(\theta),\qquad u'=2r-D,\qquad
  v'=\sigma u',\qquad t'=v'-a c_\theta .
$$
Keep $a=e$ fixed and use the interpolated first outer position in
$X_1-1+t'q_1+(c_\theta+kt')(Y_1-Y_{01})$. The change of either
first slack from the direct join is $O(D)=o(\ell)$ for $\ell>0$.
The outer test holds and there is no first inner failure for
$\theta\ge\theta_0$. For any failure at $0<\theta<\theta_0$,
(2) of band removal implies in the original frame of the cut pose
$$
                      n_x\cdot(o-b)\ge1+c\ell,
$$
where $b$ is the failing point and $o$ any first outer witness.

Thus $n_y\cdot(b-m)\le1$ at the start for every $m\in B$. As in
[the height correction](SIGNED_CUTS.md#height-correction-and-the-lower-cut),
the direct cost in this difference is at most $C r^2\ell$.
Indeed the first projected width of the whole body in the old
frame is at most $1+C r^2$ by the support estimates, so
$n_x\cdot(b-m)\le Cr^2$ and this upper
bound persists up to a change of constant as $c$ decreases by
$\ell$. Use $\partial_c n_y=-j n_x/w^2$ at fixed $(v,a)$.
For a sequence of putative failures we have $x_b\to0$, $y_b\to1$
and $y_m\to0$. A positive limit of $x_m$ gives strict improvement
of order $\ell$, dominating the correction. Otherwise
$b-m\to(0,1,k)$ by the first contact line. Uniformly at fixed
$(c_\theta,a)$ along the short correction the middle row formula
gives
$$
  \partial_u n_y=(O(r^2),O(r^2),-\sigma c_\theta+O(r^2)),\qquad
  \partial_u n_y\cdot(b-m)=2k^2r+o(r).
$$
Consequently the decrease $D=Jr\ell$ saves at least $Jk^2r^2\ell$
for small $r$. Choose $J$ so this exceeds the direct cost bound.
This proves the first gate by compactness. Use the actual height
extrema of $B$ throughout.

In the full second row put
$$
        \Delta'_2=\Delta_2+C_4 rD,\qquad A'_2=F'_2-\Delta'_2 .
$$
No second inner point is lost. In fact if this inequality were
violated, $-X_2-vq_2\ge-Cr^2$ since $|e|=O(r^2)$, $D=O(r^3)$,
$\Delta'_2\ge0$ and $q_2$ is bounded. Comparing with
$\Psi_2(\pm 4r)=o(r^2)$ gives $|q_2|\le Cr$ with a constant
independent of $C_4$. Taking $C_4$ larger absorbs $D|q_2|$ by
the extra inner slack. The new outer position differs from the
old one by $O(rD)$ since $|\partial_v F_2|\le 2r$. A lost outer
point must satisfy $1-X_2\le 2r|q_2|+Cr^2$, hence $|q_2|\le Cr$
and $1-X_2\le Cr^2$ by $\Phi_2(\pm 4r)\le Cr^2$. All such points
approach the singleton. On each line of fixed $(q_2,Y_2)$ the
new outer bound is at most $CrD\le Cr^4$ tighter than its old
bound. Even the infimum over all the joins is at least the old
maximum material coordinate on that line minus $Cr^4$. The total
loss is therefore at most $Cr^4\cdot Cr\cdot 2\omega_2(Cr)$.

Both ends have $D=0$, so the compact source has the prescribed
endpoints. Every added full second test has $u'\le2r$. The joins
require no removal at either threshold.

## The upper cut and the direct interpolation

Choose the upper cut at a level $u=u_0$ in the window. If some such
level has no $A$ pose take that level, so no upper joins
are needed and (4) follows immediately at $s=u_0$ from
[the chord gain](INNER_CHORDS.md#a-comparison-at-a-selected-upper-cut).
Otherwise use all local $A$ poses of the closed window in
the following selection.

For fixed large constants $K_1,L_1$ set
$$
              P=u-K_1h d,\qquad Q=d-L_1hu ,
       \qquad M(P)=\max_{P'\ge P} Q' .
$$
Here $Q$ is an angular coordinate just for the cut.
As in [the cut selection](ANGULAR_CUTS.md#choosing-the-upper-cut),
choose $P_0$ in the middle third of the window with
$|M(P)-M(P_0)|\le C_M h|P-P_0|$ in a slightly larger
interior interval. Write $M_0=M(P_0)$ and
$$
                 u_0=(P_0+K_1hM_0)/(1-K_1L_1h^2).
$$
Use the ordinary cut at $u=u_0$. On it
$P-P_0=K_1 h(M_0-Q)$, so $g=M_0-Q\ge0$, since otherwise
$Q\le M(P)$ and the Lipschitz bound at $P_0$ would imply
$-g\le C_M K_1 h^2(-g)$. Put
$$
          E=\Psi_2(\sigma u_0)+r^2,\qquad D_0=W(u_0)+E .
$$

Again the first row is full and the direct join works at
$d\le c_3 h^2$ for small fixed $c_3>0$. At $d\ge c_3h^2$
write $\ell=\theta d/(1-ka)$ and $c_\theta=c-\ell$.
Suppose the direct height difference for $b,m\in B$ exceeds
one and $n_x\cdot(o-b)\ge1+c_4\ell$ for an old outer witness
$o$ and small fixed $c_4>0$, with $\ell>0$. We claim
$$
                               \ell\le C_*D_0 .                 \tag{5}
$$
The proof of (8), (9) in
[the direct join test](ANGULAR_CUTS.md#when-the-direct-upper-join-can-fail)
gives the following estimates. The old height difference
is at least $1-C h^2\ell$, $n_x\cdot(b-m)=O(h^2)$ even for
$c$ changed by $O(h^2)$ at fixed $(v,a)$,
$b-m\to(0,1,k)$, and $q_1(o),q_1(b)=O(h)$.
Also $x_b=O(h^2)$ by the old first transverse failure and
the bound on $q_1(b)$. We have $x_m=O(h^2)$ as well.
Indeed in the unnormalized comparison of $b,m$ the constant
terms cancel, $d=O(h^2)$, and consequently
$x_m+\sigma u_0 q_1(m)=O(h^2)$, using $t=v+O(h^3)$.
Comparison with $\Psi_1(\pm K' h)$ gives $q_1(m)=O(h)$
and the stated bound on $x_m$.

## Comparing a second old pose

Set $\rho=C_0(D_0/h+h\ell)$ and take a pose realizing
$M(P+\rho)$ with $P$ from the cut pose. The shift from $P_0$
fits in the selection interval. Indeed $P-P_0=O(h^3)$,
$W(u_0)\le C\tau^2 h^2$, $\Psi_2(\sigma u_0)=o(h^2)$ and
$r/h\le 1/C_2$. Choose $C_0$ from the geometric estimates
below, then $\tau$ small, then $C_2$ sufficiently large,
and finally $h$ sufficiently small. Put
$U=u'-u_0$, $J=d'-d$. We have
$$
  U-K_1 hJ\ge\rho,\qquad
  J-L_1hU\ge (1-C_M K_1 h^2)g-C_M h\rho .
$$
Hence $U\ge\rho/2$, $h|J|\le U/K_1+C_Mh^2\rho$,
and by (2), (3),
$$
                          |e'-e|\le C(D_0+U^2).                 \tag{6}
$$

Vary $d$ first, then $u$, then $e$. The $d$ derivative of
the height difference in the first step is $O(h^2)$ as before.
The $u$ derivative in the second step is at least $c h$.
To compute it, expand at fixed $d,e=O(h^2)$ using
$c=(d-kv)/(1-ke)$ and $a=e$. In the original physical frame,
$$
             \partial_u n_y=(\sigma k,-k^2u,2ku)+O(h^2).
$$
Pair with $b-m$, using $x_b-x_m=O(h^2)$ and the limiting
difference $(0,1,k)$. This gives $k^2 u+o(h)$ on the whole
step. The $e$ derivative is bounded. Therefore the new old
pose has height difference at least
$$
        1+c h U-C(h^2\ell+h^2|J|+D_0+U^2)>1 .
$$
First choose $K_1,C_0$ sufficiently large. Then $U\le\tau h$
lets us absorb $C U^2$ by decreasing $\tau$. The constants
here do not require a bound on $C_M$ before these choices,
since the term containing it has an extra factor tending to
zero with $h$.

For the first transverse difference the $d$ derivative is
uniformly positive, the $u,e$ derivatives are $O(h)$ by
$q_1(o)-q_1(b)=O(h)$, and the negative part of $J$ is at
most $C_M h\rho$. Thus that difference at the new old pose
is bounded below by
$$
        1+c_4\ell+(c'L_1-C)hU-C C_M h\rho-C h(D_0+U^2).
$$
Choose $L_1$ sufficiently large using the geometric constants.
The old $A$ test bounds this expression by one. Substituting
$\rho$ and absorbing a constant times $h^2\ell$ proves (5).

## Chords in the second row

Use a chord from $(u_0,e)$ toward smaller $u$, with
$|de/du|\le\eta_0 h$ for sufficiently small fixed $\eta_0$.
The actual decrease along it in the $A$ join is
$$
                  J_0h\ell\,\xi(\ell/(C_*D_0)),
$$
using the cutoff of [band removal](ANGULAR_CUTS.md#a-short-change-of-third-row).
If $C_*D_0$ is too large to ensure return at the centered
endpoint, taper the change to zero separately as follows.
By (2) of band removal, **all** first inner inequalities
hold with margin $c h^2$ for $\theta\ge\theta_0$, with
$\theta_0<1$ fixed sufficiently close to one. Indeed every
old inner slack is bounded below by $-C h^2$ by the support
estimates. Multiply the displayed decrease by a continuous
factor one through $\theta_0$, zero at one. Keep $c_\theta$,
recompute $v,t$ and keep the interpolated first outer position.
The error in the first planes is $O(h\ell)$ and is absorbed
by their gain for small $h$. Thus a failed first inner branch
still implies the old transverse inequality of the direct
join test. There is no failure for $\theta\ge\theta_0$.

For any limiting height failure with $x_m$ tending to a
positive number the improvement of order $\ell$ from decreasing
$c$ dominates the correction. Otherwise $b-m\to(0,1,k)$.
Along this short chord with $c_\theta$ fixed the height
derivative in increasing $u$ is at least $c h$. Indeed at
fixed $c_\theta,e$ the first two components of
$\partial_u n_y$ are $O(h^2)$ and the third is
$-\sigma c_\theta+O(h^2)=ku_0+O(h^2)$, and the extra
$e$ rate costs at most $C\eta_0 h$. This computation needs
only the limiting difference. The direct join increases
height by at most $Ch^2\ell$ by (8) of band removal and
the old width bound. If the direct height exceeds one,
(5) gives full correction, and sufficiently large fixed $J_0$
rules this out after correction. Otherwise any partial
correction suffices. This verifies the first gate.

We specify the chords. Along each interpolate the unnormalized
second **inner** position affinely, so the inner test holds
on $B$ when it holds at both ends.

* If $W=W(u_0)\ge C_1 E$ with large fixed $C_1$, take the end
  at $u_-=u_0-W/h$, $e_-=(1-\eta)e$. Choose $\eta$ small so
  the chord slope is as required, by (2). The actual decrease
  used above is $O(h W)$, hence fits. The endpoint has full
  width margin at least $c W$ on $B$. To see this first move
  $e$ toward zero at fixed $u_0$. The centered margin is
  $W-\Psi_2(\sigma u_0)\ge W/2$ and the interpolation error
  is $O(W^2)$, giving margin at least $\eta W/3$ for small $h$.
  Then change $u$ at fixed $e_-$. The outer support at fixed
  $e_-$ in the expression based at $Y_{02}$ differs from
  $\Phi_2(\sigma u)$ by $o(1)|e_-|=o(W)$ uniformly, by
  uniqueness of the outer point. The centered margin term
  $W(u)$ loses at most $C\sqrt W (W/h)+C(W/h)^2$ by (3)
  and its derivative estimate along this segment. The
  normalization differs from the centered one by $O(W^2)$.
  The inner support changes by $o(h)(W/h)=o(W)$, since its
  extremizers have $q_2=o(h)$ by comparing
  $-X_2-\sigma u q_2\ge-C h^2$ with $\Psi_2(\pm K'h)$ for
  arbitrarily large fixed $K'$. As $W\le C\tau^2 h^2$,
  take $\tau$ small compared with $\eta$. Place the new
  walls in the middle of the margin. The chord error
  $O(\lambda(1-\lambda)(W/h)^2)$ at weight $\lambda$ is
  absorbed for the same reason. There are no losses on $B$.
  At the end the inner datum on $K$ is at least $c' W$
  because the old line points are material. Increase $C_1$
  so this is at least $\Psi_2(\sigma u_0)$. At the start
  the datum majorizes $b_Y(u_0)$. By (3) of the chord argument
  this last bound therefore holds all along these chords.

* For $W\le 2 C_1 E$ take one common old $A$ endpoint at
  $u_-=u_0-J_1 E/h$. By (2), (3) it has
  $|e_-|\le C(E+J_1^2 E^2/h^2)$. Thus $J_1$ can first be
  fixed sufficiently large and $E/h^2=o(1)+(r/h)^2$
  made sufficiently small by the choices of $C_2$ and $h$.
  The endpoint is in the window and the slope bound holds.
  Use its original positions. The actual decrease in the
  join is $O(hE)$, so the chord fraction is $O(h^2)$.
  The second outer slack error is
  $O(\lambda(1-\lambda)(E/h)^2)$. A lost point in $B$ has
  starting slack at most $CE^2$ and common endpoint slack
  at most $C(E/h)^2$. In coordinates consisting of $Y_2$,
  $Z_2$ and this last slack, the infimum of starting slacks
  varies monotonically in $Z_2$ at absolute rate $J_1 E/h$.
  This holds for either sign since all starts have the same
  $u_0$. Thus the length in $Z_2$ is $O(Eh)$ and the loss
  volume is $O(E^3/h)$. It tends to the free singleton $o_2$.

Use both rules on the overlap, as in band removal. Constants
can be chosen in this order. Fix the required small chord
slope, $\eta$, the geometric comparison constants $K_1,L_1,C_0$
and the endpoint margin constants. Choose $\tau$ sufficiently
small, hence a bound $C_M$ and then $C_*$. The required $J_0$,
$C_1,J_1$ are fixed before the last choices of $C_2$ and $h$.

## Chord gain and summation

Take $s=u_0-C_3 h E$ for a sufficiently large fixed $C_3$ to
cover all actual decreases in the small-$W$ rule. This is
in the stated range. By the bounded Lipschitz constant of
$\Psi_2$, $E\le2(\Psi_2(\sigma s)+r^2)$ for small $h$.
We can raise $b_Y$ to its chord on $[2r,s]$ in the free box.
Indeed the small-$W$ rule adds full tests only at $u\ge s$.
In the large-$W$ rule any added inner datum at $u<s$ is at
least $b_Y(u_0)\ge b_Y(s)$, so even the raised profile passes.
There are no other full requirements inside the interval.
The [gain computation](INNER_CHORDS.md#a-comparison-at-a-selected-upper-cut)
and connected material comparison are unchanged. Total losses
are at most $C(r^5+E^3/h)$, proving (4) by (2) of the chord
argument and $r^6/h\le r^5$. In particular the only losses
approach the free outer singleton $o_2$, disjoint from the low
segment. On its box the outer tests are graphs with the same
strict inward direction. The [local component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
therefore applies without hypotheses at either threshold.

It remains to sum over the scales that need this estimate.
Let $N(h)=B_{*,+}'(h)$ and put $t=(1-\tau)h$. If
$B_*''([t,h])=0$ then $N(h)=N(t)$. Otherwise choose $s$
as above. The chord bound (4) gives
$$
 \begin{aligned}
  B_*(s)/s&\le C N(t)+C r^{5/2}/\sqrt h+C B_*(s)^{3/2}/h ,\\
  N(h)-N(t)&\le C r^{5/2}/\sqrt h+C B_*(s)^{3/2}/h .
 \end{aligned}
$$
For the first inequality compare $B_*(t)$ with the chord,
using $B_*(2r)\ge0$, $B_*(t)\le tN(t)$ and Cauchy–Schwarz.
For the second compare the averages of $B_*'$ on $[2r,t]$
and on $[h,s]$ using (4). Each interval has length at least
$c_\tau h$, and monotonicity brackets $N(t),N(h)$ in the
needed directions. Since $B_*(s)\le Ch^2$, the last term
is at most $Ch\,B_*(s)/s$. Absorb it in the first bound
and substitute into the second to get in both cases
$$
                  N(h)\le (1+Ch)N((1-\tau)h)+C r^{5/2}/\sqrt h .
$$
Iterate from $B_3T$ down to the first scale below $C_2 r$.
At that last scale $N\le Cr\omega_2(Cr)$ by
[the free graph translation estimate](ORDERED_PRESSURE.md#keeping-the-small-factor-in-the-opposite-support).
Only the single-row argument there is used. The outer points
at full slopes up to twice the last scale have $|q_2|\le Cr$
and $1-X_2\le Cr^2$ by the two centered tests, so their projected
area is at most $Cr\omega_2(Cr)$. The product of the multipliers
stays bounded and the additive errors sum to $O(r^2)$, absorbed
since $\omega_2(r)\ge r$. Thus $N(B_3T)\le Cr\omega_2(Cr)$.
Monotonicity of $N$, convexity and (2) of the chord argument
prove (1).

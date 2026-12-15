# Growth required on the approaching side of a smooth arc

Use [the smooth nonstationary pair](SECOND_PLANES.md), including
all its hypotheses. Recall the chart $M(t,s)$, the two hulls with
selected points $P(t),Q(s)$, and their unit-normal supports
$C_1,D_1$. The supports of the curves alone are
$C_0=M\cdot P(t),D_0=M\cdot Q(s)$. Put
$$
 x=(t+s)/2,\quad h=t-s,\qquad
 X=C_1-C_0,\quad Y=D_1-D_0,\quad \Phi=1-C_0-D_0 .
$$
We work where $\omega>0$, so at small positive $h$ we have
$c h^3\le\Phi\le K h^3$. The side $h<0$ is forbidden. The
$h>0$ side is the one approached by other components. We can
shrink the interval, keeping all estimates on an extension.

**Theorem.** There is no open subinterval over which, for all
small positive $h$,
$$
                           X+Y\le K h^{2.999}.                  \tag{1}
$$
In particular, on every subinterval the ratio $(X+Y)/h^{2.999}$
is unbounded as $h\downarrow0$. At allowed points the stronger
upper bound $K h^3$ always holds. The failure in (1) must come
from forbidden directions.

An equivalent obstruction useful for checking the hypothesis
is the following sufficient condition for (1). Along each of
the two families of coordinate lines $t$ constant and $s$ constant,
assume that for every small positive $h$ an allowed point occurs on
the same line at some height
$$
                      h\le H\le K h^{0.9995}.                   \tag{2}
$$
Here use lines through the patch with some room in the extended
chart. Indeed with $t$ fixed, divide $M(t,t-h)$ by its scalar
product with $N(t)$. This gives $N(t)-\rho U(t)$ with
$\rho\asymp h$ strictly increasing in $h$ at small heights.
In these coordinates the excess of the homogeneous support over
the value at $P(t)$ is convex in $\rho$ and zero at zero.
Interpolate with the allowed point to get $X\le K' h H^2$.
Use $s$ fixed for $Y$, with normals proportional to $N(s)+\rho T(s)$.
This proves (1). Thus the accumulating components cannot provide
a sequence satisfying the uniform spacing condition (2).

The exponent in the theorem allows a small loss from cubic order.
All finite decimals in the proof denote exact rationals.

## The strip comparison to be proved

Suppose (1) holds. Work in the plane $(x,h)$ with
$g=X+Y-\Phi$. In any sufficiently small closed base interval
$I$ in this patch there are simple forbidden arcs crossing within
arbitrarily small positive heights. This follows by the
[rectangle argument](SLAB_CROSSCUTS.md#from-components-to-crosscuts).
The coordinate change is a local diffeomorphism, takes the
lower curve to the axis, and agrees with its parameter on that
axis. Thus the approaching continua still cross the shortened
interval in the new coordinates. Start with continua crossing
a slightly longer interval and restrict between the new ends.

We prove both comparisons (1) of the [covering lemma](THIN_STRIPS.md)
with
$$
                   p=5.996,\qquad p+\lambda=6.507 .             \tag{3}
$$
In either comparison let the cuts be at $a_0<b_0$ with upper
heights $u(a_0),u(b_0)$. Erase the moving tests in the region
of the comparison. It contains
$$
                 a_0<x<b_0,\qquad 0<h<u(x) .                   \tag{4}
$$
Retain all old tests elsewhere. In the allowed-graph comparison
also impose the two original supports everywhere on the upper
graph. In the forbidden-arc comparison there are no used normals
on the arc. On the two vertical cuts impose the pair $C_0,D_0$,
including the ends. Their sum is at most one by (2) of
[the chart computation](SECOND_PLANES.md#directions-adapted-to-the-two-contacts).
At a cut endpoint one can impose the original supports as well.

The network consists of the lower edge and both cuts, together
with the upper graph in the allowed case. It is connected and
contains every used boundary direction. As in the
[strip replacement](SLAB_CROSSCUTS.md#a-lower-graph-taken-from-a-forbidden-arc),
over the closed region replace each affected rotation by this
entire network preserving its sign and free angle. The strip can
be chosen small enough for the strict gate margin. All changed
planes approach paired supporting planes of the lower arc as
the strip shrinks. Thus the [material component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
applies to all the gains and losses below.

## Local geometry on one side

We give the calculations for $P$. For $Q$ exchange the two
reflected hulls, set $(\tilde t,\tilde s)=(-s,-t)$ and use the
corresponding reversed curves. This preserves $h$ and $\omega$
and reflects the base coordinate. In particular the same bounds
hold with the same exponents.

Write $m=M(t,t-h)$. At the parameter $t$ use coordinates
$T(t),-U(t),-N(t)$. For $h>0$ small,
$$
        m=vN(t)-wU(t),\qquad v=1+O(h^2),\quad
                        w=(b(t)+o(1))h .
$$
The derivative of $w$ with respect to $h$ is bounded above
and below by positive constants. For a material point $z$ put
$$
      d=N(t)\cdot(P(t)-z),\qquad B=-U(t)\cdot(z-P(t)).
$$
We have the [quadratic bound](SLAB_CURVES.md#a-quadratic-upper-support-estimate)
$d\ge c|z-P(t)|^2$. At a point attaining $C_1(m)$ the excess
is $wB-vd\ge0$. At $M(t,t-Lh)$ for a fixed sufficiently large
$L$, the corresponding expression is at most $K(Lh)^\sigma$,
where $\sigma=2.999$. Hence
$$
   B=O(h^{\sigma-1}),\quad d=O(h^\sigma),\qquad
                     |z-P(t)|=O(h^{\sigma/2}).                  \tag{5}
$$
Indeed $B\ge0$, $d\le K_0 h B$, and the new coefficient of
$B$ exceeds $2K_0 h$ for large fixed $L$. The same conclusion
holds for **any** point having nonnegative excess and satisfying
the two upper bounds used here. We shall also use this with the
smaller exponent $\sigma_*=2.998$.

## A box at an eligible point

Let $(x,r)$ be eligible as in the covering lemma with $L=3$
in its eligibility condition. Set $t_0=x+r/2$, $s_0=x-r/2$,
$m_0=M(t_0,s_0)$. Since $g(x,r)\ge0$, one of $X,Y$ there is
at least $c_0 r^3$ for a fixed $c_0>0$. Suppose it is $X$.
Choose a material point $z_*$ maximizing the upper test at
$m_0$. It satisfies (5) with $h=r$.

Use exponents
$$
        \ell=1.501,\qquad k=2.002,\qquad j=3.004 .
$$
We propose the following compact addition, of volume at least
$c_1r^{\ell+k+j}=c_1r^{6.507}$:
$$
 \begin{aligned}
    z&=P(\tau)-B U(\tau)-dN(\tau),\\
    |\tau-t_0|&\le r^\ell,\qquad
       r^k\le B\le2r^k,\qquad r^j\le d\le2r^j .                 \tag{6}
 \end{aligned}
$$
The parametrization is a diffeomorphism on a fixed small
neighborhood after shrinking the arc, since the derivative
at $B=d=0$ has absolute determinant $a(\tau)>0$.
The new points are outside the old body. In fact test them at
$M(\tau,\tau-L_1 r^{j-k})$ with $L_1$ large and fixed.
Their excess over the value at $P(\tau)$ is at least $c_2r^j$,
by the lower bound on $w$ and (6). The old excess is
$O(r^{\sigma(j-k)})=o(r^j)$ by (1), since
$2.999\cdot1.002>3.004$. All fixed tests are strict near
these points.

### Every retained moving plane accepts the box

This includes planes of the opposite sign and any old support
planes imposed on an allowed upper graph. The artificial cut
planes are handled later. A violating unit normal $m$ would
satisfy, using the frame at $\tau$,
$$
 \begin{gathered}
 v=m\cdot N(\tau),\qquad w=-m\cdot U(\tau),\qquad q=m\cdot T(\tau),\\
  c_3 q^2\le C_1(m)-m\cdot P(\tau)< w B-vd .                   \tag{7}
 \end{gathered}
$$
Here $C_1(m)$ denotes the actual support in any direction.
The first inequality follows by testing $P(\tau+c_4q)$ with
a sufficiently small fixed $c_4>0$ and using its bounded second
derivative. All old moving inequalities are support inequalities
in their outward directions.

For any sequence of violations with $r\to0$, a limiting normal
supports the hull at a limiting point $P(\tau)$ and is perpendicular
to $T$. It cannot equal $-N$ since the hull has interior. By (7)
it has limiting $w\ge0$, since $d/B\to0$. If $w\to0$ it follows
that $v\to1$. Consequently, uniformly for small $r$,
$$
                 w\ge c_5 r^{j-k},\qquad
                 |q|\le K r^{k/2}\sqrt w .                     \tag{8}
$$
Indeed near $v=1$ use $wB>vd$ and elsewhere $w$ is bounded
below. We shall compare with the coefficients $v_0,w_0,q_0$
of $m_0$ in this same frame. We have $w_0\asymp r$,
$v_0=1+O(r^2)$ and $q_0=O(r^\ell)$.

If $w\le2w_0$, $m$ must be near $N(\tau)$, and in the chart
$m=M(t',s')$ has $h'=t'-s'\ge0$ by allowedness. In fact
$$
                |t'-\tau|\le K |q|\le K' r^\ell .
$$
This follows from $m\cdot P'(t')=0$ and the uniform negative
second derivative of $m\cdot P$ locally. The estimate uses
$(k+1)/2=\ell$. Also $h'=O(r)$, since
$-m\cdot U(t')=w+O(r^\ell)$. If $h'\le r$ then
$x'=t'-h'/2$ differs from $x$ by at most
$(r-h')/2+O(r^\ell)$, so it is inside the cuts. We cannot
have $h'=0$ since then $w=O(r^\ell)$, contradicting (8).
A retained plane in this case must have $h'\ge u(x')$ by
(4). Thus
$$
               h'\ge r-|x'-x|\ge r-(r-h')/2-O(r^\ell).
$$
We have proved $h'\ge r-O(r^\ell)$ also when $h'>r$.
Since $M(t,t-h)$ paired with $-U(\tau)$ has positive
$h$ derivative here and bounded first derivatives, this gives
$$
                          w\ge w_0-O(r^\ell).
$$

Set $\rho=w_0/w$. In this near case $\rho\le1+O(r^{\ell-1})$.
If $w>2w_0$ we simply have $\rho<1/2$. In both cases
$$
              \rho v-v_0\le O(r^{\ell-1}),\qquad
                   |\rho q-q_0|=O(r^\ell)                       \tag{9}
$$
by (8) and $w\ge c_6 r$. Use $p=z_*-P(\tau)$. The witness
estimates (5) give
$$
 |p|\le K r^{\sigma/2},\qquad -K r^\sigma\le p\cdot N(\tau)\le0 .
$$
For the second estimate change the frame from $t_0$ to $\tau$,
using $N(t_0)\cdot P'(t_0)=0$, the bounds on first derivatives
and $2\ell>\sigma$. Moreover $m_0\cdot p\ge c_0r^3$, since
$P(t_0)$ maximizes that test on the curve. Now
$$
 \rho m\cdot p
 =m_0\cdot p+(\rho v-v_0)N(\tau)\cdot p+
                       (\rho q-q_0)T(\tau)\cdot p
 \ge c_0r^3-o(r^3)
$$
by $\ell-1+\sigma>3$ and $\ell+\sigma/2>3$.
But $\rho m\cdot(z-P(\tau))=w_0 B-\rho vd=O(r^{1+k}+r^j)$,
which is $o(r^3)$. This contradicts (7), since $z_*$ is a
material point. The argument has checked all retained support
inequalities without assuming uniqueness of the supporting
normal at either selected point.

## Cost of a cut

Use the old body together with all the additions in a separated
list as the trial set. The following two estimates still hold
uniformly for it, with $\sigma_*=2.998$ in place of $\sigma$.
For every nearby parameter $t$ and small $h>0$,
$$
 \begin{aligned}
 N(t)\cdot(P(t)-z)&\ge c_7|z-P(t)|^2,\\
 M(t,t-h)\cdot(z-P(t))&\le K h^{\sigma_*}.                        \tag{10}
 \end{aligned}
$$
For old material these have been proved already. Additions on
the opposite curve have uniform slack by compactness, after
shortening the parameter interval, since at the original
parameter the opposite plane is a unit away. For (6), put
$e=|t-\tau|$. The first left side is at least
$c_8 e^2+c_9 r^j-K r^k e$ by the strict second derivative
of $N(t)\cdot P$, orthogonality and continuity. This bounds
$e^2+r^j$ from below up to a positive constant since $2k>j$.
It proves the first assertion. For the second left side use the
strict second derivative of $M(t,t-h)\cdot P$, giving
$$
    -c_{10} e^2+K r^k(h+e)-c_{11}r^j
              \le K r^k h-c_{12}r^j .
$$
A positive value requires $h\ge c_{13}r^{j-k}$. In that case
$r^k h\le K' h^{j/(j-k)}\le K' h^{\sigma_*}$, since
$2.998\cdot1.002<3.004$. This proves (10).

Consider a cut over a parameter $x_0$ of total height $H_0$.
Every point of the trial set lost on its upper side violates
$C_0$ at some $h\le H_0$ with $t=x_0+h/2$. By (5) and (10)
it satisfies
$$
 \begin{aligned}
 |z-P(t)|&\le K H_0^{\sigma_*/2},\\
 |U(t)\cdot(z-P(t))|&\le K H_0^{\sigma_*-1},\\
 |N(t)\cdot(z-P(t))|&\le K H_0^{\sigma_*}.
 \end{aligned}
$$
These bounds use the estimate at the larger height $Lh$ only
for (10), which holds throughout the slightly extended patch.
Use the coordinates in (6) to write the same point with
parameter $\tau$ within $O(H_0^{\sigma_*/2})$ of $t$.
The last two bounds remain true in the new frame. Indeed the
change is $O(H_0^{\sigma_*})$ in both scalar products since
$P'(t)$ is perpendicular to both directions and the frame is
$C^1$. Thus all such points, for the entire cut, lie in a
coordinate box of side lengths bounded by constants times
$$
                    H_0,\quad H_0^{\sigma_*-1},\quad H_0^{\sigma_*}.
$$
The coordinate Jacobian is bounded, so the total cost on both
sides is $O(H_0^{2\sigma_*})=O(H_0^{5.996})$ by reflection.
In particular no count of the possible violating normals is needed.

## Conclusion

At one scale $R/2<r\le R$, horizontal separation $>KR$ for
large fixed $K$ makes the boxes disjoint. The relevant curve
parameters differ from $x$ by at most $R$ and each curve
parametrization is one-to-one locally. Opposite curves stay
a positive distance apart. After both cuts the surviving old
material and the surviving additions lie in the connected
competitor from the local argument. Consequently the $m$ boxes
give
$$
              c_{14}m R^{6.507}
                    \le K'\big(u(a_0)^{5.996}+u(b_0)^{5.996}\big).
$$
This proves (3)'s comparisons and hence the contradiction by the
covering lemma. The argument is local to a smooth pair of
nonstationary contacts with strict fixed tests. It does not
establish (1) at all nearby normals from the cubic bound on
the allowed ones.
## Formal checks

[CubicContacts.lean](CubicContacts.lean) checks the strict
inequalities between all exponents, the estimate for the
transverse projection from the extended test, the height
estimate for retained planes, and the support comparison in
the frame of (9). It also checks that no positive length can
be covered by finite subfamilies of arbitrarily small dyadic
tails with the estimates obtained in the covering lemma.
The latter applies with the largest geometric ratio of the
positive exponents there. The argument can use finite sums
at each fixed arc. The positive minimum of $d$ bounds the number
of dyadic ranges of $F$. A finite cover of the original compact
interval by slightly enlarged open covering intervals suffices,
even if infinitely many allowed pieces occur. The geometry,
area estimates and construction of the covers are written proofs.

From the repository root:

~~~sh
d=research/orourke-3d-sofa/attainment
mkdir -p .lake/build/lib/lean
lake env lean -DwarningAsError=true -R "$d" -o .lake/build/lib/lean/CubicContacts.olean "$d/CubicContacts.lean"
tmp=$(mktemp -d)
ns=OrourkeSofa.CubicContacts
lake env leanexport CubicContacts -- "$ns.powers" "$ns.transverse" "$ns.height" "$ns.witness" "$ns.no_cover" > "$tmp/cubic.ndjson"
bin=$(lean --print-prefix)/bin
"$bin/leanchecker" --from-export "$tmp/cubic.ndjson"
"$bin/lean4lean" --import "$tmp/cubic.ndjson"
~~~

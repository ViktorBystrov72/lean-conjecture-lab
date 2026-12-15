# A supporting half-space at a tied inner edge

**Computer-assisted exclusion.** The two finite covers and the
algebra below are independent of the larger threshold covers.

Use a compact connected body $B$ with a connected marked trace
for the [two rotation labels](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
Suppose $|B|>v=1.9294$ and $\operatorname{diam}(B)\le\sqrt{33}$.
Use coordinates of any enclosing unit square tube, with
$$
        0\le X,U\le1,\qquad \min_B y=-1,\quad
        \min_B U=0,\quad \max_B U=1.
$$
Either transverse coordinate may be reversed. Let
$$
        I=\{U:(0,0,U)\in B\},\qquad O=\{U:(1,0,U)\in B\}.
$$
Both are assumed nonempty. Fix $w\in I$ and take
$b=(0,0,w)$ as the origin of displacements, writing $u=U-w$.

Suppose a normalized inner corner is tied at $b$. In particular
there are orthonormal forms $f,g,h$ on $(X,y,u)$ such that
$$
 \max_B f=\max_B g=1,\qquad -\beta_0\le h\le1-\beta_0,\qquad
                  f\ge0\quad\text{or}\quad g\ge0                 \tag{1}
$$
on the body, where $0\le\beta_0\le1$. The pose in (1) can come
from either bend.

**Theorem.** If the closed intervals spanned by
$I$ and $O$ intersect, the image of $\operatorname{conv} B$ under
$(f,g)$ meets the open positive quadrant. Equivalently there is
no $\lambda>0$ with
$$
                       \lambda f+g\le0\quad\text{on }B.          \tag{2}
$$
Indeed if the image misses the quadrant, separation from that open
convex set gives a nonzero separating form with nonnegative
coefficients. The origin is in the image, so the separating value
is zero. Both coefficients must be positive by the two supports
in (1). Conversely (2) excludes the open quadrant by linearity.

Here is the application to [the comparison atom and its two endpoints](EDGE_MASS.md).
In the case of [intersecting threshold intervals](AXIS_PROJECTION.md),
at either endpoint a certificate for the outward direction cannot
use **the two branches of one tie and a third unconditional wall**.
Indeed if
$$
                a f+c g+n=-dX,\qquad a,c,d>0,\quad n\ge0
                   \ \text{on }B,
$$
then (2) holds with $\lambda=a/c$. This works with any nonnegative
sum of unconditional walls in place of $n$. For that application
the [volume](BOLT_EXTENSION.md) and diameter hypotheses hold.
The third wall in a general certificate could be conditional.
Two inner normals from different gates need not be orthogonal or
belong to a common disjunction.

## Geometry of the two pieces

Suppose (2) holds. Put $P=B\cap\{f\ge0\}$ and
$Q=B\cap\{g\ge0\}$. On $P$ one has $g\le0$ and on $Q$ one has
$f\le0$. They can only meet on $f=g=0$. In the application with
the term $-dX$ their intersection also lies in $X=0$. If the
three directions $f,g,e_X$ are independent, it consists of $b$
alone. Then each piece is connected by retracting the opposite
piece to $b$, and $b$ is a cut point since both pieces have
other points. The calculation permits the entire line $f=g=0$
in the intersection.

The two support witnesses have coordinates
$$
 (f,g,h)(p_*)=(1,-A,h_A),\qquad
 (f,g,h)(q_*)=(-B_1,1,h_B).
$$
They satisfy
$$
 A\ge\lambda,\qquad B_1\ge1/\lambda,\qquad
 8\le (1+A)^2+(1+B_1)^2+(h_A-h_B)^2\le33.                    \tag{3}
$$
The lower bound follows from $A+B_1\ge2$ and convexity. Thus
$A,B_1,\lambda,1/\lambda\le\sqrt{33}-1<4.745$.
The axial range lies in $[-1,4.745]$ and extends above $1.2$
by the [short box bound](BOX_LOSS.md). Every full slab of width
one has absolute axial coefficient less than $.519$ by integration
along the enclosing tube.

## First cover

Order the two forms so that $f_y\ge g_y$, exchanging $\lambda$
with its reciprocal if needed. Take $h=f\times g$ in the coordinate
chart, reversing $U$ and choosing the sign of the slab so that
$h_X\ge0$. Changing the sign of the slab exchanges $\beta_0$ and
$1-\beta_0$. Introduce the real parameters
$$
 \begin{gathered}
 c=h_y,\quad d=\sqrt{1-c^2},\quad K^2+H_0^2=1,\ H_0\ge0,\\
 s=H_0 X-Ku,\quad t=KX+H_0u,\quad J=dy-cs,\\
 f=aJ+b_1t,\qquad g=-b_1J+at,\qquad h=ds+cy,\qquad
 a^2+b_1^2=1,\quad a\ge-b_1.
 \end{gathered}                                                   \tag{4}
$$
These frames exhaust the choices, since $d>0$ and $J,t$ are
an oriented orthonormal pair perpendicular to $h$.
Use the half-angle parameter $t_0$ in $[0,1]$ for each pair
of nonnegative magnitudes, via
$(2t_0,1-t_0^2)/(1+t_0^2)$. In the $(a,b_1)$ pair the sign cases
$(-,+),(+,-)$ use respectively $t_0\le .415$ and $t_0\ge .414$,
enclosing the cutoff $\sqrt2-1$. Both signs of $K$ are used.
The six search coordinates are the parameter for $(a,b_1)$,
$c\in[-.519,.519]$, the parameter for $(K,H_0)$, $w,\beta_0$
in $[0,1]$, and $r=\lambda/(1+\lambda)\in[.17,.83]$.

In [the checker](pinched_gate_check.cpp) the namespace
`angles` implements the following three searches.

1. Exclude $f_y,g_y$ of the same weak sign.
2. With $f_y>0>g_y$, exclude $f_U\le0$ or $g_U\le0$.
3. Given $f_y>0>g_y$ and $f_U,g_U>0$, restrict the ranges
   for the next cover.

The first two searches need no intersection of the threshold
intervals. In particular, **(2) would force $I=\{w\}$** even
without that hypothesis. For $X=y=0$, $u<0$ would violate (1)
and $u>0$ would violate (2), since both transverse coefficients
are positive. If the intervals intersect, there must now be
points at $X=1,y=0$ on both weak sides of $u=0$. At the point
with $u\le0$ at least one branch of (1) holds, and a convex
combination of the two points gives $(X,y,u)=(1,0,0)$ for all
linear constraints. Consequently
$$
       \max(f_X,g_X)\ge0,\qquad r f_X+(1-r)g_X\le0,\qquad
                           h_X\le1-\beta_0.                      \tag{5}
$$
Only search 3 uses (5).

Here are the tests used in the three searches.

* For $g_y>0$, $g_y<.519$ since on each axial line both
  $f,g$ increase at rates at least $g_y$. Starting at the first
  of their zeroes gives at most $1/g_y$ until the upper bound
  of that same form. For $g_y\ge0$ the upper bound on $y$ from
  (1), (2) is
  $\max(f_y,g_y)+\max(c(1-\beta_0),-c\beta_0)$, since at
  most one of $f,g$ is positive.
* For the two witnesses of (3) require
  $p_*=f-A g+h_A h$ and $q_*=g-B_1 f+h_B h$ in displacement
  coordinates, identifying forms with vectors. Each coordinate
  is restricted to its interval in the tube. For each linear
  equality the code can restrict any variable by solving for
  it when its coefficient stays away from zero. It also uses
  the dot products back into the frame, the slab intervals,
  (3), and $1/(1+B_1)\le r\le A/(1+A)$.
* Use a witness $(1,0,u)$, $-w\le u\le1-w$. Test (1), (2)
  and that $f,g$ cannot both be positive. The lower cutoff
  $r f+(1-r)g\ge-3$ here follows from the witness norm at most
  $\sqrt2$. Use the same necessary sign and support tests at
  $y=-1$, $y\ge1.2$, $U=0$ and $U=1$, with the available
  coordinate intervals.
* Integrate separate upper volumes of $P,Q$ using the vertical
  bounds below. On $P$ replace $r$ in $r f+(1-r)g\le0$ by
  its lower endpoint, since $f-g\ge0$. On $Q$ use its upper
  endpoint.

The ranges delivered by search 3 are
$$
 \begin{gathered}
   f_X<0,\quad g_X\ge0,\quad \lambda\ge1,\qquad
   0<q=f_y/f_U\le1,\quad 0<R=-f_X/f_U\le 5/4,\\
   0\le S=g_X/(-g_y)\le1/2,\qquad 0<p=g_U/(-g_y)\le1,\\
   0\le C=h_y/h_X\le .65,\qquad -.25\le E=h_U/h_X\le1.3 .
 \end{gathered}                                                   \tag{6}
$$
In fact $h_X=f_y g_U-f_U g_y>0$, $g_X\ge0$ follows from (5)
once $f_X<0$, and $h_y=f_Ug_X-f_Xg_U>0$.

## Coordinates of the second cover

Use
$$
 \begin{gathered}
   p=q+RS,\quad N^2=1+R^2+q^2,\quad M_0^2=1+S^2+p^2,\\
   C=\frac{S+pR}{1+pq},\quad E=\frac{R-qS}{1+pq},\quad
   H^2=1+C^2+E^2,
 \end{gathered}
$$
with positive square roots. These identities follow from orthogonality.
Write $\beta=H\beta_0$. By (5), $0\le\beta\le H-1<1$.
The forms in the code are the **unnormalized** ones
$$
   N f=-RX+qy+u,\qquad M_0 g=SX-y+p u,\qquad H h=X+Cy+Eu .
$$
The change $T=y-CX$, $V_0=u-EX$ gives
$$
 \begin{split}
 N f&=V_0+qT,\quad M_0g=pV_0-T,\quad Hh=H^2X+CT+EV_0,\\
 V_0&\le kT,\qquad
 k=\frac{N-\lambda q M_0}{\lambda M_0+pN}.
 \end{split}                                                    \tag{7}
$$
The last inequality is exactly (2). In particular $E-kC\ge0$
by (5). One has $q+k>0$ and $1-pk>0$ by multiplying through by
the positive denominator. Thus $T\ge0$ on $P$ and $T\le0$ on $Q$.
Since $N<2$ and $\lambda\ge1$, $-1\le k\le2$.
The formula for $k$ decreases with $\lambda$, so use its endpoint
values at $1,4.745$ as well.

The six variables are now $q,R,S,w,\beta,k$. For $p_*$ take $X,T$
as unknowns with $V_0=N-qT$. For $q_*$ take $X,V_0$ with
$T=pV_0-M_0$. The following identities give the contractions of
their coordinate intervals. In the first line $A$ is from (3),
and in the second $B_1$ is from (3).
$$
 \begin{array}{lll}
   N\le(q+k)T,&M_0 A=(1+pq)T-pN,&
   Hh=H^2 X+(S+RSE)T+EN,\\
   (1-pk)V_0\le-k M_0,&N B_1=qM_0-(1+pq)V_0,&
   Hh=H^2 X+(R+RSC)V_0-C M_0 .
 \end{array}                                                    \tag{8}
$$
For the second witness $T\ge-1-C$, and
$M_0=pV_0-T\le-(1-pk)T$, so $M_0\le(1+C)(1-pk)$.
Use $A\ge1$, $B_1> .21$, $0\le T\le4.745$ on the first
witness and $V_0\ge-3$ on the second. Restrict both to the tube
and the slab and repeat the contact and chord inequalities. The
interval for a factor $z$ in $a z\in J$ is narrowed by division
for $0\notin[a]$. If the coefficient interval contains zero
and $J$ is strictly positive, a known sign of $z$ forces the
corresponding strict sign of $a$, and conversely. Use the
largest permitted absolute coefficient for a lower bound on
$|z|$. A negative $J$ is treated by negation.

## An obligatory second position

Use [the signed ratio theorem](TUBE_AXES.md) for the axis of
the enclosing tube. It applies with either sign by reversing the
roles of the bends and using the reversed world frame when
necessary. More explicitly the normalized gate forms increase
toward the outer supports. In the lower bend these are the world
$x$ and $-y$ forms. If the axial direction in material space
has the reverse sign, interchange the two forms and use the
reciprocal ratio. Both $7/8$ and $8/7$ lie in the compulsory
interval. We can therefore use a gate with opposite axial signs
and negative-to-positive absolute axial ratio $7/8$.

In centered coordinates $x=X-1/2,z=U-1/2$, let
$$
 j=c_2x+s_2z,\quad t=-s_2x+c_2z,\quad
 c_2^2+s_2^2=1,\quad |p_2|\le.519,\quad L=\sqrt{1-p_2^2}.
$$
The full slab normal may have either sign. Choose it so that
the unscaled slab and the two gate forms, the latter divided by
their respective absolute axial coefficients, are
$$
 \begin{split}
 F&=y+(p_2 t+7j/8)/L,\qquad G=-y+(-p_2 t+8j/7)/L,\\
 Z'&=p_2y-Lt,\qquad c_F=\sqrt{113}/(8L),\quad c_G=\sqrt{113}/(7L).
 \end{split}                                                    \tag{9}
$$
To see that these include every such frame, take the unit vector
along the horizontal projection of $F+G$ as the $j$ direction.
The remaining unit direction in the bending plane has positive
axial component $L$, so it is $Ly+p_2t$. The slab normal can
then be chosen as in (9). The material obeys
$$
 F\le A',\quad G\le B',\quad Z\le Z'\le Z+1,\quad
               F\ge A'-c_F\ \text{or}\ G\ge B'-c_G.             \tag{10}
$$
Both arms must be used since a single band on every axial fiber
has length at most $\max(c_F,c_G)<v$. By connectedness there
is a point satisfying both alternatives. Adding them gives
$$
                A'+B'\le c_F+c_G+
                       \frac{113}{112L}(|c_2|+|s_2|).          \tag{11}
$$
The upper supports $A',B'$ belong to $[0,6],[-2,3]$ respectively,
using $-1\le y\le4.745$, a point with $y>1.2$, and the norm of
the transverse part of each form times $1/\sqrt2$. For example
$\sqrt{.519^2+(7/8)^2}/(L\sqrt2)<.85$ and the analogous bound
with $8/7$ is $1.04$. Evaluating $Z'$ at $b$ gives $-2\le Z\le1$.

Thus the remaining five parameters are $p_2$, the half-angle
variable for $(|s_2|,|c_2|)$ with four sign choices, and $A',B',Z$.
The code tests (10) on $b$, both support witnesses, the opposite
threshold point and the four witnesses of the tube bounds used in
the first cover. For example when a witness cannot satisfy the
first alternative, its value of $G$ gives an upper bound on $B'$.

### Vertical bounds and additional witnesses

Here and below brackets on a scalar denote its interval
enclosure. Subscripts $-,+,m$ denote lower, upper and midpoint.
All the tests work with closed intervals.

To bound a section by heights on the square $0\le X,U\le1$,
consider a wall $a y+bX+cU\le d$. Use $b_-,c_-,d_+$,
and replace $a$ by a nonzero signed coefficient $a_0$. The
price to add to $d_+$ is any upper bound on
$(a_0-a)y$ in the relevant height range. For example in
`Piece::add`, if $a_m\ge0$ use
$a_0=\max(a_-,1/256)$ and a price
$(a_+-a_0)_++4.745(a_0-a_-)$, rounding the height up. Otherwise
use $a_0=-\max(-a_-,1/256)$ and the price $a_+-a_0$.
Divide with outward rounding to obtain an upper or lower plane.
A term $c(U-w)$ may first be replaced by $c_m(U-w)$ at
a cost of the coefficient radius because $|U-w|\le1$. Centered
square coordinates cost only half the coefficient radii.

For $P$ and $Q$ also bound the common plane $y=CX$ by $C_-X$
from below and $C_+X$ from above respectively. On $P$ impose
$0\le N f\le N$. Since $y\ge0$ this gives the lower plane
$(R_- X+w_- -U)/\max(q_+,1/256)$, and in the upper plane one
can use $q_-$ with a price for lifting it to $1/256$ if needed.
On $Q$ instead impose $0\le M_0g\le M_0$. For the slab upper
plane use $0\le y\le4.745$ on $P$ and $-1\le y\le C_+$ on
$Q$ when pricing the changed coefficient. On $Q$ the lower
slab plane uses $C_0=\max(C_m,1/256)$ with price
$\max(C_0-C_-,(C_+-C_0)C_+)$. The last wall in (7) uses
$k_+$ on $P$ and $k_-$ on $Q$, by the signs of $T$. These
changes enlarge the pieces. The upper and lower planes for
the last slab in (9) work the same way after possibly reversing
its sign. With the midpoint axial coefficient nonnegative,
the code uses $\max(1/256,p_{2,-})$ for the upper wall and
$\max(1/256,p_{2,+})$ for the lower wall. The two prices
allow the width of $[p_2]$ and respectively five times the
increase above its lower endpoint and the increase above
its upper endpoint.

The additional `passes` test checks the common point in
(11) and each of the seven witnesses against these enlarged
plane families. The two support witnesses are restricted to
their respective pieces with the reverse supporting inequality
also imposed. The common point must pass **both** alternatives
of (10). Each other witness may use either. Compare every
lower plane with every upper plane. For $aX+bU\le d$, the
minimum possible $bU$ on the current interval gives a necessary
bound on $X$ by division whenever $a\ne0$, and likewise
for $U$. Empty intervals disprove that choice for the witness.

## Integration

The remaining comparisons use the same square grid in the two covers.
Split $[0,1]^2$ in $X,U$ into $n^2$ cells. In cell $(i,j)$ write
$$
  (2nX,2nU)=(2i+1+\xi,2j+1+\eta),\qquad -1\le\xi,\eta\le1.
$$
Multiply the heights by $2n$. For uniform independent $\xi,\eta$ put
$$
 J(c,r)=4\mathbb E(c+r\xi)_+
   =\begin{cases}
       4c & c\ge r,\\
       0 & c\le-r,\\
       4c_++(r-|c|)^2/r & |c|<r .
     \end{cases}
$$
If $|d|+|e|\le r$, four times the mean positive part of
$c+d\xi+e\eta$ is at most $J(c,r)$. Apply convexity with weights
$|d|/r,|e|/r$ and the remaining weight on the constant, using
symmetry and Jensen. At $r=0$ this is immediate.
One can bound $J(c,r)$ by $4c_++r$ for very large $r$.

In the elementary test take **any** applicable upper plane and
lower plane, usually the most restrictive ones at the cell center.
The scaled length is bounded by the positive part of their difference.
For the second pose one can bound each piece by the unrestricted
comparison with both outer walls, or by adding the two comparisons
obtained with one extra inner alternative at a time. Also bound
the union by dropping the first gate. Taking minima of these
bounds is valid on each cell separately.

### Keeping a common displacement

The second test in the last cover uses the same geometry with a
different integration rule. Bounds chosen independently in every
cell can charge the same wall for moving in both directions.
`LinearTest` keeps some variables common to the whole square.

Consider a band of the form
$$
       a+a_0+b(X-x_0)+c(U-u_0)
         \le d y\le a+a_1+b(X-x_0)+c(U-u_0),\qquad d_->0.     \tag{12}
$$
Here $a_0,a_1,x_0,u_0$ are fixed and the same $a,b,c,d$ are used
on both edges. The band may be an enlargement already. Examples
include

* the $f$ band on $P$ with $a=w$, $(b,c,d)=(R,-1,q)$,
  $x_0=u_0=0$, $a_0=0$, $a_1=N_+$,
* the $g$ band on $Q$ with $u_0=w_m$,
  $a=-p(w-w_m)$, $(b,c,d)=(S,p,1)$, $x_0=0$,
  $a_0=-(M_0)_+$, $a_1=0$, where the subscript denotes the
  upper endpoint,
* the first slab with $a=E(w-w_m)-\beta$,
  $(b,c,d)=(-1,-E,C)$, $x_0=0,u_0=w_m$,
  $a_0=0,a_1=H_+$.

Use the centered bands in (9), (10) with the upper bounds on the
widths $c_F,c_G$, reversing the last slab if needed. Only (12)
with denominator bounded away from zero uses this rule. For
small denominators use the elementary planes, fixed throughout
the integration. If the interval for $C$ is exactly zero, both
slab inequalities produce upper planes, so the lower bound defaults
to $y=-1$. This fallback is only for separate tests on degenerate
input. In the cover the intervals for $R,S$ retain positive width
since the contractions do not change them and a split requires at
least two integer units of width. Thus $S_+>0$, giving a positive
upper endpoint in $(S+Rp)/(1+pq)$. The additional intersection
with $S+Ep$ also retains a positive upper endpoint. Indeed if
$E_+<0$, then $E_+\ge R_+-S_-$ since $q_-\le1$ and the
reciprocal of $1+pq$ is at most one. Hence
$(S+Ep)_+\ge S_++E_+>0$ as $p_-\le1$. With $C_+>0$ and
$C_-\ge0$ the midpoint of $[-C]$ rounded down is strictly
negative. The separating plane $y=CX$ is the same on
both sides with one uncertain coefficient.

For either edge choose a plane $P_0$ for the midpoint coefficients,
rounded up on an upper wall and down on a lower wall. Write
$\delta a=a-a_m$, and likewise for the other coefficients. A
valid upper or lower plane in the original direction is
$$
 P_0+\frac{\delta a+\delta b(X-x_0)+\delta c(U-u_0)-
                                           \delta d P_0}{d}.   \tag{13}
$$
Indeed multiplication by $d$ leaves $d_mP_0$ and the three
numerator changes. The four scalar ratios multiplying
$1,X-x_0,U-u_0,-P_0$ have absolute values at most the respective
coefficient radii divided by $d_-$. Use them as four **common**
uncertainties throughout this band. There is no assertion of
independence. The two edges have different $P_0$ but use the
same ratios. A plane $a+b(X-x_0)+c(U-u_0)$ is rounded
coefficientwise in the nonnegative coordinates $1,X,U$.
The price of two units in the constant of a lower plane in
`init` covers both products rounded down before subtraction.

For a chosen upper and lower comparison the difference of (13)
in scaled coordinates has cell center $m+t$, with $m$ the
nominal difference and $t$ a linear form in the common
uncertainties. Bound $|t|\le v_0$ by adding the absolute
contributions of both planes. If both use the same band, only
the last term in (13) remains and its coefficient in the
difference is $-m$. Bound the sum of the absolute slopes by $r$,
using the nominal slope difference plus both slope error budgets.
For a plane with nominal slopes $s_1,s_2$ the latter budget is
$$
      \big(\operatorname{rad} b+\operatorname{rad} c+
           (|s_1|+|s_2|)\operatorname{rad} d\big)/d_- .
$$

The function $J(m+t,r)$ is convex in $t$. When $v_0>0$, use
upper values $l,h$ at $t=-v_0,v_0$. For
$$
                 k_0=\left\lfloor\frac{2048(h-l)}{8v_0}
                                                    \right\rfloor
$$
its secant is bounded above by
$$
                 h+\frac{4k_0}{2048}(t-v_0).                   \tag{14}
$$
Indeed this line agrees at $v_0$ and is at least $l$ at $-v_0$.
Use the exact linear rule on $m-v_0\ge r$, zero on $m+v_0\le-r$,
and the ordinary bound when $v_0=0$. The constant part of (14)
is rounded up immediately. Sum the coefficients of $t$ across
cells for each band **before** taking absolute values. For a
signed integer weight $k$ on one plane, record
$k(1,2i+1,2j+1,-2nP_0(\text{center}))$. If the resulting four
sums are $(a',b',c',d')$, the extra upper charge is
$$
 \frac4{2048}\left(
  2n|a'|\rho_a+|b'-2n x_0 a'|\rho_b+
  |c'-2n u_0 a'|\rho_c+|d'|\rho_d\right),
$$
where $\rho$ denotes the four radius bounds in (13).

### A bound for steep planes

The same comparison may use a fixed upper length $L_0$ times
the fraction of the cell where its plane difference is positive.
Use $c_F+c_G$ on $P$ and $1+C_+$ on $Q$. In separate arm tests
also take the bound $c_F$ or $c_G$ of the corresponding band.
This is allowed even if the chosen planes alone would admit a
longer interval.

Write $z=m+v_0$. For $-r<z\le0$ an upper fraction is
$(r+z)/(2r)$. Indeed a sum of two centered uniform variables
is symmetric with nonincreasing density on its positive half,
supported in $[-r,r]$. Its upper tail at $-z$ is at most the
uniform tail, also when one variable vanishes. If both vanish
the length is zero for this sign. For $z>0$ let $m_*$ be the
larger absolute nominal slope minus the total slope error budget.
If $0<z<m_*$ the density is bounded by $1/(2m_*)$ by conditioning
on the other coordinate. This gives $(m_*+z)/(2m_*)$ as an
upper fraction. Otherwise use one. The code uses this alternative
only for selected steep comparisons, with no contribution from
(14) for that comparison.

## Arithmetic and replay

[The shared arithmetic](gate_bounds.hpp) uses integer multiples
of $2^{-20}$. Intervals enclose the real coefficients, with
division rounded according to the signs. Square roots are checked
by integer inequalities. The program can use an arbitrary ordering
of the planes at a cell center to choose valid comparisons.
The cell charges are in units of four times scaled mean length.
Divide the sum by $8n^3$ to get the volume bound, or by
$8n^3\,2^{20}$ for the raw integer sum. Early exit above the
target only abandons a test. To certify a volume at most $v$ the
program uses the target rounded down.

The search bisects closed intervals at their integer midpoint
and includes that point on both sides. In the first cover a box
may also finish by inclusion in the ranges (6) in search 3.
In the second cover the initial partitions of $(q,R,S,w)$ have
$8,4,4,4$ equal intervals respectively. At the insertion of (9)
all four quadrants are visited. Width weights, grid sizes and
the insertion depth only affect efficiency. An unresolved box
aborts the run. Zero worker threads selects only the first cover.

```sh
clang++ -std=c++20 -O3 -pthread -fsanitize=undefined \
  -fno-sanitize-recover=all pinched_gate_check.cpp -o /tmp/pinched_gate
/tmp/pinched_gate 3 > /tmp/pinched_gate.log
awk '/^(part |closed )/' /tmp/pinched_gate.log | LC_ALL=C sort | shasum -a 256
```

The three searches of the first cover visited respectively
8,850, 154,288 and 1,007,464 boxes with maximum depths 30, 43
and 48. The second cover closed all 512 parts in 4,024,907,860
boxes with maximum depth 66. The sorted part lines and summary
have SHA-256
`1578b8c58cf6b24578bb4ce0b385bf871a5e366fdcad419752ecefc9e854b55b`.
The largest part, numbered 386 starting at zero, took 1,137,668,617
boxes. The order of the part lines before sorting depends on the
worker schedule.

The first counts above come from the version in this directory.
The first complete run of the second cover used four workers
and preceded the initialization change for the degenerate input
discussed after (12). The paragraph there explains why the missing
lower plane cannot occur in that cover. That run also used a
further test in search 2 of the first cover. The searches do not
pass any computed data to the second cover. The ranges used there
are fixed in the source. A separate run with undefined-behavior
sanitization on the version in this directory stopped before the
second cover finished. The complete count and digest above refer
to the earlier run.

[PinchedGate.lean](PinchedGate.lean) proves scalar steps
in (2), (3), (5), (7), (8), (13) and (14). The finite covers
and the passage problem are outside those Lean statements.

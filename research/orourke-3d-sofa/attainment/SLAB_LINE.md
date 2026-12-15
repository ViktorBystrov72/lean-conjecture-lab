# A line limit of the moving normals

We analyze the case in which a magnification of the entire local
family of used normals lies on a line. This allows many disjoint
pieces at each finite stage. The centers of the two moving faces
may move at a nonzero rate. The argument treats finite changes in
the magnified problem before taking a second variation.

## Statement

Use a relaxed maximizer with the
[isolated slab hypotheses](MOVING_SLABS.md#the-local-assumptions).
At a normal in that patch assume that the exposed faces on both
sides are singletons and all fixed tests are strict there. We work
in charts tending to this one, taking unit vectors $N_j$ tending to
the given normal with perpendicular axes $T_j,U_j$ tending to
an orthonormal basis in the tangent plane. Write $H=\operatorname{conv}B$.
On the two sides use $H,-H$, respectively. Take origins $P_j,Q_j$
tending to the two contacts on these hulls, with $P_j+Q_j=N_j$.
For $h=h_j\downarrow0$, the upper material coordinates on the
first side are
$$
          P_j+h(XT_j+YU_j)+h^2 Z N_j ,
$$
and likewise with $Q_j$ on the second. The supports $C_j,D_j$
are the maxima of $Z+xX+tY$ there. In slope coordinates $q=(x,t)$
the unnormalized direction is $N_j+h(xT_j+tU_j)$. Thus the width
bound at used slopes $W_j$ is
$$
          C_j+D_j\le w_j(q)=\frac{\sqrt{1+h^2 |q|^2}-1}{h^2}.
$$

Assume that $C_j,D_j$ converge locally uniformly to finite convex
functions $C,D$ on the plane. Suppose that **every bounded sequence
of used slopes has all its limit points on $x=0$**. Let
$M_C,M_D$ denote the two Alexandrov measures of the limits.

**Theorem.** $M_C=M_D=\mu$. If the support of $\mu$ is unbounded
in both directions on the line, these hypotheses are impossible.
In particular, if
$$
             C(0,t)+D(0,t)=t^2/2 \qquad(t\in\mathbb R),           \tag{1}
$$
then $\mu=0$ and each support is a function of a single linear
coordinate plus an affine function. In this last conclusion no
convergence rate or positive lower bound on the face lengths is
assumed.

The statement does not exclude limits with a finite endpoint of
the pressure range in the absence of (1). A separate argument
below excludes a nonzero **compactly supported** limit, without
(1).

## The projected areas

For bounded sets of rescaled slopes, both whole hull faces are
free material for all large $j$. Indeed they tend uniformly to
the singleton contacts. In a small neighborhood the hull lies
in all moving half-spaces, every fixed test is strict, and the
material coincides with this local intersection by
[attachment](MOVING_SLABS.md#local-changes-preserve-the-material-component).
An outward normal at a regular point here is supplied by a moving
plane. Its slope is used. Therefore on compact sets of slopes the
area and first moment equations for the rescaled supports read
$$
 \begin{split}
 M_{C_j}=M_{D_j}&=\mu_j,\qquad
 C_j+D_j=w_j\quad\mu_j\text{-almost everywhere},\\
 \mathbb E_q (X,Y)_C+\mathbb E_q (X,Y)_D&=\nabla w_j(q)
                                      \quad\mu_j\text{-almost everywhere}.
 \end{split}                                                     \tag{2}
$$
Here the area normalization divides projected material area by
$h^2$, and the sum of the two horizontal origins is zero.

Both the areas and their marked versions, retaining $(X,Y)$,
converge weakly on compactly supported tests to the corresponding
laws of $C,D$. To see this, minimize
$u_j(q)-q\cdot(X,Y)$ in a closed disk with the test supported over
its interior. The minimizer of the limiting problem is unique at
almost every material coordinate by differentiability of the
conjugate on the disk. Uniform convergence gives convergence of
the minimizers there. Only bounded material coordinates contribute
by the local subgradient bounds. This proves the assertion by
integration. In particular the two measures agree and are carried
by the line. Putting $w=|q|^2/2$, we have $C+D=w$ on their support
and the conditional mean equation with right side $q$ almost
everywhere for $\mu$.

There is no atom. At an atom each projected face has positive
area and its conditional mean is its planar centroid. Each mean
lies in the interior of the corresponding convex face. Their sum
is $q$, so the support inequalities give
$C+D>w$ on a small punctured disk about $q$. On the other hand,
$q$ is a limit of used slopes and is approached in the limiting
allowed set from every sufficiently small positive distance.
Indeed, choose $q_j\in W_j$ converging to $q$ by (2), and take
a closed disk centered at $q$ of any fixed small radius.
The connected component through the corresponding pose above the
disk must reach its rim by
[boundary bumping](MOVING_SLABS.md#two-geometric-facts-about-the-conditional-samples).
The disk in physical slope units is in the isolated patch, missing
the marks and the other label. Extract a limit point on the rim
and use local uniform convergence. This is a contradiction.

## Classification for a nonzero common area

For $u=C$ or $D$ consider the conjugate $u^*$, and write $\mathcal D$
for the interior of its finite domain. If $\mu\ne0$ this is nonempty.
At almost every point of $\mathcal D$, $\nabla u^*$ lies on $x=0$
by the support of the area law, using an exhaustion by disks.
Thus
$$
  u^*(X,Y)=\psi(Y),\qquad
  \mathcal D=\{Y\in J,\quad l(Y)<X<r(Y)\}.                        \tag{3}
$$
Indeed use absolute continuity on compact subintervals of almost
every horizontal line, then continuity in the open convex domain.
The interval $J$ is open, $l$ is convex and $r$ concave.
Both endpoints are finite at interior $Y$, by the inequalities
$u^*(X,Y)\ge\pm X-u(\pm1,0)$. The width $L=r-l$ is positive
and concave. The function $\psi$ is finite convex on $J$.
The values on this open domain suffice for conjugating back,
by approximation along segments to interior points and lower
semicontinuity.

The measure $\mu$ on the line is the image of $L(Y)\,dY$ by
$\psi'(Y)$, defined almost everywhere. There can be no affine
subinterval of $\psi$ by absence of atoms. In particular
$c(t)=u(0,t)$ is differentiable. Two distinct maximizing heights
would force an affine interval, by conjugacy and (3), also if
one of them were a finite endpoint of $J$. More explicitly a
finite boundary value of $u^*$ is its limit along segments from
the interior, so it gives the one-sided limit of $\psi$ at an
endpoint. At an interior height the function is constant on
the closed horizontal section. Maximizers exist by finiteness
of $u$ on the plane. Hence the entire projected face at $(0,t)$
has $Y=c'(t)$, and
$$
           \mu((a,b))=\int_{c'(a)}^{c'(b)} L(Y)\,dY .             \tag{4}
$$
This follows from the increasing derivative relation between
$\psi$ and $c$, with single heights immaterial. For example
$\psi'(Y)<a$ implies $Y\le c'(a)$, and $Y<c'(a)$ implies
$\psi'(Y)\le a$. Equalities in slope carry zero area.
The extreme limits of $c'$ are the endpoints of $J$ by the
support inequalities at every interior height.

Use $c(t)=C(0,t)$ and $d(t)=D(0,t)$ from now on. By (4) both
functions are affine on any interval of zero measure. At every
point in the support of $\mu$,
$$
                c+d=t^2/2,\qquad c'+d'=t .
$$
The derivative statement follows by (2) and continuity.
Consequently no bounded gap can separate two points of the support,
since $c'+d'$ would be constant across the gap. The support is
a nondegenerate closed interval, possibly unbounded. Under (1)
it must be the whole line.

Suppose now the support extends to infinity in both directions.
At either end at least one of the two height intervals is unbounded,
since $c'+d'=t$. Its width function is positive concave, hence
bounded below away from zero along that tail. Its area in that
tail is infinite. A finite height endpoint on the other side
would give finite area there by (4), since a tangent majorant
bounds a concave width near a finite endpoint. So **both**
intervals $J$ are the whole line. Each positive concave width
is constant, and then both endpoint functions are affine.
Write the constant widths as $L_C,L_D>0$. By (4)
$$
     c'(t)=a t+b,\qquad d'(t)=(1-a)t-b,\qquad
     a=\frac{L_D}{L_C+L_D}\in(0,1).
$$
At any $t$ the projected contact intervals have these heights.
Their midpoint abscissas are opposite by (2), since the
conditional laws are uniform in $X$ by (3) and the strictly
positive constant height derivatives. Write the two midpoints as
$m(t)=k t+m_0$ and $-m(t)$. No bound on $k$ is required.

## A finite variation in the line limit

Here are details justifying passage of **finite** changes to
the limit. They also apply when the support of $\mu$ is bounded.
Choose smooth compactly supported functions $v(t),f(t)$ and a
nonnegative smooth cutoff $\chi$ equal to one on their supports,
also compactly supported. At the used labels near $x=0$ move
$x$ to $x+e v(t)$ and add to the prescribed constants the quantities
$$
       e f(t)+e^2 v(t)^2/4,\qquad -e f(t)-e^2\delta\chi(t)        \tag{5}
$$
on the two sides, respectively. First fix $\delta>0$ and
$0<|e|<1$. For large $j$ this satisfies the width condition.
Indeed $(w_j)_{xx}\to1$ on compact sets and $(w_j)_x\to0$
uniformly on the affected labels. The negative term absorbs
the linear error for this fixed $e$. Use (5) for $|x|\le1$,
no change for $|x|\ge 2$. In the intervening strip there are
no used labels on the compact $t$ range in question for large $j$.
This gives a continuous transport on the old trace, using the
old signs and free angles as in the
[slab variation](MOVING_SLABS.md#proof-of-the-first-variation).
It changes the physical coefficients by $o(1)$, preserves the marks
and leaves the planar gates strict at transported poses.

Write $v_i=v$ on both sides, $f_C=f$, $f_D=-f$,
$b_C=v^2/4$, $b_D=-\delta\chi$. For side $u$ define
$$
        R_e(X,Y)=\inf_{s\in\mathbb R}
          \{u(0,s)-sY+e(f_i(s)-Xv(s))+e^2 b_i(s)\}.              \tag{6}
$$
On $\mathcal D$ the old scaled roof is $R_0=-\psi(Y)$ by (3).
The volume comparison gives
$$
               \sum_{i=C,D}\int_{\mathcal D_i}
                                 (R_e-R_0)\,dX\,dY\le0.          \tag{7}
$$
The integration uses each side's own domain.

To prove (7), first observe that every lost old point on either
side lies in a bounded box of **scaled** coordinates. It violates
a moved inequality. Its horizontal coordinates are bounded by
comparison with the old true supports one unit to either side
of that new slope in each coordinate, using local uniform bounds.
The violating bound and the old support there then bound $Z$ on
both sides. All limits of these points satisfy the old inequalities
at every finite slope, hence their projections are in the closed
domain of $u^*$. The boundary of that domain has zero area.
The two physical boxes are disjoint.

For $\xi=(X,Y)$ in the interior, $u(q)-q\cdot\xi$ grows at
least linearly, by testing against a small closed disk about $\xi$
in $\mathcal D$. The lower bound can be made uniform on a smaller
disk of $\xi$'s. It persists with half the positive rate and a larger
additive constant for $u_j$. Indeed use local uniform convergence
on a sufficiently large fixed circle and at the origin, then use
convexity outwards along each radius. Minimizing slopes stay bounded
and the old roof converges to $R_0$, uniformly on this smaller disk.
Each old graph point is in the appropriate hull. A minimizing
slope makes $\xi$ a subgradient, and the whole subgradient is the
projection of the exposed face. These graph points are material
by the local identification near the limiting singleton.

For clarity, even a competing normal perpendicular to $N_j$ can be
controlled. At the old graph point over $\xi$ the slack of a unit
supporting plane with tangential projection of length $\gamma$ is
at least
$$
                  r h\gamma-Kh^2 .
$$
Test at the old graph point a fixed scaled distance $r>0$ in
the projected direction, using the uniform roof bound on the disk.
Thus normals with $\gamma$ bounded away from zero have room for
any fixed bounded scaled height change. Normals close to $-N_j$
have uniform positive physical margin by the positive width of
$H$ and convergence to the top contact. This covers every unchanged
plane with nonpositive $N_j$ component. The changed opposite planes
also have a strict margin by convergence. No uniqueness of the
supporting normal is needed.

Now on the same fiber every fixed bounded scaled height strictly
below $R_e$ is feasible for large $j$. For positive-facing moving
planes with unbounded slopes use the uniform linear lower bound
above, since changes have bounded slope support. Every bounded
sequence of the remaining slopes has limits on the line. Formula
(6) ensures feasibility there with a strict margin, including for
unchanged slopes. All fixed tests are strict near the two contacts.
The conclusions are uniform away from equality on compact subsets
of $\mathcal D$. A bounded height below both $R_0$ and $R_e$ gives
a surviving material point by the same reasoning at $e=0$.
The new vertical segment from there to just below $R_e$ attaches to
the survivors, since the moving tests are half-spaces on this side.
The [component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
retains all survivors and these additions in a single component.

The volume factor is $h^4$. Divide by this factor and take lower
limits of gains by exhaustion of the two open domains. For losses,
use the bounded box above, the null boundary and the upper limit
$(R_0-R_e)_+$ on each interior fiber. Equivalently one can apply
Fatou's lemma to the added indicators and its bounded reverse to
the lost indicators in the box. The limiting roofs are finite
and continuous on the open domains, by (6) and local coercivity.
The negative part is integrable. Indeed if $R_e<R_0$, some slope
in the fixed compact range improves the old minimum. Testing the
old roof one unit to either side of the corresponding new slope
bounds both $X,Y$ exactly as in the loss argument. Thus (7)
follows from maximality, with $e,\delta$ fixed in this passage
to the limit.

## An instability for any speed of the midpoints

In the case of unbounded support in both directions, $R_0$ is
quadratic in $Y$ and the minimizer in (6) at $e=0$ is unique.
On one side write $a_i=a,1-a$ respectively, $Y=c_i'(t)$.
The second-order change at fixed $X,Y$ is
$$
 R_e-R_0
   = e(f_i(t)-Xv(t))+
     e^2\left(b_i(t)-\frac{(f_i'(t)-Xv'(t))^2}{2a_i}\right)
       +o(e^2).
$$
The expansion is uniform on compact material sets by the
quadratic objective, and the change is supported in a common
bounded set for small $e$. Indeed testing the infimum against
the old minimizer gives a quadratic cost in the distance to
the fixed support, whereas $|X|$ grows at most linearly in $|Y|$
on the strip. Integrate with $dY=a_i\,dt$, add the two signs
of $e$ in (7), and let $\delta\downarrow0$. We obtain
$$
  \frac{a L_C}{2}\int v^2
     \ \le\ \int \left[(L_C+L_D)(f'-m v')^2
                    +\frac{L_C^3+L_D^3}{12}(v')^2\right]dt .     \tag{8}
$$
The variance term uses $\int_{-L/2}^{L/2} X^2\,dX=L^3/12$.
Choose any nonzero smooth compactly supported $v$ of integral
zero. Then $f'=m v'$ has a smooth compactly supported primitive
since $m$ is affine. Replacing $v(t)$ by $v(t/R)$ and choosing
the primitive anew, the left side grows as $R$ and the right
side tends to zero as $1/R$. This contradicts (8).

If $\mu=0$, the interior of each conjugate domain is empty.
Indeed every interior point has a subgradient for the conjugate
and would be covered by the area calculation on an exhaustion.
A convex set with empty interior in the plane lies on a line,
which gives the claimed cylindrical form by conjugacy.

## A bounded interval cannot carry the area

Suppose $\mu\ne0$ has support $[a,b]$ with both endpoints finite.
The functions $c,d$ are affine to the left of $a$ and to the right
of $b$. Their limiting derivatives give finite endpoints $Y_-,Y_+$
of the respective intervals $J$. The open domains $\mathcal D_i$
are bounded. In fact on a bounded height interval the convex $l$
has a finite affine minorant and the concave $r$ a finite affine
majorant. Both areas equal the same finite mass $M>0$ by (4).

Set $f=0$, $0<\delta<1/8$ and take $0\le v\le1$ equal to one on
$[a-T,b+T]$, with smooth compact support and $0\le\chi\le1$ as
in (5). For each interior fiber, an old minimizing slope lies in
$[a,b]$. On the plateau of $v$, the change of the objective in
(6) is independent of the slope and equals
$$
                    -eX+e^2 b_i,\qquad
                   b_C=1/4,\quad b_D=-\delta .
$$
A slope outside the plateau has old excess at least
$T\min(Y-Y_-,Y_+-Y)$ by the linear tails. Its perturbation can
improve on the plateau change by at most $K|e|$ with $K$ independent
of $T$ for $|e|\le1$, since $X$ is bounded. Any loss from taking
the infimum instead of using the plateau value is therefore
confined to end strips of total height at most $2K|e|/T$.
Its integral on either side is at most $K'e^2/T$ with a constant
independent of $T$.

Adding (7) for $e$ and $-e$ now gives
$2(1/4-\delta)M\le4K'/T$, impossible for large $T$.
Combined with the interval classification and (8), this leaves
only the possibility of a ray for the support of a nonzero measure.

# An energy estimate at an edge of a normal cone

Use the [straight vertex setting](STRAIGHT_VERTEX.md), after centering
the chart at an interior direction of the arc. Write $P=0$ for the
constant contact, $(X,Y,z)$ for material coordinates in the convex hull
$H$, and $(s,t,1)$ for the non-unit normal. The arc uses $(s,0)$
on an open interval $I$ containing zero, with $|s|<1/2$. The
separated approach is from $t>0$. In particular the actual lower
contacts are $-(s,0,1)/w_0(s)$, where $w_0(s)=\sqrt{1+s^2}$.
Use $C,D$ for the two non-unit supports as before.

**Theorem.** Take any compact subinterval $K\subset I$. In every
neighborhood of the vertex there is a set of **positive surface area**
of regular points of $H$ with outward unit normal $m$ such that
$$
                 m_Y>0,\qquad
        m\notin\{(s,t,1)/\sqrt{1+s^2+t^2}:s\in K,\ t>0\}.        \tag{1}
$$
In particular it does not suffice for all positive tilts generating
the surface near the vertex to stay over a compact part of the arc.
There is no restriction here on regular normals with $m_Y\le0$.

The proof uses the mean of the upper contacts conditioned on the
supporting plane. It gives control of the variation between scales
even though area in a strip of normal directions can tend to zero.
We first give the estimates on the rescaled graph and then prove
uniqueness of its limit.

## The graph at positive heights

Suppose the conclusion fails. We may work outside a fixed surface-null
set of regular points, including the exceptions to (1)'s negation in
a neighborhood of zero. Enlarge $K$ slightly inside $I$ if necessary.
At the vertex all supporting normals have $m_Y\le0$. Indeed a
positive component would put a supporting normal above the arc by
taking a small positive combination with an interior arc normal.
This would make $C(s,t)=0$ on a vertical interval of positive
heights at some $s\in I$. The estimate $D-w_0=O(t^{8/3})$ would
make that interval allowed near zero, contradicting separation.
Here one can instead combine the positive normal with two bracketing
arc normals to keep the horizontal slope fixed.

Every unit support at zero with $m_Y=0$ has $m_z>0$, by testing on
both sides of zero on the lower contact arc. Consequently the
supporting slopes $(s,0)$ at zero form a compact interval $[a,b]$
containing $I$. Write
$$
      A(\rho)=\max(a\rho,b\rho),\qquad
      \gamma(s)=1/(2w_0(s)),\qquad H_0(s)=w_0(s)/2 .
$$
All regular normals with positive $Y$ component at points tending
to the vertex tend in distance to this horizontal edge. Under the
contrary assumption their slopes stay in $K$ and $t\to0$.
Near the vertex the hull agrees with the material and all fixed
tests are strict. At almost every such point the normal is therefore
a moving plane with the [paired area law](MOVING_SLABS.md).
For small positive $t$ and $s\in K$, all upper face points at
that slope are near zero. Indeed $C\ge0$ and the horizontal
supports give
$$
             C(s,t)\le tY-c|X|                                  \tag{2}
$$
on the face for a uniform $c>0$. In a limit $Y\ge0$, and the
positive allowed approach over the limiting base slope, tested with
the selected lower contact, implies $Y\le0$. Now $X=z=0$ as well.

At almost every positive label of the upper area measure in this
patch, writing $\bar Y$ for its upper conditional mean, we have
$$
 \begin{aligned}
 C(s,t)&=\gamma(s)t^2+O(t^{8/3}),\\
 \bar Y&=t/w_0(s)+O(t^{5/3}),\\
 c_1 t\le Y&\le C_1t,\qquad |X|\le C_1 t^2 .                     \tag{3}
 \end{aligned}
$$
The first two lines follow from unit width, the mean identity and
[the opposite support estimate](STRAIGHT_VERTEX.md).
For the last line use (2) and the
[full-face conditional bound](FIXED_VERTEX.md#a-pointwise-version-on-full-faces).
It applies because the entire upper face is near zero. The last
line holds on the entire face at those labels. Throughout we
can omit the regular points over the exceptional labels. All
surface and projected area null sets in this neighborhood of
directions are equivalent, since $m_z$ is bounded away from zero.

Put $Y=e^y$ and $X=\rho Y^2$. For bounded $\rho$ and sufficiently
negative $y$ there is an upper graph
$$
                   z=-Y^2 g(\rho,y).
$$
In particular the vertical line meets the interior of the hull.
To see this, take $z=-L Y^2$ for a sufficiently large constant
depending on the bound on $|\rho|$. Use the closed family of
supports obtained from regular surface points outside the exceptional
set. They define $H$ by the
[normal cone observation](SECOND_PLANES.md#every-neighborhood-receives-area).
If such points failed to be interior along a sequence, some defining
planes would have normalized gaps at most $o(Y^2)$ at the test points.
Their limiting normals support at zero and have $m_Y\ge0$, hence
$m_Y=0,\ m_z>0$. For $t\le0$ they have $C\ge0$, giving a gap at
least $(L-O(1))Y^2$ in chart units. For $t>0$ one needs (3) on
the **planes** in this argument. A regular plane from a point
farther away may also pass close to the vertex. In a sufficiently
small neighborhood of the vertex use only regular planes based in
the original strict neighborhood, as justified in the next paragraph.
Then $C\ge c_2 t^2$, and
$tY-c_2 t^2\le Y^2/(4c_2)$ gives the same contradiction for large
$L$.

For this local use of regular planes, graph the boundary near zero
using the direction to a fixed interior ball as inward vertical
axis. In a small box the hull is the epigraph of a convex
Lipschitz function. The supporting planes at differentiability
points outside any base-null set determine this graph locally,
by taking limits from a dense set of such points. This also gives
the asserted test for being interior in the smaller box. We use
this restricted family below.

We have $A(\rho)\le g(\rho,y)\le L$. The function $g$ is convex
in $\rho$ and uniformly Lipschitz in $(\rho,y)$ on each bounded
$\rho$ interval for all sufficiently negative $y$. In fact it is
a supremum of expressions
$$
                   s\rho+t/Y-C(s,t)/Y^2.                        \tag{4}
$$
Only normals close to the horizontal edge can be active, by the
argument with the test points. Take these in a fixed small closed
neighborhood where the chart is bounded. For active planes with
$t>0$ use (3), and for $t\le0$ use $C\ge0$ to see that $|t|/Y$
and $C/Y^2$ are bounded. These estimates give the Lipschitz bound
by comparison of active expressions at two nearby arguments.
The formulas at almost every point are
$$
                  g_\rho=s,\qquad
                  g_y=2C(s,t)/Y^2-t/Y.                         \tag{5}
$$

We record the contribution $A_y(\rho)$ from $t\le0$. Use (4)
with the above local family restricted to a fixed bounded closed
chart about the edge, and include the horizontal edge itself.
Then $g\ge A_y\ge A$, $A_y$ increases with $y$, and
$A_y\to A$ uniformly on bounded intervals as $y\to-\infty$.
Indeed relevant normals approach the edge. At almost every
point with $t\le0$ one has $g=A_y$ and $g_y\ge0$.
We will also use a bound on the dependence of $A_y$ on $y$.
For $\rho$ in a compact interval not containing zero, and $y$
sufficiently negative, the local Lipschitz constant in $y$ at
fixed $\rho$ is bounded by an integrable bounded function of
$y$ independent of $\rho$. Indeed each active expression has
nonnegative derivative at most
$$
 \frac{2}{1-e^{-1}}\big(A_{y+1}(\rho)-A_y(\rho)\big)
$$
by (4). The same bound applies to one-sided slopes by compactness.
For $r=|\rho|$ bounded above and away from zero, $A_y(\rho)/r$
lies between $A_{y-d}(\operatorname{sign}\rho)$ and
$A_{y+d}(\operatorname{sign}\rho)$ for fixed large $d$, by
comparing the two nonpositive terms in (4). Thus the displayed
difference is bounded by a constant times the increment of one
bounded monotone function over a fixed length interval of $y$.
Such increments are integrable on a negative half-line.

## An identity and a signed estimate

Fix $R$ so large that $|\rho|<R-1$ for **all** the upper samples
in (3), including the whole of each conditional face. This is
possible by (3). Increase it also so that $s\rho+H_0(s)<A(\rho)$
for every $s\in K$ when $|\rho|\ge R-1$. Work on $[-R,R]$.
At positive labels, put $h=t/w_0(s)$. Equations (3) and (5) give
$$
 \begin{aligned}
 g_y&=t(\bar Y-Y)/Y^2+O(Y^{2/3}),\\
 g&=s\rho+H_0(s)- (t/Y-w_0(s))^2/(2w_0(s))+O(Y^{2/3}).
 \end{aligned}                                                   \tag{6}
$$
In particular, with $L_s(\rho)=s\rho+H_0(s)$,
$$
             |g-L_s|\le C_3(|g_y|^2+e^{2y/3}) .                 \tag{7}
$$
Use $t/Y$ bounded above and away from zero and the estimate on
$\bar Y-h$. The projected area element is $dX\,dY=Y^3 d\rho\,dy$.

We claim
$$
              \int_{-\infty}^{y_0}\int_{-R}^R |g_y|^2
                            \,d\rho\,dy<\infty                   \tag{8}
$$
for sufficiently negative $y_0$. Integrate $g_y$ over $u<y<v\le y_0$.
The result is bounded in absolute value independently of $u,v$,
by integrating first in $y$. In the positive-label part take
whole conditional faces with $\log t\in[u+d_0,v-d_0]$, where
$d_0$ bounds $|\log(Y/t)|$ in (3). The omitted positive samples
are within $2d_0$ of the two ends and give a bounded error.
This use of full conditional faces is legitimate by the choice
of $R$ and the uniform convergence of the faces to zero.
In projected area the first term of (6) on a whole face has
conditional integral
$$
 \mathbb E_{s,t}\big[t(\bar Y-Y)Y^{-5}\big]
  =\mathbb E_{s,t}\big[t(\bar Y-Y)(Y^{-5}-\bar Y^{-5})\big].      \tag{9}
$$
By (3) and the mean value theorem the integrand on the right
is bounded above and below by positive constants times
$(t(\bar Y-Y)/Y^2)^2Y^{-3}$. All errors from (6) in the
$(\rho,y)$ integral are integrable at $-\infty$. In the
nonpositive-label part $g_y\ge0$ and $g_y^2\le C_4 g_y$.
This proves (8) and also integrability of $g_y$ on that last
part.

We need the following signed consequence, with $s=g_\rho$.
For any measurable $\eta$ bounded by one and any absolutely
continuous $\phi$ on $[u,v]$ with $|\phi|$ and
$\|\phi'\|_{L^2[u,v]}$ bounded by a fixed constant,
$$
 \int_u^v\phi(y)\int_{-R}^R \eta(s)g_y\,d\rho\,dy=o(1)
                      \qquad (u<v\longrightarrow-\infty).       \tag{10}
$$
The estimate is uniform in $u$ and these tests. The two end
strips now have integral tending to zero by (8). On complete
faces use $\phi(\log t)$ instead of $\phi(y)$ and apply the
upper bound in (9), (8) and the integrable errors. The error
of changing $\phi$ is bounded by Cauchy–Schwarz using (8) and
$$
 |\phi(y)-\phi(\log t)|^2
   \le d_0\int_{y-d_0}^{y+d_0}|\phi'(v')|^2\,dv',
$$
extending $\phi$ constantly off the interval. The integral of
this bound over the strip is uniformly bounded by Fubini.
The factor $\eta(s)$ is constant on each conditional face.
This proves (10).

## Possible limits

The functions $g(\cdot,y)$ have a compact connected set of
subsequential limits in the uniform norm as $y\to-\infty$.
Indeed it is the intersection of the nested compact connected
closures of continuous half-line images, using equicontinuity.
Their integrals over $[-R,R]$ have a common limit by (10)
with both tests constant.

Every limit $G$ is the maximum of $A$ and **at most two**
lines $L_s$ for $s\in K$. To prove this, put
$$
                  e(y)=e^{2y/3}+\int_{-R}^R |g_y|^2\,d\rho .
$$
In taking a limit we may use good slices with $e(y)\to0$.
Indeed any slice sufficiently far out the negative half-line
can be replaced by such a slice within distance one, by (8)
and Fubini. The $L^2$ difference of the two graphs tends to
zero by integration of $g_y$, hence so does the uniform
difference by the Lipschitz bound. Pass to a subsequence
with $g_y\to0$ almost everywhere on those slices.

At almost every $\rho$ with $G>A$, the label is eventually
positive and the slopes converge to $G'(\rho)$ by convexity.
Equation (7) gives $G=L_{G'(\rho)}$ there, so that line
supports $G$ from below throughout. The supremum of the
resulting lines and $A$ gives $G$ everywhere by continuity.
Since $s\mapsto H_0(s)$ is strictly convex, the two extreme
slopes alone suffice, taking limits in the compact set $K$.

If there are no limits with two distinct lines, the common
integral determines at most two possible graphs. Indeed the
excess over $A$ for a single line has integral
$$
      \tfrac12 H_0(s)^2\left(\frac1{s-a}+\frac1{b-s}\right)
       =\frac{(1+s^2)(b-a)}{8(s-a)(b-s)} .                       \tag{11}
$$
This follows by the areas of two triangles. A specified
positive integral gives a nonzero quadratic equation, and a
zero integral gives the baseline alone. Connectedness implies
uniqueness in this case.

## Controlling two distinct lines

Suppose a limit is
$$
                       G_*=\max(A,L_p,L_q),\qquad p<q .
$$
Both lines are active on intervals of positive length. In fact
their intersection is at
$$
           r_*=-\frac{H_0(q)-H_0(p)}{q-p}.
$$
If the intersection were on or below $A$, at most one line
could be active with positive length, so in that case we
would use the single-line representation. Here we consider
a limit requiring two lines. On the entire active interval of
$L_p$ we have $\rho+H_0'(p)\le r_*+H_0'(p)<0$, with the
reverse strict sign on the active interval of $L_q$.
This strict separation uses $H_0''>0$.

Consider an interval of sufficiently negative times on which
the graph stays in a small fixed uniform neighborhood of $G_*$.
We prove that, as the interval moves to $-\infty$, the two
slopes measured on fixed inner subintervals have arbitrarily
small total **displacement** over that interval. The length of
the time interval need not be bounded.

Choose closed intervals $E_p,E_q$ of positive length strictly
inside the respective active intervals. Define $\sigma_p(y)$
near $p$ and $\sigma_q(y)$ near $q$ by
$$
          \int_{E_i} g(\rho,y)\,d\rho=\int_{E_i} L_{\sigma_i(y)}
                 (\rho)\,d\rho,\qquad i=p,q .
$$
The strict signs just proved give unique solutions using the
local inverses. They are Lipschitz with
$|\sigma_i'|^2\le C_5 e(y)$ almost everywhere. Use a small
fixed $\delta>0$ and set
$$
                 U_i(y)=\{\rho:|g_\rho(\rho,y)-i|<\delta\}.
$$
Ignore null sets where a derivative is undefined. By convexity
these are intervals up to null sets. They contain $E_i$ and
lie in small extensions of the two old active intervals.
To check this, bracket $g_\rho$ by secants at fixed interior
points of each of the four affine pieces of $G_*$, close to
the ends when necessary. The four limiting slopes are
$a,p,q,b$. Choose $\delta$ small and then the uniform
neighborhood sufficiently small. We may keep the strict
signs of $\rho+H_0'(s)$ with a uniform margin throughout
these extensions when $|s-i|\le 2\delta$, and arrange
$|\sigma_i-i|<\delta/4$.

At almost every point of $U_i$ we have $t>0$. Otherwise (4)
would give $g\le s\rho<A(\rho)$ for $\rho\ne0$. With
$D_i=g-L_{\sigma_i}$, equation (7) and the strict sign give
$$
           |\partial_\rho D_i|=|s-\sigma_i|
              \le C_6\big(|D_i|+|g_y|^2+e^{2y/3}\big)
              \quad\text{on }U_i.
$$
Since $D_i$ has zero average on $E_i$ it has a zero there.
Integration in both directions, or Gronwall's inequality, gives
$$
       \sup_{U_i}|D_i|+\int_{U_i}|\partial_\rho D_i|\,d\rho
                                           \le C_7 e(y).        \tag{12}
$$
In particular a supporting line taken at a point of $E_i$
where the derivative error has at most its average size gives
$g\ge L_{\sigma_i}-C_8 e(y)$ on the full interval.

For each $i$ let $V_i(y)$ be its interval of dominance in
$$
                       \max(A_y,L_{\sigma_p},L_{\sigma_q}).
$$
The inner boundary is the intersection of the two lines,
and the outer boundaries are near the original left and right
intersections with $A$, strictly away from $\rho=0$. They are
simple intersections, with a fixed gap in slopes. Indeed
$A_y\to A$ uniformly and convexity confines all slopes
near those outer intersections to small neighborhoods of
$a,b$, respectively. These intervals contain $E_i$ and
are in the same small extensions used for $U_i$.

We claim the symmetric differences satisfy
$$
             |U_i\mathbin{\triangle} V_i|\le C_9 e(y),\qquad
                  \sup_{V_i}|D_i|\le C_{10} e(y).                \tag{13}
$$
Here and below such estimates need only hold for almost
every slice. By (12) and the global lower bounds on $g$
by $A_y$ and both lines up to the indicated error, any
point of $U_i$ outside $V_i$ lies within $O(e(y))$ of
its boundary, by the slope gaps. For the other direction
consider $V_i$ outside both $U_p,U_q$. If $g=A_y$ there,
the same argument applies. Otherwise the slope is in $K$.
Slopes between $p+\delta$ and $q-\delta$ are impossible for
small $e(y)$, since $L_s$ is then uniformly strictly below
$\max(L_{\sigma_p},L_{\sigma_q})$ by strict convexity, whereas
$g\le L_s+O(e^{2y/3})$ by (6).
For $i=p$ any remaining slopes must be at most $p-\delta$,
by monotonicity and the values on $E_q$. On $V_p$ the values
of $L_s$ at these slopes exceed $L_{\sigma_p}$ by a fixed
positive amount, by the sign of $\rho+H_0'(\sigma_p)$ and
convexity in $s$. Thus $|g-L_s|$ is bounded below there,
after choosing the original uniform neighborhood small
enough. Indeed $g$ is close to $G_*$ and the new dominant
line is also close to $G_*$ on $V_p$. By (7) this costs
at most $O(e(y))$ in length. On $V_q$ the remaining slopes
are at least $q+\delta$ and the same argument uses the
opposite derivative sign. The part of $V_i$ in the other
$U$ is already bounded by the first direction of (13).
For $e(y)$ bounded below the length estimate is automatic.
Finally the uniform Lipschitz bound in $\rho$ extends (12)
over the missing lengths, proving (13).

Write $l_i,r_i$ for the endpoints of $V_i$ and put
$$
       J_i(y)=\int_{V_i(y)}(\rho+H_0'(\sigma_i(y)))\,d\rho,
              \qquad F_i(y)=\int_{V_i(y)} D_i(\rho,y)\,d\rho .
$$
The functions $l_i,r_i,J_i$ are uniformly Lipschitz and
their derivatives have uniformly bounded $L^2$ norms on
the time interval under consideration. For the inner boundary
use the formula for the line intersection, with $q-p$ bounded
away from zero under the small changes. For the outer boundaries
use the uniform slope gap and the integrable bounded estimate
on the changes of $A_y$ proved after (5), together with the
bounds on $\sigma_i'$. More explicitly the distance the
intersection can move is at most the change of the difference
of the functions at the old intersection divided by the slope
gap. This gives the Lipschitz bound and the asserted derivative
estimate by differentiation. Also $|J_i|$ is bounded below
by a fixed positive constant and $|F_i|\le C_{11}e(y)$.

Differentiate $F_i$ using these two moving endpoints. The
endpoint terms are $O(e(y))$ by (13). The change in the
integral of $g_y$ on replacing $V_i$ by $U_i$ is also
$O(e(y))$ by boundedness of $g_y$. We get
$$
              J_i\sigma_i'
                   = \int_{U_i}g_y\,d\rho-F_i'+O(e(y)).          \tag{14}
$$
Integrate over $[u,v]$ in the chosen neighborhood and divide
pointwise by $J_i$. The first term contributes $o(1)$ by (10)
with $\eta$ the indicator of $|s-i|<\delta$ and $\phi=1/J_i$.
For the second integrate by parts. The integral with the
derivative of $1/J_i$ is $o(1)$ by the uniform Lipschitz bound
and integrability of $e$. Endpoint values of $F_i$ tend to zero
uniformly as well. In fact $F_i$ is uniformly Lipschitz, with
integral of its absolute value on the interval tending to
zero. For intervals of length at least one this implies the
endpoint assertion. For shorter intervals use (8) directly
on $\sigma_i'$ to conclude. We have proved
$$
                |\sigma_i(v)-\sigma_i(u)|=o(1).                 \tag{15}
$$

To finish, suppose a different limit exists. Choose a small
closed uniform ball about $G_*$ inside the neighborhood just
used, missing that other limit. Take intervals tending out
the negative half-line joining graphs approaching $G_*$
to their first exit from the ball, in either time direction.
On a subsequence the exit graphs converge to a limit on its
boundary. It must use two lines, with slopes close to $p,q$
on $E_p,E_q$ respectively. Indeed the secant bounds on
these intervals force two distinct interior slopes there
and exclude $a,b$. In particular the limiting $\sigma_i$
give precisely those two slopes by their defining integrals.
By (15) they are $p,q$, a contradiction. This proves uniqueness
of the uniform limit also in the two-line case.

## The width obstruction

If the limiting graph is $A$, testing the support at $X=0$,
$Y=L t$ gives $\liminf C(s,t)/t^2\ge L$ for every fixed $L>0$.
This contradicts the allowed approach. Otherwise, for $s\in I$,
$$
             d(s)=\min_{|\rho|\le R}\big(G(\rho)-s\rho\big)>0.
$$
The strict inequality follows from $s\in(a,b)$ away from
$\rho=0$ and $G(0)>0$. We may work on a compact interval in
$I$ and increase $R$ so that the same minimum is obtained
over the whole real line on extending $G=A$ outside $[-R,R]$.
The graphs converge on any such larger bounded interval as
well, by (3) and convergence of $A_y$.

For every $s$ in that compact interval,
$$
                       C(s,t)/t^2\longrightarrow 1/(4d(s)).
$$
Indeed a support point contributing a positive value has $Y>0$,
and tends to zero by (2) on the enlarged compact interval
and the limiting face argument. For each sufficiently small
$Y$ the largest value of $z+sX$ is
$-Y^2(d(s)+o(1))$ by the graph convergence. Outside the
chosen $\rho$ interval the horizontal bounds alone give
$z+sX\le -Y^2(A(\rho)-s\rho)$, which suffices by enlarging
$R$. Maximizing $tY-(d(s)+o(1))Y^2$ proves the limit,
including the lower bound by taking $Y=t/(2d(s))$.

At every such $s$ there are both allowed and forbidden positive
heights tending to zero. By $D(s,t)=w_0(s)+O(t^{8/3})$ the limit
must therefore equal $\gamma(s)$. But $C(\cdot,t)/t^2$ is convex
and $\gamma$ is strictly concave on $I$. This contradiction
proves (1).

This argument leaves open the case in which regular positive
tilts near the vertex have slopes leaving every compact part
of the selected arc. It also requires the strict tests and
isolated slab of the straight vertex setting.

[VertexEnergy.lean](VertexEnergy.lean) checks the scalar identities
in (6), the positive weight in (9), the change under scaling in
(4), the strict signs at the intersection of the two lines and
the calculations in (11) and the last support estimate. The
integral estimates and the geometric proof are written arguments.

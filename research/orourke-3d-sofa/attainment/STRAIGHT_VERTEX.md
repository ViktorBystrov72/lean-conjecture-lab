# A fixed contact over a great circle

Keep the [fixed vertex hypotheses](FIXED_VERTEX.md). In the
straight case rotate the orthonormal slope chart so that the
normal arc lies in a great circle parametrized by $(s,0)$,
over a short open interval with $|s|<1/2$. Choose the positive
side to be the side of approach. The projection comparison for
the new chart holds because the measures on both sides change
by the same positive factor. Translate the vertex $A$ to zero.
The material contains the selected points
$$
    B(s)=-\frac{(s,0,1)}{w_0(s)},\qquad w_0(s)=\sqrt{1+s^2}.
$$
Use the non-unit supports $C(s,t),D(s,t)$, so
$$
 C(s,0)=0,\quad D(s,0)=w_0(s),\qquad
 C(s,t)\ge0,\quad D(s,t)\ge w_0(s).
$$
Uniform constants below refer to an inner compact subinterval,
with slightly larger ones allowed at every step.

**Theorem.** The following estimates hold throughout this patch
for small $h>0$:
$$
 \begin{aligned}
  \mu\{|t|\le h\}&\le K h^3,\\
  0\le D(s,t)-w_0(s)&\le K |t|^{8/3}.                          \tag{1}
 \end{aligned}
$$
In particular for *every* interior base interval of positive
length there is a smaller interval $J$ of positive length, a
constant $c>0$ and a sequence $t_j\downarrow0$ such that
$$
              J\times[t_j,(1+c)t_j]\quad\text{is forbidden}.    \tag{2}
$$
The heights thus have gaps of a fixed relative size across an
entire subinterval. At most one base parameter admits allowed
positive heights tending to zero with ratios of successive heights
tending to one. These conclusions require the isolated slab
hypotheses, with the fixed tests strict at the selected contacts.

## Upper samples

Write the material coordinates as $(X,Y,z)$. At an upper sample
of slope $(s,t)$ we have $z+sX+tY=C(s,t)\ge0$. At parameters
$s\pm r_0$ on the arc we have $z+(s\pm r_0)X\le0$ for some
uniform $r_0>0$. Thus
$$
                         r_0 |X|\le tY .
$$
The [conditional vertical estimate](FIXED_VERTEX.md#projected-area-near-the-vertex)
gives mean $|Y|\le |t|$. At least half the conditional area
for $0<|t|\le h$ therefore lies in a rectangle
$|Y|\le 2h,\ |X|\le2h^2/r_0$. Each projected sample is counted
once. The arc itself has zero measure, as in the fixed vertex
argument. This proves the first bound in (1).

## A section of the reflected hull

Use $(X,Y,z)$ now for points of the reflected convex hull
$-H$. For $X$ in the interior interval traced by
$X(s)=s/w_0(s)$ put
$$
       F(X,t)=\max_{(X,Y,z)\in-H}(z+tY),\qquad
                       F_0(X)=\sqrt{1-X^2}.
$$
This function is concave in $X$ and convex in $t$. The points
$-B(s)$ give $F(X,t)\ge F_0(X)$, with equality at $t=0$ by
the support inequalities. The selected face at $(s,0)$ is a
singleton by the [quadratic estimate](SLAB_CURVES.md#a-quadratic-upper-support-estimate)
for $D$ used in the fixed vertex proof. In particular the
unique maximizing $Y$ at $t=0$ is zero. As $t\to0$ the maximizing
points converge uniformly to the selected points on each compact
inner interval, by compactness and uniqueness.

For fixed $X$ let $Y_h(X)$ be the largest maximizing $Y$
at height $t=h$. This is nonnegative. The function is measurable
by compactness and continuity of $F$ in the interior. We claim
$$
                        \int Y_h(X)\,dX\le K h^3 .               \tag{3}
$$
Indeed every $Y$ strictly between zero and $Y_h(X)$ gives a
point on the upper surface over $(X,Y)$ with a supporting slope
$(s',t)$ for some $0\le t\le h$. To see this, minimize
$F(X,t)-tY$ on $[0,h]$. At zero its right derivative is
$-Y<0$. At $h$ its right derivative is $Y_h(X)-Y>0$.
A minimizer has $Y$ in the interval of maximizing coordinates
at that $t$, including the possibility $t=h$. This follows
from the left and right derivatives of a maximum of affine
functions, and convexity of the exposed segment realizes every
intermediate value. Choose $-s'$ to be a supergradient of
$F(\,\cdot\,,t)$ at $X$. This gives the full supporting
inequality $z+s'X+tY\le D(s',t)$ with equality at the point.
The supergradient is for the whole interval of sections of
$-H$, equivalently use concavity to extend the inequality
from a local neighborhood.

These slopes stay in the slightly extended patch. In fact the
uniform convergence $F(\,\cdot\,,t)\to F_0$ and the bounds by
the two secants on either side of $X$ give $s'-s(X)\to0$
uniformly on compact inner intervals, where $s(X)$ is the
inverse of $X(s)$. All points under consideration are near the
selected curve, where the reflected hull is material and all
fixed tests are strict. Almost every such projected point is a
regular sample. Indeed the rim of the full two-dimensional
projection has zero area, and the upper graph on its interior
is locally Lipschitz. At every regular sample a moving test
must be active by maximality. Its slope is the one just found
by uniqueness. Integrating over the region $0<Y<Y_h(X)$ and
using (1)'s first bound proves (3). Apply the same argument with
the sign of $Y$ reversed to handle $t=-h$.

Consequently
$$
       0\le F(X,\pm h)-F_0(X),\qquad
       \int (F(X,\pm h)-F_0(X))\,dX\le K h^4 ,                 \tag{4}
$$
by the endpoint supporting inequality in the $t$ variable.
Suppose the excess at a point of an inner interval is $e>0$.
Concavity of $F$ gives an excess at least $e/4$ throughout an
interval of length $c\sqrt e$. Indeed interpolate between this
point and one at distance $2c\sqrt e$ with nonnegative excess,
using the first half of that segment. The interpolation error
of $F_0$ is bounded by $K_1 c^2 e$ by its bounded second
derivative. Choose fixed small $c$ and use the uniform
convergence for room in the extended interval. Thus (4)
implies $e^{3/2}\le K_2h^4$.

Finally $D(s,t)$ is the maximum of $sX+F(X,t)$ over all projected
$X$. At small $t$ all maximizers are in the inner interval used
for this last estimate after restricting the $s$ interval once
more. This follows again by uniqueness at zero. Taking the
maximum gives the second bound in (1).

For instance every vertical component of a reflected subgradient
at $t>0$ is in $[0,K_3t^{5/3}]$, by comparison with $2t$ and
zero. The common mean identity therefore gives, at almost every
label in the paired area measure,
$$
 \mathbb E_{s,t}Y=\frac{t}{w_0(s)}+O(t^{5/3})
$$
on the upper side. This is stronger than the earlier one-sided
bound on this mean.

## A fixed relative gap

Put $\gamma(s)=1/(2w_0(s))$. Its second derivative is
$(2s^2-1)/(2(1+s^2)^{5/2})$, bounded strictly below zero in
the chosen chart. We have
$$
 w(s,t)-w_0(s)\le\gamma(s)t^2,\qquad
 w(s,t)-D(s,t)=\gamma(s)t^2+O(t^{8/3}) \quad (t>0).
$$
At an interior $s_0$ choose forbidden points $(s_0,t_j)$ at
arbitrarily small positive heights, possible by the separated
crossings. Then
$$
                     C(s_0,t_j)/t_j^2\ge\gamma(s_0)-o(1).
$$
The functions $s\mapsto C(s,t_j)/t_j^2$ are convex. According as
a chosen subgradient at $s_0$ is at least $\gamma'(s_0)$ or
smaller, the supporting line inequality gives on the right or
on the left, respectively,
$$
           C(s,t_j)/t_j^2\ge \gamma(s)+c_4(s-s_0)^2-o(1).
$$
Pass to one sign and a compact subinterval $J$ on that side
away from $s_0$. The gain over $\gamma$ is bounded below by
a fixed positive number there. Convexity in $t$ with
$C(s,0)=0$ gives $C(s,u)\ge(u/t_j)C(s,t_j)$ for $u\ge t_j$.
It follows that $C(s,u)>\gamma(s)u^2$ throughout (2), for
sufficiently small fixed $c>0$. This proves the assertion.

If two parameters had sequences of allowed heights with
successive ratios tending to one, take $s_0$ between them.
In the preceding argument the fixed set on the selected side
can include the corresponding one of these two parameters,
a contradiction. Equivalently, on compact intervals between
two such parameters convexity would give a strictly allowed
strip down to height zero.

These constraints still allow gaps at a geometric sequence
of scales. In the straight case the projected upper contact
set can shrink to a single vertex, so comparisons based on
a positive length of upper contacts do not apply directly.

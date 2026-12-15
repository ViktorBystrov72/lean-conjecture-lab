# Stability for a two-coordinate change of slab normals

The [section estimate](SLAB_ENERGY.md) uses interpolants along one
coordinate. Here a single inequality permits simultaneous changes
of both slope coordinates. It includes points where the support
functions have no classical Hessian. A measure on pairs of slopes
and material points records the energy. In particular one cannot
just discard the singular Hessian of a convex function.

## The measure

Let $u$ be a finite convex function on a neighborhood of a closed
rectangle $G$ in the slope plane. Extend its restriction by
$+\infty$ outside $G$. Use
$$
 Q(z)=\arg\min_q\{u(q)+|q-z|^2/2\},\qquad P(z)=z-Q(z).
$$
This parametrizes the complete subgradient graph by $z=q+p$,
with $q=Q(z)$, $p=P(z)\in\partial u(q)$. In the interior of $G$
these are the ordinary subgradients. Both maps are 1-Lipschitz
by monotonicity of the subgradients. Also $Q$ is the gradient
of the conjugate of $u+|\cdot|^2/2$, by uniqueness and continuity
of the maximizer. Thus $L=DQ$ exists almost everywhere, is
symmetric and has eigenvalues in $[0,1]$. Use the positive
semidefinite matrix measure
$$
         T_u=(Q,P)_\#\big[(L-\det(L)I)\,dz\big].                 \tag{1}
$$
Only compact subsets of $\operatorname{int}G$ in the first
coordinate will be needed. This definition is independent of
the surrounding rectangle there, since the graph and the
parametrizations agree in the open preimage.

For smooth $u$ this is $\operatorname{cof}D^2u\,dq$ at $p=\nabla u$.
Indeed the two eigenvalues of $L$ are $1/(1+\lambda_i)$ in terms of
the eigenvalues $\lambda_i$ of $D^2u$. Multiply (1) by the Jacobian
$(1+\lambda_1)(1+\lambda_2)$ to obtain the two interchanged
$\lambda_i$. In the polyhedral case each interior edge in the
slope plane is paired with its perpendicular edge of subgradients
in the material plane. On their product $T_u$ is the product of
the two length measures times the orthogonal projection onto
the slope edge direction. All other pieces contribute zero.
In fact $L$ is that projection on the product in $z$ coordinates,
and is zero or the identity on the other full-dimensional pieces.

We use weak continuity of (1) whenever $Q_j\to Q$ locally
uniformly. Here are details. The derivatives are bounded by one
and converge distributionally. The determinants also converge
distributionally by
$$
 \det DQ=\partial_1(Q_1\partial_2 Q_2)
                  -\partial_2(Q_1\partial_1 Q_2),
$$
which holds for Lipschitz maps by mollification. In each product
one factor converges uniformly on compact sets, and the other
converges weakly against continuous tests by the distributional
convergence and uniform bound. The same argument then permits
continuous tests of $(Q_j,P_j)$ in (1), supported in a common
compact set. For convex functions converging uniformly on $G$,
the convergence of $Q_j$ follows from unique minimization and
the common Lipschitz bound. In particular the projection of
$T_u$ onto $q$ is the distributional cofactor Hessian by smooth
approximation and linearity in dimension two.

## A bound for the perturbed envelope

Let $v$ be a smooth vector field and $f,b$ smooth scalars supported
in a compact subset of $\operatorname{int}G$. Define the convex
functions of the material projection $p$
$$
 F_e(p)=\max_{q\in G}
   \{p\cdot(q+ev(q))-u(q)-ef(q)-e^2 b(q)/2\}.
$$
The next inequality concerns the difference on the whole plane.
Write $M_u$ for the area measure of $\partial u$ in
$\operatorname{int}G$.
$$
 \begin{split}
 \limsup_{e\to0}e^{-2}\int (F_e+F_{-e}-2F_0)\,dp
  &\le \int g^T\,dT_u\,g -\int b\,dM_u,\\
             g(q,p)&=\nabla f(q)-Dv(q)^T p .                    \tag{2}
 \end{split}
$$
All changes occur in a fixed material disk. Indeed the affected
slopes stay a fixed distance inside $G$ for small $e$, while
the four unchanged vertices give the support of the rectangle
up to a bounded error.

**Finite families.** First take a finite set of distinct slopes
including these four vertices. Use its maximum in place of
$F_e$. For small $e$ the map $\Phi_e(q)=q+ev(q)$ is a smooth
diffeomorphism equal to the identity off the interior. This follows
from the small Lipschitz constant of $ev$ and contraction for
the inverse. In particular distinct slopes stay distinct.
At time $e$ form the lower convex hull of the data
$$
       (\Phi_e(q),\ u(q)+ef(q)+e^2 b(q)/2).
$$
Write $u_e$ for its convex piecewise affine bottom over $G$.
The conjugate of $u_e$ is exactly the finite maximum.

Integrate the finite maximum on a fixed large disk, or on a
larger square. Its derivative is the integral of the time
derivative of the winning plane, by uniqueness almost everywhere
in $p$ and bounded convergence. This derivative is continuous by
the same argument. For fixed combinatorics its second derivative
equals
$$
 -\int b\circ\Phi_e^{-1}\,dM_{u_e}+
 \sum_{i,j}\int_{E_{ij}}
               \frac{(d_i(p)-d_j(p))^2}{|q_i'-q_j'|}\,dS_p,    \tag{3}
$$
where $q_i'=\Phi_e(q_i)$ and
$d_i(p)=p\cdot v(q_i)-f(q_i)-e b(q_i)$.
The sum takes each interface $E_{ij}$ between neighboring
two-dimensional winning cells once. Indeed the velocity of
that interface out of cell $i$ is $(d_i-d_j)/|q_i'-q_j'|$,
by implicit differentiation of the equality. The two moving
boundary terms therefore give precisely the square in (3).
Vertices have zero length, and a plane touching only on an
edge does not give a further cell. The formula applies on a
finite partition into open time intervals up to the endpoints.
One can use a square for the integration and check all line
intersections, parallelisms and incidence signs by finitely many
polynomials in $e$, keeping permanent equalities throughout.
On each interval the moving polygons give the differentiation
formula by subdivision into triangles. Continuity of the first
derivative allows integration across the finitely many exceptions.
For a fixed finite family the right side stays bounded since the
distinct slopes have a positive minimum separation on the compact
time range and only bounded portions of interfaces contribute.

For each $p$ on the interface integrate the gradient of
$$
        [(f+eb)-p\cdot v]\circ\Phi_e^{-1}
$$
along the slope segment joining $q_i',q_j'$. Denote the gradient
by $g_e(\cdot,p)$. The resulting difference is $d_i-d_j$ up to
sign. Cauchy–Schwarz bounds the quotient in (3) by the integral
of the squared tangential derivative along that segment. These
are precisely the products of perpendicular edges in (1).
Thus (3) is at most
$$
                 \int g_e^T\,dT_{u_e}\,g_e
                      -\int b\circ\Phi_e^{-1}\,dM_{u_e}.        \tag{4}
$$
Boundary slope edges have zero contribution because the fields
vanish near the boundary. Even for an edge with inactive ends
the interpolation on the segment contributes a nonnegative
upper bound. The finite maximum and (3) use only the endpoint
values of the fields.

**Passage to the limit.** Take successively finer finite nets
in $G$ containing the vertices. For any simultaneous limit of
mesh and $|e|$ to zero, the lower convex hulls above converge
uniformly to $u$ on compact interior subsets. They are bounded
above and below on $G$ by uniform constants from the vertices
and the data, hence are equi-Lipschitz on compact inner sets.
The lower bound $u_e\ge u-o(1)$ holds throughout by uniform
continuity and convexity of $u$. At every $q\in G$ there are
data tending to $(q,u(q))$, which gives the upper bound in the
interior. These same facts, including the data approximating
boundary points, give locally uniform convergence of the maps
$Q_e$ by unique minimization. Consequently the first term of
(4) converges to its counterpart in (2). All material values
over the supports of the fields are bounded by interior
subgradient estimates. For the second term use weak convergence
of the Alexandrov measures, or maximize in the conjugates and
use convergence at the almost everywhere unique maximizing slope,
with zero weight at the boundary.

The convergence of (4) as both parameters vanish bounds (4)
uniformly by the right side of (2) plus an arbitrarily small
constant for sufficiently small mesh and times. Integrate with
the weight $(|e|-|s|)_+$ in the time variable $s$ to bound
the central second difference. At fixed small $e$ take the
mesh to zero in the three maxima, which converge uniformly
on the integration square by continuity of the data. Division
by $e^2$ and the limit prove (2).

## Application to a relaxed maximizer

Use the [isolated slab hypotheses](MOVING_SLABS.md#the-local-assumptions).
Work on a rectangle $G$ compactly inside the open cap. Suppose
that both entire hull faces are material with strict fixed tests
at all slopes in $G$, the hull and material coincide in neighborhoods
of the faces, and the two patches are disjoint. Use the true supports
$C,D$ and suppose $M_C=M_D=\mu$ is the common projected contact
measure there. These hypotheses hold, for example, in sufficiently
small rectangles at a pair of singleton contacts with strict fixed
tests in the isolated setting. Use $w(q)=\sqrt{1+|q|^2}$.
Then for every smooth vector field $v$ and scalar $f$ compactly
supported in the interior of $G$,
$$
 \boxed{\displaystyle
  \int v^T D^2w\,v\,d\mu \le
        \sum_{u=C,D}\int g_u^T\,dT_u\,g_u ,\qquad
  g_u=\nabla f_u-Dv^T p,\quad f_C=f,\quad f_D=\nabla w\cdot v-f.} \tag{5}
$$
The integration on each side uses its own reflected material
coordinates. It includes all slopes in the patch, even unused ones.

To prove this, choose a smooth cutoff $\chi\ge0$ of compact support
in the interior, equal to one on the support of the fields. Use
$b_C=0$, $b_D=v^T D^2w\,v-\delta\chi$ for fixed $\delta>0$.
At every used slope $q$ move the normal to $\Phi_e(q)$ and
prescribe the two upper bounds $u+ef_u+e^2 b_u/2$.
Their sum is at most $w(\Phi_e(q))$ by Taylor's formula for
both signs of sufficiently small $e$. Use the same transport
of the free angle and the same fixed clauses as in the
[first variation](MOVING_SLABS.md#proof-of-the-first-variation).
The connected-component argument there keeps the surviving
material and all local attachments. For estimating changes we
can impose the moved upper bounds also at the unused slopes
of $G$. No new rotation has to be assigned to them.

Here is the localization of the graph calculation. On one side
the old graph is at most $-F_0$ and the new upper bound is
$-F_e$. Old loss on each material line therefore has length
at most $(F_e-F_0)_+$. Whenever $F_e<F_0$ the old maximizing
slope $q$ in $F_0$ is interior, since the boundary has not
moved. Hence $p\in\partial u(q)$ and the old point at $-F_0$
belongs to the assumed material patch. One may add the entire
segment up to $-F_e$. Indeed for any retained half-space with
positive last normal coordinate and slope outside $G$, the
old gap at this point as a function of slope is convex and
nonnegative and vanishes at $q$. It is at least its value on
first leaving $G$ on the segment to that outside slope. At the
exit point the unchanged bound in $F_e$ gives gap at least
$F_0-F_e$. Retained bounds with nonpositive last coordinate
improve or are constant. The moved bounds on the other side
improve as well. All fixed tests are strict on the compact
region of the possible additions for small $e$, by strictness
at the original faces and the uniform convergence of the graphs.
Each added segment attaches at its old endpoint. The two regions
of gains and losses stay disjoint by compactness, since losses
can tend only to the old affected faces.

The volume change is thus at least the sum of the two integrals
of $F_0-F_e$. By maximality that sum is nonpositive. Adding both
signs of $e$ and using (2) yields (5) on letting $\delta$ decrease
to zero.

## A scalar consequence

For a constant unit vector $h$ take $v=\eta h$, $f=a_C\eta$,
$a_C+a_D=\partial_h w$. Use any smooth $a_C$ and any smooth
compactly supported $\eta$. Then
$$
 0\le\sum_{u=C,D}\int\left[
   (a_u-p\cdot h)^2\nabla\eta\otimes\nabla\eta+
      \eta^2 (p\cdot h-a_u)D^2 a_u\right]:dT_u .                \tag{6}
$$
Indeed for a smooth support write $A=\operatorname{cof}D^2u$,
$a=a_u$, $r=a-\partial_h u$. In the square of
$g_u=\eta\nabla a+r\nabla\eta$ integrate the cross term by parts.
Since $\operatorname{div} A=0$ and $AD^2u=(\det D^2u)I$, the
result is the displayed contribution plus
$\int\eta^2\partial_h a\,dM_u$. Pass to general supports by
mollification and (1). The two extra terms add to the left
side of (5), giving (6).

This is a necessary stability condition. It does not assert that
the moving family has a parametrization, nor that fixed gates
can be freed at an arbitrary rotation.

## Rational finite check

Run `python3 -B slab_stability_check.py` here. Each of 32 cases uses
nine planes. The program differentiates their exact integrated
maximum by clipping polygons with coefficients through order two.
It evaluates (3) separately using static vertices from pairs of lines,
and checks the interpolation bound by polynomial integration along
each pair of perpendicular edges. The polynomial fields in this
finite check vanish at the four boundary slopes and on the edges
between them. The compact support condition in the limit argument
is only needed for passing from finite grids to the interior measure.

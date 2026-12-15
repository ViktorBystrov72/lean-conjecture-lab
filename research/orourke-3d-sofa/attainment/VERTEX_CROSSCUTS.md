# Transverse changes near a fixed vertex

We complete [the fixed-contact theorem](FIXED_VERTEX.md).
Work by contradiction on a small closed interval on which
$-K\le f''\le-c<0$, with the same bounds on a slightly
larger interval. Use the notation of that theorem. In
particular $A=0$ and the graph of $f$ is the upper boundary
of the normal cone at the origin in the slope chart.

Choose a compact set $G$ of positive length in the parameter
interval such that [estimate (6)](FIXED_VERTEX.md#the-other-support-is-almost-the-support-of-the-selected-curve)
holds uniformly with $x\in G$, for each fixed $L$. This is
possible by discarding the union of the exceptional intervals
in the tails of the dyadic estimates there. Choose the
discarded lengths summable over the countably many tests
and sufficiently small in total, then take a compact subset.
We only use bases with a little room on both sides.
In particular there is a fixed $c_0>0$ such that
$$
  w(p(s)+tn)-D(p(s)+tn)\ge c_0t^2
           \quad(0<t<t_L,\ \operatorname{dist}(s,G)\le L\sqrt t)
                                                                    \tag{1}
$$
for every fixed $L$, with the threshold allowed to depend on $L$.

## Rays on the tangent cone

Put
$$
        \chi(s)=(-f'(s),1,s f'(s)-f(s)).
$$
This is a tangent vector of the material cone at the origin,
in the following precise sense. For every unit supporting
normal $m$ of the convex hull at the origin,
$$
        m\cdot\chi(s)\le0,\qquad
        m\cdot\chi(s)=0\ \Longrightarrow\ m=N(p(s)).             \tag{2}
$$
Indeed add a small positive multiple of $m$ to $(p(s),1)$ and
divide by the last coordinate. The resulting slope is still
in the normal cone at zero and therefore on or below the
graph. The derivative of the vertical displacement from the
graph is $m\cdot\chi(s)$. At equality the projected segment
is tangent to the strictly concave graph and must be constant,
since any nonzero displacement along this line goes strictly
above the graph. The antipode cannot be a supporting normal
there since the hull has interior.

For small $Y>0$ consider projection $(-f'(s)Y,Y)$ in material
coordinates. Let $F_s(Y)$ be the least support depth
$$
                    -z-sX-f(s)Y
$$
at that projection in the hull. It exists, and
$0\le F_s(Y)=o(Y)$ uniformly on compact subintervals.
In fact for every small fixed $\epsilon>0$, the direction
$\chi(s)-\epsilon e_z$ is strictly inward for all supporting
normals at zero, uniformly in $s$, by (2) and compactness.
Thus $Y(\chi(s)-\epsilon e_z)$ is interior to the hull for
all sufficiently small $Y>0$. Otherwise take a sequence tending
to zero and corresponding unit separating normals, whose limit
would support at zero and pair nonnegatively with the indicated
direction. This also gives interior projections. As the fixed
tests are strict at zero, the local hull at zero lies in the
material by the same convex attachment argument as in
[the quadratic upper estimate](SLAB_CURVES.md#a-quadratic-upper-support-estimate).

All supporting normals at the upper graph points of these
projections tend uniformly to $N(p(s))$ as $Y\to0$.
Indeed any limiting normal supports at zero and pairs
nonnegatively with the limiting $\chi$ by comparison to
the origin, so (2) applies. The same holds for points
approximating these upper graph points within $o(Y)$.

## A two-sided bound on depth

For every finite $L$ and all sufficiently small $Y$,
$$
  c_1 Y^2\le F_s(Y)\le K_1Y^2
      \qquad\text{if }\operatorname{dist}(s,G)\le L\sqrt Y.      \tag{3}
$$
The constants $c_1,K_1>0$ are independent of $L$.

To prove this consider any sequence in that range with $Y\to0$.
Choose a regular projected upper sample $(X',Y',z')$ within
$o(Y^2)$ of the upper graph point in question, satisfying
the conditional conclusions of the moving slab argument.
Here and below the area samples may be taken arbitrarily
close. The projection is interior, the upper graph is continuous
there and the local hull is material with strict fixed tests.
At almost every nearby projection the graph is regular and
has an active moving plane. Otherwise there would be an open
feasible neighborhood and a connected volume gain. Thus the
almost everywhere projected-area conclusions apply.
By (2) the slope of this sample is $q=p(s')+tn$ with
$s'-s\to0$, $t\to0$. All upper faces at slopes tending to
the limiting graph shrink to zero in this patch. Indeed a
point on the face at $p(s)$ has $Y\le0$ by vertical allowed
approach and comparison with the opposite selected contact.
The inequalities at the nearby graph slopes give
$X+f'(s)Y=0$ and then $Y\ge0$ by strict concavity. Thus
$X=Y=z=0$. Compactness now proves the shrinking assertion.
In particular [the full-face bound (4)](FIXED_VERTEX.md#a-pointwise-version-on-full-faces)
applies to almost every nearby sample.

Since $Y'>0$ the support comparison at $p(s')$ gives
$t\ge0$, and $t=0$ is impossible by the singleton property.
We have
$$
             Y'\le 3t,\qquad 0\le C(q)\le tY'.                  \tag{4}
$$
Write $d'=-z'-s X'-f(s)Y'\ge0$. The exact support equation is
$$
 C(q)=-d'+(s'-s)(X'+f'(s)Y')
          +\big(t+f(s')-f(s)-f'(s)(s'-s)\big)Y'.                \tag{5}
$$
Here $X'+f'(s)Y'=o(Y^2)$, $Y'=Y+o(Y^2)$.
Using strict concavity, nonnegativity and $Y'\le3t$
gives $|s'-s|\le K_2\sqrt t$. Thus $s'$ lies within
$(K_2+2L)\sqrt t$ of $G$ for late terms.
At the sample the width equals one. Equations (1) and (4)
give
$$
                 c_0t^2\le C(q)\le tY',\qquad
                  Y'/3\le t\le Y'/c_0.                         \tag{6}
$$
In (5) this gives $d'\le K_3Y^2$, proving the upper bound
of (3).

For the lower bound take the same samples at **half**
the projection, using the preceding argument with
$\sqrt2 L$ and $Y/2$. At any such sample let $q$ be its slope.
The tested linear form, evaluated at twice the sample point,
is $2C(q)$. At the original full projection with depth
$F_s(Y)$ its value is $2C(q)+2d'-F_s(Y)+o(Y^2)$.
It must be at most $C(q)$. Hence
$$
                  F_s(Y)\ge 2d'+C(q)-o(Y^2)\ge c_1 Y^2
$$
by (6), for a fixed sufficiently small $c_1$. This proves
(3) by the sequential criterion, with the indicated uniformity.

There is a useful consequence in the normal chart:
$$
 C(p(s)+tn)\ge c_2t^2
           \quad(0<t<t'_L,\ \operatorname{dist}(s,G)\le L\sqrt t).
                                                                    \tag{7}
$$
Indeed take $Y=\lambda t$ with $0<\lambda<1/(2K_1)$ and use
the upper bound of (3) with $L/\sqrt{\lambda}$ at this projection.
Testing its actual graph point gives at least
$(\lambda-K_1\lambda^2)t^2$. Again $c_2$ is fixed independently
of the aperture $L$.

## Cost of a connection at one parameter

At a fixed horizontal parameter $s$ consider a vertical
connection between the lower graph and an allowed slope at
relative height $h>0$. Take any compact trial set containing
the old material and satisfying the original support bounds
at the graph and the upper endpoint, including the graph on
a fixed extension on either side. Use its actual lower
support on the connection and impose the opposite plane one
unit away, cutting only upper points. Then the loss is at most
$$
                              K_4 h^{9/2}.                       \tag{8}
$$
In fact the endpoint-deficit calculation of the
[transverse connection lemma](SLAB_STRIPS.md#a-transverse-connection)
gives for each lost upper point a deficit at most $h^2/2$
from its own true upper support at each endpoint. At the base
this support is zero. At the upper endpoint the support is
nonnegative and $O(h^2)$, since the material includes zero
and the opposite selected contact at the base, and Taylor's
formula applies to $w$. Subtraction gives $|Y|\le K_5 h$.
Testing the same point on the lower graph at parameters
$s\pm\sqrt h$ yields
$$
             |X+f'(s)Y|\le K_6 h^{3/2}
$$
using the bounded second derivative and the base deficit.
These two coordinates and $z+sX+f(s)Y$ have unit absolute
Jacobian. The product of their interval lengths proves (8).
This bound includes the union of losses over the entire connection.

## Additions at good parameters

Suppose a strip has lower boundary the graph of $f$ and
contains the region
$$
                a<s<b,\qquad 0<t<d(s)^2
$$
in relative coordinates, where $d$ is positive and
$1$-Lipschitz. Erase moving tests in the strip. At
$x\in G$ with $r=d(x)$ small and $\min(x-a,b-x)>2r$ we can
add a set of volume at least $c_3r^9$ before reconnection.
Use the following material parameters, with fixed $\beta>0$
sufficiently small:
$$
 \begin{aligned}
 |s-x|&\le r/8,\qquad \beta r^2\le Y\le 2\beta r^2,\\
 X&=-f'(s)Y,\qquad
 c_1 Y^2/4\le -z-sX-f(s)Y\le c_1 Y^2/2 .
 \end{aligned}                                                   \tag{9}
$$
The material is new by (3) with a fixed multiple of
$\beta^{-1/2}$ for $L$. The change of variables from $s,Y$
and depth has Jacobian $|f''(s)|Y$, and is injective by
strict concavity. Integration gives the stated lower bound.

We verify the retained tests. Fixed clauses have uniform slack
at zero. A moving support plane that could exclude one of these
points has its normal tending to $N(p(s))$ by (2), since the
points divided by $Y$ differ from $\chi(s)$ by $O(Y)$.
This means it must be an upper plane in the chart for small $r$,
at $q=p(s')+tn$ with $s'-s\to0,\ t\to0$. Its violation and
the lower bound $C\ge0$ give
$$
        t>c_1Y/4 + c|s'-s|^2/2,\qquad C(q)<tY .                 \tag{10}
$$
This is just (5) evaluated on (9), with zero tangential error.
In particular $\operatorname{dist}(s',G)\le L_\beta\sqrt t$
with finite $L_\beta$ depending on $\beta$ and the fixed data.
By (7), $t<Y/c_2$ and $|s'-s|\le K_7\sqrt Y$. Thus for
sufficiently small fixed $\beta$ we have $|s'-x|<r/2$ and
$t<r^2/4\le d(s')^2$. The offending test was erased.
The order of choices is valid because $c_2,K_7$ do not
depend on $L_\beta$. This proves the addition claim.
Different parameters $x$ with disjoint $s$ ranges in (9)
give disjoint additions.

## The crosscut comparison

Use arbitrarily thin simple forbidden arcs $J$ above the
lower graph crossing the parameter interval $I$ from side
to side, as in [the crosscut proof](SLAB_CROSSCUTS.md#from-components-to-crosscuts).
Take $G$ inside $I$, and take $I$ short enough for the gate
trivialization. If $J$ has relative heights at most $\epsilon$,
put
$$
               d(s)=\min_{(v,y)\in J}(\sqrt y+|s-v|).
$$
Then $0<d\le\sqrt\epsilon$ and $d$ is $1$-Lipschitz.
At a minimizing point we have $y=d(v)^2$ and
$|s-v|\le d(s)$.

Take a list of points of $G$ with $R/2<d(x)\le R$ separated
by more than $5R$. Use minimizing points associated with the
two extreme members to place the vertical cuts at $a,b$.
The [same Jordan curve](SLAB_CROSSCUTS.md#a-lower-graph-taken-from-a-forbidden-arc)
encloses the indicated region below $d^2$ between the cuts.
All intermediate members meet the conditions for (9).
The network over this region consists of the lower graph
and two connections at the cuts, up to their last used
points, each of height at most $R^2$. With the old material
and all the additions as trial set, (8) gives total cost at
most $2K_4 R^9$. All these sets remain close to the vertex,
so the [material component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
and the compact connected replacement work exactly as for
the original crosscut. Consequently for a list of $m\ge3$
members,
$$
                   (m-2)c_3(R/2)^9\le 2K_4R^9 .
$$
The cardinalities are bounded independently of the arc and
scale. Cover $G$ using maximal such lists at
$R=2^{-j}\sqrt\epsilon$, $j\ge0$, and intervals of radius
$5R$. This gives $|G|\le K_8\sqrt\epsilon$, contradicting
its fixed positive length.

Thus no interval with $f''<0$ is possible. The earlier
concavity proof now shows that a $C^2$ arc in this fixed
vertex setting must be straight in the slope chart. The
proof uses the strictness of the fixed tests at the specified
material contacts and the isolated moving slab assumptions.
It has not excluded a straight arc or contact curves with
vanishing derivative only on a subset of parameters.

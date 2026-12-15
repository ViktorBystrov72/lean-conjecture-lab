# Contact velocities at an accumulating Lipschitz arc

Here is a consequence of the [crosscut comparison](SLAB_CROSSCUTS.md)
in which no initial differentiability of any material selections
is required. All derivatives in the conclusion are almost
everywhere derivatives of Lipschitz functions.

Work in the [slope chart](MOVING_SLABS.md#support-coordinates-and-the-paired-area-measures).
Write $P$ for the compact material, $C,D$ for the two support
functions there, and $w(q)=\sqrt{1+|q|^2}$. A slope is allowed
if $C+D\le w$. Write $n=(0,1)$. Suppose
$$
                  p(s)=(s,f(s))
$$
is a Lipschitz graph in the interior of the chart, consisting of
allowed slopes. We work locally on an open interval of parameters.

Suppose each compact subarc is approached from above by compact
connected sets of allowed slopes which cross the subarc's horizontal
interval in strips of uniformly vanishing height and cannot be
joined to the subarc in the local allowed set. More precisely
one may start with such a sequence over one fixed closed interval,
in the sense used [here](SLAB_CROSSCUTS.md#from-components-to-crosscuts),
with separation in a fixed larger neighborhood. Any smaller
interior interval admits such crossings by restriction.
In fact for a continuum crossing two parallel lines, the part
in the closed strip has a component meeting both lines.
Otherwise it splits into disjoint compact pieces containing
the two ends respectively, by compact Hausdorff separation of
components. Adjoin to each piece the part of the original
continuum beyond its own line. This separates the continuum.
Use reflection for approaches from below.

Then the following hold.

1. There are unique $u(s)\in\partial C(p(s))$,
   $v(s)\in\partial D(p(s))$ with $u+v=\nabla w(p)$. These
   functions are Lipschitz. The two selected points
   $$
           A=(u,C(p)-p\cdot u),\qquad
           B=(-v,-D(p)+p\cdot v)
   $$
   are in the actual material and $A-B=N=(p,1)/w(p)$.
   These assertions need no optimality.
2. In the isolated moving slab setting of
   [the area comparison](MOVING_SLABS.md#the-local-assumptions),
   suppose the lower graph is in the actual moving family $W$.
   At almost every parameter where all fixed tests are strict
   at both selected points one has
   $$
                          A'\cdot B'=0.                         \tag{1}
   $$
   Here one or both velocities may a priori vanish, though
   they cannot both vanish where $N'$ exists since $p_1'=1$.
   All constants used in the comparison below can be restricted
   to a smaller interval with uniform strictness. The strict
   set is open by continuity and compactness.
   This conclusion uses the volume maximum.

## Finding the selections

Each point of the limiting graph has width exactly one,
since an open disk of allowed points would give the prohibited
connection. Also
$$
              \nabla w(p)\in\partial C(p)+\partial D(p).
$$
Otherwise strict separation gives a direction in which every
supporting difference has strictly favorable first derivative
for the width test. In a small neighborhood the same direction
strictly improves every potentially tight difference, by
compactness, with all other differences having a uniform
margin. Nearby allowed slopes join locally: move a fixed
short distance in that direction, join the shifted points
by straight segments in the resulting open disk of strict
width, then reverse one of the movements. This contradicts
the separation hypothesis. For the derivative assertion one
can use the maximum over pairs of actual material points
in the expressions for $C,D$.

Choose a pair of subgradients with the indicated sum. At each
$p$ there are $h>0$ tending to zero with $p+hn$ allowed,
by projection of the approaching continua. For any other
$x\in\partial C(p)$, testing $x,v$ at these slopes gives
$n\cdot x\le n\cdot u$. The corresponding inequality holds
on the other face. This determines both vertical components
of any pair with the required sum. Moreover if $n\cdot x=n\cdot u$,
use the same test at nearby points of the graph to get
$$
                   (x-u)\cdot(p(s')-p(s))
                        \le |p(s')-p(s)|^2/2.
$$
Using both signs of $s'-s$ and the Lipschitz bound gives
$x=u$. This proves uniqueness. Each chosen subgradient is
the unique vertical maximizer on its entire face. Since the
face is the convex hull of the corresponding projected
material contacts, this maximizer is an actual contact.
The equations for the two support values and gradients give
$A-B=N$.

## A Lipschitz bound from arbitrarily sparse heights

For $p=p(s)$ and $q=p(s')$ one has
$$
        0\le C(p)-C(q)-u(s')\cdot(p-q)\le |p-q|^2/2.             \tag{2}
$$
Indeed add the nonnegative analogous expression for $D$
and use the sum identity at both points. Test $C$ at $p+hn$
using the support at $q$, and $D$ using the support at $p$.
At each allowed positive height $h$ this gives
$$
                h\, n\cdot(u(s')-u(s))
                         \le (h^2+|p-q|^2)/2 .
$$
Apply the same argument to $v$ and use $u+v=\nabla w$.
For $|s'-s|\le h$ both absolute vertical differences are
bounded by $C_1 h$. Also, by monotonicity on the two faces,
$$
 0\le(u(s')-u(s))\cdot(q-p)\le |q-p|^2.
$$
Resolving the horizontal component gives
$|u(s')-u(s)|+|v(s')-v(s)|\le C_2 h$ on that interval.

To see that this gives a Lipschitz bound even if the heights
have arbitrarily large ratios, cover $[a,b]$ by open intervals
of those radii centered at its points, taking every radius
less than $\epsilon$. Extract a finite subcover minimal by
deletion. It has multiplicity at most two: among any three
intervals containing one point the outermost left and right
endpoints give an interval or two overlapping intervals
covering the third. Sum the oscillation bounds along a chain
joining $a,b$. The sum of the lengths is at most
$2(b-a+2\epsilon)$. Let $\epsilon$ decrease to zero.
This proves the claimed Lipschitz estimate and therefore
also the one for $A,B$.

## The transverse coefficient almost everywhere

At points of differentiability put $e=p'$, $H=\nabla^2 w(p)$,
$a_C=e\cdot u'$, $a_D=e\cdot v'$, $l_C=n\cdot u'$,
$l_D=n\cdot v'$. Both $a$'s are nonnegative by monotonicity,
and their sum is $e^TH e>0$.

We will use (7) of [the growth estimate](SLAB_CURVES.md#a-quadratic-upper-support-estimate)
at these parameters. It follows with just the stated
differentiability at the base. Indeed (2) gives
$(C\circ p)'=u\cdot p'$ almost everywhere. To expand the
difference at $s$, integrate
$(u(s+t)-u(s))\cdot p'(s+t)$. Replace the first factor by
$t u'(s)+o(|t|)$ and use integration by parts and differentiability
of $p$ at $s$ to get
$$
            \int_0^r t p'(s+t)\,dt=e(s)r^2/2+o(r^2).
$$
The reverse difference in (7) follows by subtraction. The
same applies to $D$.

For each fixed real $\tau$, compare the support at
$p(s+h\tau)$ with the value at $p(s)+h n$ along the sequence
of allowed heights. This gives
$$
 \frac{C(p+hn)-C(p)-h u\cdot n}{h^2}
               \ge l_C\tau-a_C\tau^2/2+o(1).
$$
The left side is bounded above by $1/2$ using the other face.
If $a_C=0$, this implies $l_C=0$ and hence $u'=0$.
The corresponding assertion holds on the other side. In either
case (1) follows because $A'=(u',-p\cdot u')$ and
$-B'=(v',-p\cdot v')$ almost everywhere. When both $a$'s
are positive, maximizing the two lower bounds separately and
adding gives
$$
             \Delta=n^TH n-l_C^2/a_C-l_D^2/a_D\ge0 .
$$
As shown by the [matrix calculation](PAIRED_CHORDS.md#relation-to-the-slope-chart),
$\Delta=0$ is precisely (1) in this case. We must exclude
$\Delta>0$ on a set of positive measure.

## Localizing the estimates to a compact set

Suppose this last possibility holds on a positive-measure set
where the fixed tests are strict at both contacts. Pass to a
compact set $G_1$ of positive length on a small interior interval
where $a_C,a_D,\Delta$ are bounded below by a positive constant.
Take it so that the three derivatives $p',u',v'$ vary continuously
on it, and the first-order expansions at its points are uniform
as the increment goes to zero. The other end of an increment
need not be in $G_1$. This uses Lusin's and Egorov's theorems,
applying the latter to the suprema of normalized errors on
punctured intervals of radius $1/j$; one can take these
suprema over rational increments by continuity. The expansions
above are then uniform at these base points. Keep a compact
subset $G\subset G_1$ of positive measure where
$$
              |[s-r,s+r]\setminus G_1|=o(r)
                \quad (s\in G)                                 \tag{3}
$$
uniformly as $r\downarrow0$, by density and Egorov, first at
dyadic radii and then by inclusion. All the following estimates
are on a small fixed interval where both fixed-test margins
are uniform, with room at either end. Restrict around a density
point if needed, retaining positive measure.

The estimates of [the contact curve proof](SLAB_CURVES.md)
have the following forms here.

* Its area estimate (3) holds uniformly along the whole
  subarc. Its proof uses only Lipschitz bounds. The graph
  has zero $\mu$ measure: the vertical and a nonvertical
  limiting direction give two independent directions, and
  the mean identity forces equality in both, as in that proof.
  This argument does not need a two-sided tangent.
* The quadratic upper support estimate (4) there holds
  uniformly at bases in $G_1$. Indeed the triangle proof
  uses the uniform expansions at the three points with
  increments $0,\pm\lambda R_j$ from a base in $G_1$.
  It needs no derivative at either of the two other points.
  The bounds on the determinants follow from positivity
  of the two $a$'s and the uniform Lipschitz bounds.
* The selected material curves restricted to $G$ are
  bi-Lipschitz after shortening the fixed interval if
  necessary. Use $|u'|,|v'|$ bounded below there and the
  uniform first-order estimates. Their images stay separated
  from each other by restriction around any one point.

Here is the precise modification of the
[addition estimate](SLAB_CROSSCUTS.md#the-two-estimates-used-in-the-proof).
Choose constants
$$
 \sup_{G_1,\,i=C,D}|l_i|/a_i<L_0<L,\qquad 0<A<A_1<1/L .
$$
Let $h$ be positive and $A_1$-Lipschitz on a subinterval
$[a,b]$. At $x$ with $r=h(x)$ suppose the width at $(x,r)$
is at least one in relative coordinates, and
$\min(x-a,b-x)>Lr$. For uniform small $r$ and a fixed
sufficiently small $\theta>0$ the addition estimate holds
provided
$$
                        \operatorname{dist}(x,G)\le\theta r.    \tag{4}
$$
The boxes now lie within distance $K_0r$ of the selected
contact at a nearest point in $G$.

We include the justification since the estimates are used on
a set which might contain no interval. If no such uniform
constants existed, take a sequence $\theta\to0$, $r\to0$ of
failures and work at nearest bases $s_0\in G$. Then
$x-s_0=o(r)$, so in the linear coordinates of
[the box proof](CURVE_STRIPS.md#a-gain-at-a-center) the
width witness is at $(0,1)+o(1)$. The rescaled supports are
equicontinuous by the upper estimate at $s_0$, so (6) there
holds as before with a smaller positive constant. The retained
slope alternatives (9) there hold with $L_0,A_1$ since
$h(s_0)=r+o(r)$ and the base derivative of $p$ is uniform.
The lower supports at increments $O(r)$ and the comparisons
for unbounded $U$ use the uniform expansions at the base
only. In the choice of $s_1$ for (10) there, the intermediate
value theorem still supplies exact equality of the first
coordinate at some $s_1=s_0+r\xi/a_C+o(r)$. Indeed
$e(s_0)\cdot(u(s_0+t)-u(s_0))=a_C t+o(|t|)$ uniformly.
No monotonicity of that scalar function is needed.

For the last exclusion of the new box from the old material,
the estimate at $p(s_1)$ may be unavailable. Instead choose
$s_2\in G_1$ with $s_2=s_1+o(r)$ by (3). All fixed scaled
arguments then vary by $o(1)$, and the same upper comparison
at $p(s_2)+r\lambda n$ applies. For the opposite-plane check
in the box proof, the limiting parameter belongs to $G$, so
the contact curve there is differentiable and the coefficients
converge to its derivatives. The proof for $D$ exchanges
the two contact curves. These estimates give the same uniform
positive box volume constant and distance constant along the
sequence, a contradiction. The constants can first be fixed
strictly inside the bounds of the box proof, then the
contradiction applied to those constants. This proves (4)'s
asserted sufficiency.

## Paying for parameters outside the compact set

All constants are now fixed on the interval just chosen and
are independent of any further shortening of it. Use $\theta$
smaller if needed, in particular $\theta<L$. Take any closed
subinterval $I$ there. We will show
$$
                          |I|\le K |I\setminus G|               \tag{5}
$$
with a constant $K$ independent of $I$. This contradicts the
existence of a density point of $G$.

First consider a subinterval $[a,b]\subset I$ with an allowed
graph of sufficiently small positive height $d$ and Lipschitz
constant at most $A$. In relative coordinates there are
forbidden points on each vertical arbitrarily close to the
bottom, by separation from the approaching sets. We claim
$$
     b-a\le K_1\big(\max(d(a),d(b))+|[a,b]\setminus G|\big).     \tag{6}
$$
Use the majorant $h$ of (2) in [the strip comparison](CURVE_STRIPS.md#choosing-where-to-cut)
on this interval with constant $A_1$ in its cone. It is positive,
$h\le d$, and every parameter $s$ has a center $x$ with
$h(s)=h(x)-A_1|s-x|$. In particular $|s-x|\le h(x)/A_1$.
Write $H_0=\max h$.

A center at distance at most $Lh(x)$ from one of the ends
has height bounded by the corresponding endpoint height
divided by $1-A_1L$. Otherwise, if it fails (4), the interval
of radius $\theta h(x)$ about it lies outside $G$ and inside
$[a,b]$. If it satisfies (4), its single box and the two
connections at $a,b$ show $h(x)^4\le K_2(h(a)^4+h(b)^4)$
by (11) there. A maximum of $h$ is itself a center. Thus
$$
             H_0\le K_3(\max(d(a),d(b))+|[a,b]\setminus G|).
$$

To bound the total length covered by the centers, all near-end
centers together cost at most $2(L+1/A_1)H_0$. For centers
outside these end regions failing (4), use their intervals
of radius $\theta h(x)$. They lie in $[a,b]\setminus G$.
Select disjoint ones by radii to within a factor of two of
the largest remaining radius, discarding intersecting intervals.
Their fixed enlargements cover all intervals of radius
$h(x)/A_1$ about these centers. Thus the contribution is
at most $K_4|[a,b]\setminus G|$.

For the centers satisfying (4) consider one dyadic range
$R/2<h(x)\le R$, $R=2^{-j}H_0$. A list with mutual
distances greater than $K_5R$ has bounded cardinality.
Indeed use its extreme members as cuts and use the boxes at
all intermediate members. These meet (4), are away from the
cuts by more than $Lh(x)$, and give disjoint boxes for large
fixed $K_5$ by the bi-Lipschitz bound on $G$ and the distance
to the nearest bases. The same comparison as in (11) of
the strip proof gives $(m-2)c(R/2)^4\le 2K_6 R^4$ for a list
of $m\ge3$. There is no requirement to use the extreme
members themselves for gains. A maximal such list therefore
covers the contributions in this range using intervals of
total length $O(R)$, since the relevant radii are at most
$R/A_1$. Sum in $j$ and use the bound for $H_0$. This proves (6).

Finally use the forbidden arcs of [the crosscut argument](SLAB_CROSSCUTS.md#from-components-to-crosscuts)
over $I$ with heights less than arbitrarily small $\epsilon$.
Use (3) of that argument with constant $A$ to form $d$.
Let $F$ be the compact set of parameters where $(x,d(x))$
has width at least one, augmented by the two ends of $I$.
For points of $F$ satisfying (4) with $r=d(x)$, exactly the
packing estimate (5) of that argument holds. It uses boxes
only at the intermediate members of the separated list; their
nearest bases are separated as before. Two exceptional ends
increase the bound by at most two. For the remaining points
of $F$ use intervals of radius $\theta d(x)$ disjoint from
$G$. The family inside $I$ costs at most a constant times
$|I\setminus G|$ under fixed enlargement by disjoint selection
as above. Every interval extending outside $I$ is within
$2\theta\epsilon$ of an endpoint and any fixed enlargement
of the whole such family costs $O(\epsilon)$. By the dyadic
sum, the union of intervals about *all* points of $F$ of
radii $K_1 d(x)$ thus has length at most
$$
                      K_7(\epsilon+|I\setminus G|).
$$

For each component $(a,b)$ of $I\setminus F$ apply (6) on
compact subintervals and pass to the endpoints. Up to
$K_1|(a,b)\setminus G|$ of length, the component is covered
by the interval at its endpoint with the larger value of $d$.
Sum over these disjoint intervals and then let $\epsilon$
decrease to zero. This proves (5) and the contradiction.

## Scope

The conclusion is an orthogonality of the two velocities almost
everywhere on a limiting graph, not a classification of the
graphs. The [chord test](PAIRED_CHORDS.md) gives an additional
obstruction on smooth nonstationary pieces. A general continuum
of slopes need not have a relatively open Lipschitz arc. Even
for a graph the argument still uses strictness of the fixed
tests on the selected contacts for its second conclusion, as
well as the hypotheses of the moving slab comparison. No
conclusion on a tight reentrant gate is drawn here.


## Formal checks

[SparseSupports.lean](SparseSupports.lean) checks a slightly sharper
version of the sparse-height argument for each vertical component.
Take $K\ge1$ at least the Lipschitz constant of the graph map
$p$. The two estimates at available heights and the estimate on
$u+v$ imply a bound $(K^2+K)h$ for vertical increments at distances
at most $h$. They imply continuity even without any common
sequence of heights. The last point reached with the corresponding
Lipschitz estimate from $a$ must be $b$, since any earlier point
can be advanced by a sufficiently small available height. This
gives the bound without the overlap factor in the covering proof.
The file also checks the horizontal recovery and the algebraic
identity for $\Delta$ in the basis $e,n$. The matrix of the
Hessian in that basis has rows $(a+b,l+m)$ and $(l+m,d)$.
The mixed product with its adjugate is $ab\Delta$.
The volume and geometric comparisons above remain written arguments.

From the repository root:

~~~sh
d=research/orourke-3d-sofa/attainment
mkdir -p .lake/build/lib/lean
lake env lean -DwarningAsError=true -R "$d" -o .lake/build/lib/lean/SparseSupports.olean "$d/SparseSupports.lean"
tmp=$(mktemp -d)
lake env leanexport SparseSupports -- OrourkeSofa.SparseSupports.vertical OrourkeSofa.SparseSupports.horizontal OrourkeSofa.SparseSupports.transverse > "$tmp/sparse.ndjson"
bin=$(lean --print-prefix)/bin
"$bin/leanchecker" --from-export "$tmp/sparse.ndjson"
"$bin/lean4lean" --import "$tmp/sparse.ndjson"
~~~

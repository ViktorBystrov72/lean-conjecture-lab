# The alternatives to a single increasing graph

Use [the graph theorem](GRAPH_LIMIT.md), assuming $\mu\ne0$.
We show that any additional point of $W$ forces a pair of
diagonals and that this pair fails the finite comparison.

## An extra point forces a whole branch

Suppose $W$ has a point strictly above the increasing graph.
There is a transverse sign testing from above by
[the material strip argument](GRAPH_LIMIT.md#material-strips).
We may take $J_C$ to contain positive heights, using the
transformation $(x,t)\mapsto(-t,-x)$ with interchange of $C,D$
if necessary. Put
$$
             F(x)=\max\{t:(x,t)\in W\}.
$$
This maximum exists and is upper semicontinuous by closedness
and the upper bound $F(x)\le C_0+x^2/(2Y_0)$ from a fixed
interior sample $(0,Y_0)$ with $Y_0>0$. By the conjugate
representation,
$$
 \frac{C^*(X,Y)-X^2/2}{Y}
       =\sup_x\left(F(x)-\frac{(X-x)^2}{2Y}\right)
           \longrightarrow F(X) \qquad(Y\downarrow0).
$$
Indeed all maximizers approach $X$ by the quadratic bound and
the test at $X$, and the claimed limit follows by upper
semicontinuity. Along graph maximizers the limit is $f(X)$.
For typical fixed $Y$ the order on a material line in the
graph theorem gives a nonincreasing portion followed by a
graph portion. On an open interval of the latter part one
can use graph maximizers at **every** point by taking limits.

Let the cuts converge along a sequence $Y\downarrow0$ on the
extended line. Thus $F$ is nonincreasing to the left of a
cut $a$ and equals $f$ to the right. The cut is finite since
$F\ge f$ with $f$ unbounded above and there is an extra point.
For $x<a$ we have $F(x)\ge f(a)>f(x)$. For every such $x$
the point $(x,F(x))$ is a limit of good off-graph labels
of positive first samples. Indeed take good samples with
$X\to x$ so close at each chosen $Y$ that $(X-x)^2/Y\to0$,
and compare the supremum at $x$. In particular $J_D$ has
negative heights by the signs at those labels. The function
$F$ is strictly decreasing on $(-\infty,a)$. A constant open
piece would give good labels above its interior with $X=x$
by (1) of [the interval calculation](GRAPH_LAWS.md), whereas
$X>x$ there.

Apply the same argument to $(-t,-x)$ and obtain
$G(t)=\min\{x:(x,t)\in W\}$, strictly decreasing for $t>c$
and equal to $f^{-1}(t)$ for $t<c$. For $t>c$ we have
$G(t)\le f^{-1}(c)<f^{-1}(t)$. At each good off-graph
label above the graph the two coordinates are mutual extremes,
$t=F(x)$ and $x=G(t)$, by (1) and the two strict sample signs.
Consequently
$$
     F(x)\ge c\quad(x<a),\qquad G(t)\le a\quad(t>c).
$$
The first inequality also follows by testing $G(F(x))\le x$
and the second by testing $F(G(t))\ge t$. Both are strict
by strict monotonicity. Every $t>c$ lies in the closure of
the range of $F$ on $x<a$, using the approximation of
$(G(t),t)$ by good off-graph labels. The same holds for every
$x<a$ and the range of $G$ on $t>c$. Thus the two strictly
decreasing functions are continuous bijections of these
intervals and inverses by the mutual extremes on a dense set.
In particular their endpoint limits are $c,a$ and $c\ge f(a)$.

The same approximation by good off-graph labels works at
$(a,F(a))$ if $F(a)>f(a)$, avoiding this single point by
absence of atoms. These labels have $x<a$, so $F(a)=c$ in
that case. Likewise $G(c)=a$ if $G(c)<f^{-1}(c)$. Closedness
includes $(a,c)$ in $W$. For $x<a$, an extra point at
$t<F(x)$ above the graph would have $t\ge c$ and
$x\ge G(t)$, impossible by the inverse relation including
the endpoint. This proves that the whole extra set above
the graph is just the decreasing branch, with its endpoint
if that lies above the graph.

In fact $c=f(a)$. Otherwise choose a small disk centered
at $(a,c)$ disjoint from the main graph and its lower side.
Its boundary meets $W$ in a single point, by strict monotonicity
of both coordinates along the branch away from the endpoint.
The [bypass theorem](SLAB_BYPASS.md) excludes all area in
the disk. Yet each interior branch point there is a limit
of labels sampled off the graph, chosen in the support of
the area law. This contradiction proves the equality.

By reversing both coordinates we have the same alternative
below the graph. If both extra branches occur they meet it
at the same point. In fact let $a_+$ and $a_-$ be the two
abscissas. If $a_+<a_-$, then for $a_+<x<a_-$ the horizontal
line at $t=f(x)$ contains extra points on **both** sides.
Hence the graph label there can only have $U=0$, impossible
for positive area. But over this open interval $F=f$, and
first samples with $Y\downarrow0$ at an interior abscissa
give graph labels there. If $a_+>a_-$, the vertical line
between the two abscissas has extra points on both sides
of its graph point. Use second samples near their axis
for the same contradiction. In either argument the samples
can be taken from the full measure good set, using convergence
of maximizers to the strict extreme in the coordinate along
the axis.

## A test for a straight ray

Translate the meeting point to zero, subtracting the affine
terms of the two quadratics from the supports and translating
the material coordinates correspondingly. These changes preserve
the hypotheses. Reflect $x$ for the upper extra branch, so it
becomes an increasing continuous graph $u=g(s)$ on $s>0$,
with $g(0)=0$ and $g(s)>0$. At each such label the first
transverse coordinate is nonnegative and so is the second
in these reflected coordinates. Thus $a=e=0$ in the
[interval laws](GRAPH_LAWS.md), both open strips have the
positive sign, and the branch is uppermost and rightmost
in these coordinates. At a good label of slope $k$ we have
$$
                       b\le C_2\,\frac{s+u}{1+k}.                \tag{1}
$$
Indeed test (1) of the interval laws at a point on the original
graph with reflected coordinates $(-l,t')$, $t'\ge m_0 l$,
taking $l=s+2u/(k+m_0)$. This gives
$$
          b\big[(2k+m_0)s+u\big]\le
                      2\big(s+u/(k+m_0)\big)^2 ,
$$
as required. The same estimate holds on interchanging the
two axes and laws, using the bounds on the inverse of the
original graph.

We show that no secant of $g$ on $s>0$ can have slope greater
than one. First, $g-\lambda s$ cannot have a valley for
$\lambda>1$, meaning a strict drop below the smaller of
its two endpoint values on any compact subinterval.
Otherwise a strictly convex quadratic with slopes greater
than one, sufficiently close to $\lambda s$ up to translation,
could be slid from below to a contact in the interior.
Small perturbations of the linear term still have their minima
in a compact interior part. The
[sliding test](GRAPH_LAWS.md#how-to-use-a-support-at-a-prescribed-point)
gives good labels with $k>1$ and $\kappa>0$. This contradicts
the sign for $a=e=0$.

If there is a secant of slope greater than $\lambda>1$,
this no-valley property gives an initial open interval on
which all secants have slope at least $\lambda$. Indeed let
the secant be from $s_1>0$ to $s_2$ and compare with $s_2$
first at $s_1$ and then at every earlier point. Each earlier
value of $g-\lambda s$ is at most that at $s_1$, and they
are nondecreasing up to $s_1$. The function $g$ is concave
on that initial interval since a violation gives a valley
at the slope of the chord. Its derivative $k$ has a
nonincreasing representative, $k\ge\lambda$.

Almost every abscissa of this concave piece satisfies the
interval laws with the ordinary derivatives $g',g''$.
To justify use of length here, a tangent from above gives
all sufficiently small positive $Y$ as first samples at the
point. This follows from (1) of the interval laws, first
locally, then using separation and the fixed conjugate test
as in the sliding argument. On compact inner intervals the
range can be taken uniform. At each of these fixed $Y$ the
map $s\mapsto s-k(s)Y$ on differentiability points increases
distances by concavity, so a null set of first samples misses
almost every abscissa for almost every such $Y$. Use Fubini
and the almost everywhere second-order expansion of a concave
function. Equivalently, the image of a positive-length set of
abscissas, using all the small $Y$, has positive area.

There is a $c_\lambda>0$ with
$$
                    -\kappa b\ge c_\lambda k^2 .                 \tag{2}
$$
In (5) of the interval laws we have $t=1,p=\kappa b/2<0$,
so $z>1$ and $w=k^2 z$. The second density is nonnegative
at $-d$, hence $1+|p|\ge w/2$. This proves (2) at large
$k$. On a bounded range $k\ge\lambda$ a sequence $p\to0$
would have bounded $w,z$ and then $w,z\to1$ by those same
equations, impossible.

Combining (1) and (2) gives almost everywhere
$$
             -k'/k^2\ \ge\ c'_\lambda (1+k)/(s+g(s)).
$$
The nondecreasing function $1/k$ has bounded total increase
and its derivative integrates to at most that increase. The
right hand side has infinite integral at zero by the logarithm
of $s+g(s)$ on compact inner intervals. This contradiction
rules out the secant. Interchanging axes gives the reverse
bound on all secants. Thus $g(s)=s$. The other extra branch,
if present, is straight by the same proof with both original
coordinates negated.

If both branches occur, the positive part of the main graph
has the same properties $a=e=0$, and the upper extra branch
supplies the test at $(-l,l)$ for (1). The inverse graph
has the test supplied by the other branch. The negative
part works by reflection. This proves the pair of diagonals
in the two-branch case.

## A single extra branch cannot occur

Suppose the upper branch alone occurs. We have both $J_C$
positive and $J_D$ negative signs available. On $x>0$ the main
graph admits no negative $U$, because of the other point on
the horizontal line. Positive first samples near the axis
there give graph labels, forcing a positive sign in $J_D$ too.
On $x<0$ use negative second samples and the other point on
the vertical line to get the negative sign in $J_C$.

On the main graph to the right, $e=0$ and the same estimate
(1) gives $b\le C_3 x$. Since the first mean is positive,
$a<2b$ by the middle third bound, and $d\le3k^2 b$ by the
second mean. We claim that all secants there have slope
at least one. For $0<\lambda<1$ there is no hill of
$f-\lambda x$ above both endpoint values on any compact
subinterval. Otherwise use a strictly concave upper test of
positive slope less than one and the sliding argument. It gives
$\kappa<0,k<1$, impossible by the
[missing-end calculation](GRAPH_LAWS.md#a-missing-positive-end-on-the-second-interval).
A secant of slope less than $\lambda$ would therefore give an
initial convex piece of slopes at most $\lambda$, by the reversed
no-valley argument. At almost every abscissa there the laws
apply by small **second** samples from below. Indeed the
inverse is concave and the same distance estimate in the
inverse coordinate applies, with ordinary length preserved
up to bounded factors. On this piece $p=\kappa(a+b)/2$
has a uniform positive lower bound. Otherwise $p\to0$ in
(5) of the interval laws with $m_0\le k\le\lambda$ gives
$w\to1,t-z\to0$, inconsistent with $t\le1$ and $z=w/k^2$.
Thus $\kappa\ge c/x$, contradicting bounded increase of
the derivative. This proves the claim.

Apply the same argument with $(-t,-x)$ in place of $(x,t)$.
All secants on the negative side have slope at most one.
Consequently every point of $W$ satisfies $t\ge x$. At the
origin take $Y<0$ in the first open strip and $X=-Y$.
The origin is the unique maximizing label for this sample
by $Y(t-x)-x^2/2\le0$ and the description of $W$. Good samples
arbitrarily close must have labels approaching the origin.
The upper branch has no such negative transverse coordinate $Y$.
On the main graph to the right we proved $a,b,d=O(x)$.
To the left the transformed assertion gives the vanishing of
all transverse lengths as well, since $k$ and $1/k$ stay bounded.
The origin carries no atom. This is the required contradiction.

## A change at the pair of diagonals

Now $W=\{(\epsilon_1 r,\epsilon_2 r):\epsilon_i=\pm1,\ r\ge0\}$,
and both transverse intervals contain zero in their interiors.
The two conjugates in their respective strips are
$(|X|+|Y|)^2/2$ in each side's own coordinates.

Choose a smooth function $v$ supported in a compact subinterval
of $(0,\rho)$, with $[-2\rho,2\rho]$ in both transverse intervals.
Move the labels to
$$
   \big(\epsilon_1(r+\eta v(r)),\ \epsilon_2(r-\eta v(r))\big)
$$
with both bounds $(r^2+\eta^2 v(r)^2)/2$. This is the second
change in [the comparison](GRAPH_LIMIT.md). For example, extend
the displacement and first increment on each ray continuously
to a compactly supported field by using disjoint angular cutoffs
equal to one on the respective rays. The second increment is
then determined by the exact change of the width function.
For small $|\eta|$ both radii stay nonnegative. Maximizing
over the four signs gives on either side
$$
 \sup_{r\ge0}\{ r l-r^2/2+\eta j v(r)-\eta^2 v(r)^2/2\},
 \qquad l=|X|+|Y|,\quad j=|X|-|Y|.
$$
There is no change at $l\ge2\rho$, by the cost $(l-r)^2/2$
of using a perturbed radius and $|j|\le l$. On the remaining
compact set the maximizing radius is
$l+\eta j v'(l)+O(\eta^2)$ uniformly by strict concavity and
the derivative equation, with no change near zero. The increase
is therefore
$$
          \eta j v(l)+\frac{\eta^2}{2}
           \left(j^2 v'(l)^2-v(l)^2\right)+O(|\eta|^3).
$$
The linear term integrates to zero. On each side the integral
of the parenthesis is
$$
             4\int_0^\infty \big(l^3 v'(l)^2/3-lv(l)^2\big)\,dl.
$$
Use $v(l)=\psi(\log l)/l$ with smooth compactly supported
$\psi$. The result is $(4/3)\int(\psi'^2-2\psi^2)$, negative
after dilating any nonzero bump sufficiently and translating
its support below $\log\rho$. This violates (3) of the graph
theorem. Thus there is no extra point.

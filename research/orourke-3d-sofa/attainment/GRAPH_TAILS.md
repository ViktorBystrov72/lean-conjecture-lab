# Why an unbounded material strip cannot be supported on the graph alone

Suppose in the [graph theorem](GRAPH_LIMIT.md) that $W$ is the
graph of $f$, the area is nonzero and at least one open material
strip is unbounded transversely. We derive a contradiction using
only the area laws, their first moments and finiteness on the entire
slope plane. We keep the notation of the
[two interval laws](GRAPH_LAWS.md), including $K=k^2$. Every
secant slope of $f$ is in $[m_0,M_0]\subset(0,\infty)$.

## Two radii at a graph point

For $q=(x,f(x))$ and a candidate slope $k$ put
$$
 \Delta(h)=f(x+h)-f(x)-kh,\qquad
                  \sigma(h)=(f(x+h)-f(x))/h .
$$
Define
$$
 \alpha=\inf_{\Delta(h)<0}\frac{h^2}{2|\Delta(h)|},
 \qquad
 \beta =\inf_{\Delta(h)>0}\frac{h^2}{2|\Delta(h)|}.
$$
An empty infimum is infinity. For $\widehat\alpha,\widehat\beta$
multiply each quotient inside the corresponding infimum by
$\sigma(h)^2$. A positive $\beta$ permits a supporting parabola
from above, with radius $\beta$, and a positive $\alpha$ one
from below. If both are positive, $f'(x)=k$.

Let $A,B,E,D$ denote the extents from zero of $J_C$ in the
negative and positive directions and of $J_D$ in the negative
and positive directions, respectively. They may be zero or
infinite. At a good label,
$$
 \begin{split}
        a&=\min(A,\alpha), & b&=\min(B,\beta),\\
        d&=\min(kD,K\widehat\alpha),&
        e&=\min(kE,K\widehat\beta).
 \end{split}                                                     \tag{1}
$$
Indeed substitute the two points in (3) of the interval laws into
(1) there and use the conjugate representation. Every smaller
positive displacement satisfying these bounds gives an actual
sample point in the face. The endpoint follows by closedness.
There are good labels with $L=\max(a,b,d,e)$ arbitrarily large,
since all interior samples are accounted for up to null sets,
at least one strip is unbounded and $k$ is bounded away from
zero and infinity.

### Which signs can be unbounded

In the two intervals $[-a,b],[-d,e]$ both the largest negative
length and the largest positive length are at least $cL$, with
$c>0$ depending only on $m_0,M_0$. For example if $b=L$ and
both negative lengths are $o(L)$ the first mean is at least
$L/3-o(L)$ by the middle third bound, and the second cannot
equal $-K$ times that mean. The other cases use the same bound
and interchange of the means. Nonnegative densities therefore
give $|\kappa| L\le C_0$. Their common mass is comparable with
$L$ since an interval of length at least $L$ has density one
at zero and nonnegative affine density throughout. Thus both
intervals have length at least $c' L$.

It follows that at least one extent in each of $(A,D),(B,E)$
is infinite, and at least one in each of $(A,B),(D,E)$ is
infinite. By (1), using $m_0^2\le\widehat\alpha/\alpha,
\widehat\beta/\beta\le M_0^2$ when finite and positive,
we obtain at every good label with large $L$
$$
                     c_1 L\le\alpha,\beta\le C_1 L.             \tag{2}
$$
In particular both are finite. The lengths associated to infinite
extents are then comparable with $L$ and all other lengths stay
bounded. We can reflect both coordinates or interchange the
two axes, the supports and the laws, taking the inverse graph
in the latter operation. Thus there are only three cases, listed
by the lengths that grow with $L$:
$$
                (b,d),\qquad(a,b,d),\qquad(a,b,d,e).            \tag{3}
$$

There can be no global affine upper or lower support of $f$ at
any point. Indeed an upper support of slope $k$ gives arbitrarily
large first positive or second negative displacements at this
point by the appropriate infinite extent and (1) of the interval
laws. Use the corresponding two signs for a lower support.
This contradicts local boundedness of subgradients of the finite
convex functions. This argument only needs the sufficiency of
the displacement inequalities and applies even without a good
label at the point.

## The two envelopes at large radius

For $R>0$ let $f^+_R$ be the infimum of the parabolas with
second derivative $1/R$ majorizing $f$, and $f^-_R$ the
supremum of those with second derivative $-1/R$ minorizing
$f$. Equivalently subtract $x^2/(2R)$ and take the concave
majorant for the first, add it and take the convex minorant
for the second, undoing the subtraction or addition afterwards.
Write $H_R^\pm$ for their contact sets with $f$.

Here are elementary facts about these envelopes. They are finite
and differ from $f$ by at most $M_0^2R/2$, using a tangent
parabola at the point with that much vertical allowance and
zero slope there. Each contact set is closed and has points
arbitrarily far in either direction, by optimizing $f$ against
parabolas centered arbitrarily far away. A contact has a global
supporting parabola of the stated kind by the supporting line
of the concave or convex envelope. Every such slope lies in
$[m_0,M_0]$ by the two directions of secant comparison.
Between successive contacts the envelope has constant prescribed
second derivative. Indeed a convex minorant must be affine in
an open gap, by replacing a sufficiently short piece strictly
below the obstacle by its chord if it is nonaffine. Negate
for the concave majorant. At the two endpoints of a gap the
parabola continued across the whole line is supporting. Thus
each gap has length at most $(M_0-m_0)R$ by the difference
of its endpoint slopes.

For all sufficiently large $R$, every contact of either sign
has **both** tangent radii at least $c_2 R$, with the slope
of the prescribed support. For instance at an upper contact
take the displacements in (3) of the interval laws at a
sufficiently small fixed multiple of $R$ on side $b$ or $e$
with infinite extent. These points lie in the open domain,
and the maximizing graph label is unique by the strict
quadratic gap for every nonzero $h$. Approximate by good
samples in that strip, as in the
[unique support argument](GRAPH_LAWS.md#how-to-use-a-support-at-a-prescribed-point).
Their corresponding $k$ values tend to the prescribed slope
by the displacement formulas, since the transverse sample
coordinate stays nonzero. Inequalities (2) pass to the limit
in the two tangent comparisons against every fixed point.
This proves the assertion and also uniqueness of the slope.

Consequently $f^\pm_R$ are $C^{1,1}$, with derivative Lipschitz
constant at most $C_2/R$. At a contact, every supporting
parabola has the derivative of $f$ there, giving differentiability
of the envelope. On the contact set the two comparisons at
each pair of points give the Lipschitz bound on $k$. On gaps
the derivative is affine with absolute slope $1/R$, giving
the same global conclusion. At almost every contact abscissa
the laws hold with $k,\kappa$ the envelope derivatives and
$L\ge c_3 R$. To see this assertion in ordinary length measure,
use all small displacements of the appropriate infinite sign.
For a fixed small $Y$ on side $C$ the map $x\mapsto x-kY$
increases distances by a factor at least $1/2$ on the contact
set, by the Lipschitz bound for $k$. For $D$ use
$x\mapsto f(x)-U/k$ at small fixed $U$, with lower factor
$m_0/2$. Thus a positive-length exceptional set would account
for positive material area by Fubini. Use compact subsets if
needed. At almost every contact of positive density, comparison
along this set identifies the Taylor coefficients of the
envelope with those of the Lipschitz groups in the interval
calculation. Finally the contact radius itself in (1) and
the appropriate infinite extent imply the lower bound on $L$.

A related fact will be useful. There are both upper and lower
gaps for all sufficiently large $R$. If, for instance, $f=f_R^+$
along arbitrarily large radii, the concavity of
$f-x^2/(2R)$ gives concavity of $f$ by taking a limit.
A supporting line is impossible. Also the gap sets are nested
as the radius increases, because any upper or lower contact
for the larger radius remains one for the smaller radius.

## Choosing distant slopes

Define $m$ and $M$ as the limits of the infimum and supremum
of all secant slopes over intervals of length at least $T$,
as $T\to\infty$. Thus $m_0\le m\le M\le M_0$. Good labels with
$L\to\infty$ have all limiting slopes in $[m,M]$, by using
$|h|=\sqrt L$ in (2). For any fixed large $R$ both envelopes
have the same distant slope bounds as $f$, since their differences
from $f$ are bounded.

If $m<M$, there are sequences of good labels with
$$
 \begin{array}{lll}
 L\to\infty,& k\to M, &\kappa>0,\\
 L\to\infty,& k\to m, &\kappa<0.
 \end{array}                                                     \tag{4}
$$
For the first take $m<\lambda<M$ and the lower envelope
at large $R$. If its derivative $v$ has no set of positive
length where $v>\lambda$ and $v'>0$, then $(v-\lambda)_+$
is nonincreasing by absolute continuity. The distant secants
give a point with $v>\lambda$ and a point with $v<\lambda$.
Thus for some $\lambda'>\lambda$ the function
$f_R^-(x)-\lambda' x$ tends to $-\infty$ at both ends.
So does $f(x)-\lambda' x$, giving a global affine upper
support. This is impossible. The desired positive derivative
of $v$ occurs only on contacts, since the derivative on gaps
is $-1/R$. Use the length statement above and then let $R$
increase and $\lambda$ tend to $M$. For the second sequence
use the upper envelope, for which absence of a negative
derivative of $v$ on $v<\lambda$ would make
$(\lambda-v)_+$ nonincreasing and give a lower affine support.
If $m=M$, (4) still holds. Otherwise for some arbitrarily
large radius an entire lower envelope would be concave, or
an entire upper envelope convex. A function of either type
with equal distant bounds must be affine by monotonicity of
secants, again impossible by contact.

### Bounds for the two quotients

For large $L$, both $\widehat\alpha/\alpha$ and
$\widehat\beta/\beta$ have all limit values in $[m^2,M^2]$.
In addition, when $m<M$ there are strict improvements:
$$
 \begin{array}{ll}
   k\to M &\Longrightarrow\quad
      \liminf\min(\widehat\alpha/\alpha,\widehat\beta/\beta)>m^2,\\
   k\to m &\Longrightarrow\quad
      \limsup\max(\widehat\alpha/\alpha,\widehat\beta/\beta)<M^2 .
 \end{array}                                                     \tag{5}
$$
Indeed in each infimum one may take nearly minimizing steps
of length at most $C_3 L$, by (2), the Lipschitz bound and
$\sigma\ge m_0$. At steps with $|h|/L\to0$, $\sigma-k\to0$
by (2). At all remaining steps, after subselection the lengths
are comparable to $L$ so the distant bounds apply. When
$k\to M>m$, the initial fraction $\epsilon$ of such a secant
has slope at least $M-(M-m)/3$ by (2) for a sufficiently
small fixed $\epsilon>0$ and all late terms. The rest has
limiting slope at least $m$. This yields a strict improvement
for the whole secant. Reverse the bounds at $k\to m$.
Use almost minimizers of the hatted infimum for a lower bound
on its ratio, and of the unhatted infimum for an upper bound.
This proves all the assertions, also when $m=M$ for the
nonstrict statement.

## The three possibilities for the long intervals

Divide $a,b,d,e$ by $L$, multiply $\kappa$ by $L$, and use
subsequential limits. The preceding bounds ensure compactness,
positive mass and strict positivity of exactly the lengths
listed in the corresponding case of (3). We now use the
[algebraic consequences of the laws](GRAPH_LAWS.md#two-algebraic-consequences).
In limits where they occur as positive lengths,
$d/a$ and $e/b$ equal the limits of $K\widehat\alpha/\alpha$
and $K\widehat\beta/\beta$, respectively.

* **Two long intervals, $b,d$.** The first sequence (4) has
  limiting $K=M^2$ and $p\ge0$, forcing $M\le1$ by the
  sign rule with $a=e=0$. The second forces $m\ge1$.
  Thus $m=M=1$, and along every sequence of large labels
  $\kappa L\to0$ by the same sign rule.
* **Three long intervals, $a,b,d$.** The second sequence
  has limiting $p\le0$ and $a>0$, forcing $m>1$ by the
  missing-end calculation. The first sequence thus has
  $d/a\ge K m^2>K$ in the limit, so $K=M^2\le3$ there.
  The inequality $w-z\le1-t$ in that calculation reads
  $d(K-1)\le 2K a$. Hence
  $$
                        M^2-1\le 2/m^2 ,
  $$
  strictly if $m<M$ by (5). In particular if $m<M$ then
  $m^2<2$. In the case $m=M$ we have $m^2\le2$ as well.
  The second sequence now gives $d(K-1)\ge2K a$ and
  $m^2-1\ge2/M^2$. For $m<M$ the two conclusions would
  give
  $$
                   m^2 M^2 < 2+m^2 < 2+M^2 \le m^2 M^2.
  $$
  Thus $m=M=\sqrt2$. In any large-label limit
  $K=2,\ d/a=4$, so $w-z=1-t$. The strict clauses for
  $p\ne0$ imply $\kappa L\to0$.
* **Four long intervals.** If $M>1$ and $m<M$, take the first
  sequence. By (5) both $d/a$ and $e/b$ in the limit are
  strictly greater than $M^2m^2$. The interval containment
  calculation implies $Mm<1$. The inverse graph has upper
  bound $1/m>1$ and lower bound $1/M$, so the same argument
  gives $Mm>1$. If $m<M\le1$ start with the inverse.
  Thus $m=M$. In this case if $M>1$ both ratios would be
  $M^4>1$, again impossible, and $M<1$ is excluded by the
  inverse. At $m=M=1$ we have in every large-label limit
  $d=a,e=b$, so (4) of the interval laws requires
  $$
        0=(b^2-a^2)/2-\kappa(b^3+a^3)/3.
  $$
  If $\kappa\ge0$ then $\rho=a/b\le1$ and
  $$
         0\le\kappa b=\frac{3(1-\rho)}{2(1-\rho+\rho^2)}\le1.
  $$
  Therefore $\rho\ge1/2$ and $\kappa a\le1/2$. For the
  latter inequality one uses $(2\rho-1)^2\ge0$. Reverse the
  intervals for $\kappa<0$. Reverting to actual large labels
  gives the uniform bounds
  $$
         \tfrac12-o(1)\le\alpha/\beta\le2+o(1),\qquad
         \kappa\alpha\le\tfrac12+o(1),\qquad
         -\kappa\beta\le\tfrac12+o(1).                          \tag{6}
  $$

## Comparing a gap with the other envelope

For the first two cases take any upper gap $(s,t)$ at large
radius $R$. Its endpoints are also contacts of the lower envelope
of radius $c_2 R$, with $c_2$ decreased if necessary. Their
derivatives agree with those of $f$ and have difference
$(t-s)/R$. On the lower envelope the derivative increases
at rate at most $o(1)/R$ almost everywhere on contacts, by
$L\ge c_3 c_2 R$ and $\kappa L\to0$. On gaps it decreases.
Integration contradicts the endpoint difference.

In the four-interval case (6) also applies at **every** upper
or lower contact of radius $R$ for the ratio of the two radii
in the direction needed here. For instance $\beta\ge R$
at an upper contact implies $\alpha\ge(1/2-o(1))R$.
To check this at a prescribed contact, use first positive
samples with $Y$ arbitrarily close to $R$ from below in the
approximation argument for (2). Good samples converging to
one such sample have $\beta\ge Y-o(1)$ and $L\ge Y-o(1)$.
Pass their lower tangent comparisons to the limit before
letting $Y$ increase. This proves the assertion uniformly
by the large-label estimates. Use negative first samples for
the reverse assertion.

Take $R\to\infty$ and a gap of length $\ell$ at least half
the supremum of the lengths of all gaps of either sign at
radius $R$. This supremum is finite and positive. Reflect both
axes if needed, so that the chosen gap is upper. Choose
$H=(1/2-o(1))R$ slightly below $R/2$ so that both endpoints
are lower contacts of radius $H$. On the entire lower
envelope $G=f_H^-$,
$$
                 -1/H\le G''\le (1+o(1))/R
                           \qquad\text{almost everywhere}.      \tag{7}
$$
Indeed on the contact set use $\alpha\ge H$ and (6), and on
gaps the derivative decreases at rate $1/H$. Across the chosen
gap $G'$ increases by exactly $\ell/R$ as before.

Use the left endpoint as origin, measure horizontal distances
in units of $\ell$ and heights in units of $\ell^2/R$.
We retain $G,f$ for the scaled functions. On $[0,1]$,
$$
       \int_0^1|G''-1|\longrightarrow0
$$
by the endpoint equality and the upper bound in (7).
There is a good lower contact $x\in[1/3,2/3]$ with
$$
       \int_I |G''-1|\le o(1)|I|
     \quad\text{for every interval }I\subset[0,1]\text{ containing }x .
                                                                    \tag{8}
$$
Indeed the noncontact set has length $o(1)$ because there
$G''=-R/H$. For the averages use the weak maximal inequality
on the line, with threshold the square root of the displayed
integral (or any positive vanishing threshold if it is zero).
Equivalently select disjoint bad intervals with triples
covering a compact subset of the bad set by the finite greedy
covering argument. Their summed lengths are at most the
integral divided by the threshold. Thus we may insist that
the chosen contact satisfies (6) and all the other almost
everywhere assertions. At this point
$\kappa R=1+o(1)$ in original units by differentiation of
(8), so $\alpha/R\le1/2+o(1)$ by (6).

Yet for every $y$ with $|y-x|\le2$, in scaled coordinates,
$$
       f(y)\ \ge G(y)\ \ge G(x)+G'(x)(y-x)
                                  -\frac{(y-x)^2}{2(3/5)} .    \tag{9}
$$
Indeed integrate the second derivative from $x$. On the part
in $[0,1]$ dropping the positive term leaves an error
$o(1)|y-x|^2$ by (8). The part outside has length at most
$(5/6)|y-x|$ and contributes at worst
$-(2+o(1))(5/6)^2 |y-x|^2/2$ by (7). This proves (9) with
room since $2(5/6)^2<5/3$.

Now $x$ must be a lower contact at radius $3R/5$ in original
units. If it is in a gap there, the gap has scaled length at
most two by nesting and the original choice of $\ell$.
Both endpoint values satisfy (9). After adding the quadratic
of second derivative $5/3$ the lower envelope of this new
radius is affine in the gap, and its endpoint values are
above the same affine lower test through the value of the
obstacle at $x$. It cannot lie strictly below that value,
a contradiction. The contact implies $\alpha/R\ge3/5$,
contrary to the choice in (8).

This exhausts (3) and excludes unbounded transverse intervals
on the entire graph.

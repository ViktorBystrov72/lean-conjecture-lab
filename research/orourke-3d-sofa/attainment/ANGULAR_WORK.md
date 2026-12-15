# A quantitative test at a one-sided increase of angle

This note removes the lower oscillation assumption of
[the rough extreme argument](ROUGH_EXTREME.md) for a Hölder
exponent close to one. The resulting [exclusion](RUNNING_MINIMUM.md)
uses the estimate on one contact at a time.

Use the separated arc, isolated slab, free contacts, continuous
frame and speed bounds of that argument. Either order of the
two contacts is allowed, with reflection of the material where
necessary. Take an interior parameter as zero and the fixed
frame $T_*,U_*,N_*$ at zero. Put
$$
      \alpha=\frac{9999}{10000},\qquad
          k_*(v)=\frac{T(v)\cdot U_*}{T(v)\cdot T_*}.
$$
Assume the frame is Hölder continuous with exponent $\alpha$
on a neighborhood of zero. Suppose for some $a_0>0$
$$
                      k_*(v)\ge a_0 v
                  \quad\text{for all sufficiently small }v>0.   \tag{1}
$$
There is **no assumption on its sign to the left**.

**Theorem.** There is a positive $s$ such that $N_*+s U_*$
supports the first hull at $P(0)$. In particular
$$
                      \int_0^b k_*(v)\,dv\le K_0 b^2            \tag{2}
$$
for all sufficiently small $b>0$. The constant and the range
in (2) may depend on the base and on the contacts.

The issue is that normalization by the Hölder bound can give
an identically zero angular limit. We keep explicit errors in
the [alternating step argument](STAIRCASE.md) and use two
different heights on each side of the height of interest.

## An expansion on a fixed square

Let $L\downarrow0$ be the physical slope scale. Write
$$
                     d=L^{1/10000},\qquad e=L^\alpha=d^{9999}.
$$
Use $C,D,w$ for the supports and width in the units of $L$,
as in [the averaged cut](AVERAGED_CUT.md). Work on a fixed
square about the origin with a little room to spare. Any
fixed larger square can be used. All constants below are
independent of $L$. Functions introduced in this calculation
can depend on $L$.

In the parameter windows $v=L\tau$, write $(X,Y),(U,V)$
for the selected horizontal material coordinates in these units.
Take $x=X$ as parameter along the curves and put $h(x)=V$.
Use $z=h^{-1}(t)$ when $t$ is an independent variable.
Both $X,V$ as functions of $\tau$ are increasing bi-Lipschitz
with common bounds, so this chart is available on every fixed
compact range for small $L$. Define
$$
 k(x)=k_*(v)/e,\qquad
 p(x)=\int_0^x k(u)\,du,\qquad
 q(t)=-\int_0^t k(h^{-1}(u))\,du .
$$
The function $k$ has uniformly bounded Hölder constant of
exponent $\alpha$. We have
$$
    k(0)=0,\qquad k(x)\ge c d x\quad(x\ge0)                      \tag{3}
$$
on fixed compact intervals by (1). Moreover $Y=e p(X)$
and $U=e q(V)+O(L^2)$, with the latter error also bounded
by $K L^2$ in Lipschitz seminorm. Indeed each unit tangent
has $N_*$ component $O(L)$ on compact windows. Orthogonality
then says the two projected ratios sum to $O(L^2)$.
Use the bounded speeds to integrate.

Define
$$
 \begin{array}{ll}
     c(x,t)=A(x)+t p(x), & A'(x)=-q(h(x))-h(x)k(x),\\
     b(x,t)=B(t)+x q(t), & B'(t)=-p(z)+z k(z),\\
     A(0)=B(0)=0,        & F=-c-b .
 \end{array}
$$
Here $c,b$ are functions, distinct from unspecified scalar
constants. We have
$$
 \begin{split}
       F_x&=(h(x)-t)k(x)+q(h(x))-q(t),\\
       F_t&=p(z)-p(x)-(z-x)k(z).                                \tag{4}
 \end{split}
$$
In particular both derivatives are uniformly Hölder continuous
of exponent $\alpha$ on compact sets, and $F(0,0)=0$.

We claim that
$$
   g=(w-C-D)/e=F+u+v,\qquad
    \|u\|_\infty+\|v\|_\infty+
                \operatorname{Lip}_t u+\operatorname{Lip}_x v
                                     \le K d^{200}.              \tag{5}
$$
We include details of the estimates, since qualitative
convergence does not imply (5).

1. At the base the physical transverse increments on a window
   of radius $r$ are $O(r^{1+\alpha})$ by the Hölder bound.
   The [uniform displacement estimate](ANISOTROPIC_LIMIT.md#a-uniform-estimate-in-terms-of-the-curves)
   with weight exponent one gives $E(r)\le K r^\alpha$ in the
   notation of the averaged cut. In particular
   $E(TL)\le K T e$ for $T\ge1$ in its small scale range.
   Apply [the power estimate](AVERAGED_CUT.md#consequences)
   with growth exponent one, so the scale multiplier is
   $e^{-1/15}$. All needed physical scales tend to zero.
   This applies on each fixed square by enlargement by a
   fixed factor. The error of either support relative to
   the corresponding curve support is at most $K e^{1+1/45}$.
2. At a curve parameter $X$ write $(a,b_1)$ for its slope.
   The sample sums are the gradient of $w$, so
   $$
        a=X+e q(h(X))+O(L^2),\qquad
        b_1=h(X)+e p(X)+O(L^2)
   $$
   with Lipschitz errors of the same order on compact ranges.
   On the curve the derivative in $X$ of $(C(a,b_1)-a^2/2)/e$
   is
   $$
        ((X-a)/e) a'+p(X)b_1'
                       =-q(h(X))+p(X)h'(X)+O(e)
   $$
   almost everywhere by the selected support inequalities.
   This is the derivative of $c(X,h(X))$ up to $O(e)$.
   Integrate from zero. For the second side the corresponding
   derivative is $q(h(X))-p(X)h'(X)+O(e)$, giving $b(X,h(X))$
   with the same error.
3. At an arbitrary bounded $(x,t)$ use the [curve pairing](STAIRCASE.md#limits-giving-the-transverse-seminorms).
   For the first curve, after subtracting $x^2/2$ and dividing
   by $e$, a parameter with slope $(a,b_1)$ contributes
   $$
                c(x,t)+O(e+|x-a|)-(x-a)^2/(2e).
   $$
   The estimates follow from step 2, $|X-a|\le K e$ and
   the uniform Lipschitz bounds on compact ranges. The diagonal
   quadratic separation confines maximizing parameters to such
   ranges, and a choice with $a=x$ is available. Completing
   the square gives $c(x,t)+O(e)$ for the first curve support
   in these units. Interchange the coordinates and the two
   sides for the second.
4. Thus the normalized split errors of the two true supports
   differ from $c,b$ by at most $K e^{1/45}$. The transverse
   Lipschitz errors satisfy the same estimate on a smaller
   square by convexity and affinity in the respective variables,
   using fixed secant lengths. The width remainder after
   subtracting $(x^2+t^2)/2$ and dividing by $e$ is $O(L^2/e)$
   in $C^1$. Include it in the first error. Since
   $9999/45>200$, (5) follows.

## Two heights with appreciable slack of either sign

Set $\tau=d^4$. On
$$
                  |x|\le d^{24},\qquad d^8\le t\le1/2           \tag{6}
$$
we have $F_x\ge d^{18}$ for small $d$. Indeed at $x=0$ use
$-q(t)\ge c d t^2$ by (3), and the change in $F_x$ is bounded
by $K d^{24\alpha}$.

On **each** of $[d^8,\tau/2]$ and $[2\tau,1/2]$ there is a
height with $|F(0,t)|> d^{80}$. Otherwise on one entire
interval the derivative $F_t(0,t)$ would have absolute value
at most $K d^{39}$. Compare with a secant of length $d^{40}$
in one available direction, using (4) and
$40\alpha>39$. Change variable to $z=h^{-1}(t)$. By (4),
$$
        \left|\frac{d}{dz}\frac{p(z)}z\right|
             =\frac{|F_t(0,h(z))|}{z^2}\le K' d^{23} .
$$
Here $z\ge c d^8$. But at the two ends of the first interval
the average $p(z)/z$ is respectively at most $K d^{8\alpha}$
and at least $c d^5$. At the ends of the second interval
the corresponding bounds are $K d^{4\alpha}$ and $c d$.
These follow by integration of (3) and the Hölder upper bound
from zero. In either case the difference is impossible on a
bounded $z$ interval. No differentiation of the speeds is used.

## The narrow region without area

At physical scale $L$, in the scaled coordinates there is
no point of the support of the paired area with
$$
                       t=\tau,\qquad |x|\le d^{150}.             \tag{7}
$$
Suppose there is one. It has $g=0$ by the paired area identity
and closedness of the equality set. Thus $|F(0,\tau)|\le K d^{150}$
by (5) and the fixed derivative bounds. Use the previous two
heights and take the first hits of $|F(0,t)|=d^{80}$ when
going down and up from $\tau$. Denote them by $t_-,t_+$.
Throughout $[t_-,t_+]$ the zero of $F(\cdot,t)$ in (6) exists,
is unique and gives a continuous graph $x=f(t)$, with
$$
    |f(t)|\le d^{62},\qquad
    |f(t_\pm)|\ge c d^{80},\qquad |f(\tau)|\le K d^{132}.
$$
Use the derivative lower bound to locate each root, and the
uniform upper bound for the middle estimate. In particular the
right side of (6) is strictly allowed and the left side is
strictly forbidden for $g$ on this height interval.

Here are the details of the [area exclusion](STAIRCASE.md#removing-all-the-area-on-an-open-patch)
with shrinking constants. Choose a closed auxiliary interval on
each side of $\tau$, strictly away from $\tau$, and a cut inside
it. We can arrange that the root at the cut differs from the
root at **each** end of that interval by at least $c' d^{80}$.
Indeed between $\tau$ and the respective first hit take the first
successive levels at fractions $1/4,1/2,3/4$ of the total signed
change in the root. Use the middle level for the cut.

Any allowed continuum in the auxiliary rectangle disconnected
there from the right side has $|x-f(t)|\le K d^{182}$. This
follows by (5) and the lower bound on $F_x$, since any point
farther to the right connects horizontally to the right.
A crossing between the cut and either end would therefore
have the fixed endpoint separation needed in the [step proof](STAIRCASE.md#proof)
with total distance in the increasing $x$ direction at least
$c''d^{80}$ before stopping. Orient the $t$ axis appropriately
for each crossing, and interchange the two coordinates and
the two errors in (5). The sum inequality (3) of that proof
would give
$$
              (d^{18}-K d^{200}) c'' d^{80}\le K' d^{200}.
$$
This is impossible. The lower bound on the individual step
lengths in the proof need only hold separately for each $L$.

It follows by boundary bumping that all used points on each
cut connect to the right side in their auxiliary rectangle.
The replacement by the intervening right side and the two
allowed components there avoids an open neighborhood of the
point (7). The [same strict gain argument](STAIRCASE.md#removing-all-the-area-on-an-open-patch)
gives zero area there. This contradicts the choice of the
point and proves (7).

## From a narrow region to a true support

Use unscaled slopes $(\xi,s)$ with support function $C_{\rm phys}$
based at $P(0)$. Every sufficiently small $s>0$ is uniquely
$s=Ld^4$ for the above increasing power of $L$. At this
height the minimizing $\xi$ of $C_{\rm phys}(\xi,s)$ all
satisfy
$$
                   |\xi|/L\le K\sqrt e<d^{150}.
$$
Indeed the scaled support differs from $x^2/2$ by $O(e)$ on
the unit square, so comparison to zero and convexity give
the bound. Thus every minimizing label lies off the closed
area support by (7). For fixed $s$ this is also true of the
minimizers of $C_{\rm phys}(\xi,s')-X\xi$ on a product
neighborhood of $(0,s)$ in $(X,s')$, by compactness and the
strict comparison at the ends of the scaled unit interval.
The [material section argument](ROUGH_EXTREME.md#a-missing-cone-implies-two-actual-supporting-planes)
needs just this open neighborhood, with no uniform lower
bound on its size. It gives $C_{\rm phys}(0,s)=0$ for all
small $s>0$.

Apply any one of those supporting planes to the selected
curve for $v>0$. The [diagonal bound](TURN_WITH_JUMPS.md#geometry-in-small-cones)
and the positive lower bound on the longitudinal speed give
$$
   c s\int_0^b k_*(v)\,dv
      \le s U_*\cdot(P(b)-P(0))
      \le N_*\cdot(P(0)-P(b))\le K b^2 ,
$$
using (1). This proves (2).

# The area balance below a removed family of slab tests

This comparison uses [the smooth pair](SECOND_PLANES.md) and
[the paired areas](MOVING_SLABS.md). The estimate is local and
uses no spacing of the approaching components. It concerns the
gain before adding the two reconnecting cuts. There is a separate
issue of comparing those costs with this gain.

## Material coordinates

Use a sufficiently short compact parameter interval in the smooth
case with $a,b,\omega>0$, with some space at either end. Write
$P'=aT$, $Q'=bU$, $N=P+Q$, where $Q$ is on the reflected hull.
As in [the cubic comparison](CUBIC_CONTACTS.md) put
$m=M(t,s)$, $h=t-s\ge0$ for the nearby allowed normals.
Here $T$ denotes the tangent to the upper contact curve. Use
coordinates on the physical upper side
$$
              z=P(\tau)-B U(\tau)-D N(\tau).
$$
We take $B\ge0$, with inward depth $D$. In this note $B$ is
a transverse coordinate. The old material locally has the form
$D\ge D(\tau,B)$ in a small box, using the same letter for the
boundary depth. The boundary is the supremum of
$$
 d_m(\tau,B)=
   \frac{m\cdot(P(\tau)-B U(\tau))-C_1(m)}{m\cdot N(\tau)}
$$
over the nearby moving planes. The zero bound is included.
These functions have uniformly bounded first derivatives.
Here and throughout the proof we shrink the parameter interval,
the cap and then the material boxes as needed.

We justify the use of this representation including possible
distant supporting planes. At a parameter where $N$ is an
extreme ray of the upper normal cone, the extra plane in (1)
of [the second plane theorem](SECOND_PLANES.md) excludes any
other supporting normal on the $-U$ side. Choose such a parameter
in the interior by that theorem. Every supporting normal there
annihilates $T$. Away from a chosen small cap about $N$, all
active moving planes therefore have strictly positive $U$
component. Their $N$ component need not be positive. However
on $B\ge0$ and $0\le D\le c B$ for a sufficiently small fixed
$c$, all those tests hold by support at $P(\tau)$ and
compactness after shortening the interval. All fixed tests are
strict near the arc. Inside the cap the depth functions have
upper bound $cB/2$ after shrinking the cap, since $P(\tau)$
passes all moving planes and $|m\cdot U(\tau)|$ is small.
One can choose the constants compatibly. Indeed distant
supports with $m\cdot N$ near or below zero have $m\cdot U$
bounded below away from zero at the central parameter, since
$-N$ cannot support there. For supports with $m\cdot N>0$
the positive $U$ component alone suffices, even arbitrarily
close to the rim of the chosen cap. This gives the graph in the
indicated wedge, which suffices for all comparisons. Local
filling follows by strictness of the fixed tests and the
[attachment argument](SLAB_CURVES.md#a-quadratic-upper-support-estimate).
In particular each graph point can be joined to the selected
curve. Shrink the interval for the reflected side too, choosing
a parameter extreme on both sides.

Every material contact of a moving normal with $h$ sufficiently
small and $t$ in the interval is near $P(t)$, by compactness
and the singleton property at $N(t)$. It has $D\ge0$ by
support at $N(\tau)$. A point with $B<0$ must have
$D\ge c'|B|$ by the extra support with uniformly positive $U$
component, so cannot be such a contact for small $h$. Contacts
with $B=0$ must have $D=0$ and are area-null. These observations
include **all** samples in the conditional area law of any
sufficiently close label, up to the usual null sets.

Here are uniform estimates at a point of equality with
$d_m(\tau,B)=D(\tau,B)$:
$$
 \begin{aligned}
   B&\le C h,\qquad |\tau-t|\le C\sqrt{hB},\qquad
                   0\le D\le C h B,\\
   c h&\le (d_m)_B\le C h,\qquad
                   |(d_m)_\tau|\le C\sqrt{hB}.                 \tag{1}
 \end{aligned}
$$
The bounds for $|\tau-t|$, $d_m$ and its two derivatives
also hold whenever $d_m\ge0$ and $B\le C_1h$ with fixed $C_1$,
without requiring this plane to be active. Put $q=t-\tau$.
The strict second derivative along $P$ gives
$$
      c q^2 + (m\cdot N(\tau))d_m
               \le B(-m\cdot U(\tau)),\qquad
            -m\cdot U(\tau)=b(t)h+o(h)+O(|q|).
$$
At equality with the old graph one has in addition
$D\ge c B^2$ by the containing ball at $P(\tau)$.
For the bound $B\le Ch$ it is convenient to use the containing
ball at $P(t)$ directly. In its frame $m=vN(t)-wU(t)$
with $v\to1$ and $w\asymp h$. The excess is nonnegative,
so the bound on the squared distance by the depth gives
$|z-P(t)|\le Ch$. This implies $B,|q|\le Ch$.
Now the displayed inequality yields $q^2\le C h B$.
The same conclusion holds for $d_m\ge0$ if $B\le C_1h$,
by absorbing $C B|q|$. For $|q|\le c_2 h$ the lower bound
on $-m\cdot U(\tau)$ is immediate. Otherwise $q^2\ge c_2^2 h^2$
and the first inequality gives it for $B\le C_1h$. This
proves the transverse estimates. Differentiation gives
$$
     (d_m)_\tau=(a+\omega B-a d_m)
           \frac{m\cdot T(\tau)}{m\cdot N(\tau)}
                 + b B+b d_m(d_m)_B ,                          \tag{2}
$$
where $a,b,\omega$ on this line are evaluated at $\tau$.
Since $m\cdot T(t)=0$ this proves the last bound of (1).

After removing some tests the diagonal need no longer touch
only the selected curve. Its envelope satisfies
$$
                0\le D_\Delta(\tau,B)
                   =\max_t d_{N(t)}(\tau,B)\le C B^2 .           \tag{2a}
$$
Indeed $t=\tau$ gives zero, and the bound before (2) with
$h=0$ gives the upper estimate by maximizing $C B|q|-c q^2$
and using $N(t)\cdot N(\tau)$ bounded below. In general nearby
diagonal planes do give a positive depth when $B>0$.

## A signed integral on the original graph

Let $\mathcal S_H$ be the set of graph parameters at regular
points with active normal satisfying $0<h\le H$, in the
local boxes under consideration. Integrals use $d\tau\,dB$.
At almost every point the graph is differentiable and the
normal unique, since the coordinate map is a local
diffeomorphism and the contact is on a convex surface.
For $m=M(t,s)$ write $p=(z-P(t))\cdot T(t)$. By (2),
$$
                         D_\tau=-a(t)p+b(t)B+O(h^2).             \tag{3}
$$
Indeed $p=-a(t)q+O(h^2)$ and
$m\cdot T(\tau)=a(t)q+O(h^2)$. For the latter equality expand
$N(t)$ at $\tau$, using that $N$ is $C^2$ and $T$ is $C^1$.
The $U(t)$ component of $m$ is $O(h)$ and
$U(t)\cdot T(\tau)=O(q)$. Only bounded first derivatives of
the unit tangents are needed.

For the conditional upper samples at this label the mean
$\bar p$ satisfies
$$
                                 \bar p\le C h^2 .               \tag{4}
$$
To see this, the reflected lower contact $z'$ differs from
$Q(s)$ by $O(h)$ by the same containing ball argument.
The normal is a positive multiple of $N(s)+\rho T(s)$ with
$\rho>0$. Its nonnegative excess gives
$(z'-Q(s))\cdot T(s)\ge0$. Thus
$(z'-Q(s))\cdot T(t)\ge-Ch^2$. The two physical means, with
the second reflected, add to $m$ by the
[paired area identity](MOVING_SLABS.md#support-coordinates-and-the-paired-area-measures).
Also $m=P(t)+Q(s)+O(h^2)$ by the frame equations.
This proves (4). No pointwise sign is asserted for $p$.

Let $0\le\chi\le1$ be a cutoff on the arc of base length
at most $L$, with Lipschitz constant at most $C/L$, supported
strictly inside our patch. Use a slightly larger interval on
which to take the local integrals. For $H=o(L)$,
$$
 \int_{\mathcal S_H}\chi D_\tau
 \ \ge\ c\int_{\mathcal S_H}\chi B
      -C H^2|\mathcal S_H|-C(H/L)\int_{\mathcal S_H} B .         \tag{5}
$$
Here the unweighted errors can be confined to the $CH$ enlargement
of the cutoff interval. Indeed multiply (3) by $\chi$ and
change to surface area. The physical coordinate Jacobian is
$a+\omega B-aD$, and graph area is this Jacobian divided by
$m\cdot N(\tau)$, times $d\tau\,dB$. We can therefore use
weight $\chi(t)/a(t)$ in surface area, with errors
$O(h^2)+O(hB/L)$ per sample in (3), using (1) for both the
displacement of the argument and $D_\tau$. The same holds for
the term in $B$. Projected area differs from surface area by
a positive factor depending only on the label. The weight
now depends just on the label, so (4) applies and proves (5).
When using a local interval, every sample for a label with
nonzero weight is included by (1).

## Releasing normals on a short interval

Consider a new test family obtained by keeping the diagonal
and deleting some nearby moving normals, possibly retaining
also the true old support inequalities at other **allowed**
normals. No cuts have yet been added. Denote its graph depth
by $D_0$, so $0\le D_0\le D$. The interior of the feasible
wedge above $D_0$ attaches to the old material by depth segments.
Fix a scale $R\downarrow0$ and a base interval of length $L$
with
$$
                     c_* R^{3/2}\le L\le C R .
$$
Use a fixed enlargement of this interval on both sides of
length comparable with $L$, inside our patch. We impose the
following local conditions.

1. Every retained or added nearby test, apart from the diagonal,
   capable of giving a positive depth at $0\le B\le C_0 R^2$
   on the enlargement satisfies $h\ge c R$.
2. All original regular samples there at $0<h\le H=R^{8/5}$
   satisfy $B\le C_0 R^2$.
3. On a fixed positive fraction of the interval,
   $D_0(\tau,B)\le C B^2$ for $0\le B\le c_0 R^2$, for fixed
   $0<c_0<C_0$.

We may shorten the interval or change the constants by fixed
factors. For example, in condition 2 an old upper test at
$t=\tau$ with $h\asymp R$ and $X\le C R^3$ for every such
$\tau$ suffices. Its bound $D\ge c RB-C R^3$ combined with
(1) gives the condition. In condition 1 a fixed multiple of
$R$ of horizontal room around the removed strip suffices
when all heights up to that multiple are erased, by (1)
or the inequality for $q^2$ before it.

**Gain bound.** The depth gain $G=\int(D-D_0)\,d\tau\,dB$
over the enlargement and $0\le B\le C_0 R^2$ satisfies
$$
                             G\ge c L R^{59/10}.                \tag{6}
$$
The same lower bound up to a fixed factor holds for volume
by the Jacobian. The reflected version exchanges $P,Q$ and
uses $(-s,-t)$ for the two parameters. The gain bound is
independent of whether $X+Y$ has a uniform cubic bound in the
removed strip.

## Proof of the gain bound

Choose $\chi=1$ on the interval, supported in a first smaller
enlargement, with Lipschitz constant $C/L$. Use a second,
larger enlargement for comparisons. In the remainder of the
proof $\mathcal S_H$ and unweighted errors are restricted to
the first enlargement with an extra $CH$ of space as in (5).
Take a small constant $\eta>0$ and put
$$
                         \alpha=\eta R^{19/5}.
$$
All constants before the last choice of $\eta$ can be kept
independent of it.

At fixed $\tau$ the function $D$ is convex and nondecreasing
in $B\ge0$, since $D(\tau,0)=0$ and $D\ge0$. Where $D\le\alpha$
and the active height is larger than $H$, (1) gives
$D_B\ge cH$. Such points have length at most $C\alpha/H$
on that line. Their integral of $|D_\tau|$ is at most
$C R\alpha/\sqrt H$, since
$|D_\tau|\le CR D_B/\sqrt H$ there. These claims use regular
points on almost every line by Fubini. The case of a regular
active diagonal away from $B=0$ is excluded by the singleton
faces of $N$. No convergence of all active heights to zero
is needed. In the wedge above, all active normals at positive
$B$ are inside the chosen cap. Estimate (1) holds throughout
that cap at actual regular contacts, so the estimate for
$h>H$ includes any heights bounded away from zero.

If in the region of condition 3 a subset of area comparable
with $L R^2$ has $D>\alpha$, then (6) follows from
$D_0=O(R^4)=o(\alpha)$ there and $\alpha R^2=\eta R^{29/5}$
for small $R$.
Otherwise restrict there to $c_0 R^2/2<B<c_0 R^2$ and remove
that exceptional area, taking it less than a fixed small
fraction. Since $\alpha/H=o(R^2)$, the remaining points with
$h\le H$ still give
$$
                  \int_{\mathcal S_H}\chi B\ge c L R^4 .
$$
By condition 2 the errors in (5) are $O(L H^2 R^2+H R^4)$,
both $o(LR^4)$. Thus
$$
                   c' L R^4\le\int_{\mathcal S_H}\chi D_\tau .
                                                                    \tag{7}
$$
On the whole transverse interval integrate the derivative
of $\min(D,\alpha)$ against $\chi$. Integration by parts
bounds this result by $C\alpha R^2$. At level equality one
can ignore a null set since $D_\tau$ vanishes almost everywhere
on a level set. Subtract the part with $h>H$ just estimated.
By condition 2 this gives
$$
 \int_{\mathcal S_H}\chi D_\tau
       \le C\alpha R^2+C L R\alpha/\sqrt H
                   + \int_{\mathcal S_H\cap\{D\ge\alpha\}} |D_\tau| .
                                                                    \tag{8}
$$

Here are two estimates which bound the last term by
$C G/\sqrt\alpha$. First,
$$
              \int_{\mathcal S_H\cap\{D\ge\alpha\}} D\le C G .    \tag{9}
$$
For each nonempty dyadic range $A\le D<2A$ in this set,
starting at $A=\alpha$,
decrease $B$ by $C_1 A/R$ at fixed $\tau$. By (1),
$D\le CH B$, so the coordinate remains positive, and the
old active bound loses only $O(H A/R)=o(A)$ for fixed $C_1$.
All retained off-diagonal positive depths have $B$ derivative at least
$c R$ by condition 1 and (1), since $B\le C_0 R^2$. They
start at most $2A$. Taking $C_1$ large brings all these bounds
down to zero or less. The diagonal contributes $O(R^4)=o(A)$
by (2a).
The old depth is nonincreasing along this displacement.
The image therefore has $A/2\le D\le 2A$, and the gain is
at least $A/3$ there. Translation preserves area in these
coordinates and the images have bounded overlap by their
ranges of $D$. This proves (9).

On the part with $D\ge\alpha$, $|D_\tau|\le\sqrt\alpha$,
use (9). For the remaining part, fix a sign and a dyadic
range $J\le |D_\tau|<2J$ with $J\ge\sqrt\alpha$.
Make the same translation on this whole range:
$$
  \tau\longmapsto \tau+\epsilon J\operatorname{sign} D_\tau,
  \qquad B\longmapsto B-C_3\epsilon\sqrt R\,J .                  \tag{10}
$$
Here $\epsilon$ is a sufficiently small fixed positive constant
and $C_3$ is large and fixed. Indeed $J\le CR\sqrt H=o(L)$,
and $J^2\le CH B$ so the transverse decrement is $o(B)$
because $H\sqrt R=o(\sqrt\alpha)$. During (10) every retained
off-diagonal depth, while positive, decreases. Its transverse derivative
is at least $c h$, its horizontal speed bounded by $C R\sqrt h$
and $h\ge cR$. Thus $C_3$ can be chosen uniformly, using
only condition 1 and the positive-depth estimates of (1).
The diagonal gives at most $O(R^4)=o(\alpha)$ by (2a).
Thus the new depth $D_0$ at the translated point is at most
the old depth $D$ at the starting point.

The originally active plane increases its depth by at least
$\epsilon J^2/2$. To verify the Taylor estimate, first vary
$\tau$ at fixed $B$. The part of $d_m$ independent of $B$ has
bounded second derivatives since $P,N$ are $C^2$. The part
linear in $B$ has bounded first derivative times $B$, so
the error beyond the linear term is bounded by
$C\epsilon^2 J^2+C B\epsilon J$. Since $B\le C_0 R^2=o(J)$,
choose $\epsilon$ small. Over the transverse change the
derivative is $O(H+J)$ by (1) at the old point and the
bounded first derivatives of the coefficient. Thus the
additional error is $o(\epsilon J^2)$ by $H\sqrt R=o(J)$.
This proves the increase. At each image point the gain
is consequently at least $\epsilon J^2/2$. The integral
of $|D_\tau|$ on the original range is at most $C G/J$.
Sum this geometric series over both signs starting at
$J=\sqrt\alpha$. No disjointness between these last images
is needed. This proves the claimed bound for (8).

Finally $\alpha R^2=o(L R^4)$ and
$R\alpha/\sqrt H=\eta R^4$. Choose $\eta$ small in (7), (8)
and then $R$ small to obtain $G\ge c L R^4\sqrt\alpha$.
This is (6).

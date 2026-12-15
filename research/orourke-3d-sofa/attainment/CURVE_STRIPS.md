# Separating strips along a curve of paired contacts

Keep the assumptions and notation of
[the contact curve estimate](SLAB_CURVES.md), including (1)–(2).
Let $I$ be a closed interval of positive length inside the parameter
interval. Work on a slightly longer compact interval where the same
hypotheses hold. Suppose the following hold there, with
$a_C,a_D,l_C,l_D,\Delta$ as in (8) of that note:
$$
 \Delta>0,\qquad
     K\max\left(\frac{|l_C|}{a_C},\frac{|l_D|}{a_D}\right)<1.     \tag{1}
$$
Here $K\ge0$ is a Lipschitz bound for the **vertical gaps** used below.
The second inequality places no restriction on finite $K$ when
both $l$'s vanish.

**Theorem.** There cannot be a sequence of positive $K$-Lipschitz
functions $g$ tending uniformly to zero on the longer interval such
that

* the graph $(s,f(s)+g(s))$ consists of allowed slopes, and
* above every $s\in I$ there is a slope between the two graphs
  of width at least one, allowing the upper graph itself.

The lower graph is in the actual moving set $W$. The upper ones
need not be in $W$. In particular the second condition holds for
upper graphs locally separated from the lower one in the entire
allowed set. If a whole vertical segment were allowed it would
connect the graphs. This exclusion is local to an isolated patch
of moving slabs. Active gates are outside its hypotheses.

## Choosing where to cut

Take a constant $A>K$ so close to $K$ that (1) still holds with
$A$ in place of $K$. On $I$ put
$$
 \begin{aligned}
 m(s)&=\max\{t:0\le t\le g(s),\
                (C+D-w)(s,f(s)+t)\ge0\},\\
 h(s)&=\max_{v\in I}\big(m(v)-A|s-v|\big).
 \end{aligned}                                                   \tag{2}
$$
The first maximum is upper semicontinuous, positive by the second
hypothesis. The second is positive, $A$-Lipschitz, and
$m\le h\le g$. At height $h$ the width is at most one: above
$m$ this follows from the definition, and at $m$ the width is
exactly one by continuity and the upper allowed endpoint.
Call a parameter $v$ a center if $h(v)=m(v)$. Every maximizer
in the second formula is a center by the triangle inequality.
Choose a constant $L$ with
$$
     \max_{I,\,i=C,D}|l_i|/a_i<L<1/A .                            \tag{3}
$$

For any $[a,b]\subset I$ remove the moving tests with
$$
               a<s<b,\qquad 0<t-f(s)<h(s).
$$
Retain the rest and impose both original support bounds of $B$
on the new top graph $f+h$ over $[a,b]$. These are allowed.
Add the two complete vertical connections at $a,b$. As in the
[transverse connection lemma](SLAB_STRIPS.md#a-transverse-connection),
for any compact trial material $P$ satisfying all the preceding
requirements except the connections, the volume lost in imposing
the connections is at most
$$
                         K_1(h(a)^4+h(b)^4).                     \tag{4}
$$
For this use both endpoints of each vertical connection and the
two extra slopes on the lower graph at horizontal distances equal
to its length. The extra slopes are available on the extended
interval and the graph is Lipschitz. Use the support of $P$ on one
side of each connection and the plane one unit away on the other.

For the trace, replace the normals of all source rotations over
the closed strip by the entire connected boundary network with
the corresponding sign and the same angle in the local
trivialization. On the strip boundary the original normal is
included. Off the strip leave the source unchanged. This is a
compact relation with connected fibers, giving a connected
rotation trace with the marks unchanged. Use an interval $I$
short enough that the patch has the uniform strict gate property
of [the strip argument](SLAB_STRIPS.md#a-patch-of-the-trace);
one may always restrict first. The changes include neither mark
nor the other label.

## A gain at a center

Fix a center $s_0\in(a,b)$ with
$$
 r=h(s_0),\qquad \min(s_0-a,b-s_0)> Lr .                         \tag{5}
$$
There are constants $c_1,K_2>0$ independent of the strip, cut
and center such that before the two connections we can add
a compact set of volume at least $c_1 r^4$ outside $B$, within
distance $K_2r$ of one of the two selected material contacts at
$p=p(s_0)$. The assertion holds for all sufficiently late strips.

To see this, use the linear coordinates $q=p+r(Ue+Vn)$ from (9)
of [the growth estimate](SLAB_CURVES.md#what-this-gives-in-the-missing-transverse-direction).
The upper slope $(U,V)=(0,1)$ has width one at the center.
Thus by (10) there, for one of the two rows, say $C$,
$$
                 C_r(0,1)-J_C(0,1)\ge c_2>0                    \tag{6}
$$
uniformly, since $\Delta$ has a positive lower bound. Reflect
the material if it is the other side. Write $\alpha=a_C$,
$l=l_C$, $k=l/\alpha$ at the center, and use
$$
 \xi=e\cdot(X-u)/r,\qquad \zeta=n\cdot(X-u)/r,\qquad
 T=(C(p)-z-p\cdot X)/r^2 .
$$
The volume element is $r^4\,d\xi\,d\zeta\,dT$ since
$|\det(e,n)|=1$. Consider the box in the following coordinates:
$$
 |\xi-l|\le\varepsilon,\qquad
 \beta\le b_*:=\zeta-k\xi\le 2\beta,\qquad
 \tau\le t_*:=T-\xi^2/(2\alpha)\le 2\tau .                       \tag{7}
$$
Choose the positive constants in order, $\varepsilon$ small,
then $\beta$ small and finally $\tau$ small. We verify the
claims with all the choices uniform on $I$. All limits $r\to0$
are taken after these choices.

The difference between the upper support and the tested linear
form divided by $r^2$ is
$$
 \begin{aligned}
 E(U,V)&=C_r(U,V)-U\xi-V\zeta+T\\
       &=(C_r-J_C)(U,V)
           +\frac{(\alpha U+lV-\xi)^2}{2\alpha}
           +t_*-b_*V.                                         \tag{8}
 \end{aligned}
$$
We must have $E\ge0$ at all retained upper slopes, including
the new top graph.

First, on any fixed bounded rectangle the sum of the first two
terms in the last line of (8) is at least $-o(1)$, by (9) of
the growth estimate. Near $(0,1)$ the first term is uniformly
positive by (6) and local equicontinuity. Consequently for
$V=1$ the sum has a uniform strictly positive lower bound on
any such rectangle when $\varepsilon$ is small. Outside the
neighborhood the square is bounded below. In fact for
$0\le V\le1$ and $|U|$ larger than a fixed constant we may
use the two supporting inequalities from the lower curve at
$s_0\pm Br$ with $B$ fixed large. The coefficient of $U$ in
the lower bound for $C_r$ from each is $\pm\alpha B+o(1)$,
the coefficient of $V$ and the constant term are bounded.
Taking $\alpha B$ greater than every possible $|\xi|+2$
gives $E\ge1$ for sufficiently large $|U|$, even before the
choice of the small $\beta,\tau$ in $(0,1/4)$. This argument
uses the exact affine supporting bounds, so applies also to
unbounded $U$.

For $0<V<1$ in a bounded rectangle, a retained or new upper
slope must satisfy at least one of
$$
        |U|\ge L,\qquad V\le o(1),\qquad V\ge 1-A|U|-o(1).       \tag{9}
$$
In fact (5) confines both side cuts outside $|U|<L$.
Linearization of the $C^1$ lower graph is uniform, and the
upper graph is separated by $h(s_0+rU)\ge r(1-A|U|)$.
For small fixed $V$, say $0<V\le \tau/(8\beta)$, the
$-b_*V$ term is absorbed by $t_*$. For the remaining $V$
the second alternative in (9) is impossible for small $r$.
In the first and third alternatives the sum of the first two
terms in (8) has a uniform positive lower bound independent
of $\tau$ for small $\varepsilon$ and small $r$. Indeed any
limiting zero as $\varepsilon,r\to0$ must have
$$
                       U=k(1-V).
$$
The first alternative contradicts $|k|<L$. In the third,
$1-V\le A|k|(1-V)$ forces $V=1$, and then $U=0$,
contradicting (6) and equicontinuity. This compactness argument
applies also with $V=0$ in those two alternatives. We can now
take $\beta$ small enough to retain a positive margin there and
at the whole level $V=1$.

Here is a convenient check outside $0\le V\le1$. Choose
$s_1=s_0+r\xi/\alpha+o(r)$ on the lower graph so that
$$
                  e\cdot(u(s_1)-u(s_0))=r\xi .
$$
The scalar function has derivative close to $\alpha>0$ on the
small interval, so this is possible uniformly by continuity.
Its other coordinate satisfies
$n\cdot(u(s_1)-u(s_0))=r(k\xi+o(1))$. The exact support inequality
at $p(s_1)$ and (7) of the growth estimate imply
$$
              E(U,V)\ge t_*+o(1)+(-b_*+o(1))V                   \tag{10}
$$
for every $U,V$, where the errors in the two coefficients
are independent of $U,V$. The exact first-coordinate equality
is important here. This proves positivity for $V\le0$.
Also $E(\xi/\alpha,0)=t_*+o(1)$ by (7) of the growth estimate
and the local equicontinuity of $C_r$. For example replace
$p+r(\xi/\alpha)e$ by $p(s_1)$, whose coordinates in the scaled
chart are $(\xi/\alpha+o(1),o(1))$. For $\tau$ small this
value of $E$ is smaller than the uniform positive margin at
$V=1$. Convexity on every ray from $(\xi/\alpha,0)$ through
that level gives $E>0$ on $V>1$ as well. This proves all the
upper inequalities, with no bound required on distant slope
coordinates.

Fixed tests hold by uniform strictness at the selected points.
For the **opposite** moving planes one has to consider the
possibility of a second supporting normal at the limiting
material point. Here are details that avoid any uniqueness
assumption about supporting normals. Suppose along a sequence
of shrinking strips that a point of (7) violates a lower
supporting plane of slope $q'$ in the compact chart. Write
$$
 p-q'=\rho e+\sigma n,\qquad
 M=D(q')+C(p)+(q'-p)\cdot u\ge0.
$$
The violation gives
$$
               M<r\big((\rho+k\sigma)\xi+\sigma b_*\big)+r^2 T .
$$
Take limits along a subsequence. The limiting lower plane
supports the upper material curve at the limiting parameter,
since $M\to0$. Its pairing with the derivative of that curve
vanishes, so $\rho+k\sigma\to0$ by (6) of the growth estimate.
The limit of $\sigma$ cannot be zero: then $q'-p\to0$, whereas
the width at $p$ is one. Thus the limit of $\sigma$ is strictly
positive by the violation and $b_*\ge\beta$.

Put $\lambda'=r/\sigma$ and
$\widehat p=p-\lambda'\rho e/(1+\lambda')$. The exact identity
$$
 (p+r n,1)=(1+\lambda')(\widehat p,1)+\lambda'(-q',-1)
$$
and subadditivity of support functions give
$$
 C_r(0,1)\le (1+\lambda')C_r\!\left(
       -\frac{\rho}{\sigma(1+\lambda')},0\right)
                      +\frac{\lambda'M}{r^2}.
$$
The first term is $J_C(0,1)+o(1)$ by (7) of the growth estimate
and equicontinuity, since the argument tends to the limiting
$k$. The last term is at most $2\beta+o(1)$. This contradicts
(6) for $2\beta<c_2$. Thus the opposite moving planes hold too.

Finally the box misses $B$. Use (4) of the growth estimate
at $p(s_1)$ and the slope $p(s_1)+r\lambda n$ for a fixed
small $\lambda>0$. For points of (7) to belong to $B$ one
would need
$$
                    0\le t_*+o(1)-\lambda(b_*+o(1))+K_3\lambda^2 .
$$
Indeed this is the upper bound on their normalized support
margin by expanding about $p(s_1)$, using the same coefficients
as in (10). Choose $\lambda$ small so $K_3\lambda<\beta/4$
and then $2\tau<\lambda\beta/4$. The inequality is false
uniformly for small $r$. This proves exclusion. The box has
volume $2\varepsilon\beta\tau r^4$ and is within $K_2r$ of
the selected point.

## Disjoint gains and the comparison

The selected upper and lower material curves stay separated on
a sufficiently short interval by their unit separation at any
one parameter. Each separately is locally bi-Lipschitz, by
(2) of the growth estimate. For example, project $u$ on the
fixed vector $e$ at a central parameter and restrict to where
the scalar derivative is bounded below. Select disjoint
intervals about eligible centers with radii $K_4h(v)$,
where $K_4$ is a sufficiently large constant. Then the
corresponding boxes are disjoint. Choose greedily with radius
at least half the current supremum before deleting intersecting
intervals. There are finitely many choices for each fixed strip
by the positive minimum of $h$ on $I$. No restriction to $[a,b]$
is used when testing disjointness of these intervals.

Use $P$ equal to $B$ and the selected boxes in (4).
The [local component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
applies exactly as in the [previous strip comparison](SLAB_STRIPS.md#volume-released-in-the-strip).
The removed normals are close to the retained lower graph,
and the new top and connecting planes limit to the original
two supporting planes there, because $C+D=w$ on that graph.
The trial sets are uniformly close to $B$. Thus the surviving
old material and all surviving added pieces are in one compact
connected feasible component after imposing the connections.
By maximality and (4) we have
$$
                 \sum_{v\ {\rm selected}} h(v)^4
                       \le K_5(h(a)^4+h(b)^4).                  \tag{11}
$$

For any $s\in[a,b]$ let $v$ maximize (2), so
$h(s)=h(v)-A|s-v|$. If $v$ is outside $[a,b]$, the nearer
endpoint between $s$ and $v$ gives the same cone, contributing
at most a constant times that endpoint's fourth power to the
integral of $h^3$. If $v$ is inside but fails (5), its height
is at most the nearer endpoint height divided by $1-AL$.
The affected $s$ are then within a constant times that endpoint
height of the endpoint by (2). For all other $v$, the selection
puts $s$ within a constant times a selected height of its
selected center, with $h(s)$ at most twice that height.
Hence (11) gives
$$
          \int_a^b h(s)^3\,ds\le K_6(h(a)^4+h(b)^4).             \tag{12}
$$

This estimate holds for every subinterval. If $M_0=\max_I h$,
take the first and last points with $h\le 2^{-j}M_0$ for each
$j\ge0$ where such points exist. Their interval contains the
set $2^{-j-1}M_0<h\le 2^{-j}M_0$, whose length by (12) is at
most $16K_6\,2^{-j}M_0$. The same bound holds if the interval
is a point. Summing gives $|I|\le32K_6 M_0$. This contradicts
$h\le g\to0$ uniformly on the fixed interval.

The [crosscut comparison](SLAB_CROSSCUTS.md) removes the
assumptions on the approaching graphs, keeping $\Delta>0$ and
the two positive tangential derivatives. The cases of zero
coefficients require separate arguments.

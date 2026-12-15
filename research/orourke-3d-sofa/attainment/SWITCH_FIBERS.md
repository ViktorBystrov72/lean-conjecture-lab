# Two different threshold contacts are necessary

Use the assumptions and notation of the
[component replacement](SWITCH_BARRIERS.md). No uniqueness of a
limiting tilt is assumed. For material in row $j$ write $X,Y,Z$
and put
$$
 U=\sigma Z+(1-\sigma)/2,\qquad
 E=\{Y=0\}\cap B,\qquad T=\{X=0,Y=1\}\cap B,\qquad
 U_O=\max_{o\in O_j} U(o).
$$
Use $W=\sigma\nu k_i/u$ for the other tilt ratio, with
$\nu=-1$ for $j=1$ and $+1$ for $j=2$. Let $J$ be the smallest
closed interval containing all the limits of $W$ on $F$ as
$u\to0$ through positive values in $S_0$. Then
$J\subset\sigma\nu D_i$. In the height derivative the contribution
of the other tilt is $W\Delta U$ per unit $u$.

**Theorem.** There are points $b_+,b_-\in T$, $o\in O_j$ and
$m_+,m_-\in E$ with
$$
 \begin{gathered}
     Y(o)<1,\qquad U(b_+)<U(o)\le U_O\le U(b_-),\\
     U(m_+)>U(b_+),\qquad U(m_-)<U(b_-).
 \end{gathered}                                                  \tag{1}
$$
Define $A_\pm=(U(o)-U(b_\pm))/(1-Y(o))$. Then
$$
                 A_-\le0<A_+\le\min D_j .
$$
There is a $W_*\in J$ with $W_*>0$ such that
$$
           W_*(U(m)-U(b_+))\ \ge\ A_+ X(m)
                                \qquad(m\in E).                  \tag{2}
$$
In particular $\sigma\nu D_i$ must contain a positive number.
The partial tilt $k_j/u$ takes values bounded strictly below zero
arbitrarily near $p$ on $S'\setminus P$. If $\min J>0$ then
$A_-<0$.

Thus the case of a single threshold contact is excluded even
with a whole interval of possible full tilts. So is the case
$\min D_j\le0$. The two points of (1) occur as limits of
transverse failures at actual poses of the partial gate.

## Intervals at a fixed tilt

Fix $d\in D_j$, $W_0\in J$ and put $K=\sigma\nu W_0$.
Keep the band $L_r$, its boundary $G_r$, the radial joins
in $P$ and the pairs of endpoints to be joined in $F$ from the
[replacement rule](SWITCH_BARRIERS.md#replacement-rule).
At $u=r$ write $\xi=x/r$. For each triple $o',b',m'\in B$ set
$$
 \begin{aligned}
 f(\xi)&=X(o')-X(b')-1+
      r\big(\xi(Y(o')-Y(b'))+U(o')-U(b')\big),\\
 g(\xi,W)&=Y(b')-Y(m')-1+
      r\big(\xi(X(m')-X(b'))+W(U(b')-U(m'))\big).
 \end{aligned}                                                   \tag{3}
$$
These are the two excesses up to $O(r^2)$ uniformly in a fixed
bounded range. For a tolerance $\eta r$ require $W\in J$ and
$\min(f,g)\le\eta r$ for every triple. At fixed $\xi$ the fiber
is a closed interval, possibly empty, since each $f$ is independent
of $W$. The graph is closed. Every old endpoint on $G_r$ can first
be joined at its own $\xi$ to the nearest point of $J$ in the $W$
coordinate with error $o(r)$, uniformly by the definition of $J$.
At $z_r=(r,rK,rd)$ all transverse tests hold to $o(r)$.

For all small $r$ some required pair of endpoints has an intervening
$\xi$ with empty fiber, for a fixed $\eta>0$. Otherwise choose
$r\downarrow0$ and $\eta\to0$ with no such failure, enlarging the
tolerances by $o(r)$ if necessary for the projected endpoints.
For each required pair use the whole graph over the intervening
interval. It is compact and connected because projection onto an
interval has nonempty connected fibers and is closed. The union of
these joins over a component has the same closed incidence relation
as in the replacement rule, by compact projection using the endpoint
pairs and the closed graph. Each row $i$ full test holds to $o(r)$
uniformly since $\sigma\nu J\subset D_i$. The fixed disk in row $i$
still has linear inner slack uniformly over $J$, by the choice of
sector in [the comparison](SWITCH_SECTION.md#the-material-to-be-gained).
All other checks and the volume contradiction in the component
replacement apply. This proves the failure assertion.

Take such failures along a sequence $r\downarrow0$ and write
$\xi_1\le\xi\le\xi_2$ for the two endpoints and the empty fiber
coordinate. Use a subsequence giving limits of these three numbers.
For clarity all inequalities with fixed positive margins below
hold for the original sequence after passing to subsequences.
The linearized full test gives $f(d)\le o(r)$ uniformly.

The empty coordinate has limit strictly less than $d$. Indeed if
$\xi-d\to0$ there is no triple with $f(\xi)\ge\eta r$. If
$\xi>d$ then for every such triple $f(\xi_2)\ge f(\xi)$.
The right endpoint must be an old point, and its height test at
$b'$ holds against every material point. Take its projected $W$.
If $g(\xi,W)>\eta r$ along a sequence of these triples, their
limits have $X(b)=0$, $Y(b)=1$, $Y(m)=0$ by the old tests.
The coefficient $X(m')-X(b')$ has nonnegative limit. Decreasing
$\xi_2$ to $\xi$ therefore keeps $g\le o(r)$, a contradiction.
This proves the assertion. Consequently every triple with
$f(\xi)\ge\eta r$ has $f(\xi_1)\ge f(\xi)$, with
$Y(b')-Y(o')$ bounded strictly above zero. The left endpoint
$q_1$ is in $G_r\setminus P$ and all such $b'$ use the height
alternative there.

## At most two triples

At the empty coordinate fix one common outer point $o'$ maximizing
$X+r(\xi Y+U)$ on $B$. Increasing $f$ by this choice never changes
$g$. Over triples with this $o'$ and $f(\xi)\ge\eta r$ the open
sets $g(\xi,W)>\eta r$ cover $J$. If one covers $J$, take that
triple alone. Otherwise the unions for positive and negative slopes
are relatively open and cover $J$. Both are needed, by considering
the two endpoints of $J$. They overlap by connectedness. Take two
triples of opposite slope failing at the same $W$ and average with
positive weights summing to one to make the slope zero. The average
of $g$ exceeds $\eta r$ throughout $J$.

Pass to limits of the material points, weights and common failing
coordinate. Each selected triple has
$$
     X(o)=1,\quad X(b_l)=0,\quad Y(b_l)=1,\quad Y(m_l)=0 .
$$
This follows from $f(\xi)\ge\eta r$, $g(\xi,W)>\eta r$ at the
common failing coordinate and the old height test at the left endpoint. In
particular $a=1-Y(o)>0$. Write
$$
 \begin{aligned}
   A_l&=(U(o)-U(b_l))/a,&
   Q_l&=1-X(o')+X(b'_l),& T_l(u)&=A_lu-Q_l/a,\\
   \beta_l&=X(m_l),& L_l&=U(b_l)-U(m_l),&
   B_l&=Y(b'_l)-Y(m'_l)-1 .
 \end{aligned}
$$
Both offsets $Q_l,B_l$ are $O(r)$, the first by the transverse
excess, the second by comparison of the two height evaluations.
In particular one can use the limiting weights and discard zero
weights with only $o(r)$ change in the averaged height near the band.
Use bars for these averages. If a selected $L_l$ vanishes, use
that triple alone instead, since its height at $\xi$ then varies
by only $o(r)$ on $J$. We have either one triple or two with
$L_1L_2<0$ and $\bar L=0$.

Uniformly on $L_r$ the transverse excesses of these triples equal
$a(T_l(u)-x)+o(r)$, and their averaged height excess is at least
$$
          \bar B+\bar\beta x+u\min_{W\in J}\bar L W-o(r).
                                                                    \tag{4}
$$
Indeed $W$ on the old punctured band has distance $o(1)$ to
$J$. At $p$ the formula holds directly. At $(u,x)=(r,r\xi)$
the affine expression before the error in (4) is at least
$\eta r-o(r)$, whereas at $(r,r\xi_1)$ it is at most $o(r)$.
Hence $\bar\beta>0$.

## When the two tests separate

Put
$$
  T(u)=\min_l T_l(u),\qquad
  D=-\min_{W\in J}(\bar L W)/\bar\beta,\qquad
  H(u)=Du-\bar B/\bar\beta .
$$
At $(r,r\xi)$ we have $T(r)-r\xi\ge cr$ and $r\xi-H(r)\ge cr$
for some $c>0$. On $L_r$ either $x\ge T(u)-o(r)$ or
$x\le H(u)+o(r)$, since failure of all transverse tests requires
all the height tests. At $q_1$ the latter bound holds. At the
right endpoint the former holds. For $z_r$ this follows from
the full test. For an old right endpoint, the latter bound
would contradict $\xi_2\ge\xi$.

If every $A_l\le D$, then $T-H$ is nonincreasing in $u$, so the
graph halfway between $T,H$ separates the component of $q_1$
in $L_r$ as in the [moving test](SWITCH_BARRIERS.md#two-separating-tests).
It separates $q_1$ from the other endpoint or from every switch,
as appropriate. If every $A_l>D$, use the fixed limiting triples.
With $A=\min_l A_l$, the value $x/u=(A+D)/2$ is excluded on the
punctured $F$ near $p$ by (4) with zero offsets and errors $o(u)$.
At $q_1$ all fixed transverse tests fail by $Q_l\ge0$ and the
positive margins, giving $x/u\le D+o(1)$. Every nearby switch has
$x/u\ge A-o(1)$. This again contradicts
[selection](SWITCH_SELECTION.md).

Thus two triples are needed, $D=0$, and, after ordering them,
$A_-\le0<A_+$. The bound on $\min D_j$ follows from the full
inequality at $o,b_+$. The left endpoint ratio has strictly
negative limit since $r\xi_1\le r\xi\le T_-(r)-cr$.

## The position of the end

The component of $q_1$ in $F$ shrinks to $p$, avoids $p$ and
contains a switch. On the component the continuous ratio $x/u$
must pass every fixed $k$ between the limiting left ratio and
$A_+$. Taking limits at such crossings gives a $W(k)\in J$
satisfying simultaneously
$$
          kX(m)+W(k)(U(b)-U(m))\le0\qquad(m\in E)                 \tag{5}
$$
for every $b\in T$ for which some outer point $o_0$ has
$k(Y(o_0)-1)+U(o_0)-U(b)>0$. Indeed the fixed transverse
test then fails strictly to first order, so every old height
test must hold.

Take $k$ tending to $A_+$ from below and use $o,b_+$.
This gives (2). The end has positive area by
[the one-label comparison](SWITCH_SECTION.md), so $W_*\ne0$.
If $W_*<0$ every end point has $U(m)\le U(b_+)<U(b_-)$,
contradicting opposite signs of the two $L_l$. Thus $W_*>0$,
$L_+<0<L_-$, proving the two end inequalities of (1).
If $U(b_-)<U_O$, for a small positive $k$ both thresholds
require (5). Averaging against the two selected end witnesses
gives $k\bar\beta\le0$, impossible. Finally if $A_-=0$ take
$k\uparrow0$ through negative values, using $o,b_-,m_-$. This
gives a nonpositive member of $J$ since $L_->0$. This proves
the theorem.

The remaining configuration has two opposite signs of the height
response to $W$. Its transverse tests have opposite slope signs
or one zero slope. The proof does not exclude this configuration.

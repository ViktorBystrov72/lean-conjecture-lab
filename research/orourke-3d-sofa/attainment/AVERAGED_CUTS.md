# Averaging the two transverse cuts

Work on a compact interior interval of the
[smooth two-contact patch](SECOND_PLANES.md), shortened as in the
[material comparison](MATERIAL_STRIPS.md), with the same assumptions
and notation. Put $x=(t+s)/2,\ h=t-s,\ g=X+Y-\Phi$. At each $x$
there are strictly forbidden points arbitrarily close to height
zero. This follows from the separating crosscuts. We prove a
restriction on **allowed bands**. It does not assume a power
bound on the growth of the supports away from allowed normals.

**Theorem.** Fix $0<\eta<1/2$. Let $I$ be a closed subinterval
and $d>0$ a $1$-Lipschitz function on it, of sufficiently small
maximum $d_*$. Suppose
$$
      g(x,h)<0\qquad (x\in I,\quad d(x)/(1+\eta)<h\le d(x)).
                                                               \tag{1}
$$
Then $|I|\le C d_*^{1/10}$. All constants are independent of $I$
and $d$. In particular for **every** small $R$, each interval of
length greater than $C R^{1/10}$ meets a point with $g\ge0$ in
$R/(1+\eta)<h\le R$.

The main issue is that a broad region with no effective contact
can be adjacent to a very narrow region with substantial contact.
We estimate both the volume lost to a cut and the volume gained
away from it using a function on each **material** curve. The
two functions can have different values at the same parameter.

## The upper graph

Use the following positive Lipschitz majorant on $I$:
$$
 f(x)=\max\{h:0\le h\le d(x),\ g(x,h)\ge0\},\qquad
 v(x)=\max_{y\in I}(f(y)-|x-y|),\qquad u=(1+\eta)v.
$$
The maxima exist by compactness. We have $0<f\le v\le d/(1+\eta)$
by (1) and the Lipschitz bound for $d$. The graph of $u$ is
strictly allowed. Every $x$ is within $v(y)$ of some center $y$
where $v(y)=f(y)$, by taking a maximizer. In particular all
nonnegative values of $g$ below the upper graph occur at
$h\le v(x)$. Put $A=1+\eta<2$ and $U=\max_I u$. In estimates
involving $U$ use the original interval. We will later use a
smaller bound on subintervals, without recomputing $u$.

For any $a<b$ in $I$ erase the old moving planes in
$a<x<b,\ 0<h<u(x)$. Add the two true supports along the upper
graph between $a,b$. On the two vertical sides, including their
ends, take the planes at the curve supports $C_0,D_0$ plus
the following respective excesses:
$$
 \widehat X=\min(X,\max(\Phi-Y,\Phi/2)),\qquad
 \widehat Y=\min(Y,\max(\Phi-X,\Phi/2)).
                                                               \tag{2}
$$
Their sum is at most $\Phi$, and both old excesses are unchanged
when $g\le0$. A side on which old material is cut has been given
excess at least $\Phi/2$. Keep the old boundary planes as well.
The connected boundary of the region gives the replacement
network of [the strip argument](CUBIC_CONTACTS.md#the-strip-comparison-to-be-proved).
Use the same product with the free angle and the same protection
of the fixed clauses and material component. Uniformity for small
$U$ follows since every changed plane tends to a plane on the
retained diagonal. We use (2) on every point of a vertical cut,
including all the heights between its allowed points.

## A scale defined by the upper supports

Extend $u$ to the base of the whole chart by its endpoint values.
This is only for the estimates. Set
$$
 r(\tau)^2=\inf_{\substack{(x',h')\text{ in the chart}\\ h'\ge u(x')}}
           \frac{X(t',s')+(t'-\tau)^2}{h'},\qquad
 t'=x'+h'/2,\quad s'=x'-h'/2 .                                \tag{3}
$$
Use a fixed small closed chart, with room on all sides of our
patch. The infimum is attained since $\min u>0$. The nonnegative
function $r$ is continuous. We include even the forbidden directions
in (3). Their true supports may be imposed as extra material bounds
without requiring a visit to those normals. For the reflected side
apply all definitions after replacing $(t,s)$ by $(-s,-t)$, using
$u(-x)$ in the reflected coordinates. Denote the functions on the
original base by $r_P(\tau)=r(\tau)$ and $r_Q(\tau)$, the latter
evaluated at $-\tau$ in the reflected chart.

Here and below a point used for local estimates has room $K u(\tau)$
on both sides in $I$, with $K$ sufficiently large and fixed.
One may use $K U$ instead. The following bounds hold:
$$
 \begin{aligned}
       r(\tau)&\le C u(\tau),\\
       h'&\ge c u(\tau)\quad
          \text{for any test in (3) with quotient }\le C_1 u(\tau)^2 .
 \end{aligned}                                                   \tag{4}
$$
For the first, solve $x'+u(x')/2=\tau$ on $I$. The left side is
strictly increasing with inverse Lipschitz constant at most
$(1-A/2)^{-1}$. The height of this upper graph point is comparable
to $u(\tau)$, and allowedness gives $X\le C h'^3$. For the second,
write $|t'-\tau|\le\sqrt{C_1 h'}\,u(\tau)$. Then
$u(\tau)\le h'+A(h'/2+|t'-\tau|)$ proves the bound for small $U$,
first considering $h'\le u(\tau)$. The constants can depend on
the fixed $C_1$.

In an interval $|\sigma-\tau|\le c_1 r(\tau)^{3/2}$ for sufficiently
small fixed $c_1>0$,
$$
                  r(\tau)/2\le r(\sigma)\le 2r(\tau).           \tag{5}
$$
Indeed the square root of each quotient is $1/\sqrt{h'}$-Lipschitz
in its argument. The minimizers at both points have $h'\ge c u(\tau)$
by (4) and the Lipschitz bound on $u$. The same proof works with
fixed enlargements of the interval by decreasing $c_1$.

## The cost of a vertical side

We prove a bound that also detects centers. Let $x$ have room
$K u(x)$ in $I$ and take $0<h\le v(x)$. Suppose an old material
point $z$ satisfies
$$
                     m\cdot(z-P(t))\ge c_2 h^3,\qquad
                m=M(t,s),\quad t=x+h/2,\quad s=x-h/2             \tag{6}
$$
with fixed $c_2>0$. Use material coordinates
$z=P(\tau)-B U(\tau)-D_z N(\tau)$ on the upper side. We claim
$$
 c h^2\le B\le C r_P(\tau)^2,\qquad
 0\le D_z\le C hB,\qquad
              |\tau-x|\le C h\le C' r_P(\tau).                 \tag{7}
$$
Here $U(\tau)$ in the material frame denotes the unit tangent
of $Q$, unrelated to the scalar maximum $U$.

First the containing ball at $P(t)$ gives $|z-P(t)|\le Ch$
as in [the contact estimates](MATERIAL_STRIPS.md#material-coordinates).
The actual upper contact condition is unnecessary for that step.
The extra support excludes $B<0$, since then $D_z\ge c|B|$
and the coefficient of $B$ at $m$ tends to zero. The strict
curve bound used in (1) of that note gives
$$
  c(t-\tau)^2+c D_z+c_2 h^3\le C B(h+|t-\tau|).
$$
As $|t-\tau|\le Ch$ this yields $|t-\tau|\le C\sqrt{hB}$,
$D_z\le C hB$ and $B\ge c h^2$.

An upper graph test at the **same** $t$ has height $h_1$
with $h+c u(x)\le h_1\le C u(x)$. Indeed solve
$h_1=u(t-h_1/2)$, where the difference of left and right
has increments bounded above and below by fixed positive
multiples of the height increment and the initial deficit is
at least $(1-1/A)u(x)$. In the frame of $P(t)$ divide both
normals by their $N(t)$ components. They then read
$N(t)-\rho(h)U(t)$ and $N(t)-\rho(h_1)U(t)$ with $\rho'$
bounded below by a positive constant. Subtraction, using
$X_1\le C h_1^3$, gives $-U(t)\cdot(z-P(t))\le C u(x)^2$.
This last transverse coordinate differs from $B$ by $O(h^2)$
by orthogonality of $P'$ to $U(t)$ at $t$ and bounded frame
derivatives. Hence
$$
 B\le C u(x)^2,\quad |\tau-t|\le C u(x)^{3/2},\quad
                            u(\tau)\asymp u(x).
$$
The last comparison uses $|t-x|=h/2\le u(x)/(2A)$.

Take a minimizer in (3) at $\tau$, writing $q'=t'-\tau$.
We have $h'\ge c u(x)$ and $|q'|\le C\sqrt{h'}u(x)$ by (4).
In fact $h'\ge h+c_3 u(x)$, since when $h'\le 2u(x)$,
$$
 h'\ge u(x)-A\big(|h'-h|/2+O(u(x)^{3/2})\big).
$$
If $h'\le h$ this contradicts $h\le u(x)/A$ for small $U$.
Otherwise use $1+A/2$ in solving the inequality.
In particular $h'-h\ge c_4 h'$.

Compare the two normals in the frame at $\tau$, after dividing
by their $N(\tau)$ components. Their $-U(\tau)$ coefficients
differ, new minus old, by at least $c h'$. This follows by
varying height with the first parameter fixed at $\tau$, as
for $\rho$, then using bounded first derivatives and
$|q'|+|t-\tau|=o(h')$. The latter bound is uniform even when
$h'$ is much larger than $u(x)$. The tangential displacement
of $z$ in this frame is zero. Testing $z$ at the minimizer gives
$$
 c h'B\le C\big(X(t',s')+(q')^2\big)=C h' r_P(\tau)^2,
$$
where $m'\cdot(P(t')-P(\tau))\le C(q')^2$ by stationarity
and bounded second derivatives. This finishes (7).

Any old point lost on the upper side in (2) satisfies (6),
and the other side works by reflection. A center $y$ has
$g(y,v(y))\ge0$, so one of the two supports gives a witness
of (6) at $h=v(y)$, possibly in the reflected chart.
Thus for some $i=P$ or $Q$ and a parameter $\tau$,
$$
               |\tau-y|\le C v(y),\qquad r_i(\tau)\ge c v(y).  \tag{8}
$$

For a vertical cut at $x$ with the stated room, all the old
points lost on each side satisfy (7). With bounded coordinate
Jacobians, the total volume lost from the old body is at most
$$
       L(x)=C\sum_{i=P,Q}
          \int_{\{\tau\in I:\ |\tau-x|\le C r_i(\tau),\
                         |\tau-x|\le C u(x)\}} r_i(\tau)^5\,d\tau .
                                                               \tag{9}
$$
The fifth power is the product of transverse length $O(r_i^2)$
and depth $O(r_i^3)$. These bounds apply to the union of all
losses on the side, even for infinitely many violating heights.
In particular, integrating (9) in $x$ over an interval of cuts
costs at most $C\sum_i\int r_i^6$ in its $C\sup u$ enlargement,
by Fubini. The supremum can be taken just over these cuts.

## Lower bounds for the released volume

Let $\tau$ be interior to $(a,b)$ by $K u(\tau)$ on both sides.
Suppose $R=r_P(\tau)>0$. We claim that the comparison at
$a,b$ gains at least $c R^{7.4}$ on a material interval
of radius $c_1 R^{3/2}$ about $\tau$, **after** the new
sides are imposed. The estimate for $Q$ uses the reflected
coordinates as usual.

On this interval write $\sigma$ for the material parameter.
We may use (5) throughout and decrease $c_1$ as needed.
For any nearby normal with $B\le C_0 R^2$ giving a positive
depth, even with just the curve bound, the strict second
derivative estimate gives
$$
                  |t'-\sigma|\le C(\sqrt{h' B}+B).               \tag{10}
$$
Such a normal with $0<h'\le u(x')$ has $h'\le C u(\tau)$
and $|x'-\tau|\le C u(\tau)$. Indeed
$h'\le u(\sigma)+A(h'/2+|t'-\sigma|)$, so absorb the
square root using $A<2$ and $B=O(u(\tau)^2)$. It follows
that no cut plane can matter here, and the only remaining
off-diagonal planes giving positive depth are among (3).
All such planes have $h'\ge c u(\tau)$, by applying
$u(\sigma)\le h'+A(h'/2+|t'-\sigma|)$ and (10).
The constants needed for the horizontal room can be chosen
uniformly. For example in these two estimates $B=o(u(\tau))$
for any fixed $C_0$.

We check the three conditions of the
[area bound](MATERIAL_STRIPS.md#releasing-normals-on-a-short-interval).
We have just proved condition 1. To see condition 2, use a
minimizer at $\sigma$ in (3). By (4), (5),
$$
       h'\ge c u(\tau),\qquad
       X(t',s')+(t'-\sigma)^2\le C h' R^2 .
$$
In the frame at $\sigma$ its $-U(\sigma)$ coefficient is at least
$c h'$, because $|t'-\sigma|\le C\sqrt{h'}R=o(h')$ and the
coefficient at $t'=\sigma$ is bounded below by a positive
multiple of $h'$. The old support bound for this direction
therefore gives $D(\sigma,B)\ge c h' B-C h' R^2$. This holds
for old material even when the direction is forbidden. At
an old active normal with $0<h\le R^{8/5}$ we have
$D\le C R^{8/5} B$ by the contact estimate. This gives
$B\le C_0 R^2$ for a uniform constant, as required.

For condition 3, (10) and a positive off-diagonal retained depth
imply, by comparing with the curve and using $B\le C_0 R^2$,
$$
        X(t',s')+(t'-\sigma)^2\le C h' B .
$$
Here use $h'\ge c u(\tau)$ to absorb $O(B^2)$ into $O(h' B)$.
Consequently $B\ge c r_P(\sigma)^2\ge c'R^2$. Below that
value only the diagonal can matter and gives at most $C B^2$.
All assertions are on the interval including the fixed
enlargements required in the area proof. Take the core length
a suitably small fixed multiple of $R^{3/2}$. The gain bound
therefore gives $c R^{3/2+5.9}$ as claimed. The new material
is joined to retained old material by the local argument.
One may restrict it to the wedge in the material comparison,
where all other support planes are harmless.

Define
$$
                     F(\tau)=r_P(\tau)^{5.9}+r_Q(\tau)^{5.9}.
$$
On any closed interval $J\subset(a,b)$ whose points have room
$K u(\tau)$ in $(a,b)$, the comparison yields
$$
                         \int_J F\le C(L(a)+L(b))                 \tag{11}
$$
when the cuts have the required room in $I$. In fact, on each
side take the intervals of radius $c_1 r_i(\tau)^{3/2}$
about all points with $r_i(\tau)>0$ in $J$. Select disjoint
intervals whose fivefold enlargements cover all these points
by the interval covering lemma. Use (5) also on the enlargements.
The integral of $r_i^{5.9}$ on each enlargement is bounded by
a constant times the gain on the original interval. The two
sides are in disjoint material boxes, and on each side the
coordinate map is one-to-one. Use finite sublists and then
take the supremum if necessary. Maximality bounds the sum of
gains by the old volume lost on the two cuts. This proves (11).

## Repeated trimming

Consider a closed subinterval $J_0$ of $I$ with
$U_0=\max_{J_0} u$ sufficiently small. Take $w=D U_0^{1/10}$
with $D$ a sufficiently large fixed constant. Suppose
$|J_0|>2w$. Use candidate cuts at distances between $w/3$
and $2w/3$ from the respective ends. All room requirements
hold since $K U_0=o(w)$. Averaging the two costs (9) on
these candidate intervals and applying (4) gives cuts with
$$
       L(a)+L(b)\le \frac{C U_0^{1/10}}{w}\int_{J_0} F .
$$
Only parameters inside $J_0$ with room there occur in (9).
Thus by (11), on the interval trimmed by $w$ from each end
the integral is at most one half its previous value.

A geometric reduction yields a length estimate with a logarithmic
factor. We first prove that estimate and then use a small
improvement in the exponents. With $U_0$ held fixed in $w$,
repeat the preceding trimming $n=\lceil 10\log_2(1/U_0)\rceil$
times, as long as there is room. Start by trimming once by
$w$ on each end so (4) gives integral at most $C U_0^{5.9}$
on the interval where the first average is taken. After the
$n$ steps the integral is at most $C U_0^{15.9}$. Trim by
one more $w$ at each end. Every remaining point is within
$U_0$ of a center with height at least its own $v$.
Indeed a maximizing center outside $J_0$ would give at the
intervening endpoint a value at least the distance to that
endpoint, by the cone formula for $v$. For a center inside
$J_0$, the distance is at most $U_0$. Now (8) and (5) give
integral at least $c v(y)^{7.4}$ about that center in the
preceding interval. Hence on the final interval
$u\le C U_0^{15.9/7.4}\le U_0^2$. If any trimming fails for
lack of room, the same total trimming length bounds $|J_0|$.

Starting with $I$, repeat this argument with the new maximum
after each set of trimmings. A positive interval cannot survive
all of them since $\min_I u>0$. The sum of the trimming lengths
is bounded by
$$
                C U^{1/10}(1+|\log U|) .                         \tag{12}
$$
Indeed $U_j\le U^{2^j}$ for the successive maxima and
$z^{1/10}(1+|\log z|)$ increases near zero. This already
proves the result with any slightly smaller exponent.

To remove the logarithm, the material bound permits a small
strict improvement in the powers. In its proof take
$H=R^{31/20}$ and $\alpha=\eta_0 R^{151/40}$ with a small
fixed $\eta_0>0$. Then $H=o(R^{3/2})$,
$\alpha/H=o(R^2)$, $R\alpha/\sqrt H=\eta_0 R^4$,
$R^4=o(\alpha)$, $H\sqrt R=o(\sqrt\alpha)$,
$R\sqrt H=o(R^{3/2})$ and
$\alpha R^2=o(R^{3/2}R^4)$. The two errors in (5) there
are still $o(LR^4)$, and the direct gain $\alpha R^2$
dominates $R^4\sqrt\alpha$. Thus the same proof gives the
power $4+151/80=5.8875$ in place of $5.9$.
Condition 2 above holds for this larger $H$ by the same
argument, since $H=o(R)$. Use $5.8875$ in $F$,
$7.3875$ in the center bound, and $0.1125$ in the trimming
length and average. The same $n$ works since
$15.8875>2\cdot 7.3875$. Then (12) is $O(U^{1/10})$.
As $U\le d_*$ this proves the theorem.

These estimates retain the diagonal. When there is an allowed
upper crossing it can be advantageous to remove the diagonal
as well, as in [the stronger comparison](OPEN_BOTTOM.md).

# Both sides of an isolated outer contact

Assume hypotheses 1 and 2 of [the area estimate](GAP_AREA.md),
and the inward directions of hypothesis 4 at **both** thresholds.
There is no restriction on whether the bottom and top corners
are present. Neither line coefficient is assumed nonzero.

**Theorem.** In each row, for each sign, the limit set of the
centered support divided by $\gamma_i s^2$ as $s$ tends to zero
on that side is exactly $[0,1]$.

This strengthens [the one-sided oscillation](OSCILLATING_SUPPORT.md)
in this setting. It has a consequence for the whole bottom and
top support sets when both line coefficients are nonzero.

## A weaker area bound without end separation

Work in the first row. Use the notation $(s_i,d_i,A_i,\Delta_i)$
of [the area estimate](GAP_AREA.md). Retain the original trace
and all its labels. Fix $0<a<b$, a sign $\epsilon$, and $0<\beta<1$.
Suppose along a sequence $T\downarrow0$ we have
$$
          \Phi_1(\epsilon s)\le\beta\gamma_1s^2
                          \qquad (aT\le s\le bT).
$$
On the free outer graph near $o_1$ the area in the $(q_1,Y_1)$
plane of differentiability points with
$$
                         aT\le\epsilon t\le bT
$$
is $o(T^3)$. Here $a,b$ are fixed, with no inference of a bound
uniform as $a\to0$.

To prove this choose $\chi$ continuous in $\epsilon t$, equal to
one on the indicated band and supported on a slightly larger band
in $[aT/2,2bT]$. We may widen $\beta$ slightly, keeping it strictly
below one, and preserve the bound on that support. Indeed the
slopes of $\Phi_1$ on this scale are $O(T)$ by convexity and the
quadratic estimate. Work on the local rotation patch only and
extend by zero. For the chosen $T$ take $\delta\downarrow0$.

Keep the third row fixed. At each pose with $\chi>0$ use the
[centered interpolation](GAP_AREA.md#using-the-upper-label-alone-inside-the-gap)
with weight $\delta\chi/t^2$, interpolating the first outer wall
as well. The centered endpoint has full width with margin at
least $c t^2$ on each side, using $\Psi_1=o(t^2)$, the upper
bound on $\Phi_1$ and the slope shift $O(|t|^3)$. The normalization
error of order $\delta\chi t^2$ is absorbed. Thus on $B$ every
originally satisfied transverse inequality is preserved and the
first outer slack is at least $c'\delta\chi$. The angular speed is
bounded because $c_*-c=O(t^2)$. Use the height extrema of $B$ in
the new frame. No height test is assumed to be preserved and
neither label is dropped.

All losses come from one of the two height tests. In that row's
coordinates a lost point satisfies
$$
       Y=1+O(T),\qquad -X-s_i q_i\ge -C T^2,
       \qquad |s_i|\le C T .                                    \tag{1}
$$
Indeed the transverse branch had to fail already, and its old
bound was $P_i(Y)=O(T^2)$. The old height branch held and the
new one fails. The forms move by $O(\delta)$, and one may take
$\delta\le T^2$. Comparing (1) with the centered inner support
at slopes $\pm K T$ gives
$$
        0\le X\le C T^2+C T|q_i|,\qquad
        K T|q_i|-X\le o_K(T^2).
$$
Taking $K>C$ arbitrarily large proves $q_i=o(T)$ uniformly on
the lost set and then $X=O(T^2)$.

For each row separately count losses on lines with $q_i$ and
$X+C_5T^2Y$ constant. Use all the changed gates in that row.
Take $C_5$ so large that when $Y$ decreases at speed one, each
new transverse inner test improves, by $d_i^{\rm new}=O(T^2)$.
The new height tests improve at speed at least $1/2$. The
intersection of these gates on a line is a ray, and a shift of
$O(\delta)$ makes any old point pass all of them. Indeed at
every gate failing there, the old height test held. This gives
an $O(\delta)$ length bound for points lost through this row,
regardless of any intervening clauses. The base projection has
area $o(T^3)$ by (1) and the improved bounds just obtained.

All losses approach the two threshold points when present.
The assumed inward directions give the
[connected material comparison](MOVING_SLABS.md#local-changes-preserve-the-material-component)
there, with the old tests retained at $p$. The new coefficients
converge uniformly to the old ones. In the free outer box there
are no losses. At every target differentiability point all
active planes have $\chi=1$, so compactness gives a lower limit
of the endpoint increase divided by $\delta$ at least $c'$.
The ceiling has coefficient one in unnormalized coordinates.
Applying Fatou's lemma and maximality as in
[the gain argument](GAP_AREA.md#counting-the-gain) bounds the
target area by $o(T^3)$, as claimed. This proof does not use
the stronger estimate $O(Tr^2)$ available under the signed
end condition.

## A witness on one side exposes slopes of the other sign

Use [the graph representation](NO_ISOLATED_PAIR.md#the-local-graph)
with $q=\epsilon q_1$, $l=Y_1-Y_{01}$ and $\sigma=\epsilon t$.
Write $\phi(s)=\Phi_1(\epsilon s)$ for signed $s$. In particular
$$
 f(q,l)=\max_R(\sigma q+d l-A),\qquad
    A\ge0,\quad |d|\le C_0\sigma^2,\quad
    A\le C_0\sigma^2,\quad A=\phi(\sigma)+o(\sigma^2).
                                                               \tag{2}
$$
Here $X=1-f$ is the outer surface and $C_0\ge1$. Every small
signed slope is available. All active slopes tend uniformly to
zero as $(q,l)\to(0,0)$.

Suppose $\liminf_{s\downarrow0}\phi(s)/s^2=0$. Take the
[upward crossings](NO_ISOLATED_PAIR.md#finding-a-larger-slope-with-a-small-intercept)
$R\downarrow0$ with
$$
 \phi(R)=\beta\gamma_1 R^2,\qquad
 \phi(s)\le\beta\gamma_1s^2\quad(h\le s\le R),\qquad h/R\to0,
                    \qquad \beta=1/4.                            \tag{3}
$$
At a maximizer $(X_*,q_*,l_*)$ for $\phi(R)$,
$$
      q_*\ge\beta\gamma_1 R,\qquad q_*\le C_1 R,\qquad
      1-X_*\le C_1 R^2,\qquad l_*\to0 .                         \tag{4}
$$
These follow by $X_*\le1$, comparison with $\phi(2R)$ and the
isolated outer point. Each plane in (2) satisfies
$\sigma q_*+d l_*-A\le1-X_*$.

Fix $\lambda>0$ small and consider the rectangle
$$
       \lambda q_*/4\le q\le \lambda q_*/2,\qquad
                         |l-\lambda l_*|\le R^2 .                \tag{5}
$$
It has area at least $c\lambda R^3$ and shrinks to the origin.
Using the available slope $\sigma=q/(2C_0)$ in (2) shows
$f(q,l)\ge c_2 q^2$ for all sufficiently late indices.
If $\sigma>0$ is active in (5), interpolation of its bounds at
the witness and at the origin gives
$$
 \begin{aligned}
 0<f(q,l)&\le \lambda C_1R^2
         -\tfrac12\lambda\sigma q_* + C_0\sigma^2R^2 .
 \end{aligned}
$$
The last term is at most $\lambda\sigma q_*/4$ for all late
indices at fixed $\lambda$, by (4) and boundedness of $\sigma$.
Thus $\sigma\le C_3 R$ with $C_3$ independent of $\lambda$.
Also $A\ge0$ and $l=o(1)$ give $\sigma\ge a_\lambda R$
for some $a_\lambda>0$ at fixed $\lambda$ by the lower bound
on $f$. The slope zero cannot be active.

Choose $b<1$ so close to one that
$\phi(s)\ge\beta\gamma_1 R^2/2$ on $[bR,R]$, by the derivative
bound from convexity. The same lower bound holds for larger
positive $s$ by monotonicity. If an active positive slope is
at least $bR$, (2) gives
$$
  \tfrac12\beta\gamma_1 R^2
        \le A+o(R^2)\le C_3R q+o(R^2)
        \le C_3 C_1\lambda R^2/2+o(R^2).
$$
Fixing $\lambda$ small enough precludes this case. Decrease
$a_\lambda$ if needed. The area estimate above and (3) at
$T=R$ show that differentiability points with a positive
active slope cover only $o(R^3)$ of (5). Therefore a negative
slope is active at some differentiability point there.
At that point
$$
                       0\le A\le \sigma q+d l\le C_0\sigma^2 |l| .
$$
Hence $\phi(\sigma)=o(\sigma^2)$ along a sequence of **negative**
slopes tending to zero. In fact $|\sigma|/R\to\infty$ by
$|\sigma|q\le C_0\sigma^2|l|$. This is why the interpolation
in (5) was used only to bound the positive slopes.

The original oscillation theorem supplies the initial sign and
the upper limits on both sides. The new negative sequence
supplies the other lower limit. Continuity proves the theorem.
The same argument applies to the other row by proper reversal.

## The two end sets lie on parallel lines

Suppose also $\kappa_1\kappa_2\ne0$. Use
[the signed end condition](END_CORRECTION.md) on both signs
in both charts. It follows that the four points in (2) of
that argument are present, and the bottom corner minimizes
**both** $G$ and $-G$ on the bottom. The reversed statement
gives the same constancy on the top. Explicitly
$$
 \begin{array}{ll}
 y=0: & \kappa_1 x+\kappa_2 z=\kappa_2\alpha_1,\\
 y=H: & \kappa_1 x+\kappa_2 z=\kappa_1\alpha_2+\kappa_2 .
 \end{array}                                                     \tag{6}
$$
Each line concerns actual contacts of $B$ with the indicated
end plane. A singleton still qualifies.

There are only two possible sign patterns. Indeed the
[height test](SINGLE_OUTER.md) and its reversal give
$\min_{y=H}x\le\alpha_2+\kappa_2$ and
$\max_{y=0}z\ge\alpha_1+\kappa_1$.
If $\kappa_1>0$, the bottom equation in (6) requires
$\kappa_2<0$ and $\max_{y=0}x\ge-\kappa_2$.
If $\kappa_2<0$, the top equation requires $\kappa_1>0$
and $\min_{y=H}z\le 1-\kappa_1$. Thus either
$\kappa_1<0<\kappa_2$, or $\kappa_2<0<\kappa_1$ with both
of these additional extensions along the end lines.
This does not rule out all configurations in either pattern.

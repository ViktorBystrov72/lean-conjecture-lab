# A planar branch on the threshold line must turn backwards

Take a relaxed maximizer at any switch of unit widths.
In a material tube use $X,y=Y-1,U$, with $0\le X,U\le1$,
$y\ge-1$ and equality somewhere on the end $y=-1$.
Either transverse coordinate can be reversed. The axial
orientation is that of either row at the switch.
Let $b_0=(0,0,U_0)$ be any material point. Suppose a
foreign inner gate has an active branch there with inward unit
normal $(-a,b,0)$, where $a,b>0$. Put
$$
     n=-aX+by,\qquad T=bX+ay,\qquad a^2+b^2=1 .
$$
Write the other inward normal of that gate as $c\nabla T+d\nabla U$.
In particular $c^2+d^2=1$.

**Theorem.** Necessarily
$$
                         a>.145,\qquad c<0.                    \tag{1}
$$
Thus in the single-branch alternative of
[the cap theorem](THRESHOLD_CAPS.md) the companion has *both*
axial and $X$ coefficients negative. This says nothing about
the sign of its $U$ coefficient.

Use $v=1.9294$, so the volume $V$ is strictly greater than $v$
by [the lower bound](BOLT_EXTENSION.md). The following estimates
use no differentiability of the body or of a rotation trace.
All decimals are exact.

## Small a, including either sign of c

Assume $a\le.145$. The opposing outer support gives $n\le1$.
Consequently the body lies in a slanted box with axial range
$$
       -1\le y\le(1+aX)/b,\qquad
       H(X)=H_0+g(X-1/2),\quad H_0=1+(1+a/2)/b,\quad g=a/b,
$$
where $H(X)$ is the available axial length. Here
$H_0<2.084$ and $g<.1466$. Its loss in volume is less than
$.1546$. It contains the rectangular box of length two starting
at $y=-1$.

As in [the short tube argument](SHORT_TUBE.md), every unit slab
containing the body has absolute axial coefficient $p\le1/V<.52$.
Put $\lambda=\sqrt{1-p^2}$. In fact $p<.18$. Otherwise its
loss from the length-two rectangular box is at least
$$
 \frac{2\lambda}{p}\left[
 F\left(\frac{1-2p}{2\lambda}\right)
       -F\left(\frac{1+2p}{2\lambda}\right)\right]
 \ge .4-\frac{.040014}{p}-\frac{.16p}{1.85}>.1546 .
$$
Here $F$ is the appropriate [square excess integral](SHORT_TUBE.md#three-square-integrals).
The subtracted term clips the length lost on a line to two.
Its argument is at least $.68$, where $F<.000007$ by the
triangle formula, and $\lambda>.85$. For the last inequality
multiply by $p$ and use concavity on $[.18,.52]$. This would
already lose too much. Thus $\lambda>.9836$.

Take a diagonal pose as in [the length test](SHORT_TUBE.md#the-diagonal)
and use its orthonormal coordinates $r,j$. Write
$A=1/\sqrt2$, $j=j_0+Z$, where $Z$ is a centered unit projection
of the transverse square and $j_0$ a translation. On each axial
fiber one has a window in $r$ of length $\ell=\lambda H(X)$.
The mean loss in these units is $\lambda(H_0-V)$.
If $j_0<0$, on half the square $j\le0$ and the loss is at least
$2\lambda-2A$ there, which is too much. Assume $j_0\ge0$, so
$j\ge-A$ on every line.

On the bottom fraction $l$ of $Z$ use the lower bound
$\ell-2(j+A)$ on the loss. Indeed $|r|\le j+A$. On the top
fraction $s$ use
$$
          2\min((j-A)_+,\lambda-A)
                \ge 2(j-A)-2(j-\lambda)_+ .
$$
This is the gap estimate for one or both arms since
$\ell\ge2\lambda$. The two samples are disjoint up to null
sets when $l+s\le1$. On any fraction $l$ the conditional mean
of $X$ is at least $l/2$ by comparison with the leftmost strip.
Let $m_e$ be a uniform lower bound for the conditional mean of
the top fraction $e$ of a square projection. By symmetry the
bottom mean is at most $-m_e$. Combining the estimates gives
$$
 \begin{split}
 \lambda(H_0-V)\ \ge\
 & l\big(\lambda(H_0-g(1-l)/2)+2m_l-2j_0-2A\big)\\
 & +2s(j_0-A+m_s)-2 F(\lambda-j_0).                            \tag{2}
 \end{split}
$$
For $j_0\ge.70$ use only the high sample, freezing the increasing
clipped lower bound there at $j_0=.70$.

Two elementary estimates give a rational check of (2).

* For $0<e<1/2$ the triangular top region has mean
  $h-2\sqrt{2eA'B'}/3$ for square projection coefficients
  $A',B'$ and $h=(A'+B')/2$. Thus the mean is at least
  $\sqrt{1/4-4e/9}$ for the fractions used here, by
  $4h^2=1+2A'B'$ and completing a square. The trapezoidal
  region has mean $v_1 A'+u_1/A'$, with
  $u_1=1/(24e)$ and $v_1=(1-e)/2-u_1$. Its lower bound is
  $(1-e)/2$ for $v_1\le u_1$, and $2\sqrt{u_1v_1}$ otherwise.
  These formulas follow by the same integrations as for the
  top fifth in the short tube argument.
* For $w\ge.28$ one has $F(w)\le(A-w)_+^3/3$. For $w\ge.5$
  this follows from the triangle formula by monotonicity in
  $h$. For $.28\le w<.5$ the triangle range starts at
  $h_*=\sqrt{.5-w^2}$. The derivative in $h$ has the sign of
  $12h^2+24hw-9$, nonnegative there because
  $4w^2(.5-w^2)-(.25+w^2)^2=5(.25-w^2)(w^2-.05)$.
  On the plateau the formula is convex in $A'$, so compare
  its two endpoints. One is the common formula at $h_*$.
  At the axis $(.5-w)^2/2\le(A-w)^3/3$, by checking $.28$
  and observing that $(A-w)^3/(.5-w)^2$ is increasing.

Use the following fractions and lower bounds.

| Range of $j_0$ | $l$ | $m_l$ | $s$ | $m_s$ |
|---|---:|---:|---:|---:|
| $[0,.53]$ | .26 | .3666 | .26 | .3666 |
| $[.53,.59]$ | .22 | .3898 | .30 | .3415 |
| $[.59,.70]$ | .18 | .4100 | .32 | .3282 |
| frozen at $.70$ | 0 | 0 | .37 | .2924 |

Subtract the left side of (2) from the right. Bound the
coefficient of $\lambda$ below by
$C=v-(1-l)2.084-.1466l(1-l)/2$ and the resulting product by
$\min(C,.9836C)$. Replace $A$ by $.70711$ in the negative
terms and use $F(\lambda-j_0)\le(.70711+j_0-.9836)_+^3/3$.
The resulting lower bound is concave in $j_0$ and exceeds
$.001$ at both endpoints of every row. This contradicts (2).

## Cross sections of the foreign gate

It remains to exclude $c\ge0$. Set $u=U-U_0$, reversing
$u$ and the sign of $d$ together if necessary to have $d\ge0$.
In these coordinates the gate supplies
$$
  n\le1,\qquad q=cT+du\le1+e,\qquad
  h=-dT+cu\in[-\beta,1-\beta],\qquad n\ge0\ \text{or}\ q\ge e .
                                                                    \tag{3}
$$
Here $0\le\beta\le1$ and $e\ge0$, since the companion
weakly fails at $b_0$.

Choose any material point $m$ with $y=-1$. Then $n(m)<0$,
so $q(m)\ge e$. For every $h$ in the slab,
$$
 ce-dh\le c q(m)-dh
        =T(m)+d(h(m)-h)\le b-a+d(1-\beta-h).                    \tag{4}
$$
In particular this bound needs no neighbors of $b_0$
on its threshold line and no separating slope.

At fixed $T,u$ use $X$ as the remaining coordinate, with volume
element $dX\,dT\,du/a$. The bounds $0\le X\le1$, $y\ge-1$ and
$n\le1$ leave length density at most
$$
 P(T)=\frac{(\min(1,(T+a)/b)-\max(0,bT-a))_+}{a}.
$$
For $n\ge0$ the upper endpoint becomes $\min(1,bT)$ at $T\ge0$,
and no positive length occurs at $T<0$. Thus the corresponding
density is
$$
 P_+(T)=\frac{(\min(1,bT)-\max(0,bT-a))_+}{a}.
$$
Here $P_+$ denotes the part satisfying the sign condition, not
the positive part of $P$. Its integral is $1/b$, by using the
unit square $0\le X,n\le1$.

## Middle inclinations

Assume $.145\le a\le.675$, so $a<b$. In the $(T,u)$ plane the
extra restrictions $q\ge e$, $q\le1+e$ and the slab in (3)
form a unit square $Q$. At each $u$, let $w$ be its sectional
length in $T$. For $c>0$ put $L=(e-du)/c$. All material with
$T\ge L$ projects to $Q$, while the part below $L$ requires
$n\ge0$. Thus for $k=v-1/b>0$ the material area at this $u$
minus $kw$ is at most
$$
                 \int_{-\infty}^L P_+ +\int_L^\infty(P-k)_+ .    \tag{5}
$$
For $c=0$ one of the two bounds with $L=\pm\infty$ applies
directly, according to $q\ge e$ or $q<e$.

The maximum of (5) is attained at one of the infinite endpoints.
It is nonincreasing for $L<0$. For $T\ge0$ the difference
$P-P_+$ is
$$
           \max(0,\min((1+aT)/b,(1-bT)/a)).
$$
Its superlevel set at $k$ starts at zero since $k<1/b$.
Thus for $L\ge0$ the derivative in (5) is first nonpositive
and then nonnegative. The two endpoint bounds are $1/b$
and $\int(P-k)_+$. Integrating over the unit range of $u$
and using $\int w\,du\le1$ gives
$$
               V\le\max\{v,\ k+\int(P-k)_+\}.                   \tag{6}
$$

The integral of $P$ is $1+(1+a/2)/b$ and its support runs from
$-a$ to $(1+a)/b$. The crossings of level $k$ are at distances
$abk$ and $ak/b$ from the left and right ends. Indeed the two
outer linear ramps have slopes $1/(ab)$ and $-b/a$. The left
one reaches $P(0)=1/b>k$ since $a<b$, and the right one
reaches $P(1/b)=1>k$. The function is concave on its support.
Subtract the full rectangle of height $k$ and restore
the two corner triangles. This gives
$$
 k+\int(P-k)_+
    =k+1+(1+a/2)/b-k\big(a+(1+a)/b\big)+ak^2(b+1/b)/2<v .      \tag{7}
$$
The polynomial check is below. This contradicts (6).

## Steep inclinations

Suppose $a\ge.675$, so $b<.738$. The compatible slab in (3)
has axial coefficient $ad\le1/V$, hence $d<.769$ and $c>.639$.
The part projecting to $Q$ has volume at most $1/a$ since
$X$ has length at most one. Outside $Q$, $q<e$ and $n\ge0$,
so $0\le X\le bT$ and $0\le T=cq-dh$. Integrating first
in $X$ and then $q$, and ignoring the transverse $u$ interval,
bounds the extra volume by
$$
 \frac{b}{2ac}\int_{-\beta}^{1-\beta}(ce-dh)_+^2\,dh
       \le\frac{b}{2ac}\int_0^1 (b-a+dt)_+^2\,dt
$$
by (4) with $t=1-\beta-h$. Consequently
$$
 .675V\le aV\le
 1+\frac{.738}{2\cdot.639}\left(.063^2+.063\cdot.769+
                      \frac{.769^2}{3}\right)<.675v .             \tag{8}
$$
This proves (1).

## Reproducing the scalar checks

Run `python3 -B planar_gate_check.py` in this directory.
The [checker](planar_gate_check.py) verifies the rational bounds
and endpoint comparisons for (2). For (7) it uses the rational
parametrization $a=2t/(1+t^2)$, $b=(1-t^2)/(1+t^2)$ on
$[.0728,.38845]$ in $t$. This interval covers the stated inclinations
by monotonicity. Write $t=m/n$ with $m=l+r x$, $n=1+x$,
$x\ge0$, for the indicated endpoints $l,r$. Put $B=n^2-m^2$,
$D=n^2+m^2$. Multiply the margin in (7) by $2B^3D^2$.
Substitution gives a polynomial of degree at most ten.
The checker computes its monomial coefficients from exact
samples by finite differences. All coefficients are strictly
positive, including the leading one for the limiting right
endpoint. The steep range (8) takes only rational comparisons.
The integral estimates and the reduction from the gates are
written proofs.

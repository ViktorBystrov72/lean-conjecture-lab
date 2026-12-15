# Inclination of a backward gate at a lower threshold

Under the assumptions of [the planar branch theorem](PLANAR_GATE.md),
a branch with inward unit normal $(-a,b,0)$, $a,b>0$, must satisfy
$$
                    a>.8 .
$$
If there is also a free low point in the other row, then $a>.85$.
Here the first row with the free low point is row $i$ of the
[band replacement](SWITCH_BARRIERS.md). The threshold is in row $j$.
The second bound only needs the matching pair of
[the opposite sector theorem](OPPOSITE_SECTOR.md).

Both conclusions concern the planar branch alternative of the
[cap argument](THRESHOLD_CAPS.md). They do not exclude arbitrary
ties or establish attainment. We give a section estimate and an
exact rational certificate. The volume satisfies $V>v=1.9294$ by
[the lower bound](BOLT_EXTENSION.md).

## Coordinates

Use $X,y=Y-1,U$ of row $j$, so $0\le X,U\le1$ and $y\ge-1$.
By the planar branch theorem $a>.145$ and the companion has
negative coefficient on $T=bX+ay$. Reflect $U$ to $1-U$ if
needed, carrying the contact $U_0$ along with this change. Thus
$$
 n=-aX+by,\quad q=-sT+dU,\quad h=dT+sU,\qquad
 a^2+b^2=s^2+d^2=1,\quad s>0,\quad d\ge0 .
$$
For some $e,z$ the following hold on the body.
$$
 \max n=1,\quad \max q=1+e,\quad z\le h\le1+z,
 \qquad n\ge0\ \text{or}\ q\ge e .
$$
At $(0,0,U_0)$ the companion weakly fails, so $e\ge dU_0$
and $-1\le z\le sU_0\le1$. The two supports and the slab imply
$$
 y_{\max}\ge 1/b,\qquad 1+dU_0\le d+as,\qquad adV\le1.          \tag{1}
$$
Indeed $T\ge-a$ and each axial fiber has length at most $1/(ad)$
when $d>0$. The second inequality rules out $d=0$. Squaring
$1-d\le as$ gives $d\ge(1-a^2)/(1+a^2)$, or equivalently
$s/d\le2a/b^2$.

For the stronger bound, the matching pair has both values $U=0,1$
at a common $X_c,y_c$. In the other chart its height is at most one,
so $y_c\ge y_{\max}-1$. Applying the upper slab wall at $U=1$ gives
$$
 1+z\ge da(1/b-1)+s,\qquad
 y_{\max}\le1+(1+z-s)/(ad).                                     \tag{2}
$$
Only the endpoints are used. The segment need not be in the body.

## A one-dimensional bound

At fixed $T,U$ use the two length densities $P$ and $P_+$ from
[the cross sections](PLANAR_GATE.md#cross-sections-of-the-foreign-gate),
including the Jacobian $1/a$. They bound the unrestricted section
and its part with $n\ge0$, respectively. Write $t=s/d$.
At $U<tT$ only the latter part can occur. Its density is at most one.
For fixed $U$ the slab cuts out an interval of length $1/d$ in $T$.
Bound the density there by one plus the excess over one, then
integrate the excess over all $T$. Averaging over $U$ gives
$$
 V\le \sqrt{1+t^2}+\int (1-\min(1,(tT)_+))(P(T)-1)_+\,dT.      \tag{3}
$$
The level-one crossings of $P$ are $a(b-1)$ and $1/b$.
Indeed the first is at most $b-a$ and $a/b$, the second is
at least both. The ramp calculation of the planar branch theorem
therefore gives $\int(P-1)_+=1-a+ab/2$ for all $0<a<1$.

Suppose $a\le.4$. Then $b>.916$, $t\le2a/b^2<1$, and
$\min(1,tT)\ge.95tT$ for $0\le T\le1/b$. On this interval
$$
 ab(P(T)-1)=T+a(1-b)-(T-b+a)_+-b^2(T-a/b)_+ .
$$
Here $a<b$, so both breakpoints are nonnegative. Integrating
against $T$ in this range of inclinations gives
$$
 \int_0^{1/b} T(P(T)-1)\,dT
  =\frac{1-a^3-b(b-a)^3}{6ab^2}
  =\frac b2-\frac a6+\frac{a^2(a+b-1)}{6b^2}\ge\frac b2-\frac a6 .
$$
Since $\sqrt{1+t^2}-1\le at$ for $0\le t\le 2a/b^2$, (3) yields
$$
 V\le2-a/2+t(a-.36)\le 2-a/2+(a-.36)_+<v .
$$
The last inequality uses $.145\le a\le.4$. For $a\ge.4$
and $s\le.4$, dropping the loss in (3) already gives
$V\le 1-a/2+1/d<v$ since $d>.916$.

## Enclosing all remaining sections

For $.4\le a\le.8$ and $s\ge.4$ we use the following finite
calculation. It also works through $.85$ when (2) is available.
Write subscripts $-,+$ for lower and upper endpoints of parameter
intervals for $a,b,d,s,z$. Discard a box if
$$
 a_-d_-v>1,\qquad
 d_+(1-w)+a_+s_+<1,\qquad
 d_+<(1-a_+^2)/(1+a_+^2)
$$
holds for at least one of the three tests, where $w=\max(0,z_-/s_+)$
is a lower bound on $U_0$. One can also stop when
$1-a_-/2+1/d_-\le v$ by (3).
Use $L=4.745$ as an upper bound for $y_{\max}$ by the
[diameter bound](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md#a-short-diameter-argument-for-the-distant-case).
When using (2), discard the box if $1+z_+<d_-a_-(1/b_+-1)+s_-$,
and otherwise decrease $L$ to the smaller of its current value
and $1+(1+z_+-s_-)/(d_-a_-)$.

Integrate over $-a_+\le T\le(1+a_+)/b_-$. The following are
bounds on **lengths** before division by $a_-$. For $T\ge0$ use
$$
 \begin{aligned}
 l&=\max(0,b_-T-a_+,(T-a_+ L)/b_+),\\
 p&=(\min(1,(T+a_+)/b_-)-l)_+,\\
 r&=(\min(1,b_+T)-l)_+ .
 \end{aligned}
$$
These enclose the $X$ lengths given by $y\ge-1$, $n\le1$,
$y\le L$, and additionally $n\ge0$ for $r$. Indeed
$y=(T-bX)/a$ and $n=(bT-X)/a$. For $T\le0$ take $l=r=0$
and the same formula for $p$.

For $T\ge0$ use the enlarged slab interval in $U$
$$
 I=[0,1]\cap [(z_--d_+T)/s_+,\ (1+z_+-d_-T)/s_-].
$$
The lower bound matters only for nonnegative numerator.
A negative upper numerator gives an empty section. Put
$W=|I|$ and $G=|I\cap[w+s_-T/d_+,\infty)|$. All admissible
points with $q\ge e$ are inside this latter interval.
For $T\le0$ exchange $d_-$ and $d_+$ in $I$ and take $G=W$.
The volume is therefore at most
$$
            \frac1{a_-}\int \big(pG+r(W-G)\big)\,dT .          \tag{4}
$$
In particular $W-G$ is taken inside the same enlarged interval.
It need not bound the measure of the actual set with $q<e$.

## Exact replay

Run `python3 -B backward_gate_check.py` from this directory.
The [checker](backward_gate_check.py) uses the rational circle
map $C(t)=(2t,1-t^2)/(1+t^2)$ for both $(a,b)$ and $(d,s)$.
The initial parameter ranges are $[.2087,.5]$ (through $.557$
with the chord), $[.06,.655]$ and $[-1,1]$ for $z$.
Endpoint comparisons and (1) verify coverage. Every split
uses two closed halves of a box. The checker integrates (4)
separately on each side of zero, splitting at every crossing of
the lines defining the $X$ bounds and every crossing of those
defining the $U$ bounds. On each resulting interval the integrand
is a continuous polynomial of degree at most two, so Simpson's
rule is exact. All decisions use rational arithmetic.

The first cover has 691 terminal boxes. The second has 1192.
In every box the tests discard the box or bound $V$ by $v$,
contrary to the strict lower bound.

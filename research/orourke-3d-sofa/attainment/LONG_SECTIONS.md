# The area occupied by long parallel sections

Let $B$ be a compact body with a connected marked trace for the
[two rotation labels](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
For a unit vector $d$ and $v\in d^\perp$ let $\ell(v)$ be the length
of the part of $v+\mathbb R d$ in $B$. The section may have gaps.
Write $T(L)=\int_{d^\perp}(\ell(v)-L)_+\,dv$.

**Theorem.** In every direction the following bounds hold. All table
entries are exact decimals.

| $L$ | $T(L)$ at most | $L$ | $T(L)$ at most |
|---:|---:|---:|---:|
| 2.100 | .497230 | 2.700 | .021490 |
| 2.200 | .342840 | 2.750 | .010880 |
| 2.300 | .235840 | 2.800 | .003860 |
| 2.400 | .156140 | 2.830 | .002223 |
| 2.450 | .123970 | 2.840 | .001821 |
| 2.500 | .096140 | 2.850 | .001480 |
| 2.550 | .072250 | 2.860 | .001182 |
| 2.575 | .061700 | 2.880 | .000725 |
| 2.600 | .052000 | 2.900 | .000410 |
| 2.625 | .043160 | 2.925 | .000170 |
| 2.650 | .035140 | 2.950 | .000050 |

In particular, a bound $u(v)\ge\ell(v)$ from other constraints gives
$|B|\le\int\min(u(v),L)\,dv+T(L)$. For cells in the transverse
plane one can use upper bounds on the mean of $u$ by concavity.
The excess term is charged just once for the entire plane.

## Span as a function of occupied length

For $2<s<3$ put
$$
               S(s)=\frac{s}{4}\left(1+\sqrt{1+\frac8{s-2}}\right).
$$
If $\ell(v)>s$, even the section of the **convex hull** on this line
has length less than $S(s)$. Indeed $S(s)$ is the positive root of
$$
                   2(s-2)R^2-s(s-2)R-s^2=0.
$$
The polynomial at $3$ is $-4(s-3)^2<0$. For a hull length $R>3$,
the [chord profile](CHORD_PROFILE.md) gives
$s<R(1-\sqrt{(R-3)/(R+1)})$. Squaring
$R\sqrt{(R-3)/(R+1)}<R-s$ shows that the polynomial at $R$ is
strictly negative. This proves the assertion.

## One pose for all levels

Suppose some section has length greater than two. In the entrance
rotation, the two transverse components of $d$ have absolute values
less than $1/2$. Its axial component is larger in absolute value
than either one. At a switch this holds with the middle axis as
axial direction. The lower component of the entrance mark meets
a switch by [compact separation](TUBE_AXES.md#compulsory-poses-and-volume-in-the-two-arms).
Hence in a single lower rotation the first two components have the
same absolute value. Write $p$ for the absolute third component and
$\lambda=\sqrt{1-p^2}$. Then $0\le p<1/2$ by the full slab.
Opposite signs would confine all material on each line to length
$\sqrt2/\lambda<2$, as in the [diagonal argument](FIBER_TAIL.md).
Orient the line so that both components are positive. Reflect
the slab coordinate about its middle if needed so its speed is $p$.

As there, use the normalized lower elbow, and set
$$
 a=1/\sqrt2,\qquad r=(x+y-1)/\sqrt2,\qquad
 j=(y-x)/\sqrt2,\qquad b=\lambda(z-1/2)-p r .
$$
The two transverse coordinates $j,b$ preserve area. The gate is
$|j-|r||\le a$ and $r$ runs at speed $\lambda$. In particular all
material on a line obeys
$$
        -(j+a)\le r\le j+a,\qquad |r|\ge (j-a)_+,\qquad
                     |b+p r|\le\lambda/2 .                     \tag{1}
$$

Take any $2<s<3$. On a line with $\ell(v)>s$ put $e=\lambda s$,
$d_0=(j-a)_+$ and let $[r_0,r_0+m]$ be the span of the material
in the $r$ coordinate. Each half of (1) has available length at
most $2a<e$, so both halves occur. The open gap of length $2d_0$
is inside this span. Consequently
$$
     e+2d_0<m\le 2(j+a),\qquad
     m\le\lambda S(s),\qquad p m\le\lambda .
$$
This uses the hull bound only as an upper bound on span. The
strict lower bound counts the gap only once.

Define
$$
 k=4a-e,\qquad g=\lambda\big(\min(S(s),1/p)-s\big),\qquad
 h=\lambda+p(4a-2e)=p k+\lambda(1-p s),
$$
with $1/p=+\infty$ at zero. If $k\le0$ or $g\le0$ no such line
exists. Otherwise
$$
          -k/2\le j-a\le g/2,\qquad
                         2|b|\le h-2p|j-a| .                   \tag{2}
$$
For the second inequality, apply the slab in (1) at both endpoints
of the span. Since $r_0\le j+a-m$ and $r_0+m\ge m-j-a$, this gives
$|b|\le\lambda/2+p(j+a-m)$. Substitution of the lower bound for
$m$ gives (2). The right side in (2) is nonnegative throughout
the strip since $h\ge p\max(k,g)$.

Integrating the two trapezoids, we obtain
$$
 |\{v:\ell(v)>s\}|\le A_p(s)=
   \frac{2h(k+g)-p(k^2+g^2)}4                                  \tag{3}
$$
in the positive case, with $A_p(s)=0$ otherwise. At $p=0$ this is
the finite rectangle area $(k+g)/2$. The bound on span is what
keeps this area finite even for $s<2\sqrt2$.

## Integer verification

By the [line bound](FIBER_TAIL.md) all lengths are at most three.
For each tabulated $L$, layer integration and decreasing superlevel
areas give
$$
       T(L)\le \frac1{1000}\sum_{i=1000L}^{2999} A_p(i/1000).
$$
If no section is longer than two the result holds immediately.
Otherwise the pitch in this sum is fixed.

Run `python3 -B long_sections_check.py` in this directory.
The [checker](long_sections_check.py) uses integers with scale
$Q=10^8$. For each interval $[u,v]$ of pitch of length $1/2000$
in $[0,1/2]$, let $\lambda_-,\lambda_+$ bound $\lambda$ using
the roots at $v,u$ respectively. At level $s$ use upper bounds
$$
 K\ge\sqrt8-\lambda_-s,\quad
 G\ge\lambda_+\min\{S(s)-s,1/u-s\},\quad
 H\ge v K+\lambda_+(1-u s).
$$
The infinite term is omitted at $u=0$. Cells with $K\le0$ or
$1-u s\le0$ have zero area at this and all higher levels.
For the other cells the code checks $H\ge u\max(K,G)$.
Thus $2h x-p x^2\le 2H X-uX^2$ for $0\le x\le X$ with
$X=K$ or $G$. Use this twice in (3). After multiplying the sum
by $4Q^3$ all its terms are integers. The final division also
includes the factor $1000$ for the level spacing. Square roots
are enclosed by integer squaring. No floating-point operation
enters a comparison.

For a separate check the script substitutes rational values for
$a$ with $2a<e$ and Pythagorean pitches. It uses a rational
parameter for $R$ and $s$ on the inverse span curve. On each
side of $j=a$, it projects the linear constraints that an interval
of length $e+2d_0$ fits in both outer windows and obeys the span
bound. It computes the area of the resulting polygon by clipping
and the shoelace identity. All 432 comparisons agree with (3).
[Lean](LongSections.lean) checks the polynomial inversion,
projection inequalities, area formula and rounding comparison.
The geometric arguments, layer integration and integer computation
are separate from Lean.

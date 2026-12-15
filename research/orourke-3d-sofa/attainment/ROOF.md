# An affine upper bound on the axial length of a tube

Let a compact connected body of volume greater than $v=1.9294$
admit a connected marked rotation trace in the
[two-label model](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
Suppose it lies in a unit square tube. Write $w$ for the two
transverse coordinates relative to the center of the square and
$y$ for distance along the tube from a lower plane. Suppose
$$
                0\le y\le H+t\cdot w,\qquad |t|\le T.
$$
**Theorem.** Each row of the following table is impossible if
$H$ is at most the stated bound. The last column is used in the proof.
The plane at the lower end need not meet the body.

| $H$ | $T$ | $p_0$ |
|---:|---:|---:|
| 2.092 | .165 | .186 |
| 2.091 | .175 | .186 |
| 2.090 | .180 | .186 |
| 2.087 | .200 | .186 |
| 2.084 | .220 | .190 |
| 2.080 | .250 | .190 |
| 2.078 | .270 | .190 |
| 2.072 | .300 | .194 |
| 2.068 | .320 | .210 |
| 2.064 | .350 | .220 |
| 2.050 | .425 | .220 |
| 2.025 | .540 | .240 |
| 2.003 | .650 | .250 |

Use the stated $H$ by enlargement. In particular the roof height
$h(w)=H+t\cdot w$ stays positive on the square. The result applies
to any enclosing plane, for instance a linear combination with
nonnegative coefficients of upper support inequalities. It uses
one turn and needs no restrictions on the contacts.

## Bounds for a square projection

Let $a=1/\sqrt2$, $A=.707107>a$, and let $Z$ be any unit linear
projection of the uniform centered square. Write
$F_r(q)=\mathbb E(r Z-q)_+$ for $r>0$. The projection can differ
from one use of a bound to the next. For $q\ge0$ we use
$$
 F_r(q)\le r\max\left\{(1/2-q/r)_+^2/2,\ (A-q/r)_+^3/3\right\}.
$$
Indeed at $r=1$ these are the axis and an upper bound on the
diagonal value. For coefficients $c\ge d\ge0$, $c^2+d^2=1$,
put $b=(c+d)/2$. Use the [two formulas](SHORT_TUBE.md#three-square-integrals).
For $q<1/2$ the plateau expression is convex in $c$. On the
triangle portion the derivative in $b$ has the sign of
$12b^2+24bq-9$, which can only change from negative to positive.
There is no additional maximum at the change of formulas
$q=(c-d)/2$ with $0<d<c$. At that change the two expressions
agree to first order, since extending the plateau formula through
it adds the cubic $(q-(c-d)/2)^3/(6cd)$ to the true value.
A zero derivative there gives a minimum on the plateau side by
convexity. For $q\ge1/2$ only the increasing triangle expression
and zero occur. Rescale to arbitrary $r$.

For $l=i/200$, $1\le i\le100$, put
$$
 u=1/(24l),\qquad v_l=(1-l)/2-u,\qquad
 m_l=\min\left(\sqrt{1/4-4l/9},
 \begin{cases}u+v_l&v_l\le u,\\ 2\sqrt{u v_l}&v_l>u.\end{cases}\right).
$$
The [top fraction calculation](PLANAR_GATE.md#small-a-including-either-sign-of-c)
bounds the conditional mean on the top fraction $l$ by $m_l$
from below. In the triangle case use
$b-2\sqrt{2lcd}/3\ge\sqrt{1/4-4l/9}$ from
$b^2=1/4+cd/2$. In the trapezoid case use
$v_l c+u/c$ and $c\le1$. Thus for $q\ge0$
$$
                  F_r(q)\ge\max_l l(r m_l-q)_+ .
$$
For $q<0$ add $-q$ to the bounds at $|q|$, by symmetry.

## A pitch bound

Every enclosing unit slab has absolute axial coefficient
$p\le1/v<.52$ by integration on the lines parallel to the
tube. In fact $p<p_0$. Write $m=H-AT$ and
$\lambda=\sqrt{1-p^2}$. The rectangular subbox of length $m$
is contained in the roof box. As in the
[length argument](SHORT_TUBE.md#what-a-compatible-slab-would-cost),
a centered slab captures the greatest volume of this subbox.
Its loss is
$$
 \frac2p\left(F_\lambda((1-pm)/2)-F_\lambda((1+pm)/2)\right).
$$
The second term accounts for clipping at the whole line length.
For $p\ge p_0$ the term in parentheses being subtracted is at
most the upper bound at $p_0$, called $C$, because $F_r(q)$
increases weakly with $r$ and decreases with $q$. Use the top
fifth, of mean at least $.4$, on the first term. The loss exceeds
$H-v$ since
$$
 .4(.4\sqrt{1-p^2}-.5+pm/2)-2C-p(H-v)>0.
$$
This follows by concavity and the rational endpoint checks at
$p_0,.52$. It is impossible to lose this much volume.

## Using the same projected variable twice

Take the diagonal pose of the [length argument](SHORT_TUBE.md#the-diagonal).
Let $\lambda$ now be the length of the projected unit axis at
this pose, and $\ell$ the square root of $1-p_0^2$ rounded down
to five decimals. Then $\lambda\ge\ell$ and
$2a<\ell m\le\lambda h(w)<4a$. In the bending plane use the
coordinates with gate $|j-|r||\le a$, writing $j=j_0+Z$ for the
unit transverse projection. The fiber is contained in a window
of length $\lambda h(w)$ in $r$. If $j_0<0$ the mean available
length is at most $2\mathbb E(a+Z)_+=2a<v\ell$, impossible.

For $j_0\ge0$ the loss in this window is at least
$$
 (\ell h(w)-2j-2a)_+ +2(j-a)_+ -(2j-\ell h(w))_+.               \tag{1}
$$
Since $Z\ge-a$ and $j_0\ge0$, one has $j\ge-a$. Throughout
$-a\le j\le a$, including negative $j$, the gate reads
$0\le |r|\le j+a$. Thus (1) is the excess over the available
interval in this case.
For $j>a$ the first term vanishes. The other two give the
minimum of the gap $2(j-a)$ and the loss $\ell h(w)-2a$
when using at most one arm. These bounds increase weakly in the
window length, so using $\ell$ is valid. The mean loss cannot
exceed $\lambda(H-v)\le H-v$.

Put $z=\ell H$. The two terms involving the window length use
opposite signs of the **same** random variable
$2Z-\ell t\cdot w$. Its law is that of $R Z'$ for some unit
square projection $Z'$ and
$2-\ell T\le R\le2+\ell T$. On $j_0\in[J_0,J_1]$ the mean in
(1) is at least
$$
 2 F_1(A-J_0)+F_R(2A+2J_1-z)-F_R(z-2J_1),                      \tag{2}
$$
where the last two expectations use $Z'$.
For real $q\le q'$ the function $F_R(q)-F_R(q')$ increases
weakly in $R$ provided $q+q'\ge0$. In fact then $|q|\le |q'|$
and $F_R(q)=(-q)_++F_R(|q|)$ by symmetry. Differentiating at
the two nonnegative arguments gives the derivative of the
difference as $\mathbb E[Z'\mathbf 1_{\{|q|/R<Z'\le |q'|/R\}}]$,
which is nonnegative. The reverse order gives
the reverse monotonicity. In (2) the two arguments sum to $2A$.
Thus we can first use the appropriate endpoint of the radius
interval, and only then use separate projection bounds.

Take consecutive bins of length $1/4000$ from zero to $.85$.
For $j_0\ge .85$ drop the first term of (1) and freeze $j_0$
at $.85$ in the remaining nondecreasing expression. Use the
upper radius for the subtracted expectation. In every case
the lower bound exceeds $H-v$, a contradiction.

## Replay

Run `python3 -B roof_check.py` in this directory. The
[checker](roof_check.py) uses rational arithmetic and integer
square roots. All thirteen rows pass the pitch comparisons
and the 3400 bins and last interval for the diagonal. Even the
smallest certified surplus in the diagonal comparison exceeds
$.0002$.

## A bound using intervals on the axial lines

Suppose each transverse fiber of material is contained in some
interval of length $L(w)\ge0$, with actual fiber length at most
$P(w)\ge0$. These are measurable upper bounds. The material on
the fiber need not be connected. Take $m=1.70$, $M=2.05$ and set
$$
 D(P,L)=\min\big(P,\ m+(L-M)_+\big).
$$
Then every such body satisfies
$$
              |B|\le \int D(P(w),L(w))\,dw + c .                \tag{3}
$$
One can take $c=.2645$ in general. If the body lies below an affine
roof of mean at most $2.13$ and slope at most $.275$ as above,
one can take $c=.2386$.

Indeed in the diagonal argument $\lambda\ge l$ with $l=.85$
since the pitch is below $.52$. In the second case $l=.94$
suffices. The same rectangular slab estimate with $H=2.13$,
$T=.275$ and $p_0=.34$ excludes every pitch at least $.34$.
Here $\sqrt{1-.34^2}>.94$.

For fixed $w$, let $D_M(w)$ be the largest axial length from
a window of length $M$ allowed by the diagonal bending plane
alone, with $j=j_0+Z(w)$. In the given interval the allowed
length is at most $D_M(w)+(L-M)_+$, by truncation or extension.
It is also at most $P$. Thus the fiber length is at most
$D(P,L)+(D_M-m)_+$.

For $m<q\le M$ we have $\lambda q>2a$. If $D_M\ge q$, both
intervals in the bending plane are needed when $j>a$. The outer
bound and the charge for the gap give
$$
             \lambda q/2-a\le j\le a+\lambda(M-q)/2.
$$
The upper bound is automatic for $j\le a$. This interval has
half-length $a+\lambda(M/4-q/2)\le A+l(M/4-q/2)$, which is
positive. By the symmetric nonincreasing density of a square
projection its probability is no larger than for the enlarged
interval centered at the mean of $j$. Integrate the resulting
tail bound in $q$ to get
$$
 \mathbb E(D_M-m)_+
 \le M-m-\frac4l\big(F_1(A-lM/4)-F_1(A+l(M/4-m/2))\big)\le c .
$$
The same checker verifies the constants in (3).

# How much material can lie in a short box?

Let $B$ have a compact connected marked trace in the
[two rotation labels](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
Let $Q$ be **any** rectangular box with sides $1,1,m$ in material
space. The whole body need not lie in its infinite tube.
Write $b=|B\cap Q|$.

**Theorem.** Each row gives $m-b\ge L$. The remaining columns
are constants for the proof. All tabulated decimals are exact.

| $m$ | $L$ | upper bound on $b$ | $P$ | $k$ | $t_*$ | $D$ | $E$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | .210 | 1.790 | .240 | .970 | .150 | .430 | .120 |
| 2.04 | .220 | 1.820 | .240 | .970 | .160 | .430 | .125 |
| 2.10 | .242 | 1.858 | .270 | .962 | .162 | .450 | .136 |
| 2.15 | .255 | 1.895 | .290 | .957 | .165 | .460 | .143 |
| 2.20 | .272 | 1.928 | .290 | .957 | .180 | .460 | .153 |

In particular, at the [known lower bound](BOLT_EXTENSION.md),
**every enclosing unit square tube has axial span greater than 2.2**.
The first four rows give lower bounds on the volume outside every
axial window of the stated length. At a unit switch, in the notation
$X,y=Y-1,U$ of either row, the volumes above $y=1,1.04,1.10,1.15,1.20$
are respectively greater than $.1394,.1094,.0714,.0344,.0014$.
The last comparison uses $1.9294-1.928=.0014$.

## Forcing the two diagonal poses

Suppose $b>m-L$. Center the axial coordinate of $Q$ at zero.
Write $e$ for its unit axis and $v$ for its coordinates on the
centered transverse unit square. Every slab of width one containing
$B$ has pitch $p$, the absolute scalar product of its unit normal
with $e$. Write $\lambda=\sqrt{1-p^2}$.

We have $p<P$, hence $\lambda\ge k$. First $p\le1/b$ by axial
integration. A centered slab covers the most box volume, by the
even nonincreasing density on each half of the projection as a
function of distance from zero. For $p\ge P$ we have $1+pm>\sqrt2$.
Writing $Z$ for the unit transverse projection, the loss for the
centered slab is
$$
           \frac2p\,\mathbb E(\lambda Z-(1-pm)/2)_+.
$$
Indeed neither tail needs truncation at $m$. By the
[top fifth estimate](SHORT_TUBE.md#three-square-integrals) this loss
exceeds $L$ if
$$
       .4\big(.4\sqrt{1-p^2}-.5+pm/2\big)-pL>0.
$$
This follows by concavity and the checks at $P,1/(m-L)$.

In the entrance frame $|e_y|,|e_z|\le P$, and at a switch
$|e_x|,|e_z|\le P$. Here the coordinates are those of the
transported axis. Put $r_0=|e_x|-|e_y|$. Since $k^2>2P^2$,
$r_0$ is positive at entry and strictly negative at a switch.
Cover the trace by the lower part with $r_0\ge0$ and the union of
the upper part with the lower part where $r_0\le0$. These closed
sets contain the respective marks, so they meet. The intersection
is in the lower label with $|e_x|=|e_y|$.
Opposite signs are impossible. Both gate
differences would increase together along a suitably oriented
fiber, so all material there would fit a terminal interval of
length $\sqrt2/\lambda<m-L$ within the outer bounds. Orient
the axis so that $e_x=e_y=\lambda/\sqrt2$. The upper label
gives a diagonal in exactly the same way after changing the
world frame to $(-z,-y,-x)$.

## Lower bounds on the lost length

Let $\ell(v)$ denote the length of material **inside the box**
at $v$, and $M(v)=m-\ell(v)$. We integrate over the transverse
square with uniform probability. Put $a=1/\sqrt2$ and $A=.707107>a$.

At a diagonal use $r=(x+y)/\sqrt2-a$ and $j=(y-x)/\sqrt2$ in
the normalized lower frame. The gate is $|j-|r||\le a$.
On a box fiber $j=j_0+h\cdot v$ with $h$ a unit vector.
The coordinate $r$ runs at speed $\lambda$ over a window of length
$\lambda m$. If $j\le a$, the available length in $r$ is at most
$2(j+a)_+$. If $j>a$, either the material uses only one arm of
length $2a$, or the entire gap of length $2(j-a)$ is lost.
In particular for $0\le u<m-2a/\lambda$,
$$
  M(v)\le u\quad\Longrightarrow\quad
   |h\cdot v+j_0-\lambda m/4|\le a-\lambda m/4+\lambda u/2.       \tag{1}
$$
The projection $n$ of the full slab normal, normalized to length one,
is perpendicular to $h$.

For any compatible slab of pitch $p$ and normalized projection $n$,
the condition $M(v)\le u$ for $0\le u<m$ also implies
$$
  |n\cdot v-z|\le \frac{1-pm+2pu}{2\lambda}                      \tag{2}
$$
for a constant $z$. For $p>0$ the two intervals in slab coordinates,
of lengths $pm$ and one, must overlap by at least $p(m-u)$.
For $p=0$ use the transverse restriction itself.

At each $u$ the area satisfying any collection of these strips
on the square is largest if all strips are centered. In fact
if $K$ is the intersection, its central symmetrization $(K-K)/2$
is inside the centered intersection and has area at least $|K|$
by Brunn–Minkowski. This applies separately at each level.
Equivalently we can integrate the lower bounds on
$\Pr(M>u)$ for centered strips. It requires no symmetry of the body.
For a single strip the same conclusion follows from the projection
density.

## Separating the two directions

The unoriented direction of a unit square projection is described
up to square symmetry by its sorted absolute coefficients
$$
        c=(1-t^2)/(1+t^2),\qquad s=2t/(1+t^2),\qquad
        0\le t\le\sqrt2-1 .
$$
Two perpendicular directions have the same parameter. Let
$J(t;u,v)$ be twice the upper tail probability of this projection
averaged over thresholds moving linearly from $u$ to $v$.
For a cutoff $d$ define
$$
\begin{aligned}
 G(t,p,d)&=d\,J(t;A-\lambda m/4,A-\lambda m/4+\lambda d/2),\\
 S(t,p,d)&=(m-d)\,J\left(t;
              \frac{1-p(m-2d)}{2\lambda},\frac{1+pm}{2\lambda}\right).
\end{aligned}                                                      \tag{3}
$$
The cutoffs used below satisfy $0<d<m/2$ and $\lambda(m-d)>2A$.
The loss $\mathbb E M$ is at least $G$ from **one diagonal** plus
$S$ from **any slab**. Use (1) up to $d$ and (2) from $d$ to $m$.
The two terms may have different parameters and pitches. In particular
there is no double counting.

The [rational checker](box_loss_check.py) verifies three bounds for
each row, uniformly in pitch from zero through $P$.

* At a diagonal with $t\ge t_*$, $G(t,p,D)+S(t,p,D)\ge L$.
  Use its own full slab. Thus both diagonals satisfy $t<t_*$.
* For every diagonal, $G(t,p,.42)\ge E$.
* At any compatible slab with $t\ge.38$, $S(t,p,.42)\ge L-E$.
  Together with the previous bound this excludes every such slab.

Consequently each compatible slab has its projected normal in
one of two disjoint sectors about the transverse coordinate axes.
At a switch the two normalized projections have absolute scalar
product at most $P^2/k^2$ by orthogonality in space. Within one
sector it would be at least $c(.38)^2-s(.38)^2>P^2/k^2$.
Assign to a lower pose the sector of its full slab and to an
upper pose the **other** sector from that of its full slab.
The assignments are continuous on the two closed parts and agree
on their intersection. Connectedness makes the assignment constant.
In particular the two diagonals have full slab projections in
opposite sectors. Their two $h$ directions also lie in opposite
sectors and each has parameter less than $t_*$. This argument
permits infinitely many transfers.

## Charging both diagonal losses

Write $c=c(t_*),s=s(t_*)$, $R=km/4$ and $d=A-R$. Set
$Z_i=h_i\cdot v$ for the two diagonals and
$W=\max(|Z_1|,|Z_2|)$. Use (1) for both and center their
strips simultaneously. On $0\le u<m-2A/k$ we may enlarge both
half-widths to $d+ku/2$, since $m<4a$ and $u<m/2$. Thus
$$
 m-b\ \ge\ \frac2k\,\mathbb E\big[(W-d)_+-(W-R)_+\big].         \tag{4}
$$
The determinant magnitude $\rho$ of the two rows is at least
$c^2-s^2$. Any unit square projection has mean absolute value
at least $\sqrt2/6$, by the formula $c'/6+1/(12c')$ with $c'$
the larger absolute coefficient. The identity
$2W=|Z_1+Z_2|+|Z_1-Z_2|$ therefore gives
$$
        \mathbb EW\ge(\sqrt2/6)\sqrt{1+\rho}\ge c/3 .
$$
For $0\le x\le d$, the parallelogram $W\le x$ fits inside the
square. Indeed the smaller squared singular value of the two
rows is at least $1-2cs$, and $2d^2/(1-2cs)\le1/4$. Its area is
$4x^2/\rho\ge4x^2$. Hence $\mathbb E(d-W)_+\ge4d^3/3$.

Finally, for a projection of parameter at most $t_*$,
$$
 \mathbb E(Z-R)_+\le F_*=
    \max\left\{\frac{(.5-R)_+^2}{2},
                    \frac{((c+s)/2-R)_+^3}{6cs}\right\}.
$$
These are the axis and endpoint bounds. The proof of the
[square projection bound](ROOF.md#bounds-for-a-square-projection)
applies on the truncated interval as well. The plateau formula
is convex in the larger coefficient, the triangular formula can
only have an interior minimum where positive, and the formulas
match to first order at the transition. The last endpoint is
in the triangular or zero range. By symmetry and addition,
$\mathbb E(W-R)_+\le4F_*$. The checker verifies
$$
        \frac2k\left(\frac c3-d+\frac{4d^3}3-4F_*\right)>L .
$$
This contradicts $m-b<L$ and proves all five rows.

## Replaying the scalar comparisons

Run `python3 -B box_loss_check.py` in this directory. The only
nonrational operation required is integer square root, used for a
lower bound at denominator $10^9$ with the input first rounded down.
For $s>0$ and $u\ge0$, twice the upper tail at $u$ is
$$
          \frac{((c+s)/2-u)_+^2-((c-s)/2-u)_+^2}{cs}.
$$
This follows by taking the corner triangle and removing any part
past the shorter side of the rectangle of side lengths $c,s$.
The mean of a squared positive part of a linear segment with
endpoints $x\ge y$ is zero for $x\le0$, $(x^2+xy+y^2)/3$ for
$y\ge0$, and $x^3/(3(x-y))$ in the remaining case.

The checker encloses $t$ through $.415>\sqrt2-1$ and bisects
closed intervals in $t,p$. Use the smaller coefficient endpoints
in the first positive part, the larger difference in the second,
and an upper bound on $cs$ after replacing a negative lower
numerator by zero. If the interval contains the axis, couple the
projection with its leading coordinate. Their absolute difference
is at most $(1-c_{\min}+s_{\max})/2$. For both terms in (3)
increase each threshold endpoint before averaging. In $G$ this
uses the smallest speed, so the gate-only calculation uses just
$p=P$. In $S$ use the lower pitch for the first numerator, the
upper pitch for the second, and the smallest speed in both
denominators. All endpoints are nonnegative. The code aborts if
a comparison is unresolved.

| $m$ | terminal boxes for joint, gate, slab | greatest depth | surplus in (4), rounded down in millionths |
|---:|---:|---:|---:|
| 2 | 1683, 49, 55 | 15 | 5847 |
| 2.04 | 961, 42, 71 | 13 | 9614 |
| 2.10 | 5529, 51, 245 | 17 | 8817 |
| 2.15 | 2883, 63, 348 | 15 | 14021 |
| 2.20 | 3037, 81, 673 | 15 | 12834 |

[BoxLoss.lean](BoxLoss.lean) checks the two closed cover arguments,
the strip inequalities and scalar steps in the two-direction
estimate. For the sector signs use the difference of squares of
the transverse components of each full normal. The volume,
centering and integration arguments are written proofs.

### Second calculation for the three interval bounds

Run `python3 -B box_loss_recheck.py`. This
[second implementation](box_loss_recheck.py) parametrizes both
pitch and speed by a rational circle, through a parameter rounded
**up** on the pitch side. It moves the projection to the midpoint
of each parameter interval and adds $A$ times the interval width
to each threshold. This suffices since the unit vector in the
circle parametrization has speed at most two, and $|v|\le a$.
For the slab, the first endpoint in (3) has derivative of sign
$p/2-(m/2-d)$ and the second is increasing. Use their respective
worst endpoints. For the gate use the smallest speed as before.
For an interval of adjusted thresholds $[u,v]$ with $u<v$
the mean doubled tail is evaluated as
$2(F(u)-F(v))/(v-u)$, with $F(q)=\mathbb E(Z-q)_+$ from the
two square integration formulas. The numbers of nonempty
terminal boxes in row order are $(1016,25,42)$, $(617,23,51)$,
$(3057,35,188)$, $(1636,35,258)$ and $(1761,49,499)$.

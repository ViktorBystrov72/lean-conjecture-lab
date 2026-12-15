# The excess length of parallel sections

Let $B$ be a compact body with a compact connected marked trace for
the [two rotation labels](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
For a unit vector $d$ put
$$
        l(v)=\big|\{s:v+sd\in B\}\big|,\qquad v\in d^\perp ,
$$
using length on the line. The section can have gaps. The following
bounds hold in **every** direction, including directions that are
not axes of enclosing square tubes.

**Theorem.** Every $l(v)$ is at most $3$. With $T(L)=\int_{d^\perp}
(l(v)-L)_+\,dv$, the following upper bounds hold, with exact decimals.

| $L$ | $T(L)$ at most |
|---:|---:|
| 2.83 | .0172 |
| 2.84 | .0117 |
| 2.86 | .0061 |
| 2.88 | .0033 |
| 2.90 | .0017 |
| 2.95 | .0002 |

In particular, if $l_0(v)$ bounds the available length from any
collection of other poses, then
$$
            |B|\le \int \min(l_0(v),L)\,dv+T(L).
$$
One can partition the transverse plane and apply concavity of
$\min(\cdot,L)$ separately to upper bounds on the means on the cells.
There is one tail charge for the whole plane.

## A diagonal adapted to the direction

If no line has length greater than $2\sqrt 2$, the claims follow
immediately. Otherwise fix one with length $m>2\sqrt 2$. In the
entrance rotation its direction has absolute second and third
coordinates at most $1/m$, by the two unit slabs. Thus the first
absolute coordinate exceeds the second. At a switch the roles
of the first and second coordinates are reversed. On the connected
lower component from entry to a switch, a rotation realizes equality
of those absolute coordinates. The existence of this component uses
only [compact separation](TUBE_AXES.md#compulsory-poses-and-volume-in-the-two-arms).

In this rotation let $p$ be the absolute third coordinate of the
direction and $\lambda=\sqrt{1-p^2}$. We have $pm\le1$. Each
of the two other absolute coordinates is $\lambda/\sqrt2$.
If their signs were opposite, orient the line so that $x,-y$
both increase. In the lower gate, each has an outer upper
bound and a threshold one below that bound. The first threshold
reached starts the only possible interval of material. The
corresponding upper bound ends it within $\sqrt2/\lambda$.
This gives $m^2\le 1+2$, a contradiction.

Consequently we can orient the direction so both coordinates
are positive. In each of the two arms a transverse unit width
bounds the length on **any** parallel line by $\sqrt2/\lambda$.
Hence $\lambda l(v)\le2\sqrt2$, and $p l(v)\le1$ by the common
slab. Adding the squared inequalities proves $l(v)\le3$.
For the tail calculation, $p=0$ already gives zero.

## Exact area of a superlevel set in the entire elbow

Normalize the lower elbow by $x\le1$, $y\ge0$,
$x\ge0$ or $y\le1$, $0\le z\le1$. Reflect the third coordinate
about the middle of its slab if necessary when computing lengths.
Put
$$
     a=1/\sqrt2,\qquad r=(x+y-1)/\sqrt2,\qquad j=(y-x)/\sqrt2.
$$
The planar gate is $|j-|r||\le a$. On our lines $r$ increases
at speed $\lambda$, $j$ is constant and $z$ increases at speed $p$.
The perpendicular coordinates are $j$ and $\lambda z-pr$,
up to a plane isometry. In $r$ the slab allows a window of length
$w=\lambda/p$ with center $c$. The transverse area element in
$(j,c)$ is $p\,dj\,dc$.

Let $s\ge L>2\sqrt2$, $e=\lambda s$, and put
$$
                    k=4a-e,\qquad h=w-e.
$$
Let $l_K$ be the section length in the entire elbow. If $k\le0$
or $h\le0$, then $l_K\le s$. Otherwise $e>2a$ since $p\le1/m$
and $m>2\sqrt2$. At fixed $j\ge-a$ the planar condition gives
the interval $[-(j+a),j+a]$ with the open middle interval
$(-(j-a)_+,(j-a)_+)$ removed. For $j<-a$ it gives nothing.
A window with more than $e$ available length must reach both
sides of zero since each side has length at most $2a$. Thus
$l_K>s$ precisely when its intersection with the entire outer
interval has length greater than $b=e+2(j-a)_+$. In the reverse
implication an intersection of that length suffices since the
gap costs at most $2(j-a)_+$.

The two intervals overlap to more than $b$ precisely when both
lengths exceed $b$ and $|c|<w/2+j+a-b$. The length requirements
give $-k/2<j-a<h/2$ and the allowed range of $c$ there has length
$k+h-2|j-a|$. Integrating the two trapezoids gives
$$
             |\{v:l_K(v)>s\}|=\frac p4(k^2+4kh+h^2).            \tag{1}
$$
The right side is used only for positive $k,h$. In particular
this calculation does not require the projection of $B$ to fit a
square perpendicular to $d$.

## Integrating over lengths

Now take $k,h$ at $s=L$, again assuming both positive. Integrate
(1) over $s$ from $L$ to $L+\min(k,h)/\lambda$. Both parameters
decrease by the same amount $t=\lambda(s-L)$. The antiderivative
of the quadratic in parentheses in this variable is
$$
             (k^2+4kh+h^2)t-3(k+h)t^2+2t^3.
$$
At either $k$ or $h$ this gives $kh(k+h)$. The layer integral
for the full elbow bounds the one for $B$, giving
$$
      T(L)\le \frac p{4\lambda}kh(k+h)
             =\frac14(1-pL)k(k+h).                             \tag{2}
$$

The [rational checker](fiber_tail_check.py) bisects $[0,1/L]$.
On each interval it bounds $\lambda$ from below at the right
endpoint to bound $k$, and from above at the left endpoint
to bound $h=\lambda(1/p-L)$. The factor $1-pL$ is decreasing.
A cell containing zero is either split or discarded using $k\le0$.
All square root enclosures are checked by squaring. The six
rows close in 275, 124, 133, 42, 28 and 13 intervals, respectively.

Run `python3 -B fiber_tail_check.py` here. It also checks the
integral directly on 60 rational choices of $a,w,e$ by sliding
a window over the two intervals, integrating the excess in the
center variable first. [Lean](FiberTail.lean) checks scalar steps
in the diagonal and interval arguments, the two integrations
and the cap on an available length. The geometry and the use of
Lebesgue measure are written proofs.

The theorem applies to every relaxed maximizer. It gives no
passage through a set of rotations that is only known to be
connected.

# An inner edge cannot touch the end of a square tube

Let a compact body $B$ be contained in a tube with unit square
cross section. Choose one end of its axial range and put the
origin at any material point on that end. Thus material points are
$p=(w,y)$ with $w\in S$, $y\ge0$, where $S$ is a unit square in
the transverse plane containing zero. No bound on the length of the
tube is needed. The origin can be anywhere on its end face.

Suppose there is an orthonormal frame of linear forms $f,g,h$
such that, on $B$,
$$
 f\le1,\quad g\le1,\quad -\beta\le h\le1-\beta,\qquad
                    f\ge0\quad\text{or}\quad g\ge0,             \tag{1}
$$
where $0\le\beta\le1$, and $\max_B f=\max_B g=1$.

**Theorem.** Under these conditions $|B|\le\sqrt3$. If the two
axial coefficients of $f,g$ have strictly opposite signs, in fact
$|B|\le\sqrt2$.

At a tie of the two inner tests of a [normalized gate](PRESSURE.md#a-local-alternative-for-every-volume-variation),
take $f,g$ increasing toward their respective outer supports and
$h$ along the full slab. Both supports are one from the origin,
including at a redundant gate. The theorem therefore rules out
**all** such ties on either end of **any** enclosing unit square
tube for a relaxed maximizer. Its volume exceeds $77/40>\sqrt3$
by the [lower bound](../../../results/orourke-3d-sofa/variational/DOUBLE_SCREW.md).
The tube and the gate can come from different poses. No regularity
or path assumption enters this result.

## Two nonnegative coefficients

Reverse $h$ if necessary so its axial coefficient $c$ is nonnegative.
This replaces $\beta$ by $1-\beta$ if the sign changes. If the other
two coefficients are $a,b\ge0$, then
$$
                 y=af+bg+ch\le a+b+c\le\sqrt3.
$$
Integrate over the square of area one.

## One negative coefficient

Write the coefficients of $f,g,h$ as $-a,b,c$ with $a>0$ and
$b,c\ge0$, interchanging $f,g$ if needed. Set $d=\sqrt{1-a^2}$,
$F(w)=f(w,0)$. The transverse linear form $F$ has length $d$.
The witness $f=1$ gives $\max_S F\ge1$, so $d>0$. For the length
$L(w)$ of material on the axial fiber, we claim
$$
                  d^2 L(w)\le \sqrt2 d-a F(w)_+.                \tag{2}
$$
For $F(w)\le0$ every material point at positive height has $f<0$,
so the two coordinates $(g,h)$ lie in a unit square. Their speed
along the fiber is $\sqrt{b^2+c^2}=d$. Any two such heights are
at most $\sqrt2/d$ apart. The height zero alone adds no length.
For $F(w)>0$ orthogonality gives, at every material point,
$$
          aF(w)+d^2y=bg+ch\le b+c\le\sqrt2 d.
$$
The right side of (2) is nonnegative also on empty fibers since
$F(w)\le\sqrt2 d$ by the diameter of $S$.

The mean of $F$ on $S$ is its value at the square center. Thus
$\int_S F_+\ge1-d/\sqrt2$ by the distance to the maximizing vertex.
Integrating (2) gives
$$
       d^2 |B|\le \sqrt2 d-a(1-d/\sqrt2)\le\sqrt2 d^2.
$$
The last inequality follows from
$2d(1-d)\le1-d^2=a^2\le a(\sqrt2-d)$, using $a+d\le\sqrt2$.

## Two negative coefficients

Write the axial coefficients as $-a,-b,c$, with $a,b>0$.
Let $F,G$ be the transverse restrictions of $f,g$, and let
$d,e,D$ be the lengths of $F,G,F+G$ respectively. Both transverse
maxima are at least one by the two witnesses. At the square center
$w_0$ we have $|w_0|\le1/\sqrt2$ because the square contains zero.
Using the center once for the sum and then bounding the two offsets
to the maximizing vertices gives
$$
   2\le\max_S F+\max_S G\le (D+d+e)/\sqrt2.
$$
Orthogonality gives $D^2=2-(a+b)^2$ and $d^2+e^2=1+c^2$.
Consequently
$$
      8\le (D+d+e)^2\le3(D^2+d^2+e^2)\le6(1+c^2).
$$
Hence $c\ge1/\sqrt3$. The full slab restricts every fiber to length
at most $1/c\le\sqrt3$, as required.

[TubeEnd.lean](TubeEnd.lean) checks the finite coefficient, fiber
and mean comparisons. The choice of coordinates and the integration
over the square are written arguments.

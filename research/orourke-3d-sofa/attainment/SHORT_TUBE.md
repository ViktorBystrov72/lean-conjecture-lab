# Every enclosing unit square tube needs length greater than 2.1

**Theorem.** Let a compact connected body of volume $V\ge1.929$
have a connected marked trace for the
[two rotation tests](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md#two-tests-on-rotations).
In **every** enclosing tube of unit square cross section its axial
span exceeds $21/10$. This applies in particular to the relaxed
maximizer by [the lower bound](BOLT_EXTENSION.md). At a switch
the two height thresholds are therefore separated by more than
$1/10$, and the opposite end is more than $11/10$ from each.

We use one diagonal pose. There is no need to assign times to
the poses or to assume connected sections of the material.
All terminating decimals below are exact.

## Three square integrals

For independent uniform variables $U,W$ on $[-1/2,1/2]$ let
$Z=A U+B W$, where $A\ge B\ge0$ and $A^2+B^2=1$.
Put $h=(A+B)/2$ and $F(w)=\mathbb E(Z-w)_+$. We need
$$
  F(w)\ge(.4-w)/5\quad(w\in\mathbb R),\qquad
  F(.193)>.0452,\qquad F(.514)<.00241 .                         \tag{1}
$$

The largest fifth of the projection has mean at least $.4$.
For $B/A\le.4$ it comes from the trapezoid
$U\ge .3-(B/A)W$. Integrating $AU+BW$ there gives conditional
mean $2A/5+5B^2/(24A)\ge2/5$. Otherwise take the corner triangle
$Z\ge h-t$ with $t=\sqrt{.4AB}\le B$. Its area is $1/5$ and
the conditional mean is $h-2t/3\ge2/5$ since $4h^2=1+5t^2$.
Integrating $Z-w$ on this fifth gives the first bound.

Integrating on the same two types of regions gives, for $0\le w<h$,
$$
 F(w)=
 \begin{cases}
 (A/6+(1/12+w^2)/A-w)/2 & w\le(A-B)/2,\\
 (h-w)^3/(12h^2-3) & w>(A-B)/2 .
 \end{cases}
$$
In the first case integrate $(A/2+BW-w)^2/(2A)$ over $W$.
In the second the triangle has area $(h-w)^2/(2AB)$ and mean
excess $(h-w)/3$. The first expression at $.193$ is above
$.0452$ by completing a square at $A=.8502$. In the other case
$(h-.193)^3>.0452(12h^2-3)$ for $h\ge1/2$, by the tangent
bound for the difference at $.694$. At $.514$ only the triangle
or an empty region is possible. For $.514\le h\le.70711$,
$(h-.514)^3<.00241(12h^2-3)$. This last comparison also follows
by monotonicity of the three factors $h-.514$,
$(h-.514)/(h-.5)$ and $(h-.514)/(h+.5)$.

## What a compatible slab would cost

Suppose the body lies in the box of axial length $H=2.1$ in the
given tube. For a unit slab containing the body write $p$ for
the absolute axial component of its unit normal and
$\lambda=\sqrt{1-p^2}$. Each axial fiber has length at most $1/p$
if $p>0$. Thus $p\le1/V<.52$. We claim $p<.2$.

The slab captures the greatest box volume when centered, since
the projection has even density nonincreasing on the positive
axis. Indeed this density is a convolution of centered uniform
densities for the nonzero coefficients, and averaging such a
symmetric decreasing function on a translated centered interval
preserves this property. The projection has the distribution of
$pS+\lambda Z$ with $S$ uniform on $[-H/2,H/2]$ independent of
the transverse square projection $Z$.

If $p\ge.2$, the two tails together lose the box volume
$$
  \frac{2\lambda}{p}F(w),\qquad w=\frac{1-Hp}{2\lambda}.
$$
For the upper tail the length lost at $Z$ is
$\lambda(Z-w)_+/p$, without clipping since
$(1+Hp)/(2\lambda)\ge.71>1/\sqrt2$. Use (1) to bound this
two-tail loss below by
$$
      .42-\frac{.04}{p}-\frac{.16p}{1+\lambda}>.171 .
$$
Here $p<.52$ gives $\lambda>.85$. This exceeds the available
loss $H-V\le.171$. The claim follows for **all** compatible slabs.

## The diagonal

Take the component of the entrance mark in the lower label of
the marked trace. It meets the upper label, since otherwise a
clopen part of the lower label disjoint from the overlap would
separate the trace. The exit mark belongs to the upper label.
Write $e$ for the transported unit axis of the given tube.
At the entrance $|e_y|,|e_z|<.2$ by the two compatible slabs.
At an overlap $|e_x|,|e_z|<.2$. Hence somewhere on the component
$|e_x|=|e_y|$, with $|e_z|=p<.2$ by the full slab throughout.
If $e_x=-e_y$, orient the axis so $x$ increases and $y$
decreases. The two allowed portions of each line in the lower
turn are terminal intervals within the outer bounds $x\le1$,
$y\ge0$, each of length at most $\sqrt2/\lambda$. Thus
$V\le\sqrt2/\lambda<1.929$, impossible.

Orient the axis so $e_x=e_y=\lambda/\sqrt2$. Use the
[diagonal coordinates](TWO_CUBES.md#the-loss-at-the-diagonal)
$$
        r=(x+y)/\sqrt2-a,\qquad j=(y-x)/\sqrt2,\qquad
        a=1/\sqrt2 .
$$
The allowed set in the bending plane is $|j-|r||\le a$. On an
axial fiber, $j$ is constant and $r$ runs at speed $\lambda$.
The box supplies a window in $r$ of length $\ell=\lambda H$.
For a uniform transverse sample, $j$ has the distribution
of a translate of a square projection $Z$ since its gradient
is a unit vector perpendicular to $e$.

Put $d=a-\ell/4>0$. The length lost in the $r$ window is at least
$$
           2\min\big((|j-\ell/4|-d)_+,\,(\ell-2a)/2\big).        \tag{2}
$$
For $j\le a$ the available length is at most $2(j+a)_+$, which
proves (2) including the empty case. For $j>a$ the allowed set
consists of two intervals of length $2a$ separated by a gap
of length $2(j-a)$. Using at most one costs $\ell-2a$ or more.
Using both loses the whole gap.

Each positive superlevel set of (2) below the cap is the
complement of a centered interval about $\ell/4$. Thus the
mean loss is smallest when the center of the projection is
$\ell/4$, by the same density argument as for the slab. The sum
of the cutoff $d$ and the cap inside the minimum is $\ell/4$.
Symmetry now gives
$$
 \lambda(H-V)\ \ge\ 4(F(d)-F(\ell/4))
                  \ >\ 4(.0452-.00241)=.17116 .
$$
Indeed $\lambda>.9795$ gives $\ell/4>.514$ and $d<.193$.
Since $\lambda\le1$ and $H-V\le.171$, this is impossible.

[ShortTube.lean](ShortTube.lean) proves the scalar estimates
for both square regions, the slab and pitch bounds, the high
side of the diagonal cut and the final contradiction. The
measure and geometry arguments are written proofs.

# Forbidden intervals along a chord

Use the [pointwise crossing](CHORD_BALL.md) for a nonempty compact
body $B$ with a connected marked trace, and write $H=\operatorname{conv} B$.
Lengths are Lebesgue lengths on a line. For $L>3$ put
$$
             s_L=\sqrt{\frac{L-3}{L+1}},\qquad
             d(L)=\frac L2(1-s_L).
$$

**Theorem.** If the section of $H$ on a line has length $L>3$, then
the total length occupied by $B$ on this line is at most
$$
                       2d(L)=L(1-s_L).                         \tag{1}
$$
This bound decreases strictly from $3$ to $2$. If the *span* of the
material on the line is at least $L-d(L)$, every occupied point lies
within $d(L)$ of one of the two ends of the hull interval. No
connectedness of the section is required.

We first give an estimate in space which also describes nearby lines.
It uses a material endpoint on one side. The last part of the proof
of (1) handles two hull endpoints separately.

## Balls away from the midpoint

Let $a\in B$, $b\in H$, $v=b-a$, $L=|v|$ and $0<t\le1/2$.
Write $c_t=a+tv$. For every $0\le k<t^2$ and every $p\in B$,
$$
       |p-c_t|^2 \ \ge\
           k\left(L^2-1-\frac1{t^2-k}-\frac1{(1-t)^2-k}\right).
                                                                    \tag{2}
$$
The endpoint $a$ is the one closer to the chosen center. If both
endpoints are material one may use the estimate from either end.
At $t=1/2$ the [midpoint theorem](CHORD_BALL.md) works for any
two hull endpoints.

Indeed take the crossing at $p$ with orthonormal forms $f,g,h$ as
in that proof. Let $x=f(v)$ and $e=f(p-c_t)$. We know
$$
            -tx\le 1+e,\qquad (1-t)x\le 1+e ,
$$
so $t|x|\le1+|e|$. Further, **if $x\ge-1$** then
$(1-t)|x|\le 1+|e|$, by using the second inequality when $x\ge0$.
The same facts hold for $g$. At least one coordinate has this
stronger bound, since the gate at $a$ gives
$f(a)\ge\max_B f-1$ or $g(a)\ge\max_B g-1$, and $b$ is in $H$.
This is the step using actual material at $a$.

For $r|x|\le1+|e|$ and $r>0$, $0\le k<r^2$, we have
$$
                 kx^2\le e^2+\frac{k}{r^2-k}.
$$
Substitute $(1+|e|)^2/r^2$ for $x^2$ and clear denominators.
The difference has numerator $((r^2-k)|e|-k)^2$.
Apply this inequality with $r=t$ on one coordinate and $r=1-t$
on the other. Now $h(v)^2\le1$ and the two squared offsets sum to
at most $|p-c_t|^2$, proving (2).

For fixed $t,k$ the left side of (2) minus the right side is convex
in each of $a,b,p$ separately. The respective squared coefficients
are $(1-t)^2-k,t^2-k,1$, all positive. Thus the
[vertex test](CHORD_BALL.md#using-uncertain-witnesses) applies
to this form too.

## Where the radius is positive

The right side of (2) is positive for some $k$ precisely when
$$
                L^2>1+t^{-2}+(1-t)^{-2}.                       \tag{3}
$$
Indeed the parentheses are continuous and strictly decreasing in
$k$. Alternatively, at $p=c_t$ the bounds on the two coordinates
give the reverse of (3) directly. For $q=t(1-t)$ the right side
of (3) is $(1/q-1)^2$. Thus for $L>3$, (3) holds precisely for
$q>1/(L+1)$, or $t>(1-s_L)/2$ in this half of the chord.
If the two ends are material, this excludes the open middle
interval of length $Ls_L$ on their segment.

The expression $2d(L)=(3+s_L^2)/(1+s_L)$ is strictly decreasing,
since $s_L$ increases in $(0,1)$ and the derivative of the quotient
in $s_L$ is $1-4/(1+s_L)^2<0$. In particular $1<d(L)<3/2$.
Writing $d=d(L)$ gives the useful equality
$$
                      1=L^{-2}+d^{-2}+(L-d)^{-2}.             \tag{4}
$$

## A line whose hull endpoints may both be missing

Identify the hull segment with $[0,L]$ in unit coordinates.
Suppose the material on it is nonempty and let $m$ be its span.
For a material point of coordinate $z\in(0,L)$ use the crossing
at that point. Denote the coefficients of $f,g,h$ on the unit
direction of the line by $u,v,w$ respectively. Then
$$
  u^2+v^2+w^2=1,\quad |w|\le 1/L,\qquad
               -1/z\le u,v\le 1/(L-z).                        \tag{5}
$$
Only the supporting half-spaces and slab are used at the two
hull endpoints.

If $uv\le0$, the sum of the three squares in (5) is at most
$L^{-2}+z^{-2}+(L-z)^{-2}$. Hence $z$ lies within $d$ of an
end by the computation in (3). If $uv>0$ and $m>0$, then
$$
                      \min(|u|,|v|)\le1/m.                    \tag{6}
$$
Indeed the two forms increase together when the line is suitably
oriented. At the first **material** extreme one form is within
one of its maximum by the gate. Compare that form with its value
at the other material extreme. Compactness supplies both points.

When $m\ge L-d$, (6) bounds the smaller coefficient by $1/(L-d)$.
The larger is bounded by $1/\min(z,L-z)$ from (5). By (4) the
distance to an end is at most $d$ in this case too. This proves
the location assertion and (1) for such spans.

It remains to treat $m<L-d$. If $m\le2$ we are done. Otherwise,
in the same-sign case (5) and (6) force the larger coefficient
to have square greater than $1-1/9-1/4>9/16$. Thus every
material point lies within $3/2$ of an end of the hull segment.
The two material extremes must lie in different end intervals
since $m>2$.
The unoccupied lengths from the hull endpoints up to those
extremes add to $L-m>d>1$. The total occupied length is therefore
at most $3-(L-m)<2<2d$. This argument bounds occupied length
even when the material span itself exceeds $2d$.

[Lean](ChordProfile.lean) checks the scalar comparisons for (2),
the bound at a point of the chord, the formula for the gap
and monotonicity. The crossing, selection of branches and
the length argument are combined in the written proof.

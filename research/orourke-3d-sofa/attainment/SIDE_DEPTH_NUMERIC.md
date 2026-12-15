# Two test frames for a tie in a tube

Consider the conditions of [the tube end](TUBE_END.md) and replace the
end restriction by $y\ge-D$ as in [the shifted problem](SIDE_DEPTH.md).
The extra axial witness in the latter is a point $(0,y_*,0)$ with
$y_*>0$. Here we restrict the section to
$-\alpha\le x\le1-\alpha$, $0\le z\le1$, so the origin is on a
side of the square. An arbitrary origin in a square need not lie on a
side. The example and the numerical test below make no assertion of
global maximality in either problem.

## A formula including depth

Take $\alpha=1/2$, $f=(x+y)/\sqrt2$, $g=(-x+y)/\sqrt2$, $h=z$
and $\beta=0$. The upper walls give $y\le\sqrt2-|x|$, and the
disjunction $f\ge0$ or $g\ge0$ gives $y\ge-|x|$. Intersect with the
depth restriction. Both walls are attained, the section in $z$ has
length one, and the positive axial segment up to $\sqrt2$ is included.
For $D\ge0$ let $d=\min(D,1/2)$. The volume is exactly
$$
 2\int_0^{1/2}(\sqrt2-x+\min(D,x))\,dx
       =\sqrt2-1/4+d-d^2.
$$
The extra term is positive for every $D>0$. Retaining $y\ge0$ as a
second lower bound would erase it. For $D=2/5$ this volume is
$\sqrt2-1/100$, and for $D\ge1/2$ it is $\sqrt2$.

## Numerical checks

Run `python3 tube_end_scan.py` with NumPy and SciPy. The script splits
the disjunction into the arms $0\le f\le1, g\le1$ and
$f\le0, 0\le g\le1$, intersected with the common tube and slab.
Their interiors are disjoint. It enumerates intersections of triples
of planes and computes the hull volumes in floating point. At zero
depth it also uses random sampling and a midpoint grid.

| Frame | Depth | Hull volume |
| --- | ---: | ---: |
| Diagonal | 0 | 1.164213562 |
| Diagonal | 0.4 | 1.404213562 |
| Diagonal | 0.8 | 1.414213562 |
| $f=z$, $g\simeq 0.648779155x+0.760976746y$ | 0 | 1.081944135 |

The last example uses $\alpha\simeq0.704330063$, $\beta=0$ and
$h\simeq-0.760976746x+0.648779155y$. It lies on the boundary $f_y=0$
of the sign cases. The point values give no upper bound on a family
of frames. [SideDepthNumeric.lean](SideDepthNumeric.lean) checks the
scalar diagonal identities at zero depth and numerical comparisons.
For the role of these local tests in the volume problem see
[ordinary attainment](../../../results/orourke-3d-sofa/upper/REMOTE_ATTAINMENT.md).

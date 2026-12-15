# Phases and a computation at level two

For an ordinary passage in $K_M$, $M\ge6$, let $l,h$ be the lowest
and highest ordinates of the placed body. Let $D=\sqrt{33}<M$ as in
[the diameter bound](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
Use $\theta=\max(0,\min(1,(l-1)/(M-D)))$.

* If $\theta=0$, then $h\le1+D<M+1$. The full $z$ slab and the
  lower gate hold, so the rotation has the lower label.
* If $0<\theta<1$, then $l>1$ and $h<M+1$. Both transverse slabs
  hold and the rotation has both labels.
* If $\theta=1$, then $l\ge M+1-D>1$. The full $x$ slab and the
  upper gate hold, so the rotation has the upper label. The axial
  span can exceed one here.

A rotation with both labels can also occur at phase zero or one.
The phase starts at zero and ends at one. It may return to either
extreme, and the rotations need not be planar. A finite chain of
labeled paths follows from the open cover by $\theta<1$ and
$\theta>0$ of the **time interval**, using a Lebesgue number.
This proof does not apply to an arbitrary connected trace in place
of the interval. A single transfer is a stronger requirement than
the finite-chain conclusion.

## The one transfer test on the maximizing witness

[The program](level_two_switch.cpp) applies the
[same-cell test](TUNNEL_PHASE.md#switch-cells) to the 44-site
selection at level two in [the series](../../../results/orourke-3d-sofa/upper/REMOTE_GRID.md).
There are $4\cdot160^3$ rotation cells. It evaluates the two labels
and the tube condition, then searches each single-label graph from
the appropriate marks. From this directory run

```sh
c++ -O3 -std=c++17 -o /tmp/level_two_switch level_two_switch.cpp
/tmp/level_two_switch
```

```
rotation cells 16384000
lower cells 2328644
upper cells 3652008
switch cells 1298304
tube cells 1298304
tunnel lemma mismatches 0
lower reachable 1164316
upper co-reachable 3652008
switch cells meeting both 649152
walk vertices 222
walk transfers 1
switch cell 160 -159 -159 87
walk entry length 4.71285
walk rotation rad 5.8036
```

The last two lengths are floating-point reports in different metrics.
The integer search gives one transfer for this selection. Its
maximality at level two says nothing about which level-two selection
lies on a branch attaining the limiting volume.

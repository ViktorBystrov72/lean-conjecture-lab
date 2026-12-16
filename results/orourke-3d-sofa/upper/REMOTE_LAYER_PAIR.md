# Comparing two different section lengths

The [single-level strips](REMOTE_LAYERS.md#centering-and-comparing-the-two-marks)
use pairs of sections both longer than $t$. There is another useful
choice. Pair a section at a low level with one at a high level.
The unknown offsets of the two outer walls then cancel, and the
direction of the difference matters.

## A signed inequality

Use (1)–(4) of [the layer proof](REMOTE_LAYERS.md#the-two-end-intervals-and-any-containing-slab).
Write $c=\sqrt2$, $a(v)=d+h\cdot v$ and
$E_t=\{v\in[-1/2,1/2]^2:\ell(v)>t\}$. Choose $T\ge c/\kappa$.
For $0\le s\le T$ put $t=T-s$ and $u=T+s$. At $v\in E_t$ use the
first branch of (4). At $w\in E_u$ use the second. Both involve
the **same** offset $b$ of the additional slab, so
$$
\begin{aligned}
 |F\cdot(v-w)| &\le 2A+\gamma\big(a(v)+c-|a(w)-c|-\kappa(t+u)\big) \\
               &\le 2A+\gamma h\cdot(v-w).
\end{aligned}
$$
Indeed $c-|a(w)-c|\le 2c-a(w)$ and $\kappa(t+u)\ge2c$.
The lower level only needs the first branch, even when it is itself
above $c/\kappa$. In doubled coordinates $Z=v-w$ the two cuts are
$$
 (\pm F-\gamma h)\cdot Z\le 2A. \tag{P}
$$
In particular one must keep the **same** sign of $-\gamma h$ in
the two cuts. They can give a polygon asymmetric about the origin.
For the marked slab take $F=\nu$, $\gamma=|p|$, $2A=\kappa$.
For another slab with longitudinal coefficient $q\ge0$ take
$F=\lambda n+(qp/\kappa)\nu$, $\gamma=q/\kappa$, $2A=1$ with
the signed pitch $p$. A change of the convention for $p$ can be
absorbed by negating $n$. For an unoriented $n$ use $\lambda n$
in place of $F$ and add $\gamma |p|c$ to the right side since
$\|Z\|\le c$.

With two marks use $T$ at least as large as **both** thresholds.
Their station coordinates may run in opposite directions. They have
the same transverse material coordinates $v,w$ in that order, and (P)
holds for each mark separately. Let $K$ be the polygon in the original
square containing $Z/2$ obtained by imposing all these inequalities.
There is one such polygon for the entire band of levels.

## Converting the area bound to an integral

Let $x=|E_t|$, $y=|E_u|$, take $L\ge\max(x,y)$ and $M_0\ge|K|$.
For nonempty levels, planar Brunn–Minkowski applied to compact subsets
of $E_t$ and $-E_u$ gives
$$
 \sqrt x+\sqrt y\le 2\sqrt{M_0}.
$$
Use inner regularity to pass to the level areas. We need no measurability
of their set of differences. The following bound also holds if either
level is empty:
$$
 \frac{x+y}2\le C(L,M_0):=
 \begin{cases}
 L/2 & 4M_0\le L,\\
 L+2M_0-2\sqrt{LM_0} & 4M_0>L.
 \end{cases} \tag{C}
$$
In both cases $C\ge L/2$. It therefore suffices to consider $x+y>L$.
Then $\sqrt x+\sqrt y>\sqrt L$, so $4M_0>L$. Expand
$(\sqrt L-\sqrt x)(\sqrt L-\sqrt y)\ge0$ to get
$$
 x+y\le L+(\sqrt x+\sqrt y-\sqrt L)^2
      \le L+(2\sqrt{M_0}-\sqrt L)^2 .
$$
One can always replace $M_0$ by $\min(L,M_0)$ because $C(L,L)=L$.

For $s\in[a,b]$ take $L$ from the polygon bounding $|E_{T-b}|$.
The inclusion $E_u\subseteq E_t\subseteq E_{T-b}$ justifies this
common bound. Integrating (C) gives an upper bound
$2(b-a) C(L,\min(L,M_0))$ on the sum of the two integrals over
$[T-b,T-a]$ and $[T+a,T+b]$. Take the lesser of this bound and
the sum of the two ordinary single-interval bounds. The comparison
is between integrals on the whole pair of intervals.

The same argument gives (C) for any two compact slices of a convex
set at levels symmetric about an interval midpoint. Now $M_0$
bounds the area of the midpoint slice, which contains their Minkowski
mean. The slices may be empty. For a nested family use a single
$L$ from the left endpoint. This also works for the [compressed
slices](REMOTE_EXPOSURE.md#truncating-chords-of-the-polygon)
of (14), by the midpoint inclusion for their witnesses.

## Checks

* [RemoteLayerPair.lean](RemoteLayerPair.lean) proves (P) from the two
  scalar inequalities, (C) for compact midpoint sets and measurable
  levels, and the clipping and rounding implications. It uses the
  [planar comparison](RemotePlaneSum.lean).
* [remote_layers.cpp](poses/remote_layers.cpp) uses `pairCap` for
  (C) in integer area units. It rounds $L/2$ up or the square root
  down. In `pairedBand` the same integer breakpoints are subtracted
  from and added to $T$. Rounding $T$ **up** preserves (P). The
  uncentered offset calculation uses only the ordinary intervals.
* [test_remote_exposure.py](poses/test_remote_exposure.py) checks the
  two branches of (C), both signed cuts against exact polygon vertices
  and the undirected enclosure against both choices of the ray.
  The [exposure](REMOTE_EXPOSURE.md) and [nearby](NEARBY.md) covers
  use these bounds on full boxes of parameters.

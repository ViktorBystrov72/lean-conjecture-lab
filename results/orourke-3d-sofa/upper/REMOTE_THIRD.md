# The third coefficient and a bracket for the fourth

For the [integer rotation graph](REMOTE_GRID.md#definition-of-the-integers),
$$
 A_3=120,\qquad 245\le A_4\le248.
$$
Thus the second deficit in the dyadic series satisfies
$104\le D_2=8A_2-A_4\le107$. The third coefficient enters a
[different series](REMOTE_MULTIPLES.md) with first refinement by
three. Both upper sums are still above the independent
[volume upper bound](REMOTE_EXPOSURE.md).

Each lower certificate gives a whole walk. For the upper bounds
we drop material connectedness. Any large selection on an accepted
walk must fit in site masks from several compulsory sections of
the first turn. At level three their intersection excludes 121
sites. At level four an eighth section excludes 249 sites. The
separate search for an exclusion at 246 also uses the order of
neighboring rotations in both turns. Its full replay is pending.

## Positive certificates

At level three take every $z$ and use the following stations $s$.

| $y$ | $s$ |
| --- | --- |
| 0 | 2 through 14 |
| 1 | 1 through 15 |
| 2 | 0 through 5 and 11 through 16 |

The same three lists of centers as in the [first two walks](REMOTE_GRID.md#first-two-coefficients)
work with $m=240$. The 120 sites and 359 vertices give 717 rotation
legs. With entry, transfer and exit slides the motion has 720 segments
and encloses volume $120/343$.

The fourth walk uses different rolls at the two turns.
[`fourth_witness`](poses/remote_grid.py) lists all occupied rows
and 23 quaternion centers. On the same facet interpolate linearly
between consecutive centers in half their maximum coordinate
difference many steps. Round each displacement to the nearest
even integer, resolving ties away from zero. Across a facet change
use the single edge given by the two centers. The resulting 245
sites and 683 vertices give 1365 rotation legs, 1368 segments in
all and volume $245/512$. The end orientation is free.
[The motion test](poses/test_remote_grid.py) checks the quadratic
Bernstein bounds on the whole segments, including the slides.

## Compulsory sections

Put $m=80n$, $N=6n^3$, $w=n+2$. Use $(X,Y,Z)=R(q)e_1$ for the
**unit** first column of the center rotation. Let $S$ be a selection
of at least $L$ sites, where $L\ge121$ for $n=3$ or $L\ge246$ for
$n=4$. At least one line parallel to the entrance axis has station
span at least $h=\lfloor(L-1)/n^2\rfloor$. The slab test gives
$h|Z|\le w$ at lower centers and $h|X|\le w$ at upper centers.
In both cases $w/h\le2/5$.

Between neighboring centers the unit columns differ by at most
$4\sqrt3/m$ by the [quaternion estimate](REMOTE_GRID.md#the-geometric-estimate-behind-both-directions).
At the last lower center before the first switch, $|X|<0.43$ at
level three and $|X|<0.423$ at level four. Here $|Y|>0.8$.

**The sign at the switch.** At the start the column is within
$2\sqrt3/m$ of $(1,0,0)$. If $X+Y$ ceased to be positive on the
initial lower chain, one of the two centers straddling zero would
satisfy $|X+Y|\le 2\sqrt6/m<1/40$. Since $X^2+Y^2\ge21/25$,
the signs would be opposite and both magnitudes greater than $0.6$.
On each station line, consider the intervals satisfying
$$
 x_{\max}-w\le x\le x_{\max}
 \quad\text{or}\quad
 y_{\min}\le y\le y_{\min}+w
$$
inside the common range $x\le x_{\max}$ and $y\ge y_{\min}$.
The coordinates here are in rotated site units. If $X>0>Y$,
both intervals meet the right end of the range whenever nonempty.
Their union has length at most $w/0.6$. If $Y>0>X$, reverse the
station parameter. Even allowing 9 sites per line at level three or
11 at level four leaves fewer than $L$ in all. Thus $X+Y>0$
throughout, so the last lower center has $Y>0.8$.

For a section use integers $(a,b)$ between 4300 and 9000 satisfying
$$
 \rho b<0.8a,\qquad 12(a^2+b^2)\le m^2 T^2,
 \qquad
 (\rho,T)=
 \begin{cases}
 (0.43,145)&n=3,\\
 (0.423,109)&n=4.
 \end{cases}
$$
The form $bX-aY$ starts positive and ends negative on that chain.
Half its maximum step is at most $T$. At some lower center we have
$$
       X>0,\quad Y>0,\quad h|Z|\le w,\quad |bX-aY|\le T.        \tag{1}
$$
Indeed the last inequality rules out opposite signs or a zero
coordinate since then $|bX-aY|\ge4300\sqrt{21/25}$. Every comparison
in (1) can be made by clearing the positive quaternion norm squared.

## Covering the site selections

Translate the stations so that at least one site has station zero.
This preserves all tests on differences. Consider every center
satisfying (1). Write $u=-x$, $v=y$ and $z$ for the three signed
coordinates of each of the $N$ sites. Sort the values separately.
For each of the three minima use its first occurrence among the
first $N-L+1$ entries. With minima $i,j,k$ the mask is
$$
 \{u\ge i,\ v\ge j,\ k\le z\le k+w\}
 \ \setminus\ \{u>i+w,\ v>j+w\}.                               \tag{2}
$$
Every feasible selection is covered by the mask with its own
minima. Discard masks of size below $L$ or missing station zero.

The following reductions preserve coverage.

* Among $z$ windows with the same right end keep the earliest left
  end. For a fixed selection choose the lexicographically first
  triple of window indices covering it. Decreasing the $u$ index,
  if possible, must lose a site from (2). Such a site has $v>j+w$
  and one of the $u$ values that left the far set when the index
  increased. The analogous condition holds for $v$. Also, the
  previous $z$ window cannot contain the whole mask. These tests
  justify the early skips in `Frame::enumerate`.
* Keep only distinct maximal masks under inclusion. The same
  reduction may be applied to a batch before combining batches.
  For two families take all intersections, discarding those too
  small or missing station zero, then reduce again. If a mask has no
  such intersection with a later family it can be discarded early.
* A search tree node stores its union $U$, intersection $J$ and
  maximum size $H$. When seeking a strict superset of $p$, skip a
  node if $p\not\subseteq U$ or $H\le|p|$. When seeking masks that
  share at least $L$ sites with $p$, skip it if either
  $|p\cap U|<L$ or $H-|J\setminus p|<L$.
  These bounds apply to every member of the node.

**Material reflections.** Reflecting either transverse material
coordinate about $(n-1)/2$ preserves the box and the anchor. Write
$F=\operatorname{diag}(1,\varepsilon,\eta)$ for the linear part
and $G=\operatorname{diag}(1,1,\varepsilon\eta)$. In $GRF$ the
values $X,Y,|Z|$ are unchanged, as are all lower tests after
the material reflection. The last row's second and third entries
are multiplied by $\eta$ and $\varepsilon$, respectively.
This action preserves the lattice of rotation centers. If both
determinants are negative replace both matrices by their negatives.
The resulting proper diagonal maps are identities or coordinate
half-turns. Left and right quaternion multiplication by their lifts
are signed permutations.

Thus one can enumerate centers with those two last-row entries
nonnegative and restore the four possible relative reflections
**at every intersection and support test**. No symmetry of $S$ is
assumed. At level four the output frame of a join is the frame
of the larger input family. Counts of representatives can depend
on this choice.

## Short walks on both sides of a diagonal

This section describes the optional search at 246. The bound at 249
in the [complete counts](#complete-counts) uses just the sections.

At level four the same selection must survive four further tests.
Use $(x,y,z)=(X,Y,Z)$ on the initial lower chain and
$(x,y,z)=(Y,Z,X)$ on the final upper chain, from the last switch
to the exit. Here these are the three components of the first
rotation column in the indicated order. The cyclic order turns
the upper inequalities into the lower inequalities. It is applied
to the rows of the matrix **after** enumerating quaternion centers.
A cyclic permutation of world axes need not preserve the lattice.

On each of the two chains there is a walk from
$$
             100y\le55x\qquad\text{to}\qquad 100y\ge182x.       \tag{3}
$$
Indeed at any switch the lower slab and upper slab, together
with the step bound, give $|X|,|Z|<0.423$ and $|Y|>0.8$ at
both ends, with the same sign of $Y$. The argument excluding a
change of sign of $X+Y$ applies to every lower chain, and in cyclic
order to $Y+Z$ on every upper chain. The positive sign propagates
from the start through all switches. Hence $Y>0.8$ at the last
switch as well. At the terminal vertex $|X|,|Y|\le2/5$, so
$Z>0.8$. Together with the initial pole estimate this gives (3)
since $0.423/0.8<0.55$ and $0.8/0.423>1.82$.

Put $E=7071(y-x)$. At the beginning of each chain $E<-109$,
at the end $E>109$, and a step changes $E$ by at most 218. All
vertices with $|E|\le109$ satisfy the diagonal test (1) in the
given order. In particular $x,y>0$ there. A walk as in (3)
therefore supplies both of the following.

* From the **first** vertex in the strip, follow predecessors
  with $E<-109$ to the first vertex satisfying $100y\le55x$.
* From the **last** vertex in the strip, follow successors with
  $E>109$ to the first vertex satisfying $100y\ge182x$.

In either case all vertices up to and including that endpoint
have $x,y>0$. Before stopping, a vertex outside the strip on
the first walk has $0.55x<y<x$ and on the second has
$x<y<1.82x$. In both cases $\min(x,y)>0.3$ by
$x^2+y^2\ge21/25$. This also holds on the strip, and a single step
changes either component by less than $0.023$. The implementation
checks positivity before doing any division. We allow unrelated
starting vertices for the two walks, and no monotonicity is imposed
inside the allowed side.

### Exhaustion with deletions

For one of these four tests take an input mask $p$ and start
independently at **every** center in the prescribed strip, with
all signs. At a cell use the following rules.

1. If the slab fails, choose two sites attaining incompatible
   heights. If the gate fails, choose sites attaining the first
   coordinate maximum and second coordinate minimum and one site
   violating both alternatives. No legal subset can contain all
   members of the chosen pair or triple. Branch by deleting one
   member and retest at the same cell. Discard any mask with
   fewer than 246 sites or without a site at station zero.
2. When legal, record the mask as a success if the endpoint
   inequality holds. Otherwise send the unchanged mask to each
   neighboring cell on the specified strict side of the strip.
   The 16 station lines are stored as bit strings. For a fixed
   line the first two coordinates increase with the station.
   Extremes are at occupied ends and simultaneous gate violations
   are exactly the occupied stations in an open interval. The
   strict integer comparisons in `Pose::conflict` include ties
   with either wall on the legal side.
3. At each cell keep a history of incoming masks. Skip an input
   contained in an earlier one, including an earlier one that
   failed the wall test. Skip also any mask contained in a success
   already recorded for this input and this walk.

To see coverage, fix a feasible anchored subset $S$ of $p$ with a
witness walk. At every conflict some branch still contains $S$.
Resolving an incoming superset therefore either records a success
covering $S$ or sends a legal superset of $S$ to the next required
neighbor. This is true even if the incoming superset was illegal.
Thus a history hit has already provided the needed continuation,
possibly still in the queue. More formally, after exhaustion start
at the strip and induct along the witness. At every cell there
was an incoming superset of $S$ that was processed, unless a success
already covers $S$. Only finitely many cell and mask pairs exist,
each local deletion lowers size and no walk reenters the strip.

To enumerate neighbors change each free center coordinate by
$-2,0,2$. When exactly one would leave the facet, make that coordinate
fixed at the corresponding signed $m$ and move the old fixed
coordinate one unit inward. Ignore multiple exits and the unchanged
center. This lists all distinct adjacent cells, since different
fixed axes require both coordinates at the shared edge and the
other two free intervals to meet. Canonicalize by the sign of
the fixed coordinate. Self steps can be omitted.

After each walk keep maximal outputs and identify material
reflections. For the upper walks take $G=\operatorname{diag}
(\varepsilon\eta,1,1)$ instead of the lower $G$ above.
The cyclic tests, the endpoint inequalities and adjacency are
preserved exactly. The walks use the full diagonal strip, so
preservation of a particular entry orientation is unnecessary.
The next test starts afresh with each resulting representative.
All tests retain a representative covering the same $S$ up to
reflection if an accepted $S$ exists.

## Complete counts

[`remote_grid_cuts.cpp`](poses/remote_grid_cuts.cpp) enumerates
$4m^3$ antipodal centers per section. The first check at level three
uses reflections. The second takes all signs in a different order.
The columns give the section, centers kept, masks generated before
reduction, maximal masks in that section, and the count and largest
size after intersection with earlier sections.

| $a$ | $b$ | Kept | Generated | Maximal | Remaining | Largest |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6428 | 7660 | 19933 | 3125892 | 29690 | 29690 | 132 |
| 8660 | 5000 | 15521 | 5079093 | 41858 | 86701 | 126 |
| 5000 | 8660 | 23866 | 5347665 | 32528 | 22794 | 123 |
| 7071 | 7071 | 18501 | 2575009 | 10670 | 4370 | 123 |
| 7431 | 6691 | 17759 | 2698865 | 21438 | 136 | 122 |
| 6691 | 7431 | 19347 | 2770209 | 18603 | 105 | 122 |
| 8090 | 5878 | 16487 | 3246891 | 19887 | 0 | 0 |

| $a$ | $b$ | Kept, all signs | Generated | Maximal | Remaining | Largest |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7071 | 7071 | 74004 | 10380022 | 42612 | 42612 | 138 |
| 8090 | 5878 | 65948 | 13072216 | 71444 | 83502 | 133 |
| 6691 | 7431 | 77388 | 11224250 | 67472 | 61202 | 128 |
| 7431 | 6691 | 71036 | 10906536 | 76272 | 36730 | 127 |
| 6428 | 7660 | 79732 | 12615360 | 111794 | 26652 | 126 |
| 8660 | 5000 | 62084 | 20380220 | 156540 | 11928 | 123 |
| 5000 | 8660 | 95464 | 21538934 | 122524 | 0 | 0 |

At level four the target is 249. There are $131\,072\,000$ centers
per section.

| $a$ | $b$ | Kept | Generated | Maximal |
| ---: | ---: | ---: | ---: | ---: |
| 7771 | 6293 | 31801 | 134794956 | 4920214 |
| 6293 | 7771 | 37685 | 132100770 | 4220585 |
| 5446 | 8387 | 41871 | 176714850 | 3909117 |
| 8387 | 5446 | 29713 | 184966864 | 5579118 |
| 7071 | 7071 | 34385 | 64665512 | 2098124 |
| 8988 | 4384 | 27973 | 221423762 | 3732802 |
| 4695 | 8829 | 46149 | 225146778 | 3861688 |

The support tests in `Fourth::intersect` leave 572232, 526258,
338623 and 420999 members of the first four families, respectively.
The first join checks support in both the third and fourth families,
and the next join checks support in the fourth.

| Sections intersected | Remaining | Largest |
| ---: | ---: | ---: |
| 2 | 2569733 | 264 |
| 3 | 258068 | 260 |
| 4 | 333973 | 256 |
| 5 | 113618 | 256 |
| 6 | 8324 | 253 |
| 7 | 140 | 249 |

Every surviving mask now has exactly 249 bits. A selection of size
at least 249 inside one of them has to equal that mask. At the eighth
section $(8829,4695)$ we test the 140 masks directly at **all**
113620 centers satisfying (1), including every sign. None passes.
This proves the upper bound. Optimality of the 245-site construction
remains open.

## Reproduction

Use a C++17 compiler with 32-bit `int` and 64-bit `long long`.
The entries of the numerator matrix and the norm squared have
magnitude at most $4m^2$, and site coordinates after multiplication
have magnitude below $12\,000\,000$. All section products that need
the wider type are promoted before multiplication. The generated
mask counts use unsigned 64-bit integers.

From the repository root run

```sh
u=results/orourke-3d-sofa/upper/poses
python3 -B "$u/remote_grid.py" --third
python3 -B "$u/remote_motion.py"
python3 -B "$u/test_remote_grid.py" -v
python3 -B "$u/test_remote_grid_cuts.py" -v
c++ -std=c++17 -O3 -pthread "$u/remote_grid_cuts.cpp" -o /tmp/sofa-cuts
/tmp/sofa-cuts --third-direct
/tmp/sofa-cuts --fourth-bound 4
```

The last command is the large calculation. It accepts 1 through 8
workers, with 1 as the default. The upper enumerations are separate
from the Lean export. The tests compare individual center masks
to direct enumeration, intersections to finite products, reflections
to quaternion multiplication and the final acceptance test to the
Python wall predicates.

## Unfinished search for the exact fourth coefficient

The optional command `python3 -B "$u/remote_grid.py" --fourth 4`
uses `--fourth` in the C++ checker. It attempts to exclude 246 sites.
In this search label the seven sections in the table $a$ through $g$
in order. Join in the order $a,b,c,g,f,d,e$. The additional support
tests after the first through fifth joins use $c,d$, then $d,e$,
then $d,e,f$, then $d,e$, then $e$. Use the four short walks on the
remaining masks.

In a separate exploratory run using intermediate files, 20,201
representatives of size at least 246 gave 425, 25, 8 and finally zero
representatives after the four walks. The last stage alone cannot
certify that the input covered every possible selection. The full
replay from the seven sections was stopped after the initial support
tests. The question whether $A_4=245$ remains open here.

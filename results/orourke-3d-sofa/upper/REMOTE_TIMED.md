# Finite time tables for an ordinary passage

Fix a positive rational clear length $M$ and a nonnegative rational
volume $v$ in the [unit corridor](../SOURCES.md#the-question-and-the-corridor).
The question here is existence of a **continuous** motion at the exact
volume. Write $\mathcal V_M$ for these volumes. The [unlabelled
rotation graph](REMOTE_ENCLOSURES.md) alone recovers a relaxed maximum.
The following test keeps track of time as well.

Set $R=\lceil M\rceil+15$. Take a single sequence
$D=(D_0,D_1,\ldots)$ of nonnegative integers. Let $P_n(M,v,R,D)$
be the finite rational test below. It reads only the first $n$
entries of $D$. Then
$$
  \boxed{\quad v\in\mathcal V_M
  \quad\Longleftrightarrow\quad
  \exists D\ \forall k\ge0\quad P_{2^k}(M,v,R,D).\quad}             \tag{1}
$$
Equivalently require every $n\ge1$, or success for arbitrarily large
$n$. Only $D$ must persist between tests. The bodies and placements
can change at every resolution.

At six there is an entirely rational criterion for **attainment of
the distant value** $V$. Use the [integer coefficients](REMOTE_GRID.md)
$A_n$ from the two labelled turns. Then
$$
 V\in\mathcal V_6\quad\Longleftrightarrow\quad
 \exists D\ \forall n=2^k,\ k\ge0,\qquad
 P_n\left(6,\frac{A_n}{(n+4)^3},21,D\right).                     \tag{2}
$$
The existential quantifier over an infinite sequence matters. Neither
formula gives a decision procedure for ordinary attainment.

## What a schedule bounds

Use poses $F(t)=(A(t),b(t))$ for $0\le t\le1$ with $A(t)\in SO(3)$.
Write $d$ for the maximum absolute difference of the nine matrix and
three translation entries. Use physical material coordinates in
$[0,12]\times[0,2]^2$, with translation coordinates in $[-R,R]$.
The schedule requires
$$
 d(F(s),F(t))\le D_j|s-t|+\frac1{j+1}
       \quad(j\ge0,\ s,t\in[0,1]).                               \tag{3}
$$
In the code a body $B$ is stored at half size and the actual body is
$2B$. A fixed schedule is tied to this choice of material frame.
The starting rotation need not be the identity.

Every function satisfying (3) is continuous. Conversely, given a
continuous motion, for each $j$ use uniform continuity for short
time differences and boundedness divided by the short-time cutoff
for the other differences. Round this last slope up. Taking
$D_j=L$ for every $j$ is equivalent to the ordinary $L$-Lipschitz
bound in these coordinates.

Every passing body fits the chosen material box after rotating to
the inlet frame and subtracting the three separate minima. Its
[diameter is at most nine](RemoteUniversalBox.lean), and the two
transverse widths are at most one. For any body in the larger box
above, every rotated material vector has norm at most
$\sqrt{12^2+2^2+2^2}<13$. Clip $b_x$ upwards to $-13$ and $b_z$
downwards to $14$ when they exceed those respective limits.
The changed points still have $x\le0$ or $z\ge1$, respectively.
The other wall bounds, the two inner clauses and the endpoint tests
are preserved. The outer walls at just one material point now give
$|b_i|\le M+15$ for all coordinates. Clipping does not increase
any left side of (3). This proves the uniform choice of $R$ in (1).

## The finite test

Use $n\ge1$, $e=5/n$. A table has $n+1$ samples at $t_a=a/n$
for $a=0,\ldots,n$. Each sample consists of

* an integer quaternion $q$ with one coordinate $\pm80n$ and three
  odd coordinates of absolute value less than $80n$, giving rotation
  $H(q)/|q|^2$ as in the [rotation grid](REMOTE_GRID.md),
* three integers of absolute value at most $nR$, giving the
  translation after division by $n$.

There is no need to choose consistent quaternion signs across times.
For all pairs $a,b$ and all $0\le j<n$ test
$$
 d(F_a,F_b)\le D_j\frac{|a-b|}{n}+\frac1{j+1}+\frac4n .           \tag{4}
$$
In the $6n\times n\times n$ grid, a site with zero-based index $i$
has center $(2i+\mathbf1)/n$. Keep a site if its posed center
$(x,y,z)$ at **each** sample satisfies
$$
 \begin{aligned}
 x&\le1+e,& -e&\le y\le M+2+e,& z&\ge-e,\\
 x&\ge-e\ \text{or}\ y\le1+e,\qquad &&
 y\ge M+1-e\ \text{or}\ z\le1+e .
 \end{aligned}
$$
At $a=0$ additionally require $x\le e,\ y,z\le1+e$.
At $a=n$ require $x\ge-e,\ y\ge M+1-e$. These are the inlet and
outlet conditions with their axial cutoffs included.

Join two kept sites when their indices differ by at most one in
each coordinate. Thus closed cubes can touch even at a vertex.
A table succeeds if (4) holds and some **nonempty** connected
component $S$ satisfies
$$
                          8\#S/n^3\ge v.
$$
The predicate $P_n$ asks whether any table succeeds. Equivalently
one can select a nonempty connected set of sites first. It lies
inside one component of the kept sites, so the largest component
always suffices.

## Why the tests are exact in the limit

**Necessity.** For a genuine motion satisfying (3), take all material
cubes meeting the body. Their union is connected and covers it. At
each sample round the rotation to a containing cell center and round
the translation down to multiples of $1/n$. The [rotation
estimate](REMOTE_GRID.md#the-geometric-estimate-behind-both-directions)
on unit vectors and zero bounds the change of a matrix entry by
$2/n$. Each translation changes by at most $1/n$, proving (4).
For material, simultaneously rounding the point and the rotation
costs at most $4/n$ in each coordinate, by the
[doubled-grid estimate](REMOTE_ENCLOSURES.md#the-two-directions).
Including translation gives $5/n$. Every selected site passes.

**Sufficiency.** Use the union of the selected closed cubes and
give time $t$ the pose at $\lfloor nt\rfloor/n$. These step functions
may jump. All wall and endpoint tests hold on the **whole cubes**
with tolerance $\epsilon=9/n$, since going back from the centers
costs at most another $4/n$. For every $j$ impose the closed condition
$$
 j\epsilon\ge1\quad\text{or}\quad
 d(F(s),F(t))\le D_j(|s-t|+\epsilon)+1/(j+1)+\epsilon .
$$
The samples meet it. Indeed $j\epsilon<1$ implies $j<n$, and rounding
the two times adds at most $2/n$ to their separation.

Use the compact hyperspace of compact subsets of the material box
and the product of the compact pose box over **all real times**.
Point evaluation is continuous in this product topology. The wall
tests, the last disjunction, connectedness and a lower bound on
volume are closed, as in the [closed-record argument](REMOTE_LIMITS.md#taking-the-limit).
Projecting out the body and the function therefore gives a closed
set of pairs (target volume, tolerance). If successful targets along
arbitrarily fine grids tend to $v$, the pair $(v,0)$ is in that set.
Now (3) gives continuity and the unpadded tests give a genuine
motion of volume at least $v$. The [volume reduction theorem](REMOTE_VOLUME_SETS.md)
gives **exactly** $v$ without changing the motion or the box.
This argument does not infer a path from any one table.

For (2) the tested volumes are always at most $V$ and approach $V$
with error at most $72/n$. The same limit argument produces a body
of volume at least $V$, hence of volume $V$.

## The maximum under fixed bounds

For fixed $M,R,D$ write $T_n$ for the largest table score
$8\#S/n^3$ over nonempty successful selections, with score $-1$
when there is none. Let $T=\inf_{n\ge1}T_n$. Then
$$
 T_n\longrightarrow T,\qquad
 T_{2n}\le T_n,\qquad
 T=T_1-\sum_{k\ge0}(T_{2^k}-T_{2^{k+1}}).                        \tag{5}
$$
If no body can pass under (3) in the stated boxes, every sufficiently
fine search is empty and $T=-1$. Otherwise the volumes are exactly
$[0,T]$, including the endpoint. Indeed any $0\le v\le T$ passes
every test. Infinitely many scores above $T+\eta$ for fixed
$\eta>0$ would give a genuine body at that higher target, a
contradiction. In particular the sentinel distinguishes infeasibility
from a maximum of zero.

**Dyadic projection.** Retain the even rows of a $2n$ table. Move
the quaternion cells and material cubes to their parents. With
signed integer coordinates this halves the fixed facet coordinate
and sends each free $q_i$ to $2\lfloor q_i/4\rfloor+1$. Halve each
integer translation, rounding down. The new sample times agree
exactly with the old ones at the retained rows. Matrix entries
change by at most $2/(2n)$ and translation entries by $1/(2n)$.
The two pose changes use up the extra $4/(2n)$ in (4). The
simultaneous change in the posed sites costs at most $5/(2n)$,
precisely the extra wall tolerance. The parent cubes stay connected
and there are at most eight children per parent. This proves the
middle inequality in (5), whence the series by telescoping. The
series has no general effective tail estimate here.

With $R=\lceil M\rceil+15$ the ordinary supremum is the supremum
of these maxima over $D$, and it is attained iff one $D$ attains
that supremum. For rational $q$, the strict test $q<V(M)$ amounts
to finding a rational $r>q$ passing all levels under one schedule.
For the [relaxed maximum](REMOTE_LIMITS.md), use the independently
computed [upper estimates](REMOTE_ENCLOSURES.md) $U_n(M)$.
Then $W(M)\in\mathcal V_M$ iff there is a single $D$ such that for
each $k\ge0$ and every sufficiently large $n$,
$$
                  P_n(M,U_n(M)-1/(k+1),R,D)
$$
holds. The forward implication uses $U_n\to W(M)$, the reverse
uses the maximum under the fixed bounds. At $M=4$ this asks for
the relaxed maximum itself to have an ordinary passage. The question
of ordinary attainment of $V(4)$ is separate.

## Intersecting line sections

The cost of checking a single table drops from $O(n^4)$ site tests
to $O(n^3)$ arithmetic operations. For each row with rotation $A$,
pick a lattice step $k\in\{-1,0,1\}^3$ with $Ak$ strictly positive,
negative, positive in that order. The [octant lemma](REMOTE_SHELL.md#one-step-for-three-axes)
guarantees a choice. Group rows by the chosen step.

Consider the sites $p+h k$ on one lattice line. At a particular
row write their posed centers as $(x+uh,y-vh,z+wh)$ with
$u,v,w>0$. These coefficients already include the factor $2/n$.
All outer wall tests together give $l\le h\le r$, where
$$
 l=\max\{(y-M-2-e)/v,(-e-z)/w\},\qquad
 r=\min\{(1+e-x)/u,(y+e)/v\}.
$$
Put $a_x=(-e-x)/u,\ a_y=(y-1-e)/v,\ b_y=(y-M-1+e)/v$ and
$b_z=(1+e-z)/w$. Intersect with the following additional interval.

| Sample | Lower endpoint | Upper endpoint |
| --- | --- | --- |
| First | $a_y$ | $\min\{b_z,(e-x)/u\}$ |
| Interior | $\min\{a_x,a_y\}$ | $\max\{b_y,b_z\}$ |
| Last | $a_x$ | $b_y$ |

Both alternatives of the first inner wall give **lower** bounds,
so their disjunction takes the smaller threshold. Both alternatives
of the second wall give upper bounds. Each endpoint sample already
implies the two disjunctions. Round lower endpoints up and upper
endpoints down, retaining equality. All operations can use signed
integer division after clearing the positive denominators.

For a fixed step there are at most $13n^2$ incoming lines. Start on
an incoming face, visiting a shared edge or corner only at the first
such face. Clip each line to the box and intersect its intervals over
the rows of that group. The total cost for $m$ samples is $O(mn^2)$.
For a nonzero coordinate $k_i$ index a line by the other two coordinates
of $p-k_i p_i k$, and store the interval in signed height $k_i p_i$.
This uses $O(n^2)$ storage over all groups. Enumerate the sites of the
smallest group and test the intervals of the others. There are at most
26 groups and $6n^3$ sites. A direct-address array suffices for the
claimed operation bound. The Python implementation uses dictionaries
and a set for the final component search.

## Cost and examples

For fixed $R$ there are $O_R(n^6)$ poses per sample. For each table
one can tabulate the largest change at each time lag, giving all
the least permissible integer slopes for (4) in $O(n^2)$ rational
operations. Testing all walls and finding a largest component costs
$O(n^3)$ operations. Enumerating tables thus needs
$2^{O_R(n\log(n+1))}$ time up to polynomial factors in input bit
length and polynomial space. The search over material subsets is
unnecessary.

For constant $D_j=L$ the last test in (4) bounds adjacent changes
by $(L+5)/n$. The [inverse quaternion estimate](REMOTE_ATTAINMENT.md#rectifiable-attainment)
then leaves only $O_L(1)$ possible successor rotation centers up
to sign. For each of the two signs, enumerate the integer box of
bounded side around the old center and check the facet condition.
The translation successors also have bounded count, giving
$2^{O_L(n)}$ time for fixed $L,R$ up to polynomial factors.
A continuous rectifiable motion admits an arclength parametrization,
and changing to the normalized material frame preserves finite length.
Thus existence of a **rectifiable** witness at a prescribed rational
volume has the form $\exists L\in\mathbb N\ \forall k\in\mathbb N$
with a decidable inner test, a $\Sigma^0_2$ upper bound. At six this
also works for (2). No lower bound on computational complexity is
claimed.

The [Python checker](poses/remote_timed.py) checks one supplied table.
Run from the repository root with

```sh
p=results/orourke-3d-sofa/upper/poses
python3 -B "$p/remote_timed.py"
python3 -B -m unittest discover -s "$p" -p 'test_remote_timed.py'
```

For the unit cube at $M=4$, take $R=5$, $L=6$ and use
$q=(80n,1,1,1)$ with integer translations
$(\min(6a,n)-n,\max(0,6a-n),0)$. These approximate the two slides
of a unit cube, first one unit to the right and then five upwards.

| $n$ | Largest component in this table | Score |
| ---: | ---: | ---: |
| 4 | 74 | $37/4$ |
| 8 | 280 | $35/8$ |
| 16 | 1166 | $583/256$ |
| 32 | 6346 | $3173/2048$ |
| 64 | 41090 | $20545/16384$ |

The scores are outer estimates for the supplied samples. For example,
at $n=1$ even repeating the pose $q=(80,1,1,1)$, $t=(-6,0,0)$
with zero slopes at $M=4$ admits all six sites, scoring $48$.
A constant motion of a nonempty body cannot join those arms.
The [tests](poses/test_remote_timed.py) also compare against literal
fractional wall inequalities, check the partition for all 26 steps
and verify projection on sample tables. As a separate check, at
$n=16,32,64$ the line and pointwise algorithms returned identical
sets in the example and also with $q=(80n,2a+1,1-2a,1)$ instead.
The latter tables had $1110,6100,39346$ surviving sites, respectively.
This comparison tests the wall masks alone.

## Lean verification

The [combined verifier](verify_exposure.py) includes all these modules.

| Claim | Lean source |
| --- | --- |
| Continuous motions and slope sequences | [RemoteSchedule](RemoteSchedule.lean) |
| Closed records with time and vanishing errors | [RemoteSnapshot](RemoteSnapshot.lean) |
| Whole cubes and the left time sample | [RemoteTimeMesh](RemoteTimeMesh.lean) |
| Encoding by integer translations and rotation centers | [RemotePoseSamples](RemotePoseSamples.lean) |
| Rational wall and schedule tests | [RemoteTimedCode](RemoteTimedCode.lean) |
| Limits, arbitrary slopes, (2) with a variable box, relaxed endpoint test | [RemoteTimedPassage](RemoteTimedPassage.lean) |
| Eliminating the search over material subsets | [RemoteTimedCarve](RemoteTimedCarve.lean) |
| Exact prescribed volume and fixed-schedule reduction | [RemoteVolumeSets](RemoteVolumeSets.lean) |
| Line sections and rounding | [RemoteLineSections](RemoteLineSections.lean) |
| Parent projection at doubled resolution | [RemoteTimedRefine](RemoteTimedRefine.lean) |
| The limit and the series (5) | [RemoteTimedLimit](RemoteTimedLimit.lean) |
| Uniform translation bound, (1) and (2) | [RemoteTimedBox](RemoteTimedBox.lean) |

The operation counts, arclength observation and worked tables are
separate from the Lean proofs.

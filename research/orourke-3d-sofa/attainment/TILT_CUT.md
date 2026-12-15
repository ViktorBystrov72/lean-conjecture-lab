# Cutting the full label at a prescribed tilt

Use the [selected trace](SWITCH_SELECTION.md) of a relaxed
maximizer with the hypotheses of [weak height overlap](WEAK_HEIGHTS.md).
In particular row $i$ has a free low point, $F$ makes that row
full, $P$ makes row $j$ full and $u=\sigma s_i\ge0$ on the local
$F$ in the whole marked component $S_0$. Assume the interval $I$
of full tilts is bounded. Use $v=-k_i,\ x=k_j,\ t=\sigma s_j$,
so $t=u+\rho vx$. In row $j$ write $X,Y,U$ as in
[the edge calculation](ORDERED_EDGES.md). Put $y=Y-1$. Suppose
$$
             Y(o)\le1\le Y(b) \qquad (o\in O_j,\ b\in I_j)
$$
with some strict difference. Denote by $E$ the material at $Y=0$.
Use the original supports, also when cutting a minimal connected
subset of the material.

In a fixed sufficiently small closed ball about $p$ consider
any switch $q_*$ of $S_0$ with $x=L>0$. Such $L$ approach zero.
Write $C_F=\overline{S'\setminus P}\cup\{p\}$ and $C_P=S'\cap P$.
Define
$$
 m(L)=\min\big(\{u(q_*)\}\cup
       \{u(q):q\in C_F \text{ in the ball},\ x(q)\ge L\}\big).
$$
The minimum is positive. The notation suppresses the choice of
$q_*$. For axial rotations, meaning $u=v=0$, define
$$
 D(L)=\max_{0\le s\le L}
  \big(\max_B(X+s y)-\min_B(X+s y)-\sqrt{1+s^2}\big)_+ .
$$

**Theorem.** Uniformly at these switches,
$$
 \begin{split}
 m(L)&\le C D(L)+o(L^2),\\
 m(L)&\le C\big(D(L)+L^3\big)
                  \quad\text{if }\max_E X=1.                    \tag{1}
 \end{split}
$$
There is a sharper version below with optimization over the
transverse slope at every intermediate tilt. In particular no
prescribed rate of decay of $m(L)$ is built into the cut.
The [estimate at a common threshold coordinate](TILT_GAP.md)
gives a case in which $D(L)=o(L^2)$.

## The band and its attachments

By [the reverse ordering argument](ORDERED_EDGES.md#the-reverse-ordering)
and its final estimate, throughout the punctured local $C_F$,
and also at all nearby distinct switches of $S_0$, we have
$$
                  x>0,\qquad 0<u\le K x^2,\qquad |v|\le K u.    \tag{2}
$$
Indeed at switches the strict difference fixes the sign of $x$
once $u=O(x^2)$ is known. The bounds on the punctured closure
follow by continuity and the fact that $u=0$ in the local full
label is possible only at $p$. Take the ball disjoint from both
marks. On its rim in $C_F$, $x$ has a positive lower bound
if the rim is met. Thus the closed local band $0\le x\le L$
of $C_F$ does not meet this rim for small $L$. Keep $C_P$ and
the part of $C_F$ outside the open local region $x<L$. Both
retained pieces are compact. We describe a connected network
for the entire closed band, including $p$.

1. Use the axial interval $0\le x\le L$ in $P$.
2. At each switch of the band in $C_P$, and at $q_*$, use
   the segment in $(u,v)$ at its own $x$ from that switch
   to the axis. Give it label $P$.
3. Join every band point of $C_F$ at $x=L$ to $q_*$ by the
   segment in $(u,v)$ at this fixed tilt. Give it label $F$.
   Include $q_*$ in $F$ as well.

The network is compact by the closed families of endpoints.
Every new segment is attached to the axis directly or through
$q_*$. It contains every point at which the band meets either
retained piece. This suffices for connectedness even if the
band itself has infinitely many components. In a separation
of the new trace the entire network lies on one side.
Adding the old band to the retained part on that side would
give a separation of $S'$ by two compact sets. The old marks
are unchanged.

## Checking the interpolations

All new segments have length $O(L^2)$ in the two variables
being changed, by (2). For any fixed material pair, each
normalized difference at interpolation weight $\lambda$ is
at most the linear interpolation of the two values plus
$C\lambda(1-\lambda)L^4$, by bounded second derivatives in
the chart. The constants are uniform on $B$. On the axial
interval row $i$ is unchanged and row $j$ has full width
at most $1+D(L)$. Consequently both full tests hold on the
segments in step 2 to error $D(L)+O(L^4)$.

For step 3 both endpoints have row $i$ full. For any inner
point for which the transverse test in row $j$ held against
all of $B$ at the old boundary pose, it holds to $O(L^4)$
throughout the segment, since $q_*$ is a switch. For all
other such points the height alternative held against $B$
at that old pose. We protect this last test by a single cut
of the material for the whole family of segments in step 3.

Specifically for every old boundary pose $q$ at $x=L$ on
$C_F$ require the survivors to satisfy
$$
                  J_q(m)\ge \min_B J_q + K_1 L^2 ,
$$
where $J_q$ is the normalized row $j$ height and $K_1$ is
larger than the uniform cost of the change of a height
difference in units of $L^2$. This protects every comparison
against the surviving end witnesses. Use the
[connected end cut](END_VARIATION.md#an-end-cut-with-variable-depth)
and [projection estimate](EXPOSED_END.md) with scale $L^2$.
The horizontal coefficient is at least $L/2$ in length.
Thus the loss is $o(L^2)$ and the survivors are compact
and connected and keep the free disk. If $E$ contains a
point of $X=1$, use it as a witness for every removed point.
Up to an additive constant $J_q=Y-LX+O(L^2)$ uniformly, hence
all removed points satisfy
$$
                       Y+L(1-X)\le C_1L^2 .
$$
The box containing them has volume $O(L^3)$.

## Volume gained on the other face

Use the [free disk](SWITCH_SECTION.md#the-material-to-be-gained)
in row $i$. Every retained local $F$ pose has $u\ge m(L)$.
So does every segment of step 3. The ratios $v/u$ on these
segments are weighted averages of the endpoint ratios. They
are uniformly bounded and approach the interval $I$ as the
endpoints approach $p$. Accordingly a fixed disk inside the
free sector has a margin at least $c u$ on the inner side
relative to the free low point, with $c>0$ uniform. In detail
choose the disk with $\sigma\Delta Z_i>0$ dominating
$K|\Delta Y_i|$ relative to that point in (2). Its transverse
increase divided by $u$ is bounded below, including after
normalization. Comparison of that point against original outer
witnesses uses the same $O(L^4)$ error as the rest of step 3.

Sweep the disk in the negative $X_i$ direction by a small
fixed multiple of $m(L)$. Its base attaches to the survivors
and its volume gain is $c_0 m(L)$ with $c_0>0$. In the local
$P$ copy the low alternative is strict. All other tests at
the added material have fixed room after shrinking the disk
and the chart, by freeness. In checking differences involving
the new material as witnesses, the outer supports are unchanged
or improved compared with $B$, since the sector is strictly
away from the outer planes and both ends. The same strictness
outside the chart follows from compactness there. Use the
old supports for the cuts before taking actual extrema.

There is still strict diameter margin below the middle
length. Scaling the changed body by the reciprocal of
$1+D(L)+O(L^4)$, with a fixed upper bound for the error,
restores all tests on the indicated closed labels, including
the widths at the marks. Here $D(L)\to0$ by continuity.
Maximality bounds the gain by the cut cost plus
$O(D(L)+L^4)$, proving (1).

## Allowing the other slope to vary

At each $s\in[0,L]$ consider the unnormalized transverse test
$$
 W(s,\lambda)=\max_{o,b\in B}
   \{\Delta X+s\Delta y+\lambda (u_*+\rho v_*s)\Delta U\}
                  -\sqrt{1+s^2},\qquad 0\le\lambda\le1 ,
$$
where $u_*,v_*$ are the coordinates of $q_*$. One can replace
$D(L)$ in both estimates (1) by the smaller number
$$
           D_*(L)=\max_{0\le s\le L}\min_{0\le\lambda\le1}
                                         W(s,\lambda)_+ .        \tag{3}
$$
Replace the axis in step 1 by all poses
$(u,v,x)=(\lambda u_*,\lambda v_*,s)$ with
$W(s,\lambda)\le D_*(L)$. The parameter set is compact and
connected. It projects onto the interval and its vertical
fibers are closed intervals by convexity. It includes $p$.
The transverse test of row $j$ holds to $D_*(L)$ since its
true denominator is at least $\sqrt{1+s^2}$. The full test
of row $i$ is independent of $x$ and holds to $O(L^4)$ by
interpolation between $p$ and $q_*$. Use label $P$ on this
network. In step 2 join each indicated switch at its fixed
tilt to the entire fiber at that tilt. These segments again
have length $O(L^2)$ and both endpoint widths have the
required bounds. All arguments of steps 2 and 3, including
compactness and connectedness, now work with (3).

The proof estimates the cost of a change of trace. It does
not assert that either of the two networks works at zero cost.

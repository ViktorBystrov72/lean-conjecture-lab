# A uniform strict gap below the one-pose bound

**Research note, 27 November 2026.** Let `M` be the length of the straight section *between the corner cubes*, as in Tang and Tomar. There exists an absolute constant

$$
\delta>0\qquad\text{such that}\qquad
V^*(K_M)\le 2\sqrt2-\delta\quad(M>2+\sqrt2).
$$

In particular this holds for $M=4$. The same gap applies to the one-turn corridor and to sufficiently separated turns in the sense of Problem 6.64. This is a qualitative improvement of Tomar's explicit bound. The compactness proof here gives no numerical value for $\delta$. Tracking the losses in a separate argument gives $\delta=10^{-18}$, as shown in the [quantitative version](QUANTITATIVE.md). The optimum is unknown. The argument below is an independent extension of the equality case in [Tomar, §§3–6, v1](https://hexagonmath.org/2611.00477v1). We have not established priority beyond the sources surveyed in this project.

## The critical pose

Write $X=\mathbb R\times[0,1]^2$, $Y=[0,1]\times\mathbb R\times[0,1]$ and let the closed L-shaped corridor be

$$
L=\big(({-\infty},1]\times[0,1]\times[0,1]\big)
\;\cup\;\big([0,1]\times[0,\infty)\times[0,1]\big).
$$

A moving body is compact, connected, and follows a continuous path of rigid poses. Normalize its entrance pose to the identity. Its entrance tube $X$ moves along with it. We use two results from Tomar:

1. Two infinite unit-square tubes with acute or right axis angle $\theta>0$ meet in volume at most $1/\sin\theta$. Equality requires a pair of faces of each tube perpendicular to the common normal of the two axes, with coincident projections of the two tubes onto that normal (Lemma 3.3, including its proof of equality).
2. For $M>2+\sqrt2$ a passage of volume greater than $\sqrt2$ has a time $t_*$ with $|w_y|=1/\sqrt2$, where $w$ is the current unit direction of the entrance tube. All poses up to $t_*$ lie in $L$. Indeed the proof of Tomar's Proposition 4.4 either bounds the volume by $\sqrt2$ or forces this tilt by the intermediate value theorem before the first crossing of height $3+\sqrt2$. For a single turn, extend the translation along the second arm to reach that height as in his one-turn corollary.

These statements use the whole movement up to the chosen time. At that time the body $E$ lies in $T\cap L$, where $T$ is the transported tube. The bounds on $T\cap X$ and $T\cap Y$ are at most $\sqrt2$ each, since $1-w_x^2\ge w_y^2=1/2$. In particular, if $|E|>\sqrt2$, $E$ meets both $X$ and $Y$. The two closed pieces cover the connected set $E$, so they intersect. Thus $E$ meets $X\cap Y=[0,1]^3$.

### Deriving the two inputs

For the tube estimate, let $n$ be the common unit normal to the two axis directions $w,w'$, and put $m=n\times w$, $m'=n\times w'$. In a plane at height $z$ along $n$, the strip widths of the two tubes are the square chord lengths $l(z),l'(z)$, with their respective center offsets absorbed in the argument. The area of their overlap is $l(z)l'(z)/\sin\theta$, by the planar Jacobian of $p\mapsto(m\cdot p,m'\cdot p)$. For a unit square with $\kappa\ge\sigma$ the absolute components of $m$ in its side directions, Tonelli's theorem expresses the squared chord norm as the integral along $m$ of the overlap area of the square with its translate. Thus
$$
\int l^2=2\int_0^{1/\kappa}(1-u\kappa)(1-u\sigma)\,du
 =1/\kappa-\sigma/(3\kappa^2)\le1 .
$$
The deficit formula in [the quantitative proof](QUANTITATIVE.md) shows equality requires $\sigma=0$. Cauchy–Schwarz now gives the tube bound. Equality forces both chord functions to be unit-interval indicators, with the same support up to null sets. This gives the alignment used below.

For the critical time, let $\tau$ be the first time the maximum body height reaches $1+u$, with $u=2+\sqrt2$. The maximum varies continuously by compactness of the body and continuity of the rigid motion. Before and at $\tau$ the body lies in $L$ and below that height, because the upper elbow begins at $1+M>1+u$. If the body at $\tau$ lies entirely above $y=1$, then it is in $Y$ and $T$. A tube direction with $\mu=|w_y|<1/\sqrt2$ would give volume at most $1/\sqrt{1-\mu^2}<\sqrt2$. Otherwise it contains points $p,q$ with heights $1,1+u$ and with $x,z\in[0,1]$: take a top point and, by connectedness, a point in the closure of the portion above height one at its lower boundary. Their horizontal separation $r$ is at most $\sqrt2$ and the component of $q-p$ perpendicular to the moving tube axis has length at most $\sqrt2$. With $\nu=\sqrt{1-\mu^2}$,
$$
u^2+r^2-2\le ((q-p)\cdot w)^2\le(u\mu+r\nu)^2 .
$$
Expanding gives $(u\nu-r\mu)^2\le2$ and hence $u\nu\le\sqrt2(1+\mu)$. Squaring and dividing by $1+\mu$ yields $\mu\ge(u^2-2)/(u^2+2)=1/\sqrt2$. The absolute $y$ component of the tube axis starts at zero, so continuity gives $t_*\le\tau$ as claimed.

## Uniqueness at equality

Suppose $E$ is a compact connected set in a critical tube $T$ and in $L$, and $|E|=2\sqrt2$. All inequalities in

$$
|E|\le |T\cap(X\cup Y)|\le |T\cap X|+|T\cap Y|\le 2\sqrt2
$$

are equalities. In particular $w_x^2=1/2$, $w_z=0$ and the common normal of the tube axes is vertical. By the equality case of the two-tube lemma, $T=D\times[0,1]$ for a diagonal planar strip $D$ of width one. Each of $T\cap X$ and $T\cap Y$ is full dimensional and convex, hence the closure of its interior. The closed set $E$ has full measure in their union. It therefore contains both sets in their entirety. They meet since $E$ is connected, and their overlap has measure zero.

It follows that $D$ intersects $[0,1]^2$ in a nonempty set of area zero. A boundary line of $D$ must support the square. The diagonal slope forces the contact to be a single vertex. A vertex with $x=1$ is impossible: on its horizontal line $D$ contains a nontrivial interval to its right, since an interval to its left would also meet the square. Points there belong to $T\cap X$ but have $x>1$, outside $L$. Likewise at $y=0$ the vertical strip section would extend below the square, giving points in $T\cap Y$ outside $L$. Consequently the contact is $(0,1)$ and the unique possible strip is

$$
D=\{(x,y):0\le y-1-x\le\sqrt2\}.
$$

Write $P=(D\times[0,1])\cap(X\cup Y)$. The only equality body **in world coordinates at the critical pose** is $P$.

## An isolated pose

The body $P$ contains the two boxes

$$
H=[-11/8,-9/8]\times[0,1]\times[0,1],\qquad
J=[0,1]\times[17/8,19/8]\times[0,1].
$$

On each, $1/8\le y-1-x\le11/8<\sqrt2$. Every rigid motion $h(p)=Rp+b$ sufficiently near the identity keeps $hH$ in $x<0$ and $hJ$ in $y>1$. If $hP\subseteq L$, the $y$ and $z$ widths of $hH$ are therefore at most one. For row $i=y,z$ of $R$ the width equals

$$
\tfrac14|R_{ix}|+|R_{iy}|+|R_{iz}|.
$$

Let $d$ be the norm of the two off-diagonal entries in that row. Near the identity, $R_{ii}=\sqrt{1-d^2}$ and $d<1/4$. The width is at least $\sqrt{1-d^2}+d/4$. For $0<d<1/4$ this exceeds one: $1-\sqrt{1-d^2}=d^2/(1+\sqrt{1-d^2})\le d^2<d/4$. Thus both rows fix their corresponding coordinate axes and $R=I$ since $R\in SO(3)$. The full intervals $[0,1]$ along $y,z$ of $H$ now force $b_y=b_z=0$. The full $x$ interval of $J$ forces $b_x=0$. The identity is isolated among poses placing $P$ in $L$.

## From isolation to a gap for the supremum

Suppose a sequence of traversals, allowing different $M>2+\sqrt2$, has volumes tending to $2\sqrt2$. Discarding initial terms, each has a critical pose as above; denote its body by $E_n$ and its tube by $T_n$. These bodies are uniformly bounded. To see this choose $q_n\in E_n\cap[0,1]^3$. If $p\in E_n\cap Y$, the critical pose precedes the first crossing of a fixed height $3+\sqrt2$, so $p$ is bounded. If $p\in E_n\cap X$, write $p-q_n=\lambda w_n+\eta$, where $\eta\perp w_n$ and $|\eta|\le\sqrt2$ by the unit-square cross-section. From $|p_y-q_{n,y}|\le1$ and $|w_{n,y}|=1/\sqrt2$ we get $|\lambda|\le\sqrt2(1+\sqrt2)$. This proves the claimed uniform bound for both pieces.

Pass to a subsequence by compactness of the nonempty compact subsets of a fixed closed ball in Hausdorff distance (Blaschke selection). The limit $E$ is nonempty, compact, and connected. Tube frames also have a convergent subsequence: their rotations lie in the compact orthogonal group and their axial basepoints may be taken as the perpendicular projections of the bounded points $q_n$ onto the axes, within distance $1/\sqrt2$ of $q_n$. Thus $E$ is contained in the limiting critical tube and the closed corridor $L$. Volume is upper semicontinuous for this convergence, since eventually $E_n$ belongs to every fixed positive-radius neighborhood of $E$, and the volumes of bounded decreasing closed neighborhoods tend to $|E|$. Therefore $|E|\ge2\sqrt2$ and the equality classification gives $E=P$.

Use the distance from identity $D(h)=\max(\|R-I\|_{\rm op},|b|)$. Choose $0<r<1/2$ so small that $0<D(h)\le r$ implies $hP\not\subseteq L$, by the isolated-pose lemma. Follow the $n$-th passage backwards from its critical pose, expressing all poses relative to that pose. At its start $D=0$. At the original entrance the relative rotation takes the directed entrance axis $w_n$ to $e_x$ (to $-e_x$ if its sign was reversed). Its distance to the identity is at least $|(w_n)_y|=1/\sqrt2$. Thus continuity produces a relative motion $h_n$ with $D(h_n)=r$ and $h_n E_n\subseteq L$. The level set $D=r$ is compact in $SE(3)$. Passing to a subsequence gives $h_n\to h$, $D(h)=r$ and $hP\subseteq L$, since $L$ is closed and $E_n\to P$. This contradicts isolation. The argument used the same height and neighborhood for all $M$, proving the stated uniform gap.

At the endpoint $M=2+\sqrt2$, every time strictly before the first crossing has the body in $L$. Continuity and closedness of $L$ put the body at the crossing in $L$ as well. All arguments, including the quantitative upper bound, extend to this endpoint. The same reasoning covers bounded connected sets by taking closures in the closed corridor. It also applies when the passage starts in the first arm and only has to reach the upper height, as in Tomar's relaxed end condition. The numerical estimate in the companion quantitative argument uses additional stability information about the tube and its offset.

## Reproduction and scope

The exact arithmetic check in `Isolation.lean` verifies the two box inclusions, the scalar row-width inequalities and the rational scale comparisons used in the quantitative version. From the repository root run

```sh
lake env lean results/orourke-3d-sofa/upper/Isolation.lean
```

The global compactness argument and Tomar's equality characterization are mathematical proofs on these pages. The Lean file verifies only its named scalar lemmas.

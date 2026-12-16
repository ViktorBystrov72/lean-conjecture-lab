# Directional estimates for the Collatz shift metric

16 December 2026 · Research manuscript

Write SC for [Phase content and the Collatz count metric](shift-content.md), and PE for [Prefix error](prefix-error.md). For $T(2x)=x,\ T(2x+1)=3x+2$, let $u_n(x)$ count odd inputs before shortcut time $n$, and put
$$
 \gamma=\log_2 3,\qquad d=\gamma-1,\qquad
 g_n(a)=2^{-n}\sum_{x=0}^{2^n-1}|u_n(x+a)-u_n(x)|.
$$
Here $d$ is a constant local to this note. Use $d_{\rm hit}(x)$ for an odd count at the first hit of 1.

**Theorem.** For every fixed $q<3d/(4+8d)$ and every integer $a\ge1$,
$$
 \boxed{\displaystyle
 g_n(a)\gg_q (\log(a+1))^q\qquad
 (n\ge\lceil4\log_2(a+1)\rceil).}
 \tag{1}
$$
For example, $q=1/5$ is allowed, as $d>7/12$ by $3^{12}>2^{19}$. Omitting the branching argument in §3 still gives (1) for every $q<d/(2\gamma)$, a range including $q=9/50$.

By PE (11) and §5.4, for suitable absolute $c,\eta>0$, uniform $x\in[2^N,2^{N+1})$, all large $N$, and $1\le a\le2^{\eta N}$, it follows that
$$
 \Pr\{x,x+a\to1,\ |d_{\rm hit}(x+a)-d_{\rm hit}(x)|\ge c\sqrt N\}
 \gg_q N^{-1/2}(\log(a+1))^q.
 \tag{2}
$$
The proof of (1) uses only finite parity words and elementary geometry and probability. The analytic inputs of PE enter (2). No conclusion about all integer trajectories or an exact growth exponent for exceptional shifts is claimed. This manuscript has not been refereed or formally verified.

The main point is to distribute mass along the direction sampled in a count-gap excursion. In a time interval of length $T$ the relevant transverse scale is $\sqrt T$. We alternate two local constructions on the complement of similarly oriented triangles. One has a large number of separated points. The other spreads mass uniformly in the transverse coordinate and allows vertical branching. Taking both constructions at many different scales gives the desired estimate for all $T$ with one choice of weights.

## 1. Local abundance of points outside packed triangles

Take any finite collection of closed triangles with disjoint interiors, each given by
$$
 x\ge X_i,\qquad y\ge Y_i,\qquad x+y\le X_i+Y_i+h_i,\qquad h_i>0.
$$
Let $W$ be the complement of the union of their **interiors** in the entire plane. We use the maximum norm. For each $P\in W,\ R>0$, and all sufficiently large $B$, there are
$$
 \gg B^\gamma
 \quad\text{points of }W\text{ within distance }O(R)\text{ of }P,
 \quad\text{pairwise separated by at least }R/B .
 \tag{3}
$$
All constants are absolute. We need uniformity even when $P$ lies on the boundary of a very large triangle.

Choose a small absolute $\epsilon>0$. First suppose every triangle meeting the square of side $R$ centered at $P$ has side at most $\epsilon R$. In this square every finite square cover of $W$ has sum of the $\gamma$-powers of its sides $\gg R^\gamma$. Indeed the proof of SC §1.3 works with the following changes. Keep only the triangles meeting the square, and cover the entire outside margin of width $\epsilon R$ around the four sides by $O(1/\epsilon)$ extra squares of side $O(\epsilon R)$. This covers all protruding portions of their bounding squares. Use $L=R$ in SC (5), (7). If the enlarged covering cost is at least $R^\gamma/2$ we are done. Otherwise the retained triangles have $\sum h_i^2\ge R^2$ as in SC §1.3. The same integrals then give cost $\gg R^\gamma$, with a constant independent of $\epsilon$. The extra cost $O(\epsilon^{\gamma-1}R^\gamma)$ can be subtracted by choosing $\epsilon$ small. A maximal $R/B$-separated set in the square now proves (3) by covering its $W$-part with squares of side $2R/B$.

Suppose instead that a triangle of side at least $\epsilon R$ meets the square. Its boundary has a point within distance $R$ of $P$, by joining $P$ to a point of intersection. We may permute the coordinates $x,y,-x-y$ to make the relevant side horizontal. These linear maps and their inverses have bounded norms and preserve the family of triangles, since the three inequalities become lower bounds on the three coordinates. Translate the side to $y=0,\ 0\le x\le H$, with the triangle lying above it. Choose a subinterval $I$ of length $l=\epsilon R/8$ at distance at least $l$ from the two ends and within $O(R)$ of the boundary point. Set $r=l/C_0$, where $C_0>2$ is a sufficiently large constant for SC (3). Work in
$$
 I\times[-r,0].
$$
Any different triangle meeting the interior of this rectangle has maximum $y$-coordinate at most zero. To see this, write its constraints as $x\ge X,\ y\ge Y,\ x+y\le K$, with $Y<0$. At a meeting point $(x_*,y_*)$ we have $X\le x_*<H$ and $K\ge x_*+y_*>0$. If $K>X$ the open intervals $(X,K)$ and $(0,H)$ overlap, giving an interior intersection just above $y=0$, a contradiction. Thus $K\le X$. Cutting the triangle at $y\ge-r$ gives a triangle of side at most $r$, or a set of zero area. SC (3) applied in this rectangle now gives the lower covering cost $\gg l r^{\gamma-1}\gg R^\gamma$, since the uncovered part in its interior belongs to $W$. After allowing the bounded change of coordinates, the maximal separated set argument proves (3) in this case as well.

## 2. The transverse coordinate of an excursion

Put
$$
 p=\gamma/2,\qquad z=x+p y,\qquad t=-y.
$$
The phase lattice $x=\gamma u,\ y=-t$ then has $z=\gamma(u-t/2)$. Thus a strip around the mean evolution of $u_t$ has bounded width in $z$ after scaling by its standard deviation. We use the same letter $W$ in these coordinates. The triangle sections in the $t$ direction are
$$
 [a_i(z),b_i],\qquad
 a_i(z)=b_i-h_i+\max\big\{-(z-c_i)/p,\ (z-c_i)/(1-p)\big\},
 \tag{4}
$$
empty if $a_i(z)>b_i$, with appropriate constants $c_i,b_i$. From any point $(z,t)$ of a triangle, its section at $t+s\le b_i,\ s\ge0$, contains $[z-ps,z+(1-p)s]$ in the $z$-coordinate. If the starting point is interior and $t+s<b_i$, this whole interval lies in the interior.

In particular, for $(z_0,t_0)\in W$ and $h\ge0$,
$$
 z_0-(1-p)h\le z\le z_0+ph
 \quad\Longrightarrow\quad
 \exists\, t\in[t_0-h,t_0]\ \text{with }(z,t)\in W.
 \tag{5}
$$
Otherwise the entire segment at $z$ between the indicated heights would belong to the interior of one triangle by connectedness. The section rule at height $t_0$ would put $(z_0,t_0)$ in its interior.

At every scale $R$, (5) already yields a probability in $W$ within distance $O(R)$ of a specified point $(z_0,t_0)$, with mass $O(B^{-1})$ in every $z$-interval of length $R/B$. Use $h=R$ and the $B$ equally spaced midpoints of its transverse interval, and choose one available height at each. The next section strengthens the square estimate for this probability. For the shorter version of the theorem take $\delta=0$ and go directly to §4.

## 3. Branching between obstacles

For every fixed $0<\delta<1/4$, every $P\in W,\ R>0$, and every sufficiently large power of two $B$, we construct a finite probability $\nu$ supported in $W$ within distance $O(R)$ of $P$, with
$$
 \nu\{z\in I\}\ll B^{-1},\qquad
 \nu\{z\in I,\ t\in J\}\ll B^{-1-\delta}
 \quad (|I|=|J|=R/B).
 \tag{6}
$$
The constants and the lower threshold on $B$ are uniform in the packing, the point and the scale.

### 3.1. Common heights and narrow gaps

In any transverse interval of length $R$ mark the point at distance $(1-p)R$ from the left endpoint. Start with a parent interval having a given point $(z_0,t_0)\in W$ above its mark $z_0$. For a subinterval of length $S$, its mark $z$ has
$$
 -(1-p)(R-S)\le z-z_0\le p(R-S).
$$
Hence by (5) an available height at $z$ lies in $[t_0-(R-S),t_0]$. Define
$$
 D=4/3,\qquad F=15/4>2D+1,\qquad
 l=t_0-(D+1)(R-S),\qquad u=t_0+D(R-S).
 \tag{7}
$$
Use the same vertical window $[l,u]$ at every mark of length $S$. A mark is bad if the available heights in the window, meaning the $t$ with $(z,t)\in W$, have diameter less than $FS$.

Take $S=2^{-k}R,\ k\ge3$, and set $r=D(R-S)-FS>0$. At a bad mark, all the available heights in the window are strictly between $l+r$ and $u-r$, by the existence of the height above. A single lower triangle $i$ contains the segment $[l,l+r]$ there in its interior, and a single upper triangle $j$ contains $[u-r,u]$ there in its interior. These triangles are distinct. The facing endpoints $b_i,a_j(z)$ belong to $W$ and lie in $[l,u]$, so
$$
 0\le a_j(z)-b_i< FS.
 \tag{8}
$$
For any one pair this limits the marks to two intervals of lengths at most $pFS$ and $(1-p)FS$, by (4).

Two bad marks with different pairs have distance at least $r$. If the lower triangles differ, apply the section rule from the common height $l$ to $l+r$. Each lower triangle contains a translate of $[-pr,(1-p)r]$ there in its interior. If the upper triangles differ, apply the same rule from $u-r$ to $u$. Either way the two translates must be disjoint.

### 3.2. Choosing the next interval

At every dyadic depth $k\ge3$ there are at most four bad marks. For one pair this follows from (8), since $3/4<p<4/5$ implies $pF<3,\ (1-p)F<1$, and the marks have spacing $S$. For different pairs the separation in units of $S$ is at least
$$
 r/S=D(2^k-1)-F.
$$
For $k\ge4$ this exceeds $2^k-1$, so different pairs are impossible. For $k=3$ it exceeds five. If more than one pair occurs, two consecutive bad marks in their ordered list have different pairs, leaving at least five good marks between them out of the eight. This proves the bound.

Choose a uniform transverse coordinate in the parent interval, and inspect its successive dyadic subintervals starting at depth three. Stop at the first depth $K$ at which the mark of that subinterval is good. This rule is constant on the stopping interval, using half-open intervals throughout. It gives
$$
 \Pr(K>k)\le 4\,2^{-k}\quad(k\ge3),\qquad
 \mathbb E K\le 3+\sum_{k\ge3}4\,2^{-k}=4,\qquad
 \mathbb E K^2\ll1 .
 \tag{9}
$$
The exceptional set with no stopping interval has measure zero.

At the mark of the stopping interval of length $S$, take two available heights in the window separated by at least $FS$. This is possible by compactness. Make all these choices deterministically for each parent and subinterval. These are the two child points. For any chain of descendants, the changes of height telescope by (7). In particular, starting from a height $t_1$ at the mark of an interval of length $S$, all descendant heights lie in
$$
 [t_1-(D+1)S,\ t_1+DS].
 \tag{10}
$$
Consequently descendants of the two child points have heights separated by at least
$$
 (F-2D-1)S>0.
 \tag{11}
$$
This remains true if we finally subdivide a terminal interval of length $S'$ into equal smaller intervals and replace its marked point by a point of $W$ at the mark of the appropriate smaller interval, using (5). This last change also satisfies (7) for the two successive lengths.

### 3.3. The probability construction

Start with the length-$R$ interval whose mark is the transverse coordinate of $P$. Use one uniform transverse coordinate in this interval and at every stopping interval choose one of the two child points by an independent fair bit. Conditional on the previous intervals and choices, the same transverse coordinate is uniform on the current interval. This holds since each stopping rule is constant on its selected interval. Thus (9) holds conditionally at every generation.

Write $B=2^n,\ k=\lfloor\delta n\rfloor$, and run for $k$ generations. With probability $1-O_\delta(1/n)$ the sum of the successive depths $K_1+\cdots+K_k$ is at most $n$. Indeed the sum of their conditional means is at most $4k$ and the martingale of centered lengths has variance $O(k)$ by (9). Apply Chebyshev's inequality using $4\delta<1$.

Retain only this event and normalize. On it the stopping intervals have all been selected using at most the first $n$ dyadic digits of the uniform coordinate relative to the original interval. Finally use (5) as after (11) to move to the mark of the corresponding depth-$n$ interval. This gives a finite probability in $W$ within $O(R)$ of $P$. Before normalization an interval of length $R/B$ contains at most two possible final marks, each with mass at most $1/B$. For a fixed final mark, two different surviving sequences of the $k$ fair bits yield heights separated by at least $(F-2D-1)R/B$ by (11). Indeed at the first differing bit, the common uniform coordinate has selected the same stopping interval on both paths. Therefore a vertical interval of length $R/B$ allows only $O(1)$ such sequences, each of joint mass at most $B^{-1}2^{-k}$ before normalization. The normalization factor is bounded, proving (6).

## 4. Combining the two constructions on successive scales

Fix $0\le\delta<1/4$, and set
$$
 \theta=\frac{d}{1+d-2\delta},\quad
 \alpha=\frac{d(1-\delta)}{1+d-2\delta}.
$$
We claim that for any $\eta_0>0$, any $P\in W$ and all sufficiently large $L$, there is a probability $\mu$ on $W$ within distance $C_* L$ of $P$ with
$$
 \mu\{z\in I,\ t\in J\}
 \ll_{\delta,\eta_0} L^{\eta_0}
       (T/L)^{1+\alpha}(r/T)^{2\alpha},
 \qquad 1\le r=|I|\le T=|J|\le L .
 \tag{12}
$$
Here $C_*$ can be fixed independent of $\delta,\eta_0$. For a neighborhood of radius $cL$ with fixed small $c>0$, start with scale $cL/C_*$ instead. This affects only the constants in (12), by enlarging intervals or using the trivial probability bound when necessary.

At scale $R$ about any point, consider the following two choices of finite probabilities with a common large power of two $B$.

* Construction A uses equal mass on the separated points in (3). In the coordinates $(z,t)$ the separation is still $\gg R/B$. A square of side $R/B$ has mass $O(B^{-\gamma})$ and a strip of $z$-width $R/B$ has mass $O(B^{-d})$, since the support has diameter $O(R)$.
* Construction B uses (6), or the single choice of §2 if $\delta=0$. The corresponding bounds are $O(B^{-1-\delta})$ and $O(B^{-1})$.

In both cases the estimates apply with a fixed enlargement of the indicated widths by changing only the constants. Start at $P$ with $R_0=L$, choose the next point with the indicated probability at the current location and scale $R_j=L B^{-j}$, and decrease the scale by the factor $B$. Stop after the first $k$ steps with $R_k\le1$. At step $j$, starting at $j=0$, take construction B if $\lfloor(j+1)\theta\rfloor>\lfloor j\theta\rfloor$, and A otherwise. In every consecutive run of steps the number of choices B equals $\theta$ times the run length up to a bounded error.

All later locations after the step at scale $R_j$ are within $O(R_{j+1})$ of its chosen point by a geometric series. Consequently, to end in a fixed rectangle of sides $r,T$ as in (12), each step with $R_{j+1}\ge T$ must land in a fixed square of side $O(R_{j+1})$, and each step with $r\le R_{j+1}<T$ must land in a fixed strip of width $O(R_{j+1})$ in $z$. This remains necessary after every previous history. The averaged exponents in the two bounds are respectively
$$
 (1-\theta)\gamma+\theta(1+\delta)=1+\alpha,\qquad
 (1-\theta)d+\theta=2\alpha.
$$
Multiply the conditional bounds. The two run lengths are $\log_B(L/T)+O(1)$ and $\log_B(T/r)+O(1)$, respectively. Rounding costs a fixed power of $B$. The constants per step contribute at most $C^k$ with $C$ independent of $B$ for large $B$. Choose $B$ sufficiently large in terms of $\delta,\eta_0$ to absorb this in $O_{\delta,\eta_0}(L^{\eta_0})$. This proves (12). In particular on the scales of a binomial excursion,
$$
 \mu\{z\in I,\ t\in J\}
 \ll_{\delta,\eta_0} T L^{-1-\alpha+\eta_0},
 \qquad |I|=\sqrt T,\quad |J|=T,\quad 1\le T\le L .
 \tag{13}
$$

## 5. Application to the white phase lattice

Return to the range of SC §2, with $b$ any positive odd integer, $u_0=\lfloor m/2\rfloor,\ M=\lfloor\sqrt m\rfloor,\ L=\lfloor\epsilon_0\sqrt m\rfloor$ for a sufficiently small fixed $\epsilon_0>0$. The cells are $[\gamma u,\gamma(u+1)]\times[-t,1-t]$, for $u_0\le u<u_0+M,\ 1\le t\le L$. A cell is black if $\|3^u b/2^t\|\le2^{-8}$, white otherwise. Here $\|\cdot\|$ is distance to the nearest integer. For (12) the point $P$ must have room for all the local constructions, and the boundary of a packed triangle must be allowed as a source of mass.

With the same $(v,c,d_i)$ as in SC §2.1, where $d_i$ is denoted there by $d$, use the slightly enlarged triangles
$$
 x\ge\gamma v-1/4,\quad y\ge-d_i-1/4,\quad
 x+y\le\gamma v-\log_2|c|-3 .
 \tag{14}
$$
Every closed black cell is in the interior of one of them by SC (9). The disjointness proof there still applies. At a common point the two bounds on the integer representatives are now $2^{e-5/2}$ instead of $2^{e-4}$, still strictly less than $2^{e-1}$. All triangles lie in the vertical range $[-L-1,0]$ and have sides at most $L+1$.

Use SC (3) on the cell rectangle extended down to $y=-L-1$, taking $\epsilon_0$ small enough for the aspect ratio. For a sufficiently small absolute $\rho>0$ there is a point $P$ outside the triangles at distance at least $\rho L$ from every side of the original rectangle. Otherwise its complement in the extended rectangle would be covered by $O((M+L)/(\rho L))$ squares of side $O(\rho L)$ along the boundary, of total cost $O((M+L)(\rho L)^{\gamma-1})$. This contradicts SC (3) for small fixed $\rho$ and large $L$.

Use (12) about $P$ in a sufficiently small neighborhood, accounting for the fixed linear coordinate change. The resulting probability is supported in the original rectangle and only in white cells by (14). Assign each point of its support to one containing cell, breaking ties arbitrarily. Multiply these masses by a sufficiently small constant times $L^{1+\alpha-\eta_0}$ to obtain weights $w(u,t)$, extended by zero off the lattice range. By (13) and the bounded size of a cell they satisfy
$$
 \begin{split}
 &0\le w(u,t)\le1,\qquad \sum_{u,t}w(u,t)\gg_{\delta,\eta_0} L^{1+\alpha-\eta_0},\\
 &\sum_{\substack{\gamma(u-t/2)\in I\\ t\in J}}w(u,t)
 \ll_{\delta,\eta_0} T
 \qquad(|I|=\sqrt T,\ |J|=T,\ 1\le T\le L).
 \end{split}
 \tag{15}
$$
Indeed in both coordinates the representative differs by $O(1)$ from any point in its cell, and a bounded enlargement can be covered by a bounded number of translates of the original rectangle.

## 6. The count discrepancy

We recall the part of SC that uses the weights. Let $U$ have law $\operatorname{Bin}(m,1/2)$, independent of the fair binary digits of $x$, and use the shift $a=3^U b$. Set $h=\lceil10\log_2(L+2)\rceil$. Assume $0<\eta_0<\alpha$. By the binomial lower bound as in SC (15),
$$
 \mathbb E\sum_{0\le t\le L-h} w(U+u_t(x),t+h)
 \gg_{\delta,\eta_0} L^{\alpha-\eta_0}.
 \tag{16}
$$
In detail, conditional on $x$ every exponent in the indicated range has probability $\gg1/M$ of equaling $U+u_t(x)$ at each $t$. Here $M\asymp L$, and at most $Mh=o(L^{1+\alpha-\eta_0})$ weight is lost to the first $h$ rows.

Condition now on $U$. Let $J_t=|u_t(x+a)-u_t(x)|$. For zero gap the upper bound in SC §4 is $h g_L(a)+O(L^2 2^{-h})$. It uses only support on white cells and the individual weight bound. For the positive gaps we use the excursion argument of SC §3.1. At ages in $[T,2T)$ after a departure, the probability of survival to age $\lfloor T/2\rfloor$ is $O(T^{-1/2})$. Conditional on the full history at this age, say at time $i$, drop the requirement of later survival. Each remaining point probability for the first branch at time $t$ is bounded by
$$
 C T^{-1/2}\exp\big(-c(u_t-u_i-(t-i)/2)^2/T\big),
$$
with the proposed value of $u_t$ in the bound. Split into strips of width $\sqrt T$ in $\gamma(U+u_t-(t+h)/2)$ about the center $\gamma(U+u_i-(i+h)/2)$. Each strip carries mass $O(T)$ in the time range by (15). Summing the Gaussian bounds gives $O(\sqrt T)$, uniformly in the center. Including survival to age $\lfloor T/2\rfloor$ gives $O(1)$ per dyadic age range per departure. Age zero also costs at most one. Since the expected number of departures is $g_L(a)$ by SC (10), the entire sum in (16) is at most
$$
 O_{\delta,\eta_0}\big((1+\log L)\,\mathbb E_U g_L(3^U b)+L^2 2^{-h}\big).
$$
It follows uniformly in $b$ that
$$
 \mathbb E_U g_L(3^U b)
 \gg_{\delta,\eta_0} L^{\alpha-\eta_0}/\log L.
 \tag{17}
$$

For any $q<\alpha/2$, choose $\eta_0$ small enough that (17) is $\gg_q m^q$. Apply the disjoint-interval argument of SC §5 with this value of $q$ in place of its original one. That argument uses only the bound $\mathbb E_U g_L(3^U b)\gg m^q$ for large $m$, the scale $L=\lfloor\epsilon_0\sqrt m\rfloor$, and $0<q\le1/2$. This proves (1) for $0<q<\alpha/2$, and smaller nonpositive exponents follow at once. At $\delta=0$ the threshold is $d/(2\gamma)$. As $\delta$ increases to $1/4$, the threshold increases to $3d/(4+8d)$, as claimed. $\square$

The argument does not reach the threshold itself. The loss comes from the choice of finite blocks in §4, the trimming of unusually long branching histories and the logarithmic sum over age ranges. The proof does not give a lower bound of order $\sqrt{\log(a+1)}$ at all shifts.

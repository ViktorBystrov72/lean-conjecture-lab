# Phase content and the Collatz count metric at every integer shift

16 December 2026 · Research manuscript

Let $T(2x)=x,\ T(2x+1)=3x+2$, and let $u_n(x)$ count odd inputs before shortcut time $n$. Define
$$
 g_n(a)=2^{-n}\sum_{x=0}^{2^n-1}|u_n(x+a)-u_n(x)|,\qquad
 \gamma=\log_2 3,\qquad q=\frac{\gamma-1}{4}.
$$
The sum uses $T(0)=0$. In particular $q>1/8$ since $3^2>2^3$.

**Theorem.** For every integer $a\ge1$,
$$
 \boxed{\displaystyle
 g_n(a)\gg (\log(a+1))^{q}
 \qquad\text{if } n\ge \lceil4\log_2(a+1)\rceil .}
 \tag{1}
$$
The implied constant is absolute. The proof concerns only finite parity words and needs no hypothesis on eventual convergence.

Here is the application to first visits. Write $d(x)$ for the number of odd inputs before the first hit of 1 when it exists. By [Prefix error](prefix-error.md), abbreviated PE, (11) and §5.4, there are absolute $\eta,c>0$ such that for uniform $x\in[2^N,2^{N+1})$, all sufficiently large $N$, and every $1\le a\le2^{\eta N}$,
$$
 \Pr\{x,x+a\to1,\ |d(x+a)-d(x)|\ge c\sqrt N\}
 \gg \frac{(\log(a+1))^q}{\sqrt N}.
 \tag{2}
$$
The same event forces discrepancies of order at least $\sqrt N$ for the two first-arrival times, up to an exponentially small octave boundary error. This last inference uses the analytic inputs of PE. The estimate (1) is elementary. The upper bound for the limit metric $g(a)=\lim_n g_n(a)$ in PE is $O(\sqrt{\log(a+1)})$. Whether that order holds from below for every shift remains open here.

**Provenance.** The argument builds on the two-branch walk in [Synchronization](synchronization.md) and PE. The phase triangles, simultaneous deformation and segmentation of the time axis were developed with the companion manuscript *A power lower bound for the Collatz count metric at every shift*. The use of small-phase triangles is related to T. Tao, [*Almost all orbits of the Collatz map attain almost bounded values*](https://doi.org/10.1017/fmp.2022.8), §7. Here the denominator is a power of two. We prove an estimate for arbitrary square covers of the remaining phase set and apply it along an excursion of the count gap. We include all details of (1). The manuscript has not been refereed or formally verified.

## 1. A content estimate for the complement of a triangle packing

Let $B=[0,W]\times[0,L]$, $L>0$, $W\ge C L$ for a sufficiently large absolute constant $C$. Take a finite family of triangles with disjoint interiors,
$$
 T_i=(X_i,Y_i)+\{(x,y):x,y\ge0,\ x+y\le h_i\},\qquad 0<h_i\le L.
$$
Assume each meets $B$ and lies in its vertical range $0\le y\le L$. For any finite cover of $B\setminus\bigcup_i T_i$ up to area zero by axis-parallel squares of sides $r_j>0$,
$$
 \boxed{\displaystyle \sum_j r_j^\gamma\gg W L^{\gamma-1}.}
 \tag{3}
$$
The constants are independent of the number and sizes of the triangles and squares.

### 1.1. Moving the diagonal

For a common parameter $\delta\ge0$, replace each triangle in its own coordinates by
$$
 H_h(\delta)=\{(x,y):0\le x,y\le h,\quad
                 \delta\le x+y\le h+\delta\}.
$$
Write $H_i(\delta)$ for its translate to the $i$-th anchor. These sets have disjoint interiors. If two bounding squares have overlapping interiors, their anchors must be ordered coordinatewise. Otherwise the coordinatewise maximum of the two anchors satisfies both strict upper bounds on the sums, and a small displacement into the positive quadrant gives an interior overlap of the triangles. In the ordered case, say $(X_i,Y_i)\le(X_j,Y_j)$, disjointness forces $X_i+Y_i+h_i\le X_j+Y_j$. Adding the same $\delta$ preserves the separation of the upper sum bound for $i$ from the lower one for $j$.

Let $f_h(\delta)=|H_h(\delta)|-h^2/2$, with area denoted by $|\cdot|$. Directly
$$
 f_h(\delta)=
 \begin{cases}
 h\delta-\delta^2,&0\le\delta\le h,\\
 (2h-\delta)^2/2-h^2/2,&h\le\delta\le2h,\\
 -h^2/2,&\delta\ge2h .
 \end{cases}
$$
For $1<p<2$, two integrations by parts give
$$
 \int_0^\infty f_h(\delta)\delta^{p-3}\,d\delta
 =\frac{h^p(3-2^p)}{p(p-1)(2-p)}.
 \tag{4}
$$
Indeed $f_h$ is continuously differentiable, $f_h(0)=0$, and its second derivative is successively $-2,1,0$. The boundary terms vanish. In particular the integral is zero at $p=\gamma$. For $h\le L$ it follows that
$$
 \int_0^{2L} f_h(\delta)\delta^{\gamma-3}\,d\delta
 =\frac{h^2(2L)^{\gamma-2}}{2(2-\gamma)}.
 \tag{5}
$$

### 1.2. Cost of a hole in the packing

Consider one square $S$ of side $r>0$. Retain any subfamily in which no triangle is contained in $S$. For these indices put
$$
 P_S(\delta)=\sum_i |(H_i(\delta)\setminus T_i)\cap S|.
$$
We claim
$$
 P_S(\delta)\ll
 \begin{cases}
 \delta r(1+\log(r/\delta)),&0<\delta<r,\\
 r^2,&\delta\ge r .
 \end{cases}
 \tag{6}
$$
The second estimate follows from disjointness. In the first range, a contributing triangle has $h_i\ge\delta/2$, and the added part lies in a diagonal strip of sum width $\delta$ along the original hypotenuse.

For $h_i\ge r$, some point of $T_i$ lies within distance $\delta$ of $S$ in the maximum norm. This follows by reducing one or both coordinates of a point in the added strip until their sum is $h_i$. The homothetic copy of $T_i$ about that point of $T_i$ with ratio $r/h_i$ lies in $T_i$ by convexity and in the $2r$-neighborhood of $S$. Its area is $r^2/2$. There are $O(1)$ such triangles in total and each contributes at most $\delta r$, by vertical slices of the strip.

For $\delta/2\le h_i<r$ group the sides into intervals $s/2<h_i\le s$ with $s=r,r/2,\ldots$. The entire bounding square lies within distance $s$ of the boundary of $S$, since it meets $S$ and contains a point outside $S$. Disjointness and the area of this boundary neighborhood give $O(r/s)$ triangles in this group. Each contributes at most $\delta s$ by the strip estimate. This proves (6). In particular
$$
 \int_0^{2L}P_S(\delta)\delta^{\gamma-3}\,d\delta\ll r^\gamma,
 \tag{7}
$$
since $1<\gamma<2$. The conditional exclusion of triangles wholly inside the hole is essential for this estimate.

### 1.3. Arbitrary covers

Adjoin to the given cover two squares of side $L$, one on each side of $B$, covering the strips $[-L,0]\times[0,L]$ and $[W,W+L]\times[0,L]$. The enlarged rectangle now contains every bounding square. Discard every triangle contained in any single covering square, with this choice fixed throughout the deformation. Let $I$ denote the remaining family and $K$ the sum of the $\gamma$-powers of **all** the covering sides including the two added ones.

The part of $B$ uncovered by $I$ has area at most $L^{2-\gamma}K$, because a square of side $r$ meets $B$ in area at most $\min(r^2,Lr)\le L^{2-\gamma} r^\gamma$. Thus either $K\ge WL^{\gamma-1}/2$, or $\sum_{i\in I} h_i^2\ge WL$. In the second case, for every $\delta>0$,
$$
 \sum_{i\in I} f_{h_i}(\delta)\le\sum_S P_S(\delta).
$$
Indeed the difference between the indicator of the new union and the indicator of the old union can be positive only in the covering squares, up to a null set. This uses both the strips and the containment of every discarded triangle in a covering square. Integrate against $\delta^{\gamma-3}$ over $(0,2L)$. Equations (5) and (7) yield $K\gg W L^{\gamma-1}$. In either case we can subtract $2L^\gamma$ by choosing $C$ sufficiently large in $W\ge CL$. This proves (3).


## 2. White phases and finite weights

Let $b$ be any positive odd integer, $u_0\ge0$, and $M,L\ge1$ integers with $M\ge C L$, increasing the absolute $C$ if necessary. In the range
$$
 u_0\le u<u_0+M,\qquad 1\le t\le L
$$
call the lattice point $(u,t)$ white if $\|3^u b/2^t\|>2^{-8}$, black otherwise. Here $\|\cdot\|$ denotes distance to the nearest integer. We claim there are weights $0\le w(u,t)\le1$, supported on the white points of this range, such that
$$
 \sum_{u,t} w(u,t)\gg ML^{\gamma-1},\qquad
 \sum_{(u,t)\in S} w(u,t)\ll r^\gamma
 \quad\text{for every axis-parallel square }S\text{ of side }r\ge1.
 \tag{8}
$$

### 2.1. Black cells

Associate the cell $[\gamma u,\gamma(u+1)]\times[-t,1-t]$ to each lattice point. In a black cell let $r_0$ be the centered residue of $3^u b$ modulo $2^t$. It is an odd nonzero integer with $|r_0|\le2^{t-8}$. Set
$$
 v=u-v_3(r_0),\qquad c=r_0/3^{v_3(r_0)},\qquad
 d=\min(L,v_2(3^v b-c)).
$$
Negative exponents are allowed in rationals with odd denominator, and $v_2(0)=\infty$. Since $3\nmid c$ and $3^v b\equiv c\bmod 2^t$, we have $d\ge t$. The whole cell lies in
$$
 x\ge\gamma v,\quad y\ge-d,\quad
 x+y\le\gamma v-\log_2|c|-4 .
 \tag{9}
$$
Indeed $x+y\le\gamma u-t+\gamma+1$ and $\log_2|c|+\gamma(u-v)\le t-8$. The triangle has side $d-\log_2|c|-4\le L$ and lies in $-L\le y\le0$.

Use one such triangle per distinct pair $(v,c)$. Two distinct triangles cannot meet. At a common point, put $z=\max(v,v')$, $e=\min(d,d')$. Then $x+y\ge\gamma z-e$. Both integers $3^{z-v}c$ and $3^{z-v'}c'$ are congruent to $3^z b\bmod2^e$, and by the sum bounds both have magnitude at most $2^{e-4}$. They coincide. Comparing their ternary valuations gives $v=v'$, hence $c=c'$.

### 2.2. From square covers to weights

Any cover of the white lattice points by axis-parallel squares of sides $s_j\ge1$ gives a cover of the white cells by squares of sides $O(s_j)$ after scaling and enlarging. These cover the complement of (9) in the rectangle of cells. By (3) with $W=\gamma M$ and translation, every such cover has $\sum_j s_j^\gamma\gg ML^{\gamma-1}$.

For completeness take one large half-open dyadic square containing the lattice range, subdivide it successively down to side one, and give a unit square capacity one or zero according as it contains a white point of the range or not. For a larger square of side $s$ take the smaller of $s^\gamma$ and the sum of its four child capacities. Induction shows that the root capacity is the minimum covering cost using nodes of the tree, so it is $\gg ML^{\gamma-1}$. Send this much mass down the tree, distributing at each node among its children up to their capacities. The leaves give weights in $[0,1]$. A general square of side $r\ge1$ meets at most a bounded number of tree squares at the first dyadic side $\ge r$, or we use the root if its side is smaller than $r$. This proves (8). Extend $w$ by zero elsewhere.

## 3. Excursions of the count gap

Use fair binary digits of $x$ from low to high, and an integer shift $a$ fixed before revealing any digits. All estimates may use a finite string longer than the horizons in question. Write $\mathcal F_t$ for the first $t$ digits and put
$$
 G_t=u_t(x+a)-u_t(x),\quad J_t=|G_t|,\qquad
 Z_t(y)=T^t y-3^{u_t(y)}2^{-t}y .
$$
At time $t$, conditional on the history, the two positions have the form $X+3^r z,\ Y+3^{r'}z$, with $r,r'$ the two counts, $X,Y$ fixed and $z$ the common remaining digits. Carries from $a$ are included in $Y$. If $X,Y$ have opposite parity the step is active, with $G$ moving by a fair sign. Otherwise it is inactive and $G$ stays fixed. The type is predictable. Each branch individually has independent fair parity bits after every history, by its odd affine coefficient.

Call an active step from $G_t=0$ a departure, and write $R_n$ for the number of departures among steps $0,\ldots,n-1$. The conditional drift of $J_t$ is exactly the departure indicator. Therefore
$$
 \mathbb E R_n=g_n(a).
 \tag{10}
$$
The subsequent positive values of $J$ up to its next hit of zero form an excursion. Conditional on the history just after any departure, the probability that the excursion lasts at least $s$ positive observations is
$$
 \ll (s+1)^{-1/2}\qquad(s\ge1).
 \tag{11}
$$

To see this, when $J=j>0$ order the offsets so that the smaller count comes first, say with offsets $X,Y$. The step is inactive if $B=Y-3^j X$ is even. In an inactive step $B$ becomes $B/2$ or $(3B+1-3^j)/2$ with equal probabilities. The valuation capped at $\delta_j=v_2(3^j-1)$ decreases by one when positive and below the cap, and decreases with probability $1/2$ at the cap. The expected number of actual steps through the next active move is at most $2+\delta_j$. Since $\delta_j=1$ for odd $j$, and $2+v_2(j)$ for even $j$ by repeated difference of squares, $\sum_{j\le H}(2+\delta_j)\ll H$.

Starting at gap one, stop the active walk at $0$ or $H\ge2$. It is a simple symmetric walk. The probability of the upper exit is $1/H$, and the expected visits to $j\in(0,H)$ are $2(H-j)/H\le2$, from the elementary recurrence for the killed walk. Thus the mean number of actual steps to either exit is $O(H)$. Using $H=\max(2,\lceil\sqrt s\rceil)$, Markov's inequality and the bound for the upper exit give (11). One may extend the fair string indefinitely for this estimate of a finite event. Summing (11) over possible ages and conditioning at departures yields
$$
 \sum_{t<n}\Pr(J_t>0)\ll\sqrt n\,g_n(a).
 \tag{12}
$$

### 3.1. Cost of sampling a weight along one excursion

Let $w$ satisfy the upper bounds in (8), let $h,k$ be any fixed integers and keep the initial shift fixed. We claim
$$
 \mathbb E\sum_{\substack{0\le t<L\\J_t>0}}
 w(k+u_t(x),t+h)
 \ll L^{(\gamma-1)/2}g_L(a).
 \tag{13}
$$
Condition just after a departure, at time $j$ with $J_j=1$. At age $s=t-j=0$ the cost is at most one. Group the positive ages into $T\le s<2T$ for dyadic $T\le L$. For a given group, by (11) the probability of still being in this excursion at time $i=j+\lfloor T/2\rfloor$ is $O(T^{-1/2})$, conditional on the history at $j$.

On survival, condition on the full history at $i$. Drop the requirement of survival beyond $i$ for an upper bound by positivity. For each $t=j+s$ in the group, the increment $u_t-u_i$ then has the ordinary $\operatorname{Bin}(t-i,1/2)$ law. Its mass at $v$ is at most
$$
 C T^{-1/2}\exp\big(-c(v-(t-i)/2)^2/T\big)
$$
by the binomial point estimate, since $T/2\le t-i\le2T$. This estimate follows from the central binomial bound and the successive ratios of the probabilities away from the center.

In the $(u,t+h)$ plane take strips
$$
 l\sqrt T\le u-(k+u_i+(t-i)/2)<(l+1)\sqrt T,\qquad l\in\mathbb Z,
$$
restricted to the group of times under consideration. Each is covered by $O(\sqrt T)$ squares of side $O(\sqrt T)$, by splitting the time range into pieces of length at most $\sqrt T$. Its total weight is $O(T^{(1+\gamma)/2})$ by (8). Multiplication by the point bound and summation over $l$ give $O(T^{\gamma/2})$ conditional on the history at $i$. This uses $\sum_l e^{-c(|l|-1)_+^2}<\infty$ and is uniform in the random center $u_i$. Including the cost of survival to $i$, the group costs $O(T^{(\gamma-1)/2})$ conditional on the history at $j$. The dyadic series up to $L$ has sum $O(L^{(\gamma-1)/2})$. Sum over the departure events and use (10) to prove (13).


## 4. Random exponents of three

Let $U\sim\operatorname{Bin}(m,1/2)$ be independent of the fresh binary digits. There is a fixed $\epsilon>0$ such that for any odd $b\ge1$ and all large $m$, with $L=\lfloor\epsilon\sqrt m\rfloor$,
$$
 \boxed{\displaystyle
 \mathbb E_U g_L(3^U b)\gg L^{(\gamma-1)/2}\gg m^q .}
 \tag{14}
$$
Take $u_0=\lfloor m/2\rfloor$, $M=\lfloor\sqrt m\rfloor$, and choose $\epsilon$ so small that the aspect ratio in §2 holds. Take the weights of (8) for $b,u_0,M,L$. Let $h=\lceil 10\log_2(L+2)\rceil$. For large $L$, $1\le h<L$. Since there are at most $Mh$ units of weight at times less than $h$,
$$
 \mathbb E\sum_{0\le t\le L-h} w(U+u_t(x),t+h)\gg L^{\gamma-1}.
 \tag{15}
$$
In fact, conditional on $x$, for every exponent $u$ in the chosen range the probability of $U=u-u_t(x)$ is $\gg1/M$, since $0\le u_t(x)\le L$ and the indicated integer is within $2\sqrt m$ of $m/2$. This is the central lower bound for the binomial probabilities by Stirling's formula. The lost weight $Mh$ is $o(ML^{\gamma-1})$.

For the upper bound fix $U$ and write $a=3^U b$. The terms with $J_t>0$ cost $O(L^{(\gamma-1)/2}g_L(a))$ by (13). If $J_t=0$, let
$$
 D_t=T^t(x+a)-T^t x
     =3^{u_t(x)}a2^{-t}+Z_t(x+a)-Z_t(x).
$$
When there is no departure among steps $t,\ldots,t+h-1$, the counts remain equal and the two parities agree throughout those $h$ steps. Then $2^h\mid D_t$, since the difference is multiplied by an odd number and divided by $2^h$. Consequently
$$
 \left\|3^{U+u_t(x)}b/2^{t+h}\right\|
 \le 2^{-h}\big(Z_t(x+a)+Z_t(x)\big).
$$
Each correction is nonnegative and has mean $t/4$, because a branch with new parity $p$ updates it to $3^p Z/2+p/2$ and $p$ is fair conditional on the earlier digits. Thus the expected cost of the white terms at zero gap is at most
$$
 h\,g_L(a)+O(L^2 2^{-h}).
$$
Indeed a departure can be charged by at most $h$ preceding times, counting its own step, and Markov's inequality controls the other white terms. Since $h=O(L^{(\gamma-1)/2})$, averaging the two bounds in $U$ and comparing with (15) gives (14).

## 5. Disjoint time intervals for an arbitrary shift

Fix a large positive integer $a$, put $A=\log_2 a$, $n_0=\lfloor A/4\rfloor$, $n_1=\lceil4\log_2(a+1)\rceil$. Whenever $j<n_0$ and $G_j=0$, the integer $D_j=T^j(x+a)-T^j x$ is determined by $\mathcal F_j$, since the common affine term in the remaining digits cancels. As $0\le Z_j\le(3/2)^j-1$,
$$
 1\le a2^{-j}-((3/2)^j-1)\le D_j\le (a+1)(3/2)^j\le2^{2A}.
 \tag{16}
$$
These bounds hold for all sufficiently large $A$.

Set $m=v_2(D_j)$, a known integer in $[0,2A]$. The next $m$ steps have equal parities followed by an active step. At their end the new shift is
$$
 D_{j+m}=3^U b,\qquad b=D_j/2^m\ \text{odd},\qquad
 U\sim\operatorname{Bin}(m,1/2)\quad\text{given }\mathcal F_j .
 \tag{17}
$$
Indeed the common parity word is uniform. Conditional even on the entire history to $j+m$, the first position is uniform at all needed binary levels by its odd coefficient of the fresh digits. The other is obtained by adding $D_{j+m}$. These facts apply at any bounded stopping time by conditioning on each finite history.

Starting at $j=0$, while $j<n_0$ do the following.

* If $J_j>0$, leave step $j$ uncovered and advance by one.
* If $J_j=0$, select the entire interval of $m+L(m)$ steps beginning at $j$ and advance to its end. Here $L(m)=\lfloor\epsilon\sqrt m\rfloor$ for all $m$ large enough for (14), and $L(m)=1$ for the remaining bounded values.

All selected intervals are disjoint and lie before $n_1$ for large $A$, by (16). At each selection the length is already known. The expected number of departures in that interval conditional on its starting history is at least $c(m+L(m))^q$ by (14) and (17). For the bounded values of $m$ the one step following the wait is necessarily a departure, so the same conclusion holds after reducing $c$. Write $B_*$ for the total selected length and $s_i$ for the selected lengths. Summing conditional expectations over the possible starting times gives
$$
 g_{n_1}(a)\ge c\,\mathbb E\sum_i s_i^q
 \ge c\,\mathbb E B_*^q .
 \tag{18}
$$
The second inequality uses $0<q<1$. By (12),
$$
 \mathbb E B_*\ge n_0-\sum_{j<n_0}\Pr(J_j>0)
 \ge n_0-C'\sqrt{n_0}\,g_{n_0}(a).
$$
If the subtracted term is at least $n_0/2$, then already $g_{n_1}(a)\gg\sqrt{n_0}$. Otherwise $\mathbb E B_*\ge n_0/2$, and $B_*\le n_1$ gives $\mathbb E B_*^q\ge n_1^{q-1}\mathbb E B_*\gg A^q$. This gives (1) by (18) and monotonicity in $n$. For bounded $a$ the first active step is at $v_2(a)$ and is a departure, which suffices after decreasing the absolute constant. $\square$

The exponent $q$ uses two different square-root scales. An initial wait of length $m$ gives a binomial exponent range of width $\asymp\sqrt m$, which bounds the height of the phase rectangle used in (14). Inside a time range of length $T$, an excursion samples a strip of transverse width $O(\sqrt T)$ with Gaussian decay beyond it. The proof uses only an isotropic square bound on its mass. Better control of such tilted strips, or a way to use times far beyond $\sqrt m$ uniformly in the odd factor $b$, could improve this exponent.

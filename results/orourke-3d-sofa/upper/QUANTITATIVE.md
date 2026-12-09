# An explicit deficit at the first turn

For every $M\ge2+\sqrt2$, including the endpoint by closedness as shown in [the companion proof](README.md),

$$
V^*(K_M)\le 2\sqrt2-10^{-18}.
$$

The proof works also in the single-turn corridor. The small deficit makes the improvement mainly qualitative. We give conservative constants to make all estimates reproducible. This note uses no numerical optimization and no discretization of the passage.

## 1. The projected strip is nearly extremal

Use $L,X,Y,T,E,w$ from the critical-pose argument in the companion proof. Assume $|E|>2\sqrt2-\varepsilon$, where $\varepsilon=10^{-18}$. Orient $w$ so $w_y=1/\sqrt2$. Both $|T\cap X|$ and $|T\cap Y|$ exceed $\sqrt2-\varepsilon$ since each is at most $\sqrt2$ and together they cover $E$.

Write $w=(s a,1/\sqrt2,b)$ with $a\ge0$ and $s\in\{-1,1\}$. The tube bound for $X$ gives
$$
\varepsilon > \sqrt2 - (1/2+b^2)^{-1/2}
=\frac{2\sqrt2\,b^2}{\sqrt{1+2b^2}(1+\sqrt{1+2b^2})}\ge b^2/2 .
$$
Here $b^2\le1/2$. Put $w_0=(s/\sqrt2,1/\sqrt2,0)$. Since $1/\sqrt2-a=b^2/(1/\sqrt2+a)\le\sqrt2\,b^2$, we have $|w-w_0|<4\sqrt\varepsilon$. The unit vectors $n=\sqrt2(w\times e_y)$ and $n_0=s e_z$ differ by less than $6\sqrt\varepsilon$. Hence $m=n\times w$ and $m_0=n_0\times w_0=(-s,1,0)/\sqrt2$ differ by less than $10\sqrt\varepsilon$.

We also need control of roll about the tube axis. Take the two unit side directions of the cross-section of $T$. Let $\kappa\ge\sigma$ be the absolute components of $m$ in those directions and set $I=1/\kappa-\sigma/(3\kappa^2)$. Tomar's chord integral and Cauchy–Schwarz calculation for $T,Y$ give $|T\cap Y|\le\sqrt2\sqrt I$ (the chord integral for $Y$ is at most one). Thus $1-I<2\varepsilon$. As $\kappa^2+\sigma^2=1$,
$$
1-I=\frac{\sigma}{3\kappa^2}
       \left(1-\frac{3\kappa\sigma}{1+\kappa}\right)\ge\sigma/30 .
$$
Indeed $\kappa\ge1/\sqrt2>7/10$ and $3\kappa\sigma\le3/2$, so the factor in parentheses exceeds $1/10$. Pick the unit side vector $f$ whose signed direction makes $m\cdot f=\kappa$. We have $|f-m|^2=2(1-\kappa)\le2\sigma^2$, whence $|f-m|\le2\sigma<120\varepsilon$ and $|f-m_0|<20\sqrt\varepsilon$.

The body is contained in $[-6,6]^3$. Indeed there is $q\in E\cap[0,1]^3$, and points of $E\cap Y$ have height at most $3+\sqrt2$. For $p\in E\cap X$ the decomposition in the companion proof gives $|p-q|\le\sqrt2(1+\sqrt2)+\sqrt2$, hence $|p_i|\le3+2\sqrt2<6$. Therefore the diameter of $E$ is at most $12\sqrt3<21$. Its width in the $f$ direction is at most one because $f$ is a tube cross-section side vector. The oscillation of $\ell=y-sx=\sqrt2\,m_0\cdot p$ on $E$ is at most
$$
\sqrt2\,(1+21\cdot20\sqrt\varepsilon)<\sqrt2+\tau,\qquad \tau=10^{-6}.
$$
Let $a_0=\min_{E}\ell$, $W=\sqrt2+\tau$, $b_0=a_0+W$. The body lies in the lifted planar strip $a_0\le\ell\le b_0$, $0\le z\le1$; denote it by $S$.

## 2. Locating the strip

Put $A=S\cap X$, $B=S\cap Y$, and $r=1/64$. Each of $A,B$ has volume $W$, by horizontal and vertical slicing. Because $E\subset(A\cup B)\cap L$, each of $|A\cap B|$, $|A\setminus L|$, and $|B\setminus L|$ is at most $2W-|E|<2\tau+\varepsilon<3\tau$. Throughout this step all planar sets under discussion have full unit $z$ interval. A rectangle, or a sheared rectangle, with both parameters spanning $r/2$ has area $r^2/4>3\tau$.

* If $s=-1$, we have $\ell=y+x$. In case $b_0>1+r$, take $y\in[0,r/2]$ and $x\in[b_0-y-r/2,b_0-y]$. This set lies in $A$ with $x>1$, which exceeds the allowed volume outside $L$. Thus $b_0\le1+r$. In case $a_0<1-r$, take $x\in[1-r/2,1]$ and $y\in[a_0-x,a_0-x+r/2]$, giving the same contradiction in $B$ with $y<0$. Hence $a_0\ge1-r$, incompatible with $W>2r$.
* We therefore have $s=1$, so $\ell=y-x$. If $a_0<-r$, take $y\in[1-r/2,1]$ and $x\in[y-a_0-r/2,y-a_0]$. This lies in $A$ with $x>1$, again impossible. Thus $a_0\ge-r$ and $b_0\ge W-r>1$. If $a_0\le1-r$, the rectangle $[0,r/2]\times[1-r/2,1]$ belongs to both $A$ and $B$, impossible by the bound on $|A\cap B|$. Consequently $1-r<a_0\le1$; the last inequality uses $E\cap[0,1]^3\ne\varnothing$.

## 3. The inner layers of the boxes lie in the actual tube

We use both pairs of faces of $T$ here. For $s=1$, let $g$ be the unit cross-section side perpendicular to $f$, with the sign chosen so its ideal direction is $e_z$. We may take $g=w\times f$, because $w_0\times m_0=e_z$. Thus $|g-e_z|<24\sqrt\varepsilon$ by the estimates for $w,f$. Membership in $T$ is given by two independent unit intervals for $f\cdot p$ and $g\cdot p$. It suffices to place each coordinate between its minimum and maximum on $E$.

For $p$ in either box $H,J$ of the companion proof write $\ell(p)=y-x$. We have $1+1/8\le\ell(p)\le1+11/8$. Let $a_1=\max_E\ell$. The body in $X\cup Y$, of unit $z$ height, has volume at most $2(a_1-a_0)$ by slicing the two arms. Therefore $a_1>1-r+\sqrt2-\varepsilon/2$, while $a_0\le1$. Each of the two differences $\ell(p)-a_0$ and $a_1-\ell(p)$ exceeds $1/200$: one may use $\sqrt2>7/5$ to check the second margin after subtracting $r=1/64$ and $\varepsilon/2$. For the comparison of $f$ coordinates with the two corresponding extremal points of $E$, replacing $\sqrt2 f$ by $\sqrt2 m_0$ changes a difference by less than $2\cdot20\cdot21\sqrt\varepsilon<1/200$. The bound $21$ holds because the boxes as well as $E$ lie in $[-6,6]^3$. Hence $f\cdot p$ lies between its extremes on $E$.

Write $z_0=\min_E z$, $z_1=\max_E z$. Each horizontal section of $S\cap(X\cup Y)$ has area at most $2W$, whence $|E|\le2W(z_1-z_0)$. Since $2W>1$ and $0\le z_0\le z_1\le1$,
$$
z_0\le1-(z_1-z_0)<2\tau+\varepsilon<3\tau,\qquad
1-z_1<3\tau.
$$
If $p$ is in the layer $4\tau\le z\le1-4\tau$ of either box, both vertical gaps to these extrema exceed $\tau$. Replacing $e_z$ by $g$ changes each comparison by at most $24\cdot21\sqrt\varepsilon<\tau$. Thus $g\cdot p$ is also between its extrema on $E$. This proves that both box layers belong to $T$.

Set $t=10^{-5}$. At each vertex of either box take an inward cube of side $t$ and keep the half with vertical distance between $t/2$ and $t$ from that vertex. Since $4\tau<t/2$, the resulting box lies in the layer just proved to belong to $T$. All of it is in $X\cup Y$. The missing volume in this *actual* tube is
$$
|(T\cap(X\cup Y))\setminus E|\le2\sqrt2-|E|<\varepsilon.
$$
Because $t^3/2>\varepsilon$, each small box contains a witness in $E$ within $2t$ of its vertex.

## 4. A shell no return path can cross

Along the return path to the entrance pose let $h(p)=Rp+v$ be any pose, relative to the critical pose, at
$$
\max(\|R-I\|_{\mathrm{op}},|v|)=1/32 .
$$
Such a pose exists by the intermediate value theorem as in the companion proof. The entire preceding portion of the forward traversal lies in $L$, hence $hE\subseteq L$. The original corners have norm $<4$, so each corner moves by at most $5/32$. The witnesses of corners of $H$ therefore still have negative $x$, and those of corners of $J$ have $y>1$, even allowing $2t$ error. Consequently every moved $H$ corner has $y,z$ in $[-2t,1+2t]$ and every moved $J$ corner has $x$ in this interval.

In each of rows $i=y,z$ of $R$, write $d$ for the norm of the off-diagonal entries. The operator norm bound gives $d\le1/32$ and positive diagonal entry. From the box width formula,
$$
1+4t\ge\operatorname{width}_i(hH)\ge\sqrt{1-d^2}+d/4
   \ge 1-d^2+d/4\ge1+d/8.
$$
Thus $d\le32t$ and the distance of that row from the corresponding identity row is at most $2d\le64t$ (its diagonal defect is at most $d^2$). The first row is the cross product of the last two, so its distance is at most $128t$. The operator norm is bounded by the sum of the three row distances, giving $\|R-I\|_{\rm op}\le256t$.

For each coordinate take moved corners whose original coordinate is 0 and 1, respectively, using $H$ for $y,z$ and $J$ for $x$. Their rotation error is at most $4\cdot256t$; their final coordinates lie in $[-2t,1+2t]$. Therefore $|v_i|\le1026t$, and $|v|<2100t$. Since $2100t<1/32$, both inequalities contradict the defining shell. This excludes every passage of volume greater than $2\sqrt2-10^{-18}$ and proves the claim for its supremum.

The exact decimal comparisons and scalar row bounds are included in [the Lean checks](Isolation.lean). All rotations, tube parameters and times in this proof range continuously.

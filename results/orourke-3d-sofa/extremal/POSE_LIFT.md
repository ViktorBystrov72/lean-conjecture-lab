# When a rotation path can be lifted to poses

For the clear length-four corridor, there is a compact convex body of positive volume and a compact connected set of its feasible poses with the following property. The rotations in the set form a closed arc, but there is no continuous pose path between the two ends of the arc with rotations in a specified open neighborhood of that arc. In fact the full feasible pose space of the body is not locally path connected. On shorter subarcs for this same body, the required middle-axis travel is unbounded as one endpoint approaches the accumulation angle.

A different conclusion holds at a rotation with a strictly protruding pair whose height separation is exactly four. There the normalized middle-axis translation is unique and satisfies a quantitative continuity estimate. Along a rectifiable arc of such rotations, the pose lift is rectifiable with an explicit bound. These results identify two distinct situations in controlling the length of candidate maximizing motions.

## A compact convex footprint with alternating widths

Use the horizontal coordinate plane with coordinates $(x,z)$. Write $n(\phi)=(\cos\phi,\sin\phi)$ and $\tau(\phi)=(-\sin\phi,\cos\phi)$. Define
$$
g(s)=\begin{cases}s^6\sin(1/s)&s\ne0,\\0&s=0,\end{cases}
\qquad
f(\phi)=g(\sin 2\phi),\qquad
h(\phi)=\tfrac12+\tfrac1{1000}f(\phi).
$$
The function $g$ is odd and $C^2$, with $g'(0)=g''(0)=0$. For $s\ne0$,
$$
\begin{aligned}
g'(s)&=6s^5\sin(1/s)-s^4\cos(1/s),\\
g''(s)&=30s^4\sin(1/s)-10s^3\cos(1/s)-s^2\sin(1/s).
\end{aligned}
$$
On $[-1,1]$ these give $|g|\le1$, $|g'|\le7$ and $|g''|\le41$. The chain rule gives $|f''|\le4(41+7)=192$. Hence $h+h''\ge307/1000>0$.

Let $D$ be the intersection of the closed half-planes $v\cdot n(\phi)\le h(\phi)$ over all $\phi$. It contains the closed disk of radius $499/1000$ and is contained in the closed disk of radius $501/1000$. Its support function is exactly $h$. Indeed $p(\phi)=h(\phi)n(\phi)+h'(\phi)\tau(\phi)$ has derivative $(h(\phi)+h''(\phi))\tau(\phi)$. The derivative of $p(\phi)\cdot n(\phi_0)$ has the sign of $\sin(\phi_0-\phi)$. Thus its global maximum is $h(\phi_0)$, attained at $\phi=\phi_0$ modulo $2\pi$. This puts every $p(\phi)$ in $D$ and attains the prescribed support in each direction.

Since $f(\phi+\pi)=f(\phi)$ and $f(\phi+\pi/2)=-f(\phi)$, the widths in perpendicular directions $n(\theta)$ and $n(\theta+\pi/2)$ are
$$
1+f(\theta)/500\qquad\text{and}\qquad 1-f(\theta)/500.
$$
They alternate about one at the angles
$$
\theta_j=\tfrac12\arcsin\!\left(\frac1{(j+1/2)\pi}\right),\qquad j=0,1,2,\ldots .
$$
Here $0<\theta_j\le\theta_0<\pi/4$, $\theta_j\downarrow0$, and $f(\theta_j)$ has the strict sign $(-1)^j$.

Take $B=\{(x,y,z):(x,z)\in D,\ -1/4\le y\le1/4\}$. It is compact and convex, with volume at least $\pi(499/1000)^2/2>0$. The bounds $D\subseteq\overline B_{\mathbb R^2}(0,3/5)$ and $|y|\le1/4$ put it in the radius-$13/20$ ball about the material origin.

## Every rotation on the arc is feasible

Let $R_\theta$ fix the $y$ axis and have horizontal rows $n(\theta)$ and $n(\theta+\pi/2)$. Use the [outer-wall normalization](ORIENTATIONS.md#removing-the-translations), so the maximum world $x$ is one and the minimum world $z$ is zero. Write $t$ for the middle-axis translation.

* If $f(\theta)>0$, the $z$ width is less than one. The choice $t=1/4$ puts the whole body in $x\le1$, $0\le y\le1/2$, $0\le z\le1$, inside the lower elbow.
* If $f(\theta)<0$, the $x$ width is less than one. The choice $t=21/4$ gives $0\le x\le1$, $5\le y\le 11/2$, $z\ge0$, inside the exit.
* If $f(\theta)=0$, both widths are one. Every $t\in[1/4,23/4]$ places the body in the straight square tube along the $y$ axis inside $K_4$.

The graph of normalized feasible poses over $0\le\theta\le\theta_0$ is compact and has a nonempty closed interval over each angle, by the translation test. It is connected. A separation into two disjoint nonempty closed subsets would project to a closed cover of the arc. The projected sets would have to be disjoint, since a fiber meeting both would disconnect that interval. This contradicts connectedness of the arc. In particular this compact connected graph contains the normalized pose with $R_0=I$ and $t=1/4$ and the corresponding pose with $R_{\theta_0}$ and $t=1/4$.

## Small tilts preserve the width inequalities

For a rotation $R$ near the arc, put $w=R e_y$, $d=(w_x,w_z)$ and $k=w_y$. When $k>0$, the horizontal block $P$ of $R$ has $PP^T=I-dd^T$ and $\det P=k$ by orthogonality and the $yy$ cofactor identity. Put
$$
S=I-\frac{dd^T}{1+k},\qquad O=S^{-1}P.
$$
Then $S$ is positive definite, $S^2=I-dd^T$ and $O\in SO(2)$. Consider the open rotation neighborhood $\mathcal U$ where $k>0$, $|d|<1/4$ and the first row of $O$ has argument $\theta\in(-\pi/4,\pi/4)$. This angle is continuous on $\mathcal U$. For $R=R_\theta$ on the arc the polar factor is the horizontal block itself.

Write $r_i$ for row $i$ of $O$ and $\widetilde r_i$ for row $i$ of $P$, for $i=x,z$. Then
$$
|\widetilde r_i-r_i|=\frac{|d_i|\,|d|}{1+k}.
$$
The homogeneous width $w_D(v)=\max_{p,q\in D}v\cdot(p-q)$ satisfies $|w_D(v)-w_D(v')|\le\operatorname{diam}(D)|v-v'|$. The interval factor of $B$ contributes width $|d_i|/2$ in coordinate $i$. Thus
$$
\begin{aligned}
w_i(R B)&=w_D(\widetilde r_i)+|d_i|/2\\
&\ge w_D(r_i)+|d_i|\left(\tfrac12-\frac{\operatorname{diam}(D)|d|}{1+k}\right)\\
&\ge w_D(r_i)+|d_i|/5.
\end{aligned}
$$
The last line uses $\operatorname{diam}(D)\le6/5$, $|d|\le1/4$ and $1+k\ge1$. In particular the lower bound greater than one at every $\theta_j$ holds for the same coordinate at **all** rotations in $\mathcal U$ with that polar angle.

For any feasible translation, an $x$ width greater than one forces some point into $x<0$ because $x\le1$ on the corridor. That point has $y\le1$. Since the $y$ coordinate before translation is at least $-13/20$, this gives $t\le33/20$. A $z$ width greater than one forces some point to have $z>1$ because $z\ge0$ on the corridor. That point has $y\ge5$, giving $t\ge87/20$. The two required translation ranges are separated by $27/10$. This argument applies to all translations, including those away from the normalization.

## No continuous local lift, and arbitrarily long finite lifts

Suppose a continuous pose path with rotations in $\mathcal U$ had polar angle zero at its start and positive angle at its end. For all sufficiently large $j$ let $s_j$ be the first time its polar angle equals $\theta_j$. The times are strictly decreasing with $j$, by the intermediate value theorem, and have a common limit. At the even and odd subsequences the middle-axis translation lies in the two separated ranges above. This contradicts its continuity at the limit time. The argument permits arbitrary angular backtracking and arbitrary translations.

In particular the compact connected graph over the arc has no path between its two ends inside the larger open rotation neighborhood. The full feasible pose space is not locally path connected at the normalized pose $(I,(1/2,1/4,1/2))$. In fact the normalized poses at the even angles $\theta_{2j}$ and $t=1/4$ converge to that pose. Any relatively open neighborhood of the pose contained in the rotation chart contains some of these poses, yet none can be joined to it by a path in the chart.

For each odd $N\ge1$ the compact range $[\theta_N,\theta_0]$ has only finitely many zeros of $f$. There is a passage between the normalized lower pose at $\theta_0$ and the normalized upper pose at $\theta_N$, inside $\mathcal U$. Move monotonically along this interval in the decreasing direction, using $t=1/4$ or $t=21/4$ according to the sign. At each zero pause the rotation and interpolate $t$ between the two values. The whole intervening tube is available at the zero, so every instant of the interpolation is feasible. The outer-wall translations depend continuously on the angle. Extend the initial pose leftward and the final one upward to obtain full entry and strong exit poses.

For *any* pose path in $\mathcal U$ between these prescribed rotations, take the ordered first hits of $\theta_0,\theta_1,\ldots,\theta_N$. Consecutive hits incur middle-axis translation variation at least $27/10$. Hence the variation is at least $27N/10$. The body is fixed while $N$ varies. Its unrestricted passage is much simpler because at the identity orientation it fits the middle square and can use the three straight translations. The unbounded length assertion concerns paths with the stated endpoints confined to $\mathcal U$.

## Lifting through tight opposite protrusions

Let $B$ now be any nonempty compact body anchored in a radius-$D_0$ ball about its material origin. Use the normalized pose graph in [the orientation test](ORIENTATIONS.md#removing-the-translations). For a feasible rotation $R$, suppose there are two material points $p,q$ with
$$
x_+(R)-(Rp)_x>1,\qquad (Rq)_z-z_-(R)>1,\qquad (Rq)_y-(Rp)_y=M .
$$
Then the normalized middle-axis translation is uniquely specified by
$$
t_R=1-(Rp)_y=M+1-(Rq)_y.
$$
The two strict depths persist on an open rotation neighborhood of $R$. For every feasible $R'$ there, every allowed translation $t'$ satisfies
$$
M+1-(R'q)_y\le t'\le1-(R'p)_y.
$$
Both displayed ends differ from $t_R$ by at most $D_0\operatorname{dist}_{\rm ang}(R,R')$, where $\operatorname{dist}_{\rm ang}$ is the principal relative rotation angle. This follows from $\|R-R'\|_{\rm op}=2\sin(\operatorname{dist}_{\rm ang}(R,R')/2)\le\operatorname{dist}_{\rm ang}(R,R')$. Thus all feasible normalized translations near this pose approach $t_R$ with the same explicit linear bound.

More generally, at a reference rotation with strict depths and height separation $M+\sigma$, the same argument gives
$$
|t'-t|\le\sigma+D_0\operatorname{dist}_{\rm ang}(R,R')
$$
for any two feasible normalized heights at $R,R'$, provided the marked pair stays strictly protruding at $R'$. For instance a principal relative angle less than half the lesser depth excess divided by $D_0$ suffices. Each depth is a maximum of differences between the marked point and a support point and is $2D_0$-Lipschitz in the angle. In particular, if the two depths are at least $1+a$ and the gap is at most $M+Ma$ for $a>0$, the normalized height variation within angle $a/(4D_0)$ is at most $(M+1/4)a$. The middle-axis travel cannot make a fixed-size jump on that neighborhood as $a$ tends to zero.

Now let a rectifiable rotation arc consist entirely of feasible rotations admitting a strict pair of exact gap $M$. There is a unique normalized lift over the arc. In an arclength parametrization by $s$, the estimate above says that for every $s_0$ there is a relative neighborhood in which $|t(s)-t(s_0)|\le D_0|s-s_0|$. This bound holds globally along the arclength interval. For a fixed starting parameter, the inequality $t(s)-D_0s\le t(s_0)-D_0s_0$ extends to the right of the starting parameter. If the initial interval where it holds had a right endpoint before the end, continuity and the local inequality at that endpoint would extend it farther. Applying the argument to $-t$ gives the other bound. The normalized $x,z$ translations are already $D_0$-Lipschitz in the rotation angle by the support formulas. For the pose metric given by rotation angle plus the sum of absolute translation differences, the lift therefore has length at most $(1+3D_0)$ times the rotational length.

This estimate uses the same opposite pair in a neighborhood of each reference rotation. It leaves the existence of a rectifiable arc of feasible rotations to be proved separately. In particular, if both marked depths converge to one, the neighborhoods in the argument can shrink to zero. The example above shows the need for geometric control when active unit-wall constraints can switch at arbitrarily small angular separations.

The obstruction for continuous real angle and height functions and the scalar inequalities for the width and height bounds are checked in [PoseLift.lean](PoseLift.lean). The footprint construction and the polar matrix argument are written proofs.

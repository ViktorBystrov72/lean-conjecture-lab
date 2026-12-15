# Comparison of two pairs of free slab supports

Use slope coordinates in a bounded open convex set $G$ in the plane.
All support functions below are finite and convex on a neighborhood
of $\overline G$. Write $M_u$ for the Alexandrov measure
$M_u(E)=|\partial u(E)|$ on $G$, using planar area.

For a pair of [moving slab supports](MOVING_SLABS.md), the hypotheses
below apply on patches where the two measures are the whole projected
areas. In particular this requires identification of both hull
graphs with free material for area samples in the patch. Mere
domination of the measured contact areas by $M_u$ does not suffice.

## Paired comparison

Suppose
$$
 M_C=M_D=\mu,\qquad M_E=M_F=\nu .
$$
Put $r=C-E$, $s=F-D$. For any affine $l$ with $r,s\le l$ on
$\partial G$, define
$$
 \begin{split}
 A&=\max_{\overline G}(r-l)_+,\
 B&=\max_{\overline G}(s-l)_+,\
 J&=\int_G(E+F-C-D)_+\,d\mu+
         \int_G(C+D-E-F)_+\,d\nu .
 \end{split}
$$
Then, with $d=\operatorname{diam} G$,
$$
                   4\pi(A^3+B^3)\le d^2 J .                     \tag{1}
$$
The same estimate holds with the roles of the two pairs reversed.

In the slab problem $C+D=w$ almost everywhere for $\mu$ and
$E+F=w$ almost everywhere for $\nu$, where $w(q)=\sqrt{1+|q|^2}$.
Thus $J$ only charges violations of the width condition by one pair
on normals carrying area for the other pair. In particular $J=0$
if both pairs are allowed on the same closed set of slopes carrying
both measures. The two supports are then uniquely determined by
their boundary values. More generally their largest absolute
difference is bounded by the largest absolute boundary difference.
Different sets of used normals require checking the two inequalities
or accounting for the cost $J$.

For a second application one may take $E=F=w/2$ if one also accounts
for the cost on $\nu=M_{w/2}$. For an area-free comparison one can
instead take $E,F$ of single, possibly different, linear coordinates
plus affine functions. In the quadratic scaling $w=|q|^2/2$, the
choice $E=x^2/2,F=t^2/2$ gives zero cost for a pair with
$C+D=w$ almost everywhere for $\mu$. Neither comparison uses the
first moments.

## A scalar estimate with sharp constant

For two convex functions $u,v$ as above put $f=u-v$ and suppose
$f\le0$ on $\partial G$. If $f(p)=a>0$ at an interior point then
$$
 \int_G f_+\,(dM_v-dM_u)\ \ge\ a^3 |(G-p)^\circ|
                         \ \ge\ 4\pi a^3/d^2 .                  \tag{2}
$$
Here the polar consists of vectors whose scalar products with all
of $G-p$ are at most one. For $a=0$ the lower bound zero still
holds, by the positive case or by $f_+=0$.

First let $u,v$ be smooth. In two dimensions cofactor is linear on
symmetric matrices and takes positive semidefinite matrices to
positive semidefinite matrices. Write $H=\operatorname{cof}D^2(u+v)$.
Each row has zero divergence by equality of mixed partials. Thus
$$
 2(\det D^2v-\det D^2u)=-\operatorname{div}(H\nabla f).
$$
Integration by parts against $f_+$ gives
$$
 2\int_G f_+\,(dM_v-dM_u)
     =\int_{f>0}(\nabla f)^T H\nabla f\,dq .
$$
One can first use $(f-\epsilon)_+$ supported in the interior.
At a regular point of a level curve let $T$ be a unit tangent and
$\kappa$ its curvature. The integrand on the right is
$$
 |\nabla f|^2 (u+v)_{TT}
   \ \ge\ |\nabla f|^2 |f_{TT}|
   \ =\ |\nabla f|^3 |\kappa|.
$$
Subscripts here are directional second derivatives along straight
lines. The last equality follows by differentiating $f$ twice
along the level curve. The coarea formula therefore bounds the
right side below by
$$
            \int_0^a\int_{f=t}|\nabla f|^2 |\kappa|\,dS\,dt .   \tag{3}
$$

For a unit vector $n$ and $0<t<a$ put
$$
 L(t,n)=\max_{f(q)\ge t}(q-p)\cdot n,\qquad
 R(n)=\sup_{q\in G}(q-p)\cdot n .
$$
This is a decreasing function of $t$ in $[0,R(n)]$. Almost every
$t$ is regular by Sard's theorem. At such a $t$, each maximizer
lies on the level curve and has outward unit normal $n$.
At differentiability values of $L(\cdot,n)$ one has at every
such point
$$
                     -L_t(t,n)=1/|\nabla f(q)|.
$$
Indeed continue that point on its normal line to the nearby
levels. Its projected coordinate is a differentiable lower bound
touching $L$ at $t$. The derivative equality holds for almost every
pair $(t,n)$ by Fubini. Measurability follows from the compact
superlevel sets and monotonicity in $t$ with continuity in $n$.

Apply the one-dimensional area formula to the outward normal map
on each regular level. Its absolute Jacobian is $|\kappa|$.
Counting just one supporting point for each normal gives a lower
bound for (3) of
$$
 \int_{\mathbb S^1}\int_0^a (-L_t)^{-2}\,dt\,dn
   \ \ge\ a^3\int_{\mathbb S^1} R(n)^{-2}\,dn .
$$
The last step uses Jensen's inequality and
$\int_0^a(-L_t)\,dt\le R(n)$ for the monotone function.
The last angular integral is twice the polar area by radial
integration. Also $R(n)+R(-n)\le d$, giving the second estimate
in (2) by convexity of the inverse square.

For general convex $u,v$ first use $(f-\epsilon)_+$ with
$0<\epsilon<a$. Mollify both functions on a neighborhood, keeping
this cutoff. All late positive parts vanish off a common compact
subset of $G$. Apply the smooth result with $u$ replaced by the
mollification minus $\epsilon$, and use the value at the same $p$.
Uniform convergence and local weak convergence of the Alexandrov
measures pass the integrals to the limit, as in
[the section identity](SLAB_MOMENTS.md#identity-and-proof).
Let $\epsilon$ decrease to zero. The measures are finite on $G$
by the local bounds on subgradients. This proves (2).

The first inequality of (2) is attained when $u=0$ and
$v(q)=a(\gamma_{G-p}(q-p)-1)$, with $\gamma$ the Minkowski gauge.
The subdifferential at $p$ is $a(G-p)^\circ$. All other
subgradients lie on its boundary, of area zero. For a disk centered
at $p$ both inequalities are equalities.

## Proof of (1) and an independent sign check

Apply (2) to $(C-l,E)$ and $(F-l,D)$, taking points of positive
maximum whenever these exist. The two integrals add to
$$
   \int_G ((r-l)_+-(s-l)_+)\,(d\nu-d\mu).
$$
The positive part is nondecreasing and 1-Lipschitz, and
$r-s=C+D-E-F$. Bounding the two terms separately gives $J$.

One can also verify the sign and the strict comparison in (2)
without curvature formulas. Restrict both primal functions to
$\overline G$ before taking conjugates. For almost every dual
point $z$, write $p_u,p_v$ for the unique maximizers in these
conjugates, their gradients. Then
$$
          f(p_u)\le v^*(z)-u^*(z)\le f(p_v).
$$
The integral on the left of (2) is the integral over $z$ of
$f_+(p_v)-f_+(p_u)$, since a boundary maximizer contributes zero.
The integrand is nonnegative. In case of equality at zero, the
maximizers agree almost everywhere on $v^*-u^*>0$, by equality
in the maximizing inequalities. Thus $(v^*-u^*)_+$ has gradient
zero almost everywhere. It is Lipschitz and vanishes outside a
ball by boundedness of the interior subgradients and the boundary
order. It follows that $v^*\le u^*$, hence $u\le v$ by conjugacy.

Run `python3 -B slab_comparison_check.py` for rational polyhedral
checks of the signed integral, the edge energy and the polar bound.
The comparison alone gives no regularity of the set of used normals.

# Tied first contacts in a square tube

The [last note on the research branch](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/extremal/TIED_ENDPOINT.md)
asked whether a tied first ordinary contact could allow the strict
offset $X>T$ in the indicated bridge pose. For a **connected body
in that tube crossing the lower gate**, the answer is no. We need
neither a choice of first contact nor an equilibrium measure. A
different point of the body may supply the obstruction.

The square's roll matters. We give the test for other rolls separately.
We also correct one component in the torque calculation and give a
quantitative form of the local balance. These arguments do not decide
whether an arbitrary system of forces is realizable, or whether
$W(4)=V(4)$.

## Two gates

At one legal placement in the [corridor](../SOURCES.md#the-question-and-the-corridor)
of clear length $M>0$, let the connected point set $B$ have a point
at height $y\le1$ and another at $y>1$. Then it contains a point of
$$
 G_0=[0,1]\times\{1\}\times[0,1].
$$
In fact the closed sets $\{y\le1\}$ and $\{y\ge1,\ x\ge0\}$
cover $B$ and each meets it. Their intersection in $B$ is nonempty
by connectedness, and the remaining walls give the stated square.
Likewise heights $y<M+1$ and $y\ge M+1$ force a point of
$G_M=[0,1]\times\{M+1\}\times[0,1]$. Closed covers handle a lower
or upper mark exactly at the indicated height. Neither compactness
nor path connectedness is needed for these implications.

**Converse for a convex enclosure.** Fix a convex set $C$ and any
two points $p,q$ in $C\cap K_M$ with $y_p\le1$ and $y_q\ge M+1$.
There is a path between them in $C\cap K_M$ if and only if $C$ meets
both squares. Sufficiency follows by joining $p$, a point of $C\cap G_0$,
a point of $C\cap G_M$ and $q$ in this order with three segments.
Each segment lies in a convex part of the corridor. Necessity follows
by applying the closed covers to its image. This is a static connectivity
test for the enclosure. It does not give a rigid motion of $B$.

## The offset and equality

Use the coordinates of the
[bridge family](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/extremal/Stress.lean#L2160-L2188),
with $a=d_1,b=d_2\ge0$, $s^2=a^2+b^2$, $k^2+s^2=1$,
$k,s>0$ and any $X,Z$. Every point under consideration has the form
$$
 \begin{aligned}
 x&=-X+a\sigma+(b/s)h-(ka/s)g,\\
 y&=1+k\sigma+sg,\\
 z&=Z+b\sigma-(a/s)h-(kb/s)g,\qquad |h|+|g|\le1/\sqrt2 .
 \end{aligned}
$$
Write $m=\max(b,a/k)$ and $T=m/(\sqrt2\,s)$. At $y=1$ we obtain
$s^2(X+x)=a\sigma+sbh$. At **every** height we have
$$
 x+X-\frac ak(y-1)=\frac{bh-(a/k)g}{s}\ \le\ T .                  \tag{1}
$$
For $X>T$ any point with $y>1$ must therefore satisfy
$(a/k)(y-1)\ge X-T$ since $x\ge0$ there. For $a>0$ this leaves an
empty band of heights just above the gate. For $a=0$ it rules out
the entire upper part.

In particular, the point of $B\cap G_0$ gives
$$
                        \boxed{X\le T.}
$$
In the original normalization $X=a(D-1)+b/(\sqrt2\,s)-1$, if
$b\ge a/k$ this yields $a(D-1)\le1$. The
[earlier two-marker exclusion](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/extremal/Stress.lean#L3089-L3116)
required specific material corners in strict wings. This proof
works with any lower crossing, including limiting contacts and a
tie of any multiplicity. It does not force the force-bearing point
itself to have $x=0$. The sample with $X>T$ in the old note still
satisfies the abstract chain inequalities.

For every point of $B\cap G_0$ there is also a quantitative restriction
$$
 (m-b)|h|+(m-a/k)|g|+s x\le s(T-X).
$$
Indeed replace $bh-(a/k)g$ by $b|h|+(a/k)|g|$ in (1) and use the
diamond inequality. At equality $X=T$, every such point has $x=0$.
If $b>a/k$ it has $(h,g)=(1/\sqrt2,0)$. If $b<a/k$ it has
$(h,g)=(0,-1/\sqrt2)$. Since $k\sigma=-sg$, either strict inequality
fixes **one world point** through which the lower crossing must go.
When $b=a/k$ the exposed face is the whole side $h-g=1/\sqrt2$.

## Arbitrary roll

Write a tube as $p=c+\lambda e+h v+g w$ with $|h|,|g|\le1/2$.
For a unit square the three columns form an orthonormal frame and
$e$ is its axis. Take any $u,r\ge0$ and $t$ such that
$F(p)=u x+r z-t y$ vanishes on $e$. Its range on the tube is
$F(c)+[-H,H]$, where $H=(|F(v)|+|F(w)|)/2$. The two gates force
$$
 -t-F(c)\le H,\qquad F(c)+t(M+1)-u-r\le H,
 \qquad Mt\le u+r+2H .
$$
The first inequality alone uses only the lower crossing. For
$e=(a,k,b)$, $c=(-X,1,Z)$, set $u=1$, $r=0$, $t=a/k$ to get
$$
 X\le\frac{|v_x-(a/k)v_y|+|w_x-(a/k)w_y|}{2}
       \le\sqrt{\frac{1+(a/k)^2}{2}} .
$$
The second estimate uses Cauchy–Schwarz and the orthonormal frame.
The special $T$ of (1) applies to the displayed diamond coordinates.
For another roll the support function gives the appropriate bound.

One can test the two gates exactly for any convex polyhedral tube.
For each gate, solve the linear constraints for membership in the
tube and in that square. Feasibility for both gives the three segments
above. Using only the coordinate directions in the support test can
miss a separating line oblique to the square.

## Torque at a tied contact

In the [local torque balance](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/extremal/STRESS.md#local-torque-in-orientation-space)
fix **any Borel set of rotations** and restrict the ordinary and
opposite contact measures to it, calling the restrictions $\mu,\nu$.
For an ordinary ordered chord $\Delta=R(a_c-b_c)$ the torque is
$T_c=\Delta\times e_j$. Direct expansion gives

| Branch | $T_c$ | $(e_z-e_x)\cdot T_c$ |
| --- | --- | --- |
| $x$ | $(0,\Delta z,-\Delta y)$ | $-\Delta y$ |
| $y$ | $(-\Delta z,0,\Delta x)$ | $\Delta x+\Delta z$ |
| $z$ | $(\Delta y,-\Delta x,0)$ | $-\Delta y$ |

The final projection corrects $-\Delta x$ in the last paragraph of
the tied-endpoint calculation. For a negative contact set
$A=x(q)-x(p)\ge0,\ B=z(q)-z(p)\ge0$. Its ordered chord is $p-q$
in world coordinates. Its torque is $(B,0,-A)$. Balance now gives
$$
 \int(A+B)\,d\nu=\int (T_{c,z}-T_{c,x})\,d\mu.                       \tag{2}
$$
These are integrals. A conditional mean on one side includes the
mass ratio when expressed using a conditional mean on the other.
If the right side is nonpositive then $A=B=0$ for $\nu$-almost
every such contact. At the normalized placement, $x(p)\le0\le x(q)$
and $z(p)\le1\le z(q)$ then put the marks at $(0,1,1)$ and $(0,M+1,1)$.
For measures without atoms a statement about an individually specified
orientation need not follow.

At four, the [diameter bound](REMOTE_SEPARATION.md) gives
$|\Delta|^2\le33$. Each ordinary chord has component one along its
branch, so $T_{c,x}^2+T_{c,z}^2\le32$. Both components of balance yield
$$
 \left(\int A\,d\nu\right)^2+\left(\int B\,d\nu\right)^2
       \le32\,\|\mu\|^2 .
$$
For instance, dot the two compensated components with
$(\int A\,d\nu,\int B\,d\nu)$ and apply Cauchy–Schwarz before
integrating. In particular if $A+B\ge d$ almost everywhere for
$\nu$, then $d\|\nu\|\le8\|\mu\|$. These are local necessary mass
bounds. They impose no positive lower bound on $A+B$ by themselves.

## Verification

[RemoteTiedEndpoint.lean](RemoteTiedEndpoint.lean) proves both gate
lemmas, the convex converse, (1), the offset test and its equality
and stability statements, and the two-gate support test.
[RemoteLocalTorque.lean](RemoteLocalTorque.lean) proves the torque
components, (2), the almost-everywhere conclusion and the scalar
and vector mass bounds given integrability and the stated balance.
The construction of an equilibrium measure under a putative gap
is the earlier written argument. The roll-independent
Cauchy–Schwarz simplification is also a written corollary.
Use the [upper verifier](verify_exposure.py).

# Equilibrium of the material contacts at a possible relaxation gap

Suppose a compact connected body $B$ has a relaxed passage through $K_4$ and $|B|>V(4)$, where $V(4)$ is the ordinary passage supremum. The following necessary conditions apply to **every** such relaxed passage. They concern deformations of the material itself. The value of $W(4)-V(4)$ is unknown.

* There is a probability measure on active contact branches of the four-point orientation test. Endpoint forces balance as a vector measure on $B$, and contact torques balance as a vector measure on the orientation trace. Its opposite-wing contacts are limits of actual protruding pairs.
* Exactly $1/5$ of its mass lies on opposite-wing height contacts, and $4/5$ on unit-width or unit-wall contacts. The convex hulls of two explicitly normalized families of symmetric $3\times3$ contact matrices must intersect. At most seven contact branches suffice to witness this matrix obstruction.
* In an entrance body frame, ordinary contact branches carrying positive longitudinal force cross every cut in a common material interval of length greater than $2\sqrt{14}-6$. For each cut their crossing mass is greater than $(4-\sqrt2)/30$.

These conclusions give tests for ruling out the gap for a proposed shape and its full orientation trace. They include a second requirement in addition to the [near-contact criterion](BRIDGE.md): individual nearly tight heights must be part of a balanced system. They do not assert that every balanced system obstructs passage.

An axial deformation sharpens the cut condition to a finite weighted interval cover. The bridge inclination bound lowers the required number to at most four contacts for a candidate above the certified lower bound. Absence of that cover constructs a near-volume-preserving deformation with an ordinary continuous passage. A directed-cycle criterion gives an exact test for the Lipschitz axial displacements with fixed Lipschitz bound and margin. [Axial deformation](AXIAL_DEFORMATION.md)

## Testing a deformation at all orientations

Let $F$ be the compact connected set of rotations in a relaxed passage, with normalized marked entrance and exit rotations $R_0,R_1$. For each $R\in F$ write $x(p),y(p),z(p)$ for the coordinates of $Rp$, with the material point $p\in B$. Evaluation at different material points in the same row always uses the same $R$. For the following families of tests each displayed brace must have minimum at most zero. Quantify independently over every material point appearing in a brace, allowing repetitions.

| Family | Affine branch values |
| --- | --- |
| Total height | $\{y(p)-y(q)-6\}$ |
| Lower elbow | $\{x(r)-x(p)-1,\ y(p)-y(q)-1\}$ |
| Upper elbow | $\{z(q)-z(s)-1,\ y(p)-y(q)-1\}$ |
| Opposite protrusions | $\{x(r)-x(p)-1,\ z(q)-z(s)-1,\ 4+y(p)-y(q)\}$ |
| Entrance and exit | Singletons $\{a(p)-a(q)-1\}$ for $a=y,z$ at $R_0$ and $a=x,y$ at $R_1$ |

These are the [translation criterion](ORIENTATIONS.md) and the endpoint width conditions, with the supporting extrema written as point quantifiers. The upper elbow test, for example, requires $y(p)-y(q)\le1$ for every $p$ whenever $q$ protrudes past the unit $z$ range. All label spaces are compact finite unions of products involving $F$ and $B$.

A brace is *active* if its minimum is zero. A contact branch is a zero entry of an active brace. Thus every other entry of that brace is nonnegative. At a tied brace include each zero branch as a separate possible label. In the opposite-protrusions family retain a zero axial branch only if this labeled tuple belongs to the closure of tuples with the two other entries strictly positive. Ordinary branches require no such restriction. These labels form a compact space $C$. Each branch has data $(a,b,n)$, where $a,b$ are its ordered material endpoints and $n=R^Te_j$ is the unit material normal for the indicated world coordinate. These data are continuous on each labeled piece. The coordinate difference is $n\cdot(a-b)$, equal to 1 on ordinary branches and $-4$ on the last branch of the opposite-protrusions brace. The height singleton cannot be active: the rigorous [diameter bound for relaxed bodies](RELAXATION.md#compactness-and-attainment-for-the-relaxed-problem) gives a constant $D_0<6$ with $\operatorname{diam}B\le D_0$.

Let $X$ be a Lipschitz vector field on the material ball. If
$$
 n\cdot(X(a)-X(b))<0\quad\text{at every contact branch},
 \tag{1}
$$
then $V(4)\ge |B|$. To prove this, apply the material change $p\mapsto p+tX(p)$ while retaining each rotation in $F$. The branch functions change *exactly* by $t n\cdot(X(a)-X(b))$. If $C$ is nonempty, compactness gives a common strictly negative upper bound $-2\kappa$ in (1). For small positive $t$, every deformed brace then has minimum at most $-\kappa t$. Otherwise there are $t_j\downarrow0$ and labels of bad braces converging to a limit after extraction. At each original brace choose an entry with nonpositive value. In an opposite-protrusions brace choose a unit entry whenever one is nonpositive, leaving the axial entry only for a tuple with two strict protrusions. Pass to a subsequence on which the selected branch index is fixed. All limiting branch values are nonnegative, since the deformed minima exceed $-\kappa t_j$ and the field is bounded. The chosen branch therefore limits to a retained contact branch, including the required closure test for axial entries. Its derivative is eventually strictly below $-3\kappa/2$, a contradiction. If $C$ is empty, compactness already gives uniform strict inequalities on all the original braces.

The image $B_t$ is compact and connected. For $t\operatorname{Lip}(X)<1$, its inverse map on the image is Lipschitz with constant $1/(1-t\operatorname{Lip}(X))$, so $|B_t|\ge(1-t\operatorname{Lip}(X))^3|B|$. Cover $B_t$ by the finite union of closed rational grid cubes meeting it. If the Hausdorff error is at most $e$, every branch of a brace for the cover changes by at most $2e$ from the corresponding brace of $B_t$. Choose $2e<\kappa t$. The cover is connected and satisfies all tests at all $R\in F$. Its semialgebraic pose space therefore has a genuine continuous passage by the [orientation component theorem](ORIENTATIONS.md#connecting-orientations). Letting $t\downarrow0$ proves the claim. For an already strict configuration the same argument works without a deformation.

## Force balance

One may perturb the orientations as well. Let $Y:F\to\mathbb R^3$ be continuous in world coordinates, and replace each $R$ by $R_t=\exp(t[Y(R)]_\times)R$, where $[v]_\times d=v\times d$. The marked endpoints use this same rule. The new rotation trace is a compact connected image of $F$. For a branch $c$ with world direction $e_{j_c}$ and rotation $R_c$, put
$$
 T_c(X,Y)=n_c\cdot(X(a_c)-X(b_c))+
     Y(R_c)\cdot\big(R_c(a_c-b_c)\times e_{j_c}\big).
$$
The deformed branch equals its original value plus $tT_c(X,Y)+O(t^2)$ uniformly on the compact label spaces. This follows by expanding the rotation exponential at zero, with bounded $Y,a,b,X(a),X(b)$. Thus the same descent proof works when $T_c(X,Y)<0$ at every retained contact. The volume bound for $B_t$ still depends only on $X$.

The assumed strict volume gap rules out such descent. For a pair of fields $Z=(X,Y)$, abbreviate this function as $T_c(Z)$. Choose any finite list $Z_1,\ldots,Z_d$ of polynomial test pairs (polynomials in material and rotation-matrix coordinates, respectively) and form the compact set
$$
 \{(T_c(Z_1),\ldots,T_c(Z_d)):c\in C\}\subset\mathbb R^d .
$$
Its convex hull contains the origin. Otherwise finite-dimensional strict separation gives a test pair with strictly negative joint derivatives, since polynomials are Lipschitz on the compact material ball. By Carathéodory's theorem there is a probability measure on at most $d+1$ branches annihilating the $d$ tests.

Enumerate the monomials times the three coordinate vectors on each of the two compact sets, with the other field zero. Taking a weakly convergent subsequence of the above probabilities on compact $C$ gives a probability measure $\mu$ with
$$
 \int_C T_c(X,Y)\,d\mu(c)=0
 \qquad \text{for all continuous fields on }B\text{ and }F .
 \tag{2}
$$
Indeed the integrands for polynomial fields are continuous and polynomial restrictions are dense among the continuous fields on each compact set by Stone–Weierstrass. In particular the pushforwards of the vector measure $n_c\,d\mu(c)$ by the first and second material endpoints agree as finite vector measures. Equation (2) thus holds for bounded Borel test fields as well. This includes cut indicators without any hypothesis on the mass of a slicing plane.

With $X(p)=p$ and $Y=0$, (2) reads $\mu(C_+)-4\mu(C_-)=0$, where $C_-$ consists of axial height contacts in the opposite-protrusions braces and $C_+$ consists of the remaining unit branches. Since the total is one, $\mu(C_-)=1/5$. A negative contact comes from a brace at which $x(r)-x(p)\ge1$ and $z(q)-z(s)\ge1$; one or both may equal one. Each negative contact is a limit of actual strictly opposite protrusions by the retained-label construction. In particular $x(q)\ge x(p)$ and $z(q)\ge z(p)$ at the limiting $R$.

For the symmetric matrix obstruction, define
$$
 A_c=\tfrac12\big((a_c-b_c)n_c^T+n_c(a_c-b_c)^T\big).
$$
Linear fields $X(p)=Hp$ for symmetric $H$ with $Y=0$ give $T_c(X,0)=\operatorname{tr}(H A_c)$. Separation in six real dimensions yields $0\in\operatorname{conv}\{A_c:c\in C\}$ with at most seven terms. Each such convex representation has the same mass split by the trace identity. Equivalently,
$$
 \operatorname{conv}\{A_c:c\in C_+\}
 \ \cap\ \operatorname{conv}\{-A_c/4:c\in C_-\}
 \ne\varnothing.
$$
Failure of this matrix test gives a near-volume-preserving affine deformation and rules out the relaxation gap for that body and trace. Satisfying the matrix test alone is weaker than (2).

## Every middle material cut carries force

Use material coordinates $(u,v)\in\mathbb R\times[0,1]^2$ at the entrance. Put $L=\min_Bu$, $U=\max_Bu$; then $U-L\le D_0<6$. On each negative contact $n\cdot(a-b)=-4$. Thus $|a-b|\ge4$ and $|v_a-v_b|\le\sqrt2$ imply $|u_a-u_b|\ge\sqrt{14}$. Every such contact has one endpoint at or below $U-\sqrt{14}$ and another at or above $L+\sqrt{14}$. The open interval
$$
 J=(U-\sqrt{14},L+\sqrt{14})
$$
has length at least $2\sqrt{14}-D_0>0$. Its endpoints lie between $L$ and $U$ since some negative contact exists.

For $t\in J$, evaluate (2) with $Y=0$ and $X(p)=\boldsymbol e_1\,\mathbf1_{u_p>t}$. At any negative contact write $n=(n_1,n_\perp)$. Since
$$
 n_1(u_a-u_b)=-4-n_\perp\cdot(v_a-v_b)\le-4+\sqrt2,
$$
the value of $T_c(X,0)$ there is at most $-(4-\sqrt2)/D_0$. On ordinary contacts with both ends on the same side the value is zero. At any crossing its positive part is at most one. Consequently the $\mu$-mass of ordinary branches crossing the cut with strictly positive $T_c(X,0)$ is at least $(4-\sqrt2)/(5D_0)>(4-\sqrt2)/30$. This holds for every cut in the entire common interval, for the same equilibrium measure.

## A force-bearing contact needs noncollinear incidences

Apply the force-balance argument to the reduced contact set with actual global supports. The reduction preserves the strict-descent implication and hence the existence of the balancing measure under a relaxation gap. Its opposite-wing mass is still $1/5$. Orient each edge so that its normal $n$ has $n\cdot e\ge0$, exchanging its endpoints when negating $n$. A positive edge advances by one in the coordinate $n\cdot p$, and an opposite-wing edge recedes by four in that coordinate. Every positive edge has its tail at the global minimum or its head at the global maximum of this coordinate. [Support reduction](AXIAL_DEFORMATION.md#ordinary-contacts-can-use-actual-global-supports)

At each incidence mark the vector $+n$ at the head and $-n$ at the tail. Disintegrate the two copies of the force measure over their common vertex space, using the sum of their endpoint marginals as the reference measure. The conditional distribution of signed unit vectors has mean zero at almost every vertex, by the vector pushforward identity. The set where its support is noncollinear must have positive reference measure. More precisely, for almost every force-bearing opposite-wing contact, either its lower endpoint is such a vertex or a following ordinary edge leads to one.

To prove this, consider a force-bearing opposite-wing edge from $q$ to $p$ in direction $n$. At $p$ an incoming signed incidence is $+n$, and $n\cdot e>0$. If the conditional directions there are collinear, zero mean requires a positive amount of the incidence $-n$. This is an outgoing edge with the same oriented normal. It must be ordinary, since two consecutive opposite-wing steps of size four in the same direction would give width at least eight, above the diameter bound. Its head has coordinate $n\cdot p+1$, while the body already contains $q$ with coordinate $n\cdot p+4$. Thus this edge uses its lower support and $p$ is a global minimum of $n\cdot p$.

The head of the ordinary edge now lies one above the minimum, while the maximum is at least four above the minimum. An ordinary edge with the same normal must start at the minimum or one below the maximum. An opposite-wing edge would require a target four below its tail. Thus the head has an incoming incidence $+n$ and cannot have an outgoing incidence $-n$ of that direction. Its balance therefore requires noncollinear incidences. These arguments apply for almost every original edge and almost every conditional choice of its successor. The null set where the balances fail has zero measure under each endpoint marginal.

Consequently an isolated contact cycle with collinear normal incidence forces cannot support the necessary opposite-wing mass. At a noncollinear balanced vertex the conditional support contains at least three distinct signed unit vectors, since the only zero mean on two unit vectors uses an antipodal pair.

## Local torque in orientation space

Set $X=0$ in (2). The pushforward by $c\mapsto R_c$ of the torque vector times $d\mu$ vanishes on every Borel set $G\subset F$. Write $x,y,z$ for world coordinates at each negative contact, with $p$ the lower point and $q$ the upper. Its torque is
$$
 R(p-q)\times e_y=(z(q)-z(p),0,x(p)-x(q)).
$$
The first component is nonnegative and the third nonpositive. Indeed for strict opposite protrusions the opposite-protrusions sets are disjoint when $M>0$, forcing both $x(q)>x(p)$ and $z(q)>z(p)$; take the limit of such tuples. Consequently
$$
 \int_{C_-\cap\{R_c\in G\}}
       (x(q)-x(p)+z(q)-z(p))\,d\mu
 =
 \int_{C_+\cap\{R_c\in G\}}
       (e_z-e_x)\cdot\big(R_c(a_c-b_c)\times e_{j_c}\big)\,d\mu .
$$
If the right side has no positive contact mass over $G$, almost every negative contact there has **both** transverse differences zero. Its endpoints then make an exactly vertical chord of length four. All negative contacts with a genuine transverse offset need local compensating torque from ordinary contacts, in the same measurable set of orientations. This condition concerns the geometry of individual rotations and is independent of the material cut condition.


For one of the vertical negative contacts just described, the two points have $x(p)=x(q)=x_+-1$ and $z(p)=z(q)=z_-+1$. These equalities follow by taking limits from genuine opposite pairs: $x(p)\le x_+-1\le x(q)$ and $z(p)\le z_-+1\le z(q)$. At the corresponding normalized placements in the approximating orientations one has $y(p)+b_y\le1$ and $y(q)+b_y\ge5$. The allowed translations $b_y$ are bounded, so along a subsequence their limits give equality at both heights, as $y(q)-y(p)=4$. The limiting endpoints occupy the two reflex vertices $(0,1,1)$ and $(0,5,1)$ at that normalized placement.

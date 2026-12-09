# Contact stationarity for a relaxed maximizer

Let $B$ attain the relaxed maximum $W(M)$ at a fixed clear length $M\ge4$ and let $F$ be any compact connected trace of its feasible rotations, including marked entrance and exit rotations. This note gives a volume stationarity condition for $B$ without imposing boundary smoothness. It uses deformations of the whole material set, so connectedness persists under the variation.

There is a probability measure $\mu$ on the active contact branches and a scalar $\lambda\ge0$ such that, for every $C^1$ material field $X$ and every continuous angular velocity field $Y$ on $F$,
$$
\int T_c(X,Y)\,d\mu(c)=\lambda\int_B\operatorname{div}X(p)\,dp . \tag{1}
$$
In particular $\mu(C_-)\le1/(M+1)$, where $C_-$ consists of the opposite-wing height branches. Equality is the case $\lambda=0$. If the relaxed value $W$ is differentiable at $M$, there is a choice with
$$
\lambda=\frac{1}{3W(M)-(M+1)W'(M)},\qquad
\mu(C_-)=\frac{-W'(M)}{3W(M)-(M+1)W'(M)} . \tag{2}
$$
A finite upper left slope at $M$ already suffices for a choice with $\lambda>0$. This includes a one-sided criterion applicable at the benchmark length four.

## Contacts and admissible variations

Use the [four-point translation tests](ORIENTATIONS.md#removing-the-translations) and the marked endpoint slab tests. Write each test as a finite brace whose minimum must be nonpositive. The labels quantify over $R\in F$ and the material points occurring in the brace. The [contact construction for a possible gap](STRESS.md#testing-a-deformation-at-all-orientations) supplies the same braces at length four and the rule for retaining opposite-wing branches. At any $M\ge4$ the total height singleton is strictly inactive, by the uniform relaxed diameter bound $D_0<6\le M+2$. Each remaining branch is a material point difference in a world coordinate, plus a constant. On a unit-width or unit-wall contact its coordinate difference is $1$. On a contact in $C_-$ it is $-M$, with constant $M$.

More explicitly, a contact is a zero branch of a brace whose other entries are nonnegative. An opposite-wing height branch is retained only if its label is in the closure of labels whose two width entries are strictly positive. This is a closed condition on the material and rotation label space. Thus the contact space $C=C_+\sqcup C_-$ is compact. Each $c\in C$ has ordered endpoints $p_c,q_c\in B$, world coordinate direction $e_{j(c)}$ and rotation $R_c$. These data are continuous on the labeled pieces. Put $n_c=R_c^Te_{j(c)}$ and
$$
T_c(X,Y)=n_c\cdot(X(p_c)-X(q_c))+
 Y(R_c)\cdot\bigl(R_c(p_c-q_c)\times e_{j(c)}\bigr).
$$

For small $t>0$ vary the set by $p\mapsto p+tX(p)$ and the rotations by $R\mapsto\exp(t[Y(R)]_\times)R$. The first map is injective and bi-Lipschitz on a ball containing $B$ if $t\operatorname{Lip}(X)<1$ there. The shape remains compact and connected. The new rotation trace is a compact connected image of $F$ with the two marked orientations. The volume satisfies
$$
|B_t|=|B|+tA(X)+O(t^2),\qquad A(X)=\int_B\operatorname{div}X(p)\,dp,
$$
by change of variables and the uniform expansion of $\det(I+tDX)$. The branch values have uniform first derivatives $T_c(X,Y)$. If the length also changes to $M+t\kappa$, the derivative gains $\kappa$ on an opposite-wing height branch. The original total height test has a uniform margin and survives any fixed variation for sufficiently small $t$.

If $T_c(X,Y)+\kappa\mathbf1_{C_-}(c)<0$ for all retained contacts, the varied shape and rotation trace obey all tests at the new length. To check the implication, prefer an originally nonpositive width entry in the opposite-wing brace whenever one exists. Otherwise the two widths are strictly positive, and the height entry was nonpositive. In every other brace choose any originally nonpositive entry. If feasible strict inequalities failed along a sequence $t\downarrow0$, one could take limits in the compact label spaces with the chosen index fixed. The original chosen entry would limit to a retained zero branch of an active brace. Uniform expansion and its strictly negative derivative contradict the supposed failure. This is the same compact margin argument with the additional derivative of the length term. The resulting orientation trace represents a relaxed passage by the interval fibers of the normalized pose graph.

## A dual measure at the maximum

With $\kappa=0$, maximality prevents simultaneous strict inequalities $T_c(X,Y)<0$ for every contact and $-A(X)<0$. Adjoin one objective label $\star$ to $C$ and use $-A(X)$ on that label. For each finite list of test field pairs, form the vector of their derivative evaluations at each label. These vectors form a compact set. Its convex hull contains zero because otherwise a separating linear combination would give a forbidden strictly negative variation. Thus there is a probability on the labels annihilating the finite list. Weak compactness of the probabilities on the compact label space and the finite intersection property give one probability annihilating every test pair.

Call the weight on the objective label $\lambda$ and the remaining measure $\mu$. The contact measure has positive total mass. Otherwise testing by $X(p)=p$, $Y=0$ would force $3|B|=0$. Divide both weights by that contact mass to normalize $\mu(C)=1$. This proves (1). The same dilation test now gives
$$
1-(M+1)\mu(C_-)=3\lambda W(M). \tag{3}
$$
The case $\lambda=0$ gives the equilibrium without a volume term from the gap argument. When $\lambda>0$ the same stationarity equation prescribes a nonzero boundary force.

If $W$ is differentiable at $M$, include the length variable $\kappa$ and replace the objective derivative by $-A(X)+\kappa W'(M)$. Maximality bars strict negativity on every label, since $|B_t|\le W(M+t\kappa)$ for a varied shape with a relaxed passage. The dual construction again works. There is a strictly feasible direction for the contacts alone, namely $X(p)=-p$, $Y=0$, $\kappa=-(M+1)$. Its derivative is $-1$ on both contact types. It rules out $\lambda=0$ in the extended dual equation. Varying $\kappa$ alone gives $\mu(C_-)=-\lambda W'(M)$. Substitution into (3) proves (2). In the interior of the length range $M\ge4$, the relaxed value is monotone by compression and the left-limit relation. It is differentiable with finite derivative almost everywhere there.

More generally suppose
$$
\limsup_{h\downarrow0}\frac{W(M-h)-W(M)}{h}\le C_0<\infty
$$
for a nonnegative constant $C_0$. Test variations with $\kappa<0$ by adjoining a label for the inequality $\kappa<0$ and replacing the objective derivative by $-A(X)-C_0\kappa$. The left upper slope prevents strict negativity on all these labels. The same strict direction for the contacts also has $\kappa<0$, so it again forces $\lambda>0$. If $\nu\ge0$ is the weight on the new label, testing by $\kappa$ alone gives $\mu(C_-)+\nu=C_0\lambda$ after normalization. Thus
$$
\mu(C_-)\le C_0\lambda,qquad
\lambda\ge\frac{1}{3W(M)+(M+1)C_0} . \tag{4}
$$
This criterion does not require equality of the ordinary and relaxed suprema.

## Boundary and section consequences

Testing (1) by $X=0$ says that the torque vector times $d\mu$ pushes forward to the zero measure on the rotation trace $F$. Testing by $Y=0$ gives a distributional balance of forces at the two material endpoints. If $\lambda>0$, the same identity bounds $|A(X)|$ by $2\|X\|_\infty/\lambda$ for every compactly supported $C^1$ field. In particular $B$ has finite perimeter and $\operatorname{Per}(B)\le2/\lambda$. The Gauss–Green formula for sets of finite perimeter then identifies the material force measure with $\lambda\nu_B\,\mathcal H^2\lfloor_{\partial^*B}$, where $\nu_B$ is the outward measure-theoretic unit normal and $\partial^*B$ is the reduced boundary. The bound is $6W(M)-2(M+1)W'(M)$ in (2) and at most $6W(M)+2(M+1)C_0$ in (4). At a flat relaxed value the measure can be chosen with no mass on the opposite-wing height branches and the bound is $6W(M)$.

Let $u$ be any unit material direction, $s_p=u\cdot p$, and $A_u(r)=\mathcal H^2(B\cap\{p:s_p=r\})$. Define the signed force crossing a cut by
$$
F_u(r)=\int(n_c\cdot u)\bigl(\mathbf1_{s_{q_c}<r<s_{p_c}}-
                              \mathbf1_{s_{p_c}<r<s_{q_c}}\bigr)\,d\mu(c).
$$
Then, for almost every $r$,
$$
F_u(r)=\lambda A_u(r). \tag{5}
$$
Indeed substitute $X(p)=u\varphi(s_p)$ into (1) with $Y=0$. Each force term integrates $\varphi'$ between its two endpoint levels with the indicated sign. Fubini gives $\int\varphi'F_u$ on the left and $\lambda\int\varphi'A_u$ on the right. The derivative can be any smooth compactly supported test function by taking an antiderivative.

For the entrance material axis $u$, the transverse coordinates range over a unit square. If opposite-wing height contacts carry positive mass, let $s_{\min},s_{\max}$ be the section extremes and put $b=\sqrt{M^2-2}$. Every negative branch spans at least $b$, so it crosses every cut in $(s_{\max}-b,s_{\min}+b)$, an interval of positive length for $M\ge4$. Its force contribution on each such cut is at most $-(M-\sqrt2)/D_0$. In fact its full coordinate difference is $-M$ and its transverse contribution is at least $-\sqrt2$. The positive ordinary crossing branches each contribute at most one. Thus (5) implies for almost every cut in the common interval
$$
\mu\{c\in C_+:\text{the force across this cut is positive}\}
\ \ge\ \lambda A_u(r)+\frac{M-\sqrt2}{D_0}\mu(C_-).
$$
This links actual material section area to the same active contacts that provide compensating forces for the two-wing height constraints. An estimate on loss between inner connected components would give the finite upper left slope used in (4). The estimates alone leave both the exact value at $K_4$ and the size of that slope open. [Inner-component transfer](EROSION_TRANSFER.md) · [Scalar mass and slope identities in Lean](Stress.lean)

# One zero line slope

**Theorem.** In the setting of hypotheses 1 and 2 of
[the area estimate](GAP_AREA.md), a switch with one horizontal
contact line and one nonhorizontal contact line is impossible if
the inward direction of hypothesis 4 exists at the threshold of
the horizontal row.

Use proper reversal if necessary to put $\kappa_1=k\ne0$,
$\kappa_2=0$. In particular $q_2=x-\alpha_2$ and $e=d_2=a$.
Take either sign $\sigma$ of the first slope and suppose
$$
         \Phi_1(\sigma s)\le\beta\gamma_1 s^2
                      \qquad(r\le s\le B_0T),\quad r/T\to0,
                    \qquad \beta=1/4,\quad T\to0 .
$$
For any fixed $0<a_0<b_0<B_0$ and $c_0>0$ we prove that the
first outer graph near $o_1$ has base area at most $CTr^2$
at differentiability points with
$$
          a_0T\le\sigma t\le b_0T,\qquad d=d_1\le-c_0t^2 .      \tag{1}
$$
This contradicts [the negative tilt lemma](NEGATIVE_TILTS.md).

## The variation

On the original trace keep all original labels. Use
[the inner estimate](CURVATURE_CUTS.md) with
$b_0<B_3<B_0$ to get $\Psi_2(\sigma v')\le Crv'$ up to
$v'=B_3T$. Choose a continuous cutoff $\chi$ equal to one
on (1) and supported at $d\le-c_0t^2/2$ and
$a_1T\le\sigma v\le b_1T$, with $0<a_1<a_0<b_0<b_1<B_3$.
Only the local rotation patch is used. The first row is full
on $B$ at every changed pose, even at label $A$. Indeed if
the inner plane failed, then $Y_1\le1+O(T)$ by the height
test and $P_1(Y_1)\ge\Delta_1\ge cT^2$ by the gap and $d<0$,
contrary to $\Psi_1(t)=o(T^2)$.

Use a parameter $\delta\downarrow0$ at fixed $T,r$. Interpolate
the first row and position at fixed third row toward the center
as in [band removal](ANGULAR_CUTS.md#coordinates-and-the-source),
at weight $\delta\chi/t^2$. The speed in $c$ per unit $\delta\chi$
is $u=(c_*-c)/t^2$, uniformly bounded. Next use the correction
in coordinates $(c,t,a)$
$$
    \delta\chi\zeta(C,R,-L),\qquad
              C=-u-D k t,\qquad R=-C/k .                       \tag{2}
$$
Here $t$ on the right is the original slope. The cutoff $\zeta$
in the old $e$ is zero up to $K_0Tr$, one from $2K_0Tr$,
and linear between. Choose $L>0$ fixed, then $D$ sufficiently
large, then $K_0$ sufficiently large. The speeds in (2) are
bounded uniformly independently of $D$ for all sufficiently
small $T$ after $D$ is fixed.

Keep the interpolated first position in the expression
$X_1-1+tq_1+d(Y_1-Y_{01})$. Both first slacks are at least
$c\delta\chi$ on $B$ since (2) preserves $d$ and its effect
on these inequalities at near contacts is $o(1)\delta\chi$,
as in [the finite change](FINITE_PATCH.md#removing-the-band-and-making-a-finite-change).
Take the new second outer and height supports of $B$.
The first row stays full so no lower height loss is possible.

The original second transverse inequalities that held on $B$
continue to hold wherever imposed. To see this, compare any
failing point with a final outer witness, taking $\delta\le Tr$.
Only $\zeta>0$ can matter. The old slack was at most $C'\delta$
and $P_2(Y_b)\le\Psi_2(v)+C'\delta\le C''Tr$ with constants
independent of $K_0$. Hence $Y_{02}-Y_b\ge c>0$ by
$\Delta_2\ge c_2|e|$ and the choice of $K_0$. At the limit
the second outer normal has rate $(R,L,0)$ along (2) after
division by its scalar multiplier. The physical $x$ difference
is zero by the line equation, and the $y$ difference strictly
negative. This rules out a failure by the same compactness
argument as [the end correction](END_CORRECTION.md). It applies
also to full second rows. For an upper gate with old transverse
failure and a height failure starting at equality,
$e\le-2K_0Tr$ is impossible as in the
[upper gate test](FINITE_PATCH.md#cost-of-the-upper-gates).
The remaining check concerns $\zeta=1$.

## A strict second order margin

At $\zeta=1$ the combined initial velocity in $(c,t,a)$ per
unit $\delta\chi$ is
$$
                     (-D k t,\ R-a u,\ -L).                    \tag{3}
$$
Use a gate point $b$ with the transverse branch weakly failing
and the upper height comparison an equality against a top
witness $m$ in the old pose. This is the configuration arising
as $\delta\downarrow0$ at fixed $T,r$. Write
$(x',y',z')=m-b$ in the physical frame at $p$, and
$X_m=1-z_m$, $X_b=1-z_b$. We have
$$
      y'=1+o(1),\quad X_b=O(T^2),\quad x_b-\alpha_2=o(T),
      \qquad |t|\,|x'|\le X_m/K'+o_{K'}(T^2)                   \tag{4}
$$
for every sufficiently large fixed $K'$. Indeed at $b$ use
$-X_b-vq_2(b)\ge-CT^2$ and compare with the centered supports
$\Psi_2(\pm K'T)=o_{K'}(T^2)$, first at a fixed large multiple
and then at arbitrarily large multiples. At $m$ compare with
$\Psi_2(\pm K'|t|)$ and use the estimate at $b$.
The height equality gives the first assertion since the
moving frame tends to $p$.

Let $\dot H$ be the derivative of $n_y\cdot(m-b)$ along (3).
In the original coordinates
$$
       n_y=\frac{(at-c,1+vt,-vc-a)}
                      {\sqrt{1+a^2+v^2}\sqrt{1+c^2+t^2}} .
$$
At $a=O(T^2)$ and $c=-kt+O(T^2)$, its partial derivatives
in the independent coordinates $(c,t,a)$ have components
$$
 \begin{array}{c|ccc}
        &x&y&z\\ \hline
   \partial_c&-1+O(T^2)&-c+O(T^2)&O(T)\\
   \partial_t&O(T^2)&O(T^3)&O(T)\\
   \partial_a&O(T)&O(T^2)&-1+O(T^2).
 \end{array}
$$
For example the middle entry in the second row follows from
unit length, since the first and third components of $n_y$
are $O(T)$ and $O(T^2)$ respectively. These derivatives give
$$
 \dot H\le -D k^2 t^2+C_4T^2+C_D |t|\,|x'|
                         -(L-O_D(T))X_m+o_D(T^2) .             \tag{5}
$$
Here $z'=X_b-X_m$ and $C_4$ can be fixed before $D$.
In detail the $y$ component of (3) applied to the normal
contributes $Dktc\,y'=-Dk^2t^2+o_D(T^2)$ plus a term bounded
by $C_L T^2$. The $z$ component contributes
$(L+O_D(T))(X_b-X_m)$. The $x$ component is at most
$C_D|t|\,|x'|$ in absolute value.
Choose $D$ using $|t|\ge a_1T/2$, then $K'$ large using (4).
It follows that $\dot H\le-c T^2$ uniformly for small $T$.
The estimate works on both signs and includes $X_m=0$.

For each sufficiently small $T,r$ this strict derivative excludes
all losses at $\zeta=1$ for sufficiently small $\delta$. In a
contrary sequence at fixed $T,r$, take a final top witness and
divide the increase by $\delta\chi>0$. Passing to the limit
gives a nonnegative derivative at an old equality with weak
transverse failure, contrary to (5). The motion follows two
successive smooth increments, so the initial derivative is
their sum, even if $\chi$ tends to zero. No bound on how small
$\delta$ must be in terms of $r/T$ is needed.

## Area

Only the upper gates with $|e|\le2K_0Tr$ can lose old points,
and a lost point had the old height branch. In the second
chart the bound on $\Psi_2$ at $\sigma v$ in absolute slope
and at a slightly larger slope gives $|q_2|\le Cr$ and
$0\le X_2\le CTr$. More explicitly, use the arguments $v$
and $(1+\eta)v$ of $\Psi_2$ for small fixed $\eta>0$,
subtracting $-X_2-vq_2\ge-CTr$ from the second support bound.
The [line count](GAP_AREA.md#the-volume-cost) gives cost at most
$C\delta Tr^2$, since all speeds are bounded and $\delta\le Tr$.
The displacement at the second threshold retains a connected
component containing all survivors. In the first outer box
all active planes at a target differentiability point have
$\chi=1$, since both $t,d$ are fixed there. The strict outer
slack and compactness give the lower limit $c>0$ for gain
divided by $\delta$ on that graph, as in
[the area argument](GAP_AREA.md#counting-the-gain).
These gains attach to the survivors. Fatou's lemma and
maximality prove the asserted bound at (1), completing the
contradiction.

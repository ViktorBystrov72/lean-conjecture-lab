# Two free isolated outer points cannot occur under the gap hypotheses

**Theorem.** No relaxed maximizer and marked connected rotation
trace have a switch satisfying hypotheses 1–4 of
[the area estimate](GAP_AREA.md). In particular, besides the
isolated outer points the hypotheses include free low contacts,
straddling high contacts, two-sided approaches, separation at
the ends and an inward direction at the opposite threshold.

The proof needs to account for a large difference between two
scales. A plane with slope much larger than $s$ can influence
the outer boundary where $|q_1|$ is of order $s$. In particular
the support over the height $Y_{01}$ alone need not equal the
support over all heights.

## The local graph

Use the notation and estimates (1) of [the area argument](GAP_AREA.md).
By [the oscillation theorem](OSCILLATING_SUPPORT.md) there is a sign
$\epsilon$ such that
$$
   \phi(s)=\Phi_1(\epsilon s),\qquad
   \liminf_{s\downarrow0}\frac{\phi(s)}{\gamma s^2}=0,\qquad
   \limsup_{s\downarrow0}\frac{\phi(s)}{\gamma s^2}=1,
   \qquad \gamma=\gamma_1 .
$$
Write $q=\epsilon q_1$, $l=Y-Y_{01}$, $\sigma=\epsilon t$,
$d=d_1$, and $A=A_1$. The outer graph in a fixed box about
$o_1$ has equation $X=1-f(q,l)$, where
$$
       f(q,l)=\max_{R\ {\rm local}}(\sigma q+d l-A).
                                                               \tag{1}
$$
The switch gives zero in this maximum. All maximizing planes
have rotations approaching $p$ as $(q,l)\to0$ by freeness.
In particular $A\ge0$, $|d|\le C_0\sigma^2$,
$A\le C_0\sigma^2$ and $A=\phi(\sigma)+o(\sigma^2)$
for positive $\sigma$. Take $C_0\ge1$.

At almost every point of this graph we can take a realizing
plane with an active **transverse inner endpoint** at the
same rotation. Indeed, the graph is Lipschitz and filled
on the inside, so the point belongs to the essential boundary.
By [the force distribution](FORCES.md#surface-area-and-force-transmission)
it is an endpoint in the compact support of the contact
distribution. In the indicated box only the first outer
endpoint is possible, by freeness and compactness. Its
branch satisfies the transverse equality at the other end.
At differentiability points the plane slopes in (1) are
unique, even if the rotation is not. For the chosen plane,
using the inner endpoint $b$ gives
$$
        F_1-A+d(Y_b-Y_{01})=-X_b-tq_1(b)\le\Psi_1(t).
$$
Consequently along any such points converging to the origin
with $\sigma>0$ and $A=o(\sigma^2)$ we have
$$
                          |d|\ge c_0\sigma^2                    \tag{2}
$$
for a fixed $c_0>0$. The argument needs no lower bound on
individual packet weights.

## Finding a larger slope with a small intercept

Fix $\beta=1/4$. Choose $k_j\downarrow0$ with
$\phi(k_j)/k_j^2\to0$ and put
$$
       \lambda_j=\sqrt{\phi(k_j)/(\gamma k_j^2)}+1/j,\qquad
       h_j=\lambda_j k_j .
$$
For $h_j\le s\le k_j$,
convexity and $\phi(0)=0$ give
$\phi(s)/(\gamma s^2)\le\lambda_j$. Let $R_j$ be the first
$s>h_j$ with $\phi(s)=\beta\gamma s^2$. Such points exist
for all large $j$ and tend to zero by the upper limit and
continuity. Then $R_j\ge k_j$, so $h_j/R_j\to0$. The bound
$\phi(s)\le\beta\gamma s^2$ holds throughout $[h_j,R_j]$.

We claim there are poses with positive slopes $T_j$ such that
$$
       T_j\to0,\qquad T_j/R_j\to\infty,\qquad
                      A(T_j)/T_j=o(R_j),                         \tag{3}
$$
where the notation $A(T_j)$ refers to the particular chosen
pose. To prove it, fix a small $\nu>0$. Put $R=R_j$ and
consider the rectangle
$$
                 \nu R\le q\le2\nu R,\qquad |l|\le R^2 .
$$
Using the available slope $\sigma=\nu R/(2C_0)$ in (1)
gives $f(q,l)\ge c\nu^2 R^2$ with an absolute constant for
the fixed geometry. At all active planes $d\to0$ uniformly
on these shrinking rectangles. Since $A\ge0$, every active
slope is therefore at least $a_\nu R$ with $a_\nu>0$
for all sufficiently large $j$ at fixed $\nu$.

Choose $b<1$ sufficiently close to one that
$\phi(s)\ge\beta\gamma R^2/2$ on $[bR,R]$ for all large $j$.
Indeed the one-sided slopes of $\phi$ up to $R$ are bounded
by $5\gamma R$ by comparison with $2R$. Decrease $a_\nu$
if necessary. The area estimate with $T=R$, $r=h_j$,
$a_0=a_\nu,b_0=b,B_0=1$ gives at most $C_\nu R h_j^2$
of the rectangle with active slopes at most $bR$.
This is $o_\nu(R^3)$, whereas the rectangle has area
$2\nu R^3$. At a remaining differentiability point take an
active slope $T>bR$. Its intercept satisfies
$$
            A(T)/T\le q+|d|R^2/T\le2\nu R+o_\nu(R).
$$
Take $\nu\downarrow0$ by a diagonal subsequence. If $T/R$
stayed bounded on any subsequence, then
$\phi(T)=A(T)+o(T^2)=o(R^2)$. This contradicts the choice
of $b$ for $T\le R$ or monotonicity of $\phi$ for $T\ge R$.
This proves (3).

## A forced patch of surface

Suppress the sequence indices and write $T$ for the slope
in (3). In particular $\phi(T)=o(T^2)$. Let $r$ be the
**last** level $\phi(r)=\beta\gamma r^2$ in $[R,T]$.
Then
$$
       r/T\to0,\qquad A(T)=o(Tr),\qquad
            \phi(s)\le\beta\gamma s^2\quad(r\le s\le T).          \tag{4}
$$
The first statement follows from monotonicity of $\phi$ and
the other two follow from (3) and the choice of $r$.

Choose a material point $(X_*,q_*,l_*)$ maximizing
$X-1+r q$. We have
$$
     c r\le q_*\le C r,\qquad 0\le1-X_*\le C r^2,\qquad l_*\to0 .
$$
Use $X_*\le1$, the value $\beta\gamma r^2$, and the bound
on $\phi(2r)$ for the first two estimates. The last follows
by uniqueness of the outer contact. At the chosen pose of
slope $T$ we must have
$$
                 d(T) l_*\le A(T)-Tq_*+1-X_*
                            \le -Tq_*/2 .
$$
Thus $d(T)\ne0$ and $|l_*|\ge q_*/(2C_0 T)$.

Fix $0<\eta<1/(16C_0)$ and consider the following patch
in the base of (1):
$$
   q_*/3\le q\le q_*/2,\qquad
   \operatorname{sign} l=\operatorname{sign} l_*,
           \qquad \eta q/T\le |l|\le 2\eta q/T .                  \tag{5}
$$
It tends to the origin by (4) and has area at least $c r^2/T$.
The plane of slope $T$ gives
$$
                  f(q,l)\ge Tq-|d(T)|\,|l|-A(T)\ge Tq/2
$$
throughout this patch. On the other hand put
$l'=(q/q_*)l_*$. Every plane satisfies
$$
                \sigma q+d l'-A\le(q/q_*)(1-X_*)\le Cr^2 .
$$
This follows by testing the plane at the material maximizer
and at $o_1$ and interpolating. The segment need not be
material. Since $l'$ has the sign of $l$ and $|l'|>2|l|$,
an active plane in (5) has $d l<0$. In particular
$$
             \sigma\ge T/2,\qquad A\le\sigma q,\qquad
                             A/\sigma^2\to0                     \tag{6}
$$
uniformly. At differentiability points choose the realizing
plane with the inner endpoint. By (2),
$$
       0<f(q,l)\le \sigma q-c_0\sigma^2\eta q/T .
$$
Thus **all** differentiability points in the patch have
$T/2\le\sigma\le C_1 T$, for a fixed $C_1$. This bound on
the actual slopes is what prevents other far planes from
accounting for the patch.

## Closing the estimate

For use of the area estimate we need (4) on a slightly longer
interval containing these slopes. Let $m_T$ be the supremum
of $\sigma/T$ at the differentiability points in (5) and
put $M_T=\max(1,m_T)$. Then $\phi(M_T T)=o(T^2)$ by (6),
(1) of [the area estimate](GAP_AREA.md) and continuity.
Pass to a subsequence $M_T\to M_*\in[1,\max(1,C_1)]$.
The slopes of $\phi$ on $[0,(M_*+1)T]$ are bounded by
$C_2T$ by the quadratic upper bound and convexity.
Consequently for small fixed $\delta_0>0$ we have
$\phi(s)\le\beta\gamma s^2$ on $[T,(M_*+2\delta_0)T]$
for all sufficiently late indices. Use monotonicity up
to $M_T T$ and the derivative bound beyond it.

Apply (3) of [the area estimate](GAP_AREA.md) with
$a_0=1/2$, $b_0=M_*+\delta_0$, $B_0=M_*+2\delta_0$
and the $r,T$ of (4). The patch gives
$$
                         c\,r^2/T\le C T r^2 .
$$
Cancellation of $r^2>0$ is legitimate however small the gap's
lower end is. This is impossible as $T\to0$, proving the theorem.

The estimate does not cover a nonfree contact, a missing strict
high sign or a threshold where the required direction fails.
It does not address a failure of local connectedness within a
single label.

## Formal scope

[GapArea.lean](GapArea.lean) proves the scalar estimates for
the gate box, the tilt at the material witness, both bounds
on the slopes of the exposed patch and the final incompatible
area inequalities. The construction of the changes of trace,
the area estimate and the limiting arguments are written proofs.

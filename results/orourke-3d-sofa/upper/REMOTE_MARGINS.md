# Clearance, one-sided limits and necessary contacts at short gaps

Let $\mathcal V_M$ be the set of volumes for ordinary passages of
compact connected bodies in the [unit corridor](../SOURCES.md#the-question-and-the-corridor)
of clear length $M>0$. Write $V(M)=\sup\mathcal V_M$ and let $V$ denote
the [series for distant turns](REMOTE_GRID.md). Use $O(M)$ for the
supremum when **every placed point is in the topological interior**
of the corridor. The entrance and exit tests are still the original
weak ones. Write $W(M)$ for the relaxed supremum that permits a compact
connected set of poses joining the arms.

The [inverse problem](REMOTE_FRONTIER.md#prescribing-the-volume-first)
fixes the volume first and finds the supremum of the possible margins.
The [finite table](REMOTE_ENCLOSURES.md#a-table-for-all-gaps) approximates
that supremum with a uniform error bound on bounded gap ranges.

## The cost of a prescribed margin

An $r$-protected motion tolerates every extra translation in the
**world-coordinate** cube $[-r,r]^3$ at every time. The entrance and the
strong exit, with terminal $z\ge1$, are protected as well. Denote its
volume set by $\mathcal V_M(r)$. For $0\le r<1/2$ put
$$
 w=1-2r,\qquad L=\frac{M+2r}{1-2r}.
$$
Then
$$
 \mathcal V_M(r)=w^3\mathcal V_L,\qquad
 \sup\mathcal V_M(r)=w^3 V(L).                                    \tag{1}
$$
Indeed the [erosion and endpoint slides](REMOTE_CLEARANCE.md#eroding-the-corridor)
work at every positive length. An extra translation in each coordinate
can be chosen independently, so the eroded corridor is
$(r,r,r)+wK_L$. In particular $r=0$ handles the two exit conventions.
This argument does not give the Euclidean erosion at the inner corners.

The rescaling also gives a [sharp diameter bound](REMOTE_DIAMETER.md#diameter-clearance-and-prescribed-volume).
When $L\ge\sqrt{33}-2$, the maximum diameter at allowance $r$
is $w\sqrt{33}$. It remains attainable at each prescribed volume
in $[0,w^3\pi/1536]$.

If $M\ge\sqrt{33}-2$, [compression](REMOTE_SEPARATION.md#from-distant-turns-to-a-shorter-corridor)
gives $V(L)\le V(M)$. If $3M+38r\ge16$ then $L\ge16/3$.
The [stabilization theorem](REMOTE_SEPARATION.md) identifies the
**whole** set in (1) with $w^3\mathcal V_6$. In particular
$$
 \boxed{\sup\mathcal V_4(r)=(1-2r)^3 V
        \quad\text{for }2/19\le r<1/2.}                          \tag{2}
$$
At $r=2/19$ the answer is $(15/19)^3V$. Throughout this range ordinary
attainment is equivalent to ordinary attainment at six. The lower
endpoint on $r$ is sufficient. The unprotected value at four is still
unknown.

Conversely one may spend the entire allowance on adding a closed
Euclidean ball of radius $r$ to the material. By the
[ball comparison](REMOTE_BALL.md), for $0<r<1/2$ the resulting
inequality across the two one-sided limits is
$$
 O(M)^{1/3}\ge(1-2r)W(L)^{1/3}+2r(\pi/6)^{1/3}.
$$

## The open corridor gives the right limit

For **all** $M>0$ the exact statement is
$$
 \boxed{O(M)=\lim_{L\downarrow M}V(L)\le V(M).}                   \tag{3}
$$
No open passage attains $O(M)$. There are at most countably many
positive lengths at which the inequality in (3) is strict.

To see this, rescale about the origin by $(M+2)/(L+2)$ for $L\ge M$.
This sends the outer height interval onto $[0,M+2]$, the entrance into
the entrance and the exit into the exit. Both inner clauses hold by
the same comparisons. Hence $V(M)/(M+2)^3$ is nonincreasing,
as in the [earlier scaling argument](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/extremal/RELAXATION.md#gaining-clearance-by-shortening-the-corridor).
The suprema are [finite](REMOTE_SEPARATION.md#from-distant-turns-to-a-shorter-corridor)
and positive, since small balls pass. Thus
$f(M)=V(M)/(M+1)^3$ is **strictly** decreasing.

Compactness of the swept set and the [short endpoint corrections](REMOTE_CLEARANCE.md#contacts-at-physical-walls)
identify the open volume set $\mathcal O_M$ with the union of the
positive-margin sets. As $r$ varies from zero to $1/2$ the effective
length ranges from $M$ to infinity, with $w=(M+1)/(L+1)$. Consequently
$$
 \mathcal O_M=\bigcup_{L>M}\left(\frac{M+1}{L+1}\right)^3\mathcal V_L,
 \qquad O(M)=(M+1)^3\sup_{L>M} f(L).
$$
This is (3). For any particular $L>M$ insert a length strictly between
$M$ and $L$. Strict decrease of $f$ gives nonattainment, and monotonicity
gives the countability assertion.

In fact $\mathcal O_M=[0,O(M))$. For any $0\le v<O(M)$ take a protected
passage of a body of volume greater than $v$, with some $r>0$. Cover
the body by all the closed cubes of a grid meeting it, of diagonal
less than $r$. The cover still passes in the interior with the same
motion and endpoints. Its finite intersection graph is connected,
since otherwise the body would be separated by two disjoint compact
unions, both meeting it. Order the cubes so that each after the first
touches a predecessor. Start with a point in the first cube, and grow
that cube by homothety about the point. Grow each subsequent cube about
a point of contact with a predecessor, keeping the previous union.
All intermediate sets are compact and connected. Each added volume is
continuous from zero through the full cube volume since distinct grid
cubes overlap only on null sets. Stop at volume $v$.

## Two independent wall tests

For an ordinary strong passage write $p,q$ for any two placed points
**at the same time**. Use the [face scores](REMOTE_CLEARANCE.md#the-sum-of-two-opposite-distances)
$\ell_x,u_x,\ell_z,u_z$, and put
$$
 C(p)=\max(|p_y-M-1|,1-p_z),\qquad D(p)=\max(|1-p_y|,p_x).
$$
We distinguish three scores.
$$
 \begin{aligned}
 U(p,q)&=\min\{\ell_x(p)+u_x(q),\ p_y+D(q),\
                      C(p)+M+2-q_y,\ \ell_z(p)+u_z(q)\},\\
 E(p,q)&=p_y+M+2-q_y,\qquad G(p,q)=C(p)+D(q).
 \end{aligned}
$$
All are nonnegative. Respectively they test the four unit wall pairs,
the two outer height faces, and the two inner height faces in reverse
order. Each score has a minimum on the compact product of time and
two copies of the body.

**Transfer rule.** Given $w>0$ and $L>0$, put $d=1-w$ and
$b=M+1-w(L+1)$. A sufficient condition for $B/w$ to pass at $L$ is
$$
 U\ge d,\qquad E\ge b+d,\qquad G\ge d-b                            \tag{4}
$$
throughout the given passage. To check this, take the componentwise
minimum $u$ over the placed body of the first vector below.
$$
 \begin{aligned}
 l(p)&=(\ell_x(p),\ \min(p_y,C(p)+b),\ p_z),\\
 h(q)&=(u_x(q)-d,\ \min(M+2-q_y-b-d,D(q)-d),\ u_z(q)-d).
 \end{aligned}
$$
Expanding (4) gives $l(p)+h(q)\ge0$ coordinatewise. Thus $u\le l(p)$
and $u+h(p)\ge0$ for every $p$. Replace the placed point by $(p-u)/w$.
The four outside bounds follow at once. At the first inner corner
compare $p_x$ and $1-p_y$. The larger is nonnegative. If the first
is larger then $\ell_x(p)=p_x$ guarantees $p_x-u_x\ge0$, and otherwise
$D(p)=1-p_y$ guarantees $p_y-u_y\le w$. Likewise compare $p_y-M-1$
and $1-p_z$ at the second corner. One obtains $p_y-u_y\ge w(L+1)$
or $p_z-u_z\le w$. Ties cause no difficulty.

The start has $p_x\le0$ and $u_x\ge0$. The inlet bounds give
$D(p)=1-p_y$ and $u_z(p)=1-p_z$ there. At the strong exit
$\ell_x(p)=p_x$ and $C(p)=p_y-M-1$. Thus the transformed endpoints
meet the inlet and weak outlet tests. Compactness and continuity give
a continuous $u$ without selecting the points realizing its components.

**First consequence.** If $0<d<1$ is at most both $U$ and $E/(M+2)$
everywhere then
$$
                         |B|\le(1-d)^3 O(M).                    \tag{5}
$$
In fact take $w=1-d$. For $M<L\le M/w$ one has $d-b=wL-M\le0$
and $b+d\le d(M+2)$. Apply (4), then let $L\downarrow M$ in (3).
In particular at any volume **at least** $O(M)$, each strong motion
has either a simultaneous pair on one of the [four unit wall pairs](REMOTE_CLEARANCE.md#the-four-possibilities-at-equality)
or two points simultaneously at heights $0,M+2$. For $M>\sqrt{33}-2$,
including four, the [diameter bound](REMOTE_SEPARATION.md) rules out
the latter. The two material points on a unit pair are distinct.

**Second consequence.** With $w=1$ and $L\ge M$ it suffices to have
$G\ge L-M$. A positive minimum of $G$ would carry the same body at
every slightly longer gap. By (3), at a volume **strictly greater**
than $O(M)$, each strong passage must therefore also contain a time
with
$$
              p_y=M+1,\quad p_z\ge1,\qquad q_y=1,\quad q_x\le0.
$$
This second event can occur at a different time from the unit pair.
The argument does not assert that there is a jump in $V$ at four.

For a weak exit append a unit slide in $z$. The second event cannot
occur in the outlet, since all heights are at least $M+1$. A new unit
pair on the slide is possible only through the full terminal height
span, as in the [endpoint analysis](REMOTE_CLEARANCE.md#the-four-possibilities-at-equality).

## Relation to the relaxed problem

The [left-limit theorem](REMOTE_LIMITS.md) gives $W(M)=V(M-)$ and
a relaxed maximizer for every $M>0$. At four we have
$$
                  V\le O(4)=V(4+)\le V(4)\le W(4)=V(4-)\le 23/10.
$$
The first inequality follows from compression and (3), and the last
from the [two half turns](NEARBY.md). All four
values agree at $M\ge16/3$ with $4$ replaced by $M$, using (1),
stabilization of both volume sets and the open interval at six.
An equality of suprema alone does not turn a connected family into a
continuous motion. See the [rotation criterion](REMOTE_INTERIOR.md).

## Verification

[RemoteMargins.lean](RemoteMargins.lean) checks (1) using the
positive-length versions of the [clearance](../../../ConjectureLab/Orourke/RemoteClearance.lean)
and [endpoint](../../../ConjectureLab/Orourke/RemoteWallContact.lean) lemmas.
Its theorem for (2) takes the diameter cut and the lower witness in
the stabilization theorem as inputs. For $\sqrt{33}(1-2r)\le M+2r$ the
series statement requires neither numerical input.
[RemoteRightLimit.lean](RemoteRightLimit.lean) proves (3), the union
formula, nonattainment and countability. [RemoteGrow.lean](RemoteGrow.lean)
proves the open volume interval using a [variant with overlapping cubes](REMOTE_LIMITS.md#the-open-interval).
[RemoteFaceTransfer.lean](RemoteFaceTransfer.lean) and
[RemoteUnitContacts.lean](RemoteUnitContacts.lean) check (4), (5) and
both contact conclusions for strong motions. Use the
[upper verifier](REMOTE_EXPOSURE.md#what-is-checked).

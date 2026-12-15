# Exclusion of two horizontal contact lines

**Theorem.** A relaxed maximizer and a marked rotation trace cannot
satisfy hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
with both line coefficients zero.

Together with [the nonzero case](HEIGHT_CHARGE.md) and
[the mixed case](FLAT_EXCLUSION.md), this excludes those two
hypotheses for every pair of slopes. It still requires the hypotheses,
in particular the freeness and approach conditions. It does not
assert ordinary attainment.

The proof uses just one material corner. Its inner contacts at
positive tilt in a full row have too little total weight to account
for the observed outer area. At the remaining contacts the partial
gate gives a strictly larger tilt than a full row could have. A
change of the partial row alone then gives a volume gain.

## A strip of positive tilt

By [the corner theorem](HORIZONTAL_CUT.md) at least one corner is
material. Apply [proper reversal](END_CORRECTION.md#statement) if
needed to have
$$
                   C_-=(0,0,\alpha_1)\in B .
$$
Here $B$ is the original relaxed maximizer. Write $Y_0=Y_{01}>1$,
$q=z-\alpha_1$, $l=y-Y_0$. On the first free outer patch
$x=1-f(q,l)$, with
$$
 f=\max(tq+dl-A),\qquad F(t,d)=\sqrt{1+t^2+d^2}-1,
 \qquad \Delta=F(t,d)-A.
$$
We use $d=O(t^2)$, $A\ge0$, and the [graph facts](NEGATIVE_TILTS.md).

Take $P,r,L=r/P,m$ from [the paired selection](HORIZONTAL_PAIRS.md)
in this order. Put $\sigma=\operatorname{sign}m$. Fix a small
$\delta>0$ in (3) there so the tilt is positive on that sign. The
strip used in its proof has the form
$$
  (q,l)=(\lambda q_*+\sigma u r,\lambda l_*),\quad
  (\lambda,u)\in J=[1/4,1/2]\times[\delta,2\delta],
  \qquad |q_*|\asymp r,\quad |l_*|\asymp L .
$$
Write $\rho=rL$. The strip has area comparable to $\rho$ and
$\rho/P=L^2\to0$. At almost every point, with fixed $0<a<b<B_0$,
$$
  aP\le\sigma t\le bP,\qquad cP^2\le d\le CP^2,\qquad
  0\le A\le C(Pr+r^2)=o(P^2).                                  \tag{1}
$$
In particular $\Delta=t^2/2+o(P^2)$. Also $0\le f\le CPr$ on the
strip, by (1), its formula and continuity. All little-oh estimates
here are uniform along the selected sequence.

The first outer support satisfies $\Phi_1(\sigma s)\le s^2/8$ for
$r\le s\le B_0 P$. For any small fixed $\xi>0$ with $(1+\xi)b<B_0$,
$$
         \Psi_1(t)+\Psi_1((1+\xi)t)\le CP\rho.                  \tag{2}
$$
This is a **one-row** estimate. In [the profile bounds](SMALL_MARGIN.md#the-two-profiles)
the low profile $B_1$ has no curvature on the gap since $W_1\ge cs^2$
whereas $B_1=o(s^2)$. Its right derivative at $r$ is at most
$Cr\omega_1(Cr)\le C r L$, by the [translation bound](ORDERED_PRESSURE.md#keeping-the-small-factor-in-the-opposite-support)
and (1) of the paired selection. Integrate from zero using convexity,
$B_1(0)=0$ and $\Psi_1\le C B_1$. No estimate comparing $\omega_2(Cr)$
to $L$ is needed.

## The inner endpoints at the corner

Use [the endpoint law](END_PRESSURE.md) for $B$ with this tube.
The [projection identity](HEIGHT_CHARGE.md#how-much-area-the-other-row-can-supply)
on the first free box identifies outer projected mass with base area
divided by $3V$. Consider a contributing first transverse pair over
the strip, ignoring a null set. The slopes and intercept at its outer
endpoint are those of (1). Its inner endpoint $b'$ satisfies
$$
        x_{b'}+t q_{b'}+d y_{b'}=dY_0-\Delta.                  \tag{3}
$$
If the first row is full on $B$, testing its inner wall at $C_-$
gives $dY_0-\Delta\le0$. By (2) and nonnegativity of $x_{b'},y_{b'}$
we have
$$
 x_{b'}+d y_{b'}\le -tq_{b'},\qquad
 x_{b'}+(1+\xi)tq_{b'}\ge-CP\rho.
$$
Consequently $0\le -tq_{b'}\le CP\rho/\xi$, and these inner
endpoints lie in a box about $C_-$ of side lengths of order
$$
                       P\rho,\quad \rho/P,\quad \rho .
$$
All three tend to zero. The endpoint law bounds their total weight
by $C\rho^2/P=o(\rho)$. This is a bound on the individual weighted
pairs, so a vanishing first weight in a packet causes no problem.

In all other contributing pairs the first transverse branch is from
the partial label $A$ and its height companion weakly fails. Thus
$y_{b'}\ge1-o(1)$ by compactness and convergence of the current
height row and bottom support. In (3) use $x_{b'}+tq_{b'}\ge-\Psi_1(t)$
and (1), (2). We get
$$
                (Y_0-1)d\ge t^2/2-o(P^2).
$$
In particular there is a fixed $c_1>0$ such that
$$
                  Y_0 d-t^2/2\ge c_1P^2                       \tag{4}
$$
by the positive lower bound on $d/P^2$. At a differentiability
point (4) is a property of the graph gradient. Any portion where it
fails receives only the first kind of weight. The projection identity
therefore bounds the area of the exceptional part by $o(\rho)$.

## Center only the partial copy

Use [the change across a first gap](END_TRANSFER.md#extending-the-chord)
with $T=P$, the present $r,\sigma$ and intermediate constants
$b<b'<b''<B_0$. Distinguish its scale
$\widehat\rho=r\max_i\omega_i(C_*r)$ from $\rho$ above. Only
$\widehat\rho=o(r)$ is needed now. The stopping level $h\ge b''P$
tends to zero. The total loss is at most
$$
               C(r^7+h^4\widehat\rho^3)=o(r^3).               \tag{5}
$$
Keep every $D$ copy, center the first row on $A$ copies with the
weight there and insert the intervals of first centerings at
switches. There is no need to change the first row on a $D$ copy
or to estimate the effect of such a change on the upper gate.

All new outer planes hold on the old body. Moreover, for a fixed
small $\epsilon>0$ with $b+2\epsilon<b'$ and $a>2\epsilon$, every
new first plane of slope $s$ in
$$
                  (a-\epsilon)P\le\sigma s\le(b+\epsilon)P
$$
has its first row full on the **old** body. On $D$ this is the
old full row. On the inserted intervals it follows from
[the centering inequality](SMALL_MARGIN.md#centering-one-row) at
a switch. On $A$ the weight is one there, which gives full width
on $B$ even if originally partial. Indeed the change at fixed
second row takes $d$ towards zero with $v=t+ed$ fixed, and changes
$t$ by at most $|ed|=O(t^4)$. A changed slope in the indicated
band has original slope strictly between $2r$ and
$h-2\sqrt{\widehat\rho h}$ on this sign for small $P$. All active
planes on the shrinking strip come from the local patch by freeness.

Write $D'$ for the tilt and $A'$ for the intercept of any such
plane. They are the prescribed values before recomputing any
supports on a competitor. The tests at the old singleton and $C_-$ give
$$
         A'\ge0,\qquad Y_0D'\le F(s,D')-A'\le s^2/2+O(P^4),   \tag{6}
$$
since $D'=O(P^2)$. In particular (6) also holds for the centered
planes whose outer wall was put in the middle of a margin.

Write $1-g$ for the new outer graph. It satisfies $0\le g\le f$
since the switch plane remains and the outer walls retain $B$.
The graph is convex in the sense that $g$ is the maximum of the
new affine functions. On the shrinking strip the columns between
the graphs attach to the surviving old graph. All other tests
are strict there by freeness, as in [the outer graph comparison](HORIZONTAL_ENDS.md#loss-and-gain).
The [retention argument](END_TRANSFER.md#counting-losses-and-retaining-the-material)
gives a connected competitor with these gains and loss bounded by
(5). Maximality implies
$$
                    \int_{\rm strip}(f-g)\,dq\,dl=o(r^3).     \tag{7}
$$

## Comparing the gradients on a fixed rectangle

Pull $f,g$ back to $J$ by the displayed affine map and divide by
$Pr$. Denote the results by $f_P,g_P$. They are convex, bounded
between zero and a common constant. Their integral difference tends
to zero by (7), because the Jacobian is $r|l_*|\asymp rL$ and
$Pr\cdot rL=r^3$. On compact subrectangles of the interior they
are uniformly Lipschitz by the one-dimensional secant bounds.
After extraction they converge locally uniformly to the same convex
function. Pass also to limits of $q_*/r$ and $l_*/L$, the latter
bounded away from zero. Extract so that the exceptional area fractions
in (4) are summable.

Choose an interior point where the limit and every function of the
subsequence are differentiable, where (1) holds throughout, and
where (4) holds eventually. This is possible by almost-everywhere
differentiability and summability of the exceptional measures.
Both gradients converge to the limit gradient there. Indeed the two
secants of any fixed small step in each coordinate bound its partial
derivative, and one can let the step decrease after taking limits.
The $u,\lambda$ derivatives of $f_P$ are
$$
        \sigma t/P,\qquad (q_*/r)t/P+(l_*/L)d/P^2 .
$$
The same formulas hold for $g_P$ with $s,D'$. Hence
$(s-t)/P\to0$ and $(D'-d)/P^2\to0$. The new slope lies in the
enlarged band. Dividing (4) and (6) by $P^2$ gives a contradiction.
This finishes the exclusion.

## A second comparison by sections

One can also compare (4) and (6) on the original strip without
passing to limits of functions. Outside a set of area $o(\rho)$,
at common differentiability points at least one of
$$
           |s-t|\ge c_2P,\qquad |D'-d|\ge c_2P^2
$$
holds for a fixed small $c_2>0$. Indeed if the first fails, (6)
applies. The error in replacing $s^2$ by $t^2$ is at most
$(2b+c_2)c_2 P^2$. For $c_2$ small compared to $c_1$ the second
inequality follows.

Let $I$ denote the integral in (7). On lines of fixed $l$ use
[the convex line estimate](PARTIAL_PLANES.md#passing-from-volume-back-to-area)
at scale $P$ for the first set. On lines of fixed $q$ use it at
scale $P^2$ for the second set. The sections are intervals by
convexity of the strip. The respective parameter ranges have
length $O(L)$ and $O(r)$. Cauchy–Schwarz on these ranges bounds
the square of the covered area by
$$
      C(L/P+r/P^2) I=o(r^4/P^2)=o(\rho^2),
$$
whereas that area is at least $c\rho$. This confirms the scale
comparison even when $L$ decays faster than every power of $P$.

# Two free singletons with nonzero line slopes are impossible

**Theorem.** A relaxed maximizer with its original marked connected
trace cannot satisfy hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
at an unmarked switch if $\kappa_1\kappa_2\ne0$. No assumption
on inward directions or the support sets at the ends is needed.

The proof compares the projected areas of the two **outer** graphs.
The choice of a largest slope below a cutoff is important. It makes
the relevant rectangle as tall as the long height interval, even
when the derivative at its midpoint is very small.

## A lower bound on the other transverse weight

Use both original labels wherever available. Fix $\eta>0$.
In a sufficiently small rotation neighborhood of the switch,
consider any balanced packet away from the switch for which
$$
                         \Delta_j\ge\eta s_j^2.                 \tag{1}
$$
There is a uniform lower bound $c_\eta>0$ on the total weight
of transverse pairs in the **other** row $i$. This applies even
if no branch of positive weight realizes the outer support of
row $j$ in the packet.

Put $j$ first by [proper reversal](END_CORRECTION.md#statement)
if needed. This preserves the margins, absolute slopes, height
displacements and weights in the corresponding charts. Suppose
the assertion fails and take a sequence approaching the switch
with second transverse weight tending to zero. Pass to limits of
the four slots with fixed types, weights converging, and a fixed
weak sign of the first tilt. Use $X,Z,L,U$ for the limiting sums
of weighted differences in [the moment equations](SWITCH_TORQUE.md#the-full-moment-equations).
Then $Z=0$ and
$$
                 X_z=0,\qquad L_z=U_z,\qquad U_x=X_y+L_x .       \tag{2}
$$
Every limiting first transverse difference lies between the two
contact lines, so $X_z=\kappa_1 X_y$. Moreover at each such pair
before taking the limit,
$$
 d_1(Y_{01}-Y_1(b))\ge\Delta_1-\Psi_1(t)\ge\eta t^2/2 .
$$
Here $b$ is its inner endpoint, $\Psi_1(t)=o(t^2)$ and $|d_1|\le Ct^2$.
The outer endpoints converge to the singleton. The limiting
height differences therefore have common sign and magnitude
bounded below. Since $\kappa_1\ne0$, (2) gives $X_y=0$ and zero
total first transverse weight.

At most one height type can occur in each packet, and after
extraction the type is fixed. Indeed, if a
lower height pair occurs, its companion weakly fails, giving the
same inequality for its inner point, now with $Y_1(b)\to1$.
Thus $d_1\ge c t^2$ since $Y_{01}>1$. Fullness of the first row
would give $\Delta_1+d_1(m-Y_{01})\ge0$ at a fixed low inner
witness of height $m<1$. At $b$ the same expression with $Y_1(b)$
in place of $m$ would be at least $d_1(1-m)/2>\Psi_1(t)$,
impossible. Hence the upper label, needed for an upper height
pair, is absent there.

If only lower height pairs remain, (2) gives $L_x=L_z=0$.
The threshold has $x=0$ and all bottom abscissae are nonnegative.
Every bottom point of positive limiting weight must therefore have
$x=0$. The line equation at heights zero and one gives
$L_z=-\kappa_1 t_L$ with $t_L$ the lower height weight. If only
upper pairs remain then $U_z=U_x=0$. The upper threshold has
$z=1$ and all top points satisfy $z\le1$, so each top point of
positive limiting weight has $z=1$. The second line equation gives
$U_x=-\kappa_2 t_U$. Either way all weights vanish, contradicting
their sum one. This proves the uniform bound by compactness.

## How much area the other row can supply

For any fixed $K,\eta>0$, the area on the free graph of row $j$
covered at differentiability points by planes satisfying (1) and
$0<|s_j|\le K T$ is at most
$$
                           C T\,\omega_i(C T).                  \tag{3}
$$
The graph area here and below is measured on the $(q,l)$ base,
where $l=Y-Y_0$. Use the modulus of [the other singleton](HEIGHT_WINDOWS.md#an-estimate-with-one-height-sign).

To see this, use one [common probability on packets](FORCES.md)
for the original trace. In each of the two free boxes all
contributing endpoints are outer transverse endpoints in that row
when full pairs are oriented outwards. Shrink the boxes so their
rotations are in the local chart and the normal component in the
outward coordinate is between $1/2$ and $1$. This follows by
compactness and freeness. Projecting the vector measure identity
(2) of that reference onto this coordinate gives projected area,
since the graph is filled on its inner side and the change from
$(Y,Z)$ to $(l,q)$ has absolute determinant one. Thus the total
endpoint weight on any Borel part of this graph is between its
projected area divided by $3V$ and twice that quantity. In
particular exceptional sets of zero projected area receive no
weight there.

At a differentiability point the realizing plane determines both
slopes and its intercept, hence also $\Delta_j$. The area in (3)
is at most $3V$ times the probability of packets satisfying the
indicated restrictions in the local chart. In every such packet
row $i$ has transverse weight at least $c_\eta$. All its outer
endpoints lie in its free box for small $T$, by uniqueness at
the switch. They satisfy
$$
             1-X_i\le CT^2,\qquad |q_i|\le CT,
                    \qquad |l_i|\le\omega_i(C T).
$$
Indeed $|s_i|\le 2K T$, and the outer support equality gives
$1-X_i\le 2K T|q_i|+CT^2$. The centered support bounds at
$\pm(2K+1)T$ give $(2K+1)T|q_i|\le1-X_i+CT^2$.
The definition of the modulus gives the last inequality. Apply
the upper endpoint weight bound on this rectangle to prove (3).
This argument controls packet probability without dividing by
an individual first-row weight that might tend to zero.

## The largest slope below the cutoff

Take row $i$ first again. Write $B$ for a height length in this
section. From [the two patches](PAIRED_WINDOWS.md) and
[the opposite height interval](PAIRED_PLATEAU.md#both-signs-have-long-gaps-in-one-row)
we need only the following facts on a sequence $P\downarrow0$.
With $m=\omega_j(C_2P)$, $B=L_j(K_0 P^2m)$ and $h=P^2m B$,
$$
 \begin{aligned}
    L_i(C_0P)&\le C P m B,\\
    \Phi_i(s)&\le\gamma_i s^2/4 \qquad(C_3 h\le |s|\le c_3P).
 \end{aligned}                                                    \tag{4}
$$
In particular $B>0$, $B\to0$ and $h/B=o(P)$. The existence of
these scales follows from the two earlier arguments under just the
hypotheses of the present theorem. The weight bound above did not
use (4). Nor will we need the obstruction at a high inner point.

In row $j$ let $l$ measure positive displacement on a side realizing
$B$, reflecting tilt as well as height when needed. Drop the row
subscript on $q,f,s,d,A,F,\Delta,\gamma$. Thus
$$
                 f(q,l)=\max(sq+dl-A),\qquad
                 f(0,B)\le (K_0P^2m)^2 B.                       \tag{5}
$$
This estimate uses the right derivative up to $B$ and continuity
at $B$, without assuming continuity of the inverse height function.
Fix a small constant $c_4<c_3/2$. In the fixed compact local
rotation patch take the **largest** absolute slope $T$ among
rotations carrying a balanced packet with
$$
             |s|\le c_4P,\qquad \Delta\ge(3/4)\gamma s^2 .       \tag{6}
$$
All packets here are for the original labels. The set is compact
and contains nonzero slopes. For example use the
[planes exposed on the height axis](OSCILLATING_SUPPORT.md#exposing-the-two-signs-of-tilt)
at a sequence tending to the singleton, with $A=o(s^2)$ and an
inner equality. At small slopes $F=\gamma s^2+o(s^2)$.

In fact
$$
                    0<T\le C h,\qquad T/B=o(P).                 \tag{7}
$$
Otherwise $|s_i|/T\to1$ at maximizing rotations puts row $i$
in the gap (4) along a subsequence with $T/h\to\infty$.
This gives $\Delta_i\ge c s_i^2$ while (6) gives the corresponding
bound in row $j$. This contradicts the
[necessary condition for balanced rotations](PAIRED_PLATEAU.md#a-necessary-condition-at-every-balanced-rotation),
since each $\Psi$ is little-oh of squared slope and
$W=\Delta+o(s^2)$ in each row.

## A rectangle of full height order

Let $\tau T$ be a maximizing signed slope, $\tau=\pm1$. Use the
rectangle
$$
              3/2\le r=\tau q/(\gamma T)\le5/2,
                      \qquad B/4\le l\le B/2 .                 \tag{8}
$$
Its area is $\gamma T B/4$. On this rectangle the plane in (6)
gives $f(q,l)\ge\gamma T^2(r-1/2)$, since its intercept is at most
$(1/4+o(1))\gamma T^2$ and its tilt times $l$ is $o(T^2)$.

At almost every point take a realizing plane in a balanced packet
with a transverse inner endpoint. Such planes suffice by the same
measure identity as in (3). Their slopes tend uniformly to zero
by freeness. At all late indices
$$
        F\ge(15/16)\gamma s^2,\qquad
        |dl|\le\min(\Delta,\gamma s^2/32)
$$
by $|d|\le C\Delta\le C's^2$ and $B\to0$. Write $u=\tau s/T$.
Comparison with the chosen plane gives
$$
        r-1/2\le ur-(15/16)u^2+2\Delta/(\gamma T^2),
           \qquad \Delta\ge \gamma T^2/6 .                     \tag{9}
$$
Indeed $r-1/2-ur+(15/16)u^2\ge1/3$ by completing the square in
$u$ and checking the endpoints of the resulting concave quadratic
in $r$. This argument includes slopes of the opposite sign.

We claim $|s|<16T$. If $|s|\ge16T$, positivity of $f$ gives
$$
          A\le(5/2)\gamma T |s|+\gamma s^2/32
                \le(3/16)\gamma s^2.
$$
Hence $\Delta\ge(3/4)\gamma s^2$. The inner equality and
$\Psi(s)=o(s^2)$ give $|d|\ge c s^2$ by boundedness of the
heights. If $d<0$, use $f>0$, $A\ge0$ and $l\ge B/4$. If
$d>0$, test the plane also at $(0,B)$ using (5) and $B-l\ge B/2$.
In either case for fixed constants $c,K>0$ we get
$$
             c s^2 B\le K T |s|+(K_0P^2m)^2 B .                 \tag{10}
$$
For $|s|\ge c_4P$ this is impossible by (7), after division by
$s^2 B$. For $|s|<c_4P$ the plane qualifies in (6), contradicting
$|s|>T$. This proves the claim. This use of the far height in
(5) avoids any lower bound on the derivative at an intermediate
height.

By (9) and the claim, almost all of (8) is counted in (3) with
$K=16$ and $\eta=\gamma/(6\cdot16^2)$. A zero slope has zero
margin and cannot occur in (9). Thus
$$
                \gamma T B/4\le C T\omega_i(C T).
$$
But the [opposite witness estimate](HEIGHT_WINDOWS.md#comparing-opposite-heights-at-a-prescribed-slope)
at $C_0P$, together with (4) and (7), gives
$$
           \omega_i(C T)\le C'\big(L_i(C_0P)+T/P\big)
                            \le C''P m B=o(B).
$$
This contradicts the area inequality since $T B>0$, proving the
theorem.

[HeightCharge.lean](HeightCharge.lean) checks the limiting moment
implication, the scalar comparisons in (9) and (10), the large
slope threshold and the last contradiction. The compactness,
projected measure and geometric arguments are written proofs.
The theorem only rules out the indicated switch configuration.

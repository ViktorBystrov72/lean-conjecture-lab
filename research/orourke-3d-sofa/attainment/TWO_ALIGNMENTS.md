# Alignment is necessary at both ends

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md)
and $\kappa_1\kappa_2\ne0$. Use the functions $p_{i,\epsilon}$,
$L_{i,\epsilon}$ and $L_i$ of [the height comparison](HEIGHT_WINDOWS.md).
No hypothesis on the rates of these four functions is made.

**Theorem.** In **each** row order one of the two values of
$\Lambda_\sigma$ must vanish. In the original coordinates set
$$
  G=\kappa_1 x+\kappa_2 z,\qquad
  k_2=(\alpha_2+\kappa_2,H-1,1),\qquad
  k_1=(0,1,\alpha_1+\kappa_1).
$$
Then
$$
 \begin{aligned}
  \max_{B\cap\{y=H\}}\kappa_2(G-G(k_2))&=0,\\
  \min_{B\cap\{y=0\}}\kappa_1(G-G(k_1))&=0.
 \end{aligned}                                                   \tag{1}
$$
Neither function being optimized is constant on its indicated set.
Moreover, for $i=1,2$ and the other row $j$ there are arbitrarily
small $P>0$ with
$$
                     L_i(P)\le C P L_j(K_0P^2)                  \tag{2}
$$
for fixed $C,K_0$. In particular $L_1/L_2$ has lower limit zero and infinite upper
limit. The same holds for the ratio of the heights on the sides
$-\epsilon_*$, where $\epsilon_*=-\operatorname{sign}(\kappa_1\kappa_2)$.

The point of the proof is to use a plane found on one side of
the outer point as a lower bound on the graph on **either** side.
The two height functions can have jumps at different scales.

## A plane with nonzero end derivative

Work in the current first row, dropping its subscript. Fix
positive constants $c_1,C_1,C_2$. Put $L=L_i(P)$.
Suppose there is a plane of the local trace with
$$
    c_1P\le |t|\le C_1 P,\qquad
    A\le C_2 P^2 L,\qquad
    \sigma=\operatorname{sign}t,\qquad\Lambda_\sigma\ne0.        \tag{3}
$$
Then (2) holds with constants allowed to depend on the three
fixed constants. No sign of its vertical slope is required.
The plane need not have an inner endpoint.

In fact, write $q=\sigma q_i$ and take $l$ positive on a side
realizing $L$. Write $f$ in these coordinates and $g(l)=f(0,l)$.
Then $0\le g(l)\le P^2 l$ up to and including $L$, by convexity
and continuity. Use the rectangle
$$
              K P L\le q\le 2 K P L,\qquad L/4\le l\le L/2 .
$$
For fixed large $K$, the plane in (3) and $|d|\le C t^2$
give $f(q,l)\ge 2 P^2 L$. Every realizing plane has horizontal
slope $s\ge cP$ in these coordinates, by comparison with
$g(l)$ at zero. Write its other coefficients as $D,A'$. We have
$$
       A'\le s q+C s^2 l\le C' Ls^2 .
$$
The active slopes tend uniformly to zero by freeness. At
differentiability points use a plane with an inner endpoint
as in [the graph argument](NEGATIVE_TILTS.md). Thus $|D|\ge c s^2$.
If $D<0$, then $c s^2 l\le s q$ by $A'\ge0$ and $f\ge0$.
If $D>0$, test at $(0,L)$ to obtain
$$
                   c s^2(L-l)\le P^2 L+s q .
$$
Either way $s\le C P$ throughout this set of full area.

For precision, the bound (8) of
[the height comparison](HEIGHT_WINDOWS.md#comparing-opposite-heights-at-a-prescribed-slope)
applies with this larger $L$ and either sign of $D$.
Indeed for each such plane let $r$ be the last crossing of
$\Phi_i(\sigma r)=\gamma_i r^2/4$ below $s$.
If $r/(sL)\to\infty$, then $A'=o(sr)$, and
[the forced rectangle](NO_ISOLATED_PAIR.md#a-forced-patch-of-surface)
has area at least $c r^2/s$ at comparable slopes of this
**same** sign $\sigma$. The
[signed estimate](OUTER_FLUX.md) works on this sign for both
vertical directions. Extending the gap beyond the largest
slope as in [the closing estimate](NO_ISOLATED_PAIR.md#closing-the-estimate)
therefore gives $r\le C s^2\omega_j(C_*r)$ on such a
sequence. Consequently, uniformly,
$$
                        r\le C P(L+P\omega_j(C_*r)).
$$
Here and below $\omega_j$ is the modulus using only the opposite
outer point, as justified in the height comparison.

Take the supremum of the occupied slopes on the rectangle.
Their intercept ratios tend uniformly to zero, hence
$\Phi_i(\sigma s)=o(P^2)$ there, also at the supremum by
continuity. Monotonicity down to $cP$ shows that all these
slopes have the same last crossing $r$. Put
$N=\omega_j(C_*r)$. The gap from $r$ extends a fixed fraction
of $P$ beyond the supremum by the $O(P)$ bound on slopes of
$\Phi_i$ on bounded multiples of $P$. Thus the signed area
bound gives
$$
          c P L^2\le C P r N\le C' P^2 (L+P N)N.
$$
For instance, to use fixed band parameters one can pass along
any contrary sequence to a limit of the supremum divided by $P$,
which lies in a fixed compact subinterval of $(0,\infty)$.
As in the [height comparison](HEIGHT_WINDOWS.md#short-intervals-of-the-height-variable),
this gives $L\le C P N$ and then $r\le C P^2 N$. Using (5)
there at $K_0P^2$ for a sufficiently large fixed $K_0$ gives (2).
This comparison uses only a supremum and monotonicity. In
particular no regularity of the relative rates at $P$ and $P^2$
is involved.

## Finding scales in either row

In the current first row put $L_g(S)=L_{i,\epsilon_*}(S)$.
If both end derivatives are nonzero, the height comparison
already gives (2) for every sufficiently small $P$.
Otherwise exactly one derivative vanishes, and on that slope
sign the change is favorable for $\epsilon_*$ in the sense of
(3) of [the height comparison](HEIGHT_WINDOWS.md).

There are arbitrarily small $S>0$ for which
$$
      w=L_g(S)-L_g(S/2)\ \ge\ \sqrt S\, L_g(S).
$$
Otherwise sum the strict reverse bounds for $S=P/2^n$,
$n\ge0$. The left sides sum to $L_g(P)$ since $L_g(0+)=0$,
whereas the sum on the right is at most
$\sqrt P\,L_g(P)/(1-1/\sqrt2)$. This is impossible for small
$P$. The difference defining $w$ is the length of the interval
$S/2<p_{i,\epsilon_*}(l)\le S$ up to endpoints.

For such an $S$, use
[the two short half intervals](HEIGHT_WINDOWS.md#short-intervals-of-the-height-variable)
at the middle heights of this interval, taking $P=S$ there.
The points counted in (9) of that argument have area at least
$c S w^2$. At almost every counted point there is a plane with
$$
    cS\le |t|\le C S,\qquad \epsilon_*d\ge c t^2,\qquad
    A\le C S^2 L_g(S).
$$
The contribution on the favorable slope sign is at most
$C S^{5/2}L_g(S)^2$ by (4) there, using a rectangle of
height $L_g(S)$ and width $C S L_g(S)$ and the bound
$r\le C S L_g(S)$ on that sign. This is strictly less than
$c S w^2$ for all sufficiently small such $S$. A plane on
the nonzero sign remains. It satisfies (3) with $P=S$,
since $L_g(S)\le L_i(S)$. This proves (2) at arbitrarily
small scales in both orders.

If either row had both derivatives nonzero, its estimate at
**every** small scale would contradict (2) at a sequence of
scales for the other row. The sign characterization in the
height comparison gives the first equality in (1). Under
$(x,y,z)\mapsto(1-z,H-y,1-x)$ the coefficients become
$(-\kappa_2,-\kappa_1)$, $G$ changes by a constant, the top
becomes the old bottom and the second threshold becomes the
old first threshold. This gives the second equality. The other
sign in each order has a nonzero maximum, proving nonconstancy.
Finally, on the sequence for (2) the other row realizes its
largest height on the side $-\epsilon_*$ by the height comparison.
Its ratio to the height on that side of the current row is at
least $1/(C P)$. Interchanging the roles proves the ratio claim.

Both end alignments and the repeated changes of the larger
height remain necessary conditions. This argument does not
exclude their simultaneous occurrence.

## A second factor from the opposite graph

In (2) put $m=\omega_j(C_6P)$, with the modulus of the opposite
singleton alone and $C_6$ sufficiently large and fixed. Then, for
a fixed $K_1$ and a possibly larger $C$, we can replace (2) by
$$
                     L_i(P)\le C P m L_j(K_1P^2m).               \tag{4}
$$
This holds under (3) and hence along the arbitrarily small
scales identified above. It also holds for (1) of
[the height comparison](HEIGHT_WINDOWS.md) at **every**
small scale, with $L_{i,\epsilon_*}$ on the left.

Here are the details of applying the
[restricted integral estimate](OUTER_FLUX.md#restricting-the-integral-to-the-opposite-heights)
twice. In the proof under (3) we have just one last crossing
$r$ for the counted planes. For the assertion with one height
sign, use **all** planes (6) of the height comparison. Denote
the supremum of the crossings in either argument by $r_*$ and
write $N=\omega_j(C_*r_*)$, $L$ for the height being bounded.
Use the same constant $C_*$ at every application, increasing it
if necessary. We already have
$$
 L\le C P N,\qquad r\le C T(L+T N),\qquad r_*\le C P^2 N,
$$
where $T$ is the individual slope magnitude and $T\le C P$.
In particular $N\le m$ for all sufficiently small $P$.

First the bound for each individual crossing improves to
$$
                      r\le C T(L+T N m).                        \tag{5}
$$
Indeed along a sequence with $r/(TL)\to\infty$ the ordinary
forced patch estimate already gave $r\le C T^2 N$.
Hence $R=T r\omega_j(C_*r)\le C T^3 N^2\le T^2m^2$
eventually. All slopes of the forced patch are comparable to
$T$, and $C_6$ can absorb the fixed band constants. The
restricted integral gives $c r^2/T\le C T r N m$. This proves
(5) by contradiction. On a favorable sign for the chosen tilt
we already had $r\le C T L$.

For the second application consider a nonempty dyadic band
$S/2\le T\le S$ with $S\le C P$, or the one rectangle under
(3) with $S=P$ and fixed comparable slopes. Take one slope
sign at a time. Its common last crossing satisfies
$$
           R=S r\omega_j(C_*r)\le C S^2 (L+S N)N
                             \le C P S^2 N^2 \le S^2 m^2 .
$$
The first, coarser height estimate is used in this step, so
there is no circular choice of $m$. By (5) and the restricted
integral the area in this band is bounded by
$$
                      C S^2(L+S N m)N m .
$$
For the rectangle under (3) divide by its width factor $P$.
For the height intervals divide by $S$, take square roots and
sum as in the height comparison. Both give
$$
                  L^2\le C P(L+P N m)N m.
$$
Consequently $L\le C P N m$ and (5) gives $r_*\le C P^2 N m$.
Apply the opposite witness inequality at $K_1P^2m$ and
absorb the term $C N/K_1$ with $K_1$ fixed large. This
proves (4). All estimates still allow jumps of the four
inverse height functions.

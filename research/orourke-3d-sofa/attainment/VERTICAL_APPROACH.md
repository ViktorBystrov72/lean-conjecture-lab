# The full row cannot approach only in the axial direction

Use the [selected trace](SWITCH_SELECTION.md) on the whole marked
component of a relaxed maximizer. Suppose the full row $i$ of
the selected label $F$ has a free low point, with respect to the
whole component. Denote the other row by $j$. Use the
[row coordinates](TILTED_ROWS.md#statement-and-coordinates)
$u=s_i$, $v=-k_i$, $x=k_j$.

**Theorem.** It is impossible that $|u|=o(|v|)$ on the punctured
$F$ at $p$. Neither row needs strict height overlap, and both
signs of $u$ are allowed.

Indeed no other local $F$ point can have $u=v=0$, by freeness.
By the [restricted overlap](../../../results/orourke-3d-sofa/upper/REMOTE_CONTACTS.md#contacts-on-opposite-faces)
there is an outer point of row $i$ at height at least one. Use it
against the free low point. The full inequality
$-v\Delta Y+u\Delta Z\le (v^2+u^2)/2$ implies $v>0$ in the
punctured neighborhood. The [free disk](SWITCH_SECTION.md#the-material-to-be-gained)
is now taken in a sector pointing towards smaller $Y_i$ inside
the low face. It has a linear full margin in $v$, since
$|u|=o(v)$, and the same strict low alternative at the other
label. A small chart sphere on $F$ stays away from $v=0$.

## The cut and the joins

On the local band $0\le v\le r$ of $S'\cap F$ we have
$|u|=o(r)$ uniformly and all poses approach $p$. On the two
tails $|x|\ge Lr$ keep $u,x$ and raise $v$ to $r$. The full
row is preserved to $o(r)$ by the first-order full test in
the limiting direction $(u,v)=(0,1)$. The partial transverse
differences change by $o(r)$ because their $v$ derivative
vanishes at $p$. Use [the exposed end cut](EXPOSED_END.md)
on these tails with a fixed depth multiplier larger than the
cost in height. Choose $L$ large enough to spend less than half
the disk gain at thickness proportional to $r$. On every tail
switch include the original switch and join to its image by
interpolation using the other label $P$. Both transverse widths
are preserved to $o(r)$ on the original material throughout.
On the added material use the strict low alternative in $P$.

Apply the [component rule](SWITCH_BARRIERS.md#replacement-rule)
to the central part $|x|\le Lr$. Use original points at $v=r$
and images on the two seams as endpoints. Set their $u$ to zero
by including the intervening segments, of length $o(r)$. Switches
of this part use radial segments in $P$ to $p$, and use
$(0,r,0)$ as the common endpoint in $F$ for components meeting
a switch, also joining it to $p$ in $P$. All radial segments
satisfy both transverse requirements on the old material to
$o(r)$ by interpolation or the limiting full direction. A seam
switch can use both prescriptions. All changes are made in a
chart missing the marks.

Join the required pairs of endpoints at $u=0,v=r$ by varying
$x$ on the intervening interval. These joins give a connected
replacement by closed incidence, including at both seams.
Throughout them the full row margin on the disk is linear in
$r$. It remains to check the partial test in row $j$. Use all
original material as outer and inner witnesses and the joint
survivors as height witnesses.

## Separation on either side of the axis

Suppose there is a failure of both tests by $\eta r$ for fixed
$\eta>0$ along a sequence of joins. At $x=0$ the transverse
test holds exactly. Pass to a subsequence and denote the
intervening coordinate by $x_*$. The two excesses on the
central part and the comparison segments are
$$
 \begin{aligned}
 f&=-Q+x(Y(o')-Y(b'))+o(r),\\
 g&=B_0+x(X(m')-X(b'))+v\nu_j(Z(m')-Z(b'))+o(r),
 \end{aligned}
$$
where $Q=1-X(o')+X(b')\ge0$, $B_0=Y(b')-Y(m')-1$, and
$(X,Y,Z)$ refer to row $j$. At the endpoint farther in the
sign of $x_*$ the transverse test fails by the same margin up
to $o(r)$. Thus height holds against the selected survivor.
At the limit we have $X(o)=1,X(b)=0,Y(b)=1,Y(m)=0$. In fact
$Y(b)\le1$ follows by comparison with the old source, where
the same transverse test failed and the height test held
against the whole body. Hence $\beta=X(m)\ge0$. At fixed
$v=r$ the height comparison now forces $x_*<0$ by order $r$,
$\beta>0$ and $a=1-Y(o)>0$.

Write $L_0=\nu_j(Z(m)-Z(b))$. For $L_0\le0$ the height
excess at $x=x_*$ is at least $\eta r-o(r)$ throughout the old
central band, and the transverse excess there is the same up
to $o(r)$. No old point there can have $x=x_*$. The actual left
source has $x<x_*$, and the right source has $x>x_*$ or the
component contains a switch. A switch with $x\le x_*$ would
fail the transverse test. This contradicts connectedness.

If $L_0>0$, use the fixed limiting triple. The actual left source
has $x<0$ by order $r$, so the fixed transverse test fails there
as well. Its height test gives
$$
                    \beta x+L_0 v\le o(|x|+v).
$$
Here the error is relative to $|x|+v$ since $|u|=o(v)$ on the
punctured label. Thus the source has $x/v<-L_0/(2\beta)$ for
large indices. It belongs to $S'\setminus P$. Every nearby
switch with $v>0$ has $x/v>-L_0/(2\beta)$ by the same fixed
transverse test. At equality both fixed tests fail strictly
for all sufficiently close punctured points. The original
shrinking $F$ component of the source misses $p$ and meets
a switch, contradicting continuity of $x/v$ on it.

All errors are consequently $o(r)$. The original disk and the
added slab avoid the end cuts, and the net volume gain is
linear in $r$. Removing the residual error by a common scaling
contradicts maximality. This proves the theorem.

# Consecutive starts in first-visit layers

Let $\mathcal L_D$ be the set of positive starts whose first visit to 1
takes exactly $D$ ordinary steps. The [two clock entries](queries.md)
are the shortcut count and the number of odd inputs. Fix a length
$L+1$, a modulus $M>0$ and a residue $r$. We prove two statements.

* In every sufficiently late layer, a positive fraction of its members
  start disjoint intervals of length $L+1$ inside the layer, with left
  endpoint congruent to $r\bmod M$. The fraction depends only on $L,M$.
* There is one function on **all** positive starts assigning such
  disjoint intervals with the same translation of both clock entries.
  If the input never reaches 1, neither does any member of its interval.

The constants below are sufficient. For adjacent pairs the
[optimal ordinary shift](pairs.md) is much smaller.

For related results see [Counting consecutive Collatz blocks with a
prescribed first arrival](https://rstation.ai/problems/collatz/papers/307)
on fixed odd budgets and first arrivals from above. Its first row
for five consecutive starts gives the prefix beginning at 98 used in
the [arithmetic tests](test_pairs.py).

## Synchronizing the prefix

Take $a<2^s$ with the property that $a,\ldots,a+L$ all reach $z$ after
$s$ shortcuts with a common odd count $p$. This is `Fusion.Run s a L`.
The [consecutive partner construction](fusion.md) supplies such
prefixes for arbitrary $L$. The sequence lies in one binary block,
and adding $2^s v$ to each start replaces $z$ by $3^p v+z$.

For any unit target $y$ and $k\ge2\cdot3^{p+n}$, the
[prescribed residue theorem](census.md#prescribing-low-binary-digits-as-well)
gives a choice with $v\equiv b\bmod 3^n$ whose intermediate point
reaches $y$ after $k$ more shortcuts with one odd input. Distinct
targets require disjoint intervals since a shared point would give
the same target. Taking $2^m$ unit preimages of 4, each at shortcut
distance $6m$ with $m$ odd inputs, gives $2^m$ disjoint intervals
with left endpoints congruent to $2^s b+a\bmod 2^s3^n$. Every member
has first clock

$$
(s+k+6m+2,\ p+1+m).
$$

Consequently, for **every** $D\ge s+p+3+2\cdot3^{p+n}+7m$ we can
choose $k$ to put all these intervals in $\mathcal L_D$ with a single
clock. [Lifting intervals](../../ConjectureLab/CollatzQueryIntervals.lean) ·
[Prescribing the time](../../ConjectureLab/CollatzQueryCohorts.lean)

## A fixed fraction in every late layer

Let $N_D=|\mathcal L_D|$ and let $U_D$ count its elements prime to 3.
Doubling preserves this property and adds one ordinary step. Every
unit in $\mathcal L_{D+2}$ has at least three unit preimages at
ordinary distance seven. One comes from seven halvings, the others
from six shortcuts with one odd input and respective source residues
1 and 2 modulo 3. Here the target is above 2, so the added prefix
does not include an earlier visit. Thus

$$
3 U_{D+2}\le U_{D+9}.
$$

For any $x=2^j w$ in the layer with $3\mid x$ and $w$ odd, replace $w$
by $4w+1$. This is injective, preserves $j$, and gives a unit.
Since $3(4w+1)+1=4(3w+1)$ and $w>1$, the replacement adds exactly
two halvings. Hence

$$
N_D\le U_D+U_{D+2}\le U_{D+9}.
$$

[Lifting a layer](../../ConjectureLab/CollatzQueryLayers.lean) ·
[Three branches](../../ConjectureLab/CollatzQueryBranches.lean) ·
[Unit comparison](../../ConjectureLab/CollatzQueryProportion.lean)

Set $s=\mathrm{Fusion.depth}(0,L)$ from the
[finite prefix construction](../../ConjectureLab/CollatzFusionTable.lean)
and $\ell(L)=10+2s+2\cdot3^s$. Lift all units of $\mathcal L_{D+9}$
with a synchronized prefix and sufficiently many additional halvings
to obtain at least $N_D$ disjoint intervals in $\mathcal L_{D+\ell(L)}$.
There are at most two ordinary parents per vertex, so
$N_{D+h}\le2^h N_D$. The fraction of left endpoints among all starts
in the later layer is at least $2^{-\ell(L)}$.

For general $M,r$ first take intervals of length $L+M$, then move the
left endpoint forward by at most $M-1$ to meet the congruence. For every
$D\ge\ell(L+M-1)$ this gives a fraction at least $2^{-\ell(L+M-1)}$
in $\mathcal L_D$. This fraction is measured **within a layer**.
[Layer bound](../../ConjectureLab/CollatzQueryCohorts.lean) ·
[Arbitrary classes](../../ConjectureLab/CollatzQueryClasses.lean)

## One function for all starts

Choose a prefix as above covering $L+M$ consecutive inputs. Given
$x>0$, encode it as a bit $c=[3\mid x]$ and a target

$$
Y=4x+c\,2^{\nu_2(x)} .
$$

Then $4x\le Y\le5x$, $3\nmid Y$ and the change in the clock is
$(2,0)$ by the same odd-part replacement or two initial halvings.
The pair $(Y,c)$ recovers $x$. The digit matters, since 12 and 13
both give $Y=52$.

Put $k=2\cdot3^{p+1}$ and choose the unique one-odd path of length
$k$ to $Y$ from a source $w\equiv z+3^p c\bmod 3^{p+1}$. Equivalently,
take the unique $0\le u<k$ satisfying

$$
2^u\equiv 2^kY-3(z+3^p c)\pmod{3^{p+2}},
\qquad w=(2^kY-2^u)/3.
$$

Start the interval at $2^s((w-z)/3^p)+a$ and align inside it as above.
Each member recovers $Y$ by iteration and $c$ from the quotient by
$2^s$ modulo 3. Intervals for distinct inputs are therefore disjoint.
Writing $f(x)$ for the aligned left endpoint gives

$$
x\le f(x)\le f(x)+L\le 5\cdot2^{s+k}x .
$$

For every $0\le i\le L$, the clock of $f(x)+i$ exists exactly when
the clock of $x$ exists and is then larger by $(s+k+2,p+1)$. No time
bound or convergence assumption on $x$ enters the construction.
[Translation](../../ConjectureLab/CollatzQueryTranslation.lean) ·
[Encoding](../../ConjectureLab/CollatzQueryEncoding.lean) ·
[Disjointness](../../ConjectureLab/CollatzQueryAnchors.lean) ·
[Uniform copies](../../ConjectureLab/CollatzQueryCopies.lean)

For $M=1$ the prefix $4,5$ at $s=3$ gives a shift of 25 ordinary
steps. The prefix $4,5,6$ at $s=5$ gives a shift of 64. The function
`interval` in [verify_pairs.py](verify_pairs.py) implements this rule.
Its output length in bits can be exponential in $p$.
[Tests](test_pairs.py) · [Lean reproduction](choices.md#reproduction)

# A uniform estimate for sparse odd inputs

Let $A(k,d,y)$ be the [inverse count](census.md) of paths to $y$ with
$k$ shortcuts and $d$ odd inputs. For $1\le d\le k$ and $3\nmid y$
write

$$
R(k,d,y)=\frac{2\cdot 3^{d-1}A(k,d,y)}{\binom{k}{d}} .
$$

This ratio compares a single target with the mean over the units modulo
$3^d$. For any integer $q\ge1$ we prove

$$
d^q\le k^{q-1},\qquad k>3^{\binom{2q+6}{2}}
\quad\Longrightarrow\quad
|R(k,d,y)-1|\le408\,d/k .
$$

In particular $R\to1$ uniformly over these $d,y$ for each fixed $q$.
Taking $y=4$ gives the corresponding count of first visits at shortcut
time $k+2$. The target may also vary with $k$. The constants are
conservative. This estimate does not cover $d$ comparable to $k$,
including the central range $d\sim k/2$. It provides no universal
bound on the time to reach 1.
[Explicit estimate](../../ConjectureLab/CollatzQuerySparse.lean) ·
[Uniform limit](../../ConjectureLab/CollatzQueryLimit.lean)

## A correction on each doubling cycle

Write $e(y)=[3\nmid y]$ and introduce the positive operator

$$
(Pf)(y)=
\begin{cases}
3f((2y-1)/3)&y\equiv2\bmod 3,\\
0&\text{otherwise}.
\end{cases}
$$

For any row $f$ of period $3^n$ vanishing on multiples of 3, $Pf-f$
has period $3^{n+1}$, vanishes on multiples of 3 and has zero sum over
a period. Indeed the odd-parent contribution is $3\sum_{j<3^n}f(2j+1)$
and $2j+1$ permutes the residues modulo $3^n$. On the units, powers
of 2 traverse the whole period of units.

Let $a_0=e$. For $i\ge0$ set $L=2\cdot3^{i+1}$, $g=Pa_i-a_i$ and

$$
a_{i+1}(y)=\frac1L\sum_{\ell=0}^{L-1}\sum_{j=0}^{\ell-1}g(2^j y).
$$

Subtracting the shifted average and applying the zero sum gives

$$
a_{i+1}(y)-a_{i+1}(2y)=Pa_i(y)-a_i(y).
$$

The period of $a_i$ divides $3^{i+1}$ and $\|a_i\|_\infty\le C_i$
where $C_0=1$ and $C_{i+1}=8\cdot3^{i+1}C_i$.
[Balance](../../ConjectureLab/CollatzQueryBalance.lean) ·
[Primitive](../../ConjectureLab/CollatzQueryOrbitSum.lean) ·
[Coefficients](../../ConjectureLab/CollatzQueryCorrection.lean)

## Comparing the recurrence with Pascal's rule

For arrays $f_d(y)$ set $f_{-1}=0$ and write

$$
(Uf)_d(y)=f_d(2y)+(Pf_{d-1})(y),\qquad
(Sf)_d(y)=f_d(y)+f_{d-1}(y).
$$

These two positive operators commute with each other and with a shift
up by one degree. Let $\delta_i g$ be supported in degree $i$ with row
$g$. For $\alpha=\sum_{i=0}^m\delta_i a_i$ the correction identity makes
all terms except one cancel,

$$
(U-S)\alpha=\delta_{m+1}(Pa_m-a_m).
$$

Set $M(j,n)=U^j S^n\delta_0 e$. Then $M(0,n)_d(y)=\binom nd e(y)$.
A row $g$ vanishing on multiples of 3 with $|g|\le C$ satisfies

$$
|(U^jS^n\delta_i g)_d(y)|\le C\,M(j,n)_{d-i}(y)
$$

for $i\le d$, and the left side vanishes for $i>d$.
[Operators](../../ConjectureLab/CollatzQueryTransfer.lean) ·
[Degree shifts](../../ConjectureLab/CollatzQueryShift.lean) ·
[Truncation](../../ConjectureLab/CollatzQueryTruncation.lean)

Fix $k$ and $r\ge d/(k+1-d)$, and define

$$
E=4\sum_{i=1}^m C_i r^i + 8k C_m r^{m+1}.
$$

Assume $E\le1$. Induct on $d$ with the same $k,r,m$ for all smaller
degrees. The induction hypothesis gives $M(j,n)_b\le2\binom kb$
for $b<d$ and $j+n\le k$. Also $\binom{k}{d-i}\le r^i\binom kd$.
Thus replacing $\delta_0e$ by $\alpha$ at either end of the comparison
costs at most $2\sum_{i=1}^m C_i r^i\binom kd$ per end. Replacing
one $U$ by $S$ on the corrected array costs at most
$8C_m r^{m+1}\binom kd$, by the residual in degree $m+1$. Summing at
most $k$ such replacements gives

$$
|M(j,n)_d(y)-M(0,j+n)_d(y)|\le E\binom kd .
$$

This closes the induction because the comparison term is at most
$\binom kd$.
[Binomial ratios](../../ConjectureLab/CollatzQueryRatios.lean) ·
[Remainder](../../ConjectureLab/CollatzQueryRemainder.lean) ·
[Induction](../../ConjectureLab/CollatzQueryUniform.lean)

The normalized count $2\cdot3^{d-1}A(k,d,y)$ still needs a boundary
correction. At degree one, the difference from $M(k,0)_1(y)$ on units
is $b(y)-b(2^k y)$, where $b$ on residues $1,2,4,5,7,8$ modulo 9
takes the values $0,0,1,2,2,1$ respectively. The difference is zero
on nonunits. Propagating this inequality at higher degrees by the
positive recursion bounds the absolute error by $2M(k,0)_{d-1}(y)$.
Dividing by $\binom kd$ gives $|R-1|\le E+4r$.
[Boundary proof](../../ConjectureLab/CollatzQueryCountError.lean)

## Choosing the truncation order

Suppose $16\cdot3^m r\le1$ and $k\le3^{\binom m2}$. Each term of the
sum in $E$ after the first costs at most half its predecessor.
Thus $\sum_{i=1}^m C_i r^i\le48r$, and
$3^{\binom m2}C_m=(8\cdot3^m)^m$ gives $k C_m r^m\le1$.
Hence $E\le200r$. With $r=2d/k$ this proves the claimed bound under
the explicit conditions

$$
400d\le k,\qquad 32\cdot3^m d\le k,\qquad k\le3^{\binom m2}.
$$

Under the hypotheses at the top, the least such order for the last
inequality satisfies $m>2q+6$ and
$(32\cdot3^m)^q\le3^{\binom{m-1}{2}}<k$. Taking the $q$th power and
using $d^q\le k^{q-1}$ gives the middle inequality and then the first.
[Envelope](../../ConjectureLab/CollatzQueryEnvelope.lean) ·
[Order selection](../../ConjectureLab/CollatzQuerySparse.lean) ·
[Reproduction](choices.md#reproduction)

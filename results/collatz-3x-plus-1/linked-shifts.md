# Linked restrictions on the half-turn and shorter shifts

Let $q=137528045312$, $p=217976794617$. As in
[the quarter-turn argument](quarter-turn.md), assume a positive
Collatz cycle at or above $2^{71}$ with $q$ odd operations and $p$
halvings. The [count reduction](../../ConjectureLab/CollatzHeightPeriods.lean)
gives these counts at ordinary length $355504839929$. Write
$2^{e_i}X_{i+1}=3X_i+1$ on the odd inputs and
$s(h)=\#\{i\bmod q:e_i\ne e_{i+h}\}$.

**Theorem.** If $s(q/2)=6$, then
$$
            s(q/4)=s(3q/4)\ge10,\qquad
            s(uq/8)\ge18\quad(u=1,3,5,7).
$$
In the proof we establish that with exactly three nonconstant
columns modulo $q/4$, the ordered pairs of terminals at the two
active blocks distinguish all four chronological copies.
This last assertion does not require the half-turn condition.

## 1. A general inequality

For a shift $h$ of even order $r=q/\gcd(q,h)$, let $D$ be the number
of nonconstant columns modulo $q/r$ and put $\sigma=s(q/2)$. Then
$$
                           s(h)\ge4D-\sigma.                 \tag{1}
$$
Indeed a nonconstant column with equal opposite entries is a
repetition of two copies of a nonconstant word when read in steps
of $h$. It contributes at least four changes. Each other nonconstant
column contributes at least two changes and costs at least two
units of $\sigma$. This proves (1). By [the projection bounds,
§§2–4](shift-orders.md) we have $D\ge6$ at order eight and $D\ge3$
at order four. Thus only order four with $D=3$ remains.

## 2. What follows from three columns alone

Write $n=q/4$ and use [the quarter-turn notation, §§1–2](quarter-turn.md)
up to the paragraph counting changes. Those steps use only $D=3$.
The projected blocks in order are $A,B,T$ of lengths $na,nb,nt$,
where $A,B$ are active. The minimum exponent sums are
$n(a+E_A),n(b+E_B),n(t+E_T)$. The inputs $x_j,b_j,t_j$ and terminals
$A_j,B_j,T_j$ are numbered by $j=0,1,2,3$ in chronological order
from the consecutive minimal copies, so $t_j$ leads to $x_{j+1}$.
Indices are read modulo four. Set
$$
  L(x)=\frac{\log_2 x}{n},\quad \alpha=\log_2 3=1+\beta,\quad
  \tau=p-q\alpha,\quad X=L(x_0),\quad V=L(b_0).
$$
For the weights of the cited argument we have
$$
\begin{aligned}
 & W=w_A+w_B>0.167,\quad C=\beta-W<0.418,\quad
 F=\beta-E_A-E_B-E_T\le C-X-V-4/n,\\
 & a+w_A,\ b+w_B\le C,\qquad
 E_A\ge X+w_A+2/n,\qquad E_B\ge V+w_B+2/n,\\
 &f_A=\beta a-w_A\ge0,\qquad f_B=\beta b-w_B\ge0,\qquad
 0.331<t\le L(t_1)<C+f_B-X,\\
 & L(x_j),L(b_j)\le jC,\quad L(t_j)<jC+f_B-X\qquad(j=1,2),\\
 & A_0\ne A_1,\quad B_0\ne B_1,\quad T_0\ne T_1,\quad
 T_3>T_0,\quad T_3\ne T_1.
\end{aligned}                                                \tag{2}
$$
Every projected lap has homogeneous log increase at most $F$.
The total positive log correction over a segment of at most $q$
steps is at most $\tau/n<1/n$.

The identity $f_A+f_B=C-\beta t$ gives $\alpha t<2C$.
Thus $t<0.528$ and
$$
                    a+w_A\ge1+W-t-C>0.221.                  \tag{3}
$$

## 3. No coincidence in both active columns

We prove that the four pairs $(A_j,B_j)$ are distinct.
Two copies agreeing in both terminals agree over a projected lap
except possibly at its last exponent. Their starting inputs differ
by a multiple of $2^{\min(p_i,p_j)}$ for the corresponding integer
lap sums $p_i,p_j$, by affine subtraction. Each lap sum divided by
$n$ is at least $1+W+X$. In view of (2) the pair must involve copy
$3$. Suppose its partner is $j\in\{0,1,2\}$. Then $x_3>x_j$ and
$x_0<x_{j+1}$. Hence $\Delta=T_3-T_j>0$ and for $Z=L(x_3)$,
$$
 h=\frac{x_3-x_j}{2^{p_j}}\ \text{is a positive odd integer},\qquad
              3^n h=2^\Delta x_0-x_{j+1}.                   \tag{4}
$$
In particular
$$
 1+W+X\le p_j/n\le Z\le X+3F+\tau/n<3C-2X,\quad
 X<0.030,\quad L(h)<0.087,\quad \Delta/n>\alpha-X.           \tag{5}
$$

**Partners $j=1,2$.** Let $\rho_i$ be the excess of the lap sum
$p_i/n$ over the sum of the normalized column minima $1+\beta-F$.
All excesses are nonnegative, with
$$
 \sum_{i=0}^3\rho_i=4F+\tau/n,\qquad
 \sum_{i=0}^2\rho_i\le X+3F+\tau/n-Z<0.087 .
$$
For $k=2,j-1$ we get $(T_k-T_j)/n\le\rho_k<0.087$, so
$$
              E(k)=T_3-T_k-p_j>0
$$
by (5) and $p_j/n<3C$. The four $T$ copies have the same additive
term. Thus $2^{T_k}x_{k+1}\equiv2^{T_3}x_0\pmod{3^{nt}}$.
On subtracting the two congruences after division by their powers
of two and using (4), we conclude that $3^{nt}$ divides
$$
                  (2^{E(2)}-2^{E(j-1)})x_0-h .             \tag{6}
$$
This is odd. Also
$$
 E(k)/n+X\le 4F+\tau/n-p_j/n+X
                 <4C-1-W<0.505.
$$
Its absolute value is below $2^{0.506n}$ by (5), whereas
$\alpha t>0.524$. This rules out both partners.

**Partner $j=0$.** We spell out the adjustment to
[the rational argument, §4](quarter-turn.md), which there used
a larger lower bound for $a+w_A$ in a more restricted pattern.
Set $x=x_0,y=x_1,z=x_3,Y=L(y),J=n(a+E_A)$ and $h'=(y-x)/2^J$.
The common prefix makes $h'$ a positive integer and (3) gives
$L(h')<0.197$. By (5), $Y-X\ge Z-2F-\tau/n-X>0.330$.

For an offset $l$ within a lap let $m_l$ be the sum of the column
minima in the preceding $l$ places of the lap and put
$G_l=(\alpha l-m_l)/n$. Lap zero implies
$G_l\ge(71-\tau)/n-X$. From this offset on lap $i=1,2$ to $z$
the increase is at most $(3-i)F-G_l+\tau/n$. By (5), $F>0$
and every intervening log is at least $Z-2F+G_l-\tau/n>0.330$.
Thus $z=3^{2n}2^{-p_1-p_2}y\exp(E)$ with
$0<E\le (2n/3)2^{-0.330n}$. Substituting (4) gives
$$
 R=\frac{2^{2\Delta+J}x^2h'}{2^{p_1+p_2+p_0}h^3}
  =\frac{(1-x/y)\exp(-E)}{(1-x/z)(1-y/(2^\Delta x))^2}.
$$
Both $x/z$ and $y/(2^\Delta x)$ are below $2^{-1.166n}$ by (4)–(5),
whereas $x/y\ge2^{-0.418n}$. The denominator on the right exceeds
$1-x/y$, so $0<1-R\le x/y+E<2^{-0.320n}$. Cancel common powers of
two on the left. Since $R>1/2$, the remaining denominator is at most
$\max(h^3,2x^2h')<2^{0.270n}$ by (5) and $L(h')<0.197$.
This is impossible. The four pairs are therefore distinct.

## 4. Six half-turn mismatches

Assume $\sigma=6$. There are just three unequal pairs of opposite
terminals in the three columns together. The distinctness in §3
requires at least one in $A,B$ for indices $0,2$ and one for $1,3$.
Since $T_1\ne T_3$, this forces $T_0=T_2$. Now $B_0\ne B_2$
because otherwise the two starts $b_0,b_2$ agree through $B,T$
and the prefix of $A$, requiring a log at least $1+W$ by (2)
of [the quarter-turn proof](quarter-turn.md). Both are at most $2C$.
Similarly $A_1\ne A_3$ by comparing $t_0,t_2$ through $T,A$
and the prefix of $B$, since $2C+f_B<1+W$.
We have exhausted the three unequal pairs. Therefore
$$
                   A_0=A_2,\qquad B_1=B_3,\qquad T_0=T_2.
$$
Column $T$ costs four changes. Each of $A,B$ costs either two or
four. If both cost two, (2) forces $A_3=A_0=A_2$ and
$B_2=B_1=B_3$, contradicting the distinctness of pairs $2,3$.
Thus the total is at least ten. Together with (1) this proves
the theorem.

## Background

The input estimates come from [the reciprocal inequality](score.md)
and [the projection argument](shift-orders.md). The use of divisibility
on matching prefixes also occurs in the
[Armstrong half-period research notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-s-unit-approximation-law/README.md),
an AI-assisted source. For published context on cycles see
[C. Hercher, *There are no Collatz m-cycles with m ≤ 91*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf),
Journal of Integer Sequences 26 (2023), Corollary 29 and the
[corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf).

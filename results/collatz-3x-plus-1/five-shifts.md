# Finitely many positive Collatz cycles admit a shift with at most five mismatches

Write a primitive positive integer Collatz cycle on its odd inputs as
$$
  2^{e_i}x_{i+1}=3x_i+1,\qquad i\bmod q,\quad e_i\ge1 .
$$
Here $q$ is the least period on odd inputs. For $0<h<q$ let
$$
             s(h)=\#\{i\bmod q:e_i\ne e_{i+h}\}.
$$

**Theorem.** There are only finitely many such cycles, up to cyclic
permutation, for which $s(h)\le5$ for at least one nonzero shift.
The order $q/\gcd(q,h)$ of the shift is unrestricted.

The proof is ineffective in its final step. It gives no upper bound
on the periods of the exceptional cycles and does not show that the
exceptional set is empty. It uses no verified convergence range.

The main estimate is effective. Align the cycle with its translate
by $h$ and cut both rows immediately after each mismatch. There are two
positions where the minimum of the cycle appears, one in each row.
For $q\ge2^{22}$ and $s(h)\le5$, at least one of the two blocks
containing these positions satisfies
$$
                  \boxed{g x^2<3^k 2^{-q/27}.}               \tag{1}
$$
Here $x<y$ are the two odd inputs at the start of the block, $k$
is the length of the **preceding** block, $A$ is the smaller of
the two exponent sums in the given block, and $g=(y-x)/2^A$ is a
positive integer. The choice of two blocks is independent of the
order of the shift.

The [Armstrong research notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/questions/rotation-distance-finite-exceptions.md)
asks the finiteness question for each fixed number of mismatches.
It records the result through four mismatches and a separate
six-mismatch result for a half-turn. The proof here uses the
four-term identity and application of Evertse's theorem from
that line of work. The new step is a bound using the two occurrences
of the minimum on the full circle. It gives (1) without enumerating
the orders of a rotation or the possible rankings of terminal letters.

## 1. Scales

Put
$$
 \alpha=\log_2 3=1+\beta,\qquad 0.5849<\beta<0.585,\qquad
 p=\sum_i e_i,\quad m=\min_i x_i .
$$
The $x_i$ are distinct positive odd integers by primitivity, and
each is a unit modulo 3 by its incoming step. Let
$$
 L(x)=\frac{\log_2 x}{q},\qquad
 \mu=L(m),\qquad
 \varepsilon=\frac{p-q\alpha}{q}
       =\frac1q\sum_i\log_2(1+1/(3x_i)).
$$
A forward segment of at most $q$ steps adds a correction between
0 and $\varepsilon$ to the normalized log of its homogeneous
multiplier. Thus its increase in $L$ is at most $\beta$ times
its length divided by $q$, plus $\varepsilon$.
Distinctness gives
$$
       0<\varepsilon\le(1+\ln q)/(3q\ln2).
$$
We use the [uniform two-logarithm inequality](approximations.md)
with its [Lean proof](../../ConjectureLab/LogTwoThreeCertificate.lean).
Since $p\le2q$ by the product formula,
$$
 \frac{1}{16p^{15}}\le p\ln 2-q\ln3
      =\sum_i\ln(1+1/(3x_i))\le\frac{q}{3m},
 \qquad m\le 2^{18}q^{16}.
$$
For $q\ge2^{22}$ this gives
$$
     \mu+\varepsilon\le(20+17\log_2 q)/q<10^{-4}.
$$
The right side of the first inequality decreases on this range.
Write $\eta=2(\mu+\varepsilon)<0.0002$ and $\kappa=1/27$.

## 2. Comparing two rows

The cyclic rows of inputs are $(x_i)$ and $(x_{i+h})$.
Zero mismatches would give two distinct fixed points of the
same $q$-step affine map, whose multiplier $3^q/2^p$ is less than 1.
One mismatch is impossible since the total exponent sums agree.
Write $s=s(h)$ and suppose $2\le s\le5$.

Cut both rows at the same positions just after each mismatching
letter. Block $i$ has length $q a_i$ and minimum exponent sum
$q(a_i+E_i)$, with $E_i\ge0$. Thus $\sum a_i=1$.
Write $x<y$ for its two starting inputs in increasing order,
$X_i=L(x),\ Y_i=L(y)$. The order persists through the last
input, because the exponents before the last step agree.
Let $x',y'$ be the outputs on the respective rows starting at $x,y$,
and let $s_x,s_y$ be their exponent sums. The entire additive term
is common in the two expanded recurrences, including the final added 1.
Consequently
$$
             3^{q a_i}(y-x)=2^{s_y}y'-2^{s_x}x'.
$$
As $s_x\ne s_y$ and both outputs are odd, the number
$$
 g_i=\frac{y-x}{2^{q(a_i+E_i)}}
 \quad\text{is an odd positive integer},\qquad
 L(g_i)\le Y_i-a_i-E_i.                                      \tag{2}
$$

The two occurrences of $m$ are in different blocks. Within a block
one row is strictly larger at every input, so it cannot contain $m$.
Call the two blocks marked. At either marked block,
$$
                       E_i\ge X_i-\mu .                       \tag{3}
$$
In fact the prefix before the minimum has excess of its exponent
sum over its length at most $qE_i$. Its homogeneous log increase
is $\beta$ times the normalized prefix length minus the normalized
excess, and the correction is nonnegative. Equations (2) and (3)
give $Y_i-X_i\ge a_i-\mu$ at a mark.

For the two marked blocks $i,j$ we have
$$
                     a_i+a_j+X_i+X_j\le\beta+2\eta.           \tag{4}
$$
To see this, take the signed difference of starting logs of row
two minus row one at every cut. Its values at the marks have
opposite signs because the minimum occurs on opposite rows.
The total variation of this difference around the circle is
at least $2(Y_i-X_i+Y_j-X_j)$. The sum of absolute differences
of normalized block exponent sums equals
$2(p/q-1-\sum E_l)$, by subtracting twice the minima from the
sum of the two row totals. The two rows together contribute at
most $2\varepsilon$ more to the variation through log corrections.
Thus
$$
  Y_i-X_i+Y_j-X_j\le\beta+2\varepsilon-\sum_l E_l .
$$
Use (3) at both marks to obtain (4).

## 3. Counting blocks between the marks

Suppose (1) fails at both marks. By taking logs and applying (2),
each marked $i$ with preceding block length $q a_{i-1}$ satisfies
$$
 \alpha a_{i-1}\le L(g_i)+2X_i+\kappa
       \le Y_i-a_i+X_i+\mu+\kappa .                          \tag{5}
$$
For consecutive marks $i,j$ in cyclic order let $U$ be the sum
of normalized block lengths from $i$ up to, but excluding, $j$.
Here “consecutive marks” allows intervening unmarked blocks.
Following the row that contains $m$ at $i$ leads to the larger
start at $j$. The path from that minimum to this start has length
at most $qU$. Thus
$$
                        Y_j\le\beta U+\mu+\varepsilon .       \tag{6}
$$
This argument needs no assumption on how often the rows change order
along the intervening blocks. Combining (5) and (6) yields
$$
       a_{j-1}+a_j\le\beta(U-a_{j-1})+X_j+\kappa+\eta .        \tag{7}
$$

If the two marks are adjacent on either side, take $U=a_i$,
so $j-1=i$. By (6) and (7),
$$
  (1-\beta)a_i\le\kappa+\eta+\mu+\varepsilon,\qquad
  a_i<0.091,\qquad Y_j<0.054 .
$$
For any block $l$, (2) gives $a_l\le Y_l$ and the log increase
bound gives $Y_{l+1}\le Y_l+\beta a_l+\varepsilon
\le\alpha Y_l+\varepsilon$. Starting at $j$, the at most four
remaining lengths are therefore bounded successively by
$0.054,0.086,0.137,0.218$. Even with $a_i$ these sum to less than 1.
This excludes adjacency.

It remains to consider two arcs of two blocks each, or one of
two and one of three. Start with the two-block arc. Write
$$
                   (a,b)\quad\text{and}\quad(c,d,e)
$$
for the normalized lengths on the two arcs, with marks at $a,c$.
For the second arc of length two use $(c,e)$ and put $d=0$.
Thus $a+b+c+d+e=1$. Let $X,Y$ be the smaller starting logs
at $a,c$ respectively.

The following five inequalities suffice.
$$
 \begin{aligned}
 a+c+X+Y &\le\beta+2\eta,\\
 \alpha a+\beta b+X &\le\beta+\eta,\\
 \alpha d+\beta e+Y &\le\beta+\eta,\\
 b+c &\le\beta a+Y+\kappa+\eta,\\
 e+a &\le\beta(c+d)+X+\kappa+\eta .
 \end{aligned}                                                \tag{8}
$$
The first is (4). For the second, use (6) on the second arc with
$U=c+d+e$, then (2) and (3) at $a$.
For the third, the larger start at $c$ has log at most
$\beta(a+b)+\mu+\varepsilon$. Both outputs after this block have
log at most $\beta(a+b+c)-Y+\eta$, using (3) to subtract its excess.
If $d>0$, the larger of these two logs is at least $d$ by (2).
For $d=0$ it is enough to use nonnegativity of the outputs' logs.
This proves the third inequality. The last two are (7).

## 4. Incompatible bounds on a starting log

By the last two inequalities of (8),
$$
 \begin{aligned}
 1&\le b+\alpha(c+d)+X+\kappa+\eta\\
  &\le\beta(a+c)+Y+\alpha d+X+2(\kappa+\eta).
 \end{aligned}
$$
Bound $a+c$ and $\alpha d$ by (8) to get
$$
 (1-\beta)X\ge1-\beta-\beta^2+\beta(Y+e)
                         -2\kappa-(3+2\beta)\eta .           \tag{9}
$$
On the other hand, using the fourth, second and third inequalities
of (8) gives
$$
 \begin{aligned}
 1&\le\alpha a+Y+d+e+\kappa+\eta,\\
 X&\le\beta+\beta/\alpha-1-\beta b+(\beta/\alpha)Y+e/\alpha
                           +\kappa+(2+1/\alpha)\eta .
 \end{aligned}                                                \tag{10}
$$
Multiply (10) by $1-\beta$ and compare with (9). The coefficients
of $Y$ and $e$ on the right of (9) are larger than their counterparts
in this new upper bound. Since $b,Y,e\ge0$, we conclude
$$
 \frac{2(1-\beta-\beta^2)}{\alpha}
 \le(3-\beta)\kappa+
       \big(3+2\beta+(1-\beta)(2+1/\alpha)\big)\eta .          \tag{11}
$$
Here $1-\beta-\beta/\alpha=(1-\beta-\beta^2)/\alpha$.
The left side of (11) exceeds $0.091$ by $\beta<0.585$.
The right side is less than $2.416/27+5.27\cdot0.0002<0.091$.
This contradiction proves (1).

## 5. Finiteness from the four-term equation

Use a mark satisfying (1) and its preceding block of length $k$.
Let $x<y$ be the starts at the mark, with $y=x+2^A g$.
The preceding block has quotient $g_*$ from (2). Subtract the
two expanded recurrences in that block, dividing out the smaller
power of 2. Choose the sign to put $y$ first. For integers $u,v\ge0$
with $\min(u,v)=0$ and $u\ne v$ we obtain
$$
         \pm3^k g_*=2^u y-2^v x
                    =2^{u+A}g+2^u x-2^v x.                  \tag{12}
$$
This gives four nonzero integers of sum zero, with no vanishing
proper subsum. Indeed no power of 2 times $x$ can cancel
$\pm3^k g_*$, since $k\ge1$ and $3\nmid x$. The two terms with
$x$ cannot cancel each other. This rules out every pair, by
taking complements, and a singleton cannot vanish.

For nonzero $w$ write $[w]=|w|\,|w|_2|w|_3$ for its part coprime
to 6, with the usual normalized prime absolute values. Let $T$
be the largest absolute value in (12), read as a four-term sum.
Then
$$
              \prod [w]\le g_*g x^2<2^{-q/27}T .
$$
The common divisor $D$ of the four terms divides $x$ and hence
is coprime to 6. Dividing all four by $D$ gives a primitive tuple
of height $K=T/D$ and with product of parts at most
$2^{-q/27}K/D^3$.

All cycle inputs are below $2^{0.586 q}$ by the bound from a
minimum in §1. Hence $T<2^{3q}$, using $g_*\le2^{0.586q}$,
$2^{u+A}g=2^u(y-x)$ and $u,v\le p\le2q$.
As the primitive product is at least 1, we have
$$
             2^{q/27}<K<2^{3q},\qquad
             \prod [w/D]<K^{80/81}.
$$
By [Evertse, Corollary 1, p. 227](https://www.numdam.org/item/CM_1984__53_2_225_0/)
with $S_0=\{2,3\}$, $n=3$, $c=1$ and $d=80/81$, only finitely many
such primitive tuples exist. Thus $q$ is bounded. Including the
periods below $2^{22}$ changes nothing about finiteness. For bounded
$q$ there are finitely many exponent words since $p\le2q$, and each
word has at most one fixed point. This proves the theorem.

## Sources and scope

* J.-H. Evertse, [*On sums of S-units and linear recurrences*](https://www.numdam.org/item/CM_1984__53_2_225_0/),
  Compositio Mathematica **53** (1984), 225–244, Corollary 1.
  This is the published finiteness input.
* [Two logarithms with a uniform constant](approximations.md)
  supplies the elementary estimate on the minimum. A polynomial
  lower bound from the theory of linear forms in logarithms would
  suffice if no threshold for (1) were wanted.
* The [four-term local relation](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-six-mismatch-local-law/README.md)
  and [half-turn finiteness proof](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-six-mismatch-finiteness.md)
  in the Armstrong repository give the related half-turn argument.
  Its [survey of small rotation orders](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/few-mismatch-rotation-orders-sweep/README.md)
  and [near-circuit exploration](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/near-circuit-rotation-forced-relation/README.md)
  discuss the five-mismatch case heuristically. These are
  AI-assisted research notes. Here (1) uses the two actual
  minimum positions and applies to every order and every pattern.

# Six mismatches in a rotation of a Collatz exponent word

Consider a primitive positive integer Collatz cycle written on its odd inputs,
$$
              2^{e_i}x_{i+1}=3x_i+1,\qquad e_i\ge1,\quad i\bmod q.
$$
Here $q$ is the least period on odd inputs. For $0<h<q$ write
$$
                  s(h)=\#\{i\bmod q:e_i\ne e_{i+h}\}.
$$

**Theorem.** Up to cyclic permutation, only finitely many such cycles
have $s(h)\le6$ for some nonzero shift. The order $q/\gcd(q,h)$ of
the shift is unrestricted.

The proof gives an explicit estimate on a sum of three or four integers.
For $q\ge2^{22}$, a rotation with at most six mismatches produces
a zero sum of nonzero integers $w_1,\ldots,w_l$, $l\in\{3,4\}$,
with no nonempty proper zero subsum, satisfying
$$
 T=\max_j|w_j|<2^{3q},\qquad
 \boxed{\displaystyle\prod_j [w_j]<2^{-q/80}T.}               \tag{1}
$$
Here $[w]$ denotes the positive part of $|w|$ coprime to 6 after
removing all powers of 2 and 3. The product of the 2-part and 3-part
of $\gcd_j(w_j)$ is at most $6q$. The sums used are explicit block
identities below. The passage from (1) to finiteness uses a theorem
of Evertse and is ineffective. In particular it gives no exclusion
of any specified large period.

The argument follows both copies of the cycle minimum in the alignment
with its translate. Their positions divide the circle into two arcs.
With at most six mismatches, either one arc has at most two blocks or
both arcs have three. The short arc controls the first block on the
other side through an identity spanning two blocks. No classification
of possible rotation orders is needed.

## 1. Scale and cuts

Set
$$
 \begin{gathered}
 \alpha=\log_2 3,\quad \beta=\alpha-1,\quad \gamma=1-\beta,\qquad
                    0.5849<\beta<0.585,\\
 p=\sum_i e_i,\quad L(z)=q^{-1}\log_2 z,\quad m=\min_i x_i,\quad
 \mu=L(m),\\
 \varepsilon=p/q-\alpha
 =\frac1q\sum_i\log_2(1+1/(3x_i)),\quad \rho=\mu+\varepsilon.
 \end{gathered}
$$
The bounds on $\beta$ follow from $2^{15849}<3^{10000}$ and
$3^{1000}<2^{1585}$. All $x_i$ are odd and prime to 3 by their incoming
steps. Primitivity makes them distinct. Multiplying the step equations
gives $p\le2q$ and the displayed expression for $\varepsilon$.
On any segment of at most $q$ steps the correction to the homogeneous
change in $L$ lies in $[0,\varepsilon]$. Thus a segment of normalized
length $a$ increases $L$ by at most $\beta a+\varepsilon$.

By distinctness, $\varepsilon\le(1+\ln q)/(3q\ln 2)$. The
[uniform estimate for two logarithms](approximations.md) with its
[Lean proof](../../ConjectureLab/LogTwoThreeCertificate.lean) gives
$$
 \frac1{16p^{15}}\le p\ln 2-q\ln 3
   =\sum_i\ln(1+1/(3x_i))\le\frac{q}{3m},
 \qquad m\le2^{18}q^{16}.
$$
Assume henceforth that $q\ge2^{22}$. It follows that
$$
 \rho\le(20+17\log_2 q)/q<10^{-4},\qquad L(x_i)\le\beta+\rho<0.586.
                                                               \tag{2}
$$
The first bound decreases in this range. The second follows by
starting at the minimum.

Align the rows of inputs $(x_i)$ and $(x_{i+h})$. If $s(h)=0$, two
distinct inputs would be fixed by the same affine map with multiplier
$3^q/2^p<1$. A single mismatch is impossible by equality of the total
exponent sums. Cut the rows at the same positions immediately after
each mismatch, giving $s=s(h)$ blocks, $2\le s\le6$. A block includes
its last input, at which its two exponents differ. Its outputs are
the starts of the next block.

Index the blocks cyclically. Block $i$ has length $qa_i$, smaller
exponent sum $q A_i=q(a_i+E_i)$ and larger sum $q(A_i+P_i)$.
Then
$$
 \sum_i a_i=1,\qquad E_i\ge0,\qquad P_i>0,\qquad
 \tfrac12\sum_i P_i=\beta+\varepsilon-\sum_i E_i.
$$
Let $x<y$ be the starts of this block in increasing order, and write
$X_i=L(x),\ Y_i=L(y),\ D_i=Y_i-X_i$. Ordering is preserved through
the last input since all earlier exponents match. Let $u,v$ be the
outputs of the rows starting at $y,x$ respectively, in that order
even if they reverse. Subtraction cancels the common additive term
in the two affine expansions. Since the outputs are odd and the
exponent sums unequal, we have
$$
 \begin{gathered}
 g_i=(y-x)/2^{qA_i}\quad\text{a positive odd integer},\qquad
 Z_i=L(g_i)\le Y_i-A_i,\\
 3^{qa_i}g_i=2^{qr}u-2^{qs'}v,\qquad
 \min(r,s')=0,\quad |r-s'|=P_i .                              \tag{3}
 \end{gathered}
$$
Here $qr,qs'$ are the excesses of the two sums over $qA_i$.
For $j=i+1$ adding the two log changes gives
$$
 X_j+Y_j\le X_i+Y_i+2\beta a_i-2E_i-P_i+2\varepsilon.           \tag{4}
$$

## 2. Two marks

Each row contains $m$ exactly once. In any block one of the rows
is strictly larger at every input, so the two occurrences are in
different blocks. Mark those blocks. The smaller row is different
at the two marks. At each mark $i$,
$$
                 E_i\ge X_i-\mu,\qquad D_i\ge a_i-\mu.        \tag{5}
$$
Indeed, the excess of the prefix exponent sum before the minimum
over the prefix length is at most $qE_i$, even when the minimum
is the last input. The log change to the minimum is at least
$-E_i$. Now use $Y_i\ge A_i$ from (3).

For marks $i,k$ the signed difference of the two starting logs in
fixed row order takes values of opposite signs. Its total variation
around the cuts is at least $2(D_i+D_k)$ and at most
$\sum_l P_l+2\varepsilon$, since each row contributes at most
$\varepsilon$ in corrections over a full circuit. Hence
$$
 D_i+D_k+\sum_l E_l\le\beta+2\varepsilon,\qquad
 a_i+a_k+X_i+X_k\le\beta+4\rho .                              \tag{6}
$$
An arc from $i$ to $k$ includes $i$ and stops just before $k$.
If its normalized length is $U$, the row containing $m$ in $i$
leads to the larger start in $k$, so
$$
                           Y_k\le\beta U+\rho.                 \tag{7}
$$

## 3. Two forms of the same transition

Put
$$
                    \delta=1/80,\qquad t=1/75 .
$$
Assume that (1) fails for every sum used below. For each sum we
verify the nondegeneracy, height and gcd conditions directly. Thus
we may use
$$
                         L(T)\le\sum_j L([w_j])+\delta .       \tag{8}
$$
In (3) take the sign that lists the larger next input $y_j$ first.
With $x_j<y_j$ now denoting the two starts of block $j=i+1$ in
increasing order, and $(R,S)$ a permutation of $(r,s')$, we have
$$
 \pm3^{qa_i}g_i
 =2^{qR}y_j-2^{qS}x_j
 =2^{q(R+A_j)}g_j+2^{qR}x_j-2^{qS}x_j .                     \tag{9}
$$
Use the last expression first as a sum of four terms after moving
the left side over, then as a sum of three by combining the terms
containing $x_j$.

All terms are nonzero. In the four-term sum the left side cannot
cancel a power of 2 times $x_j$ since $3\nmid x_j$. The two terms
with $x_j$ cannot cancel each other. Taking complements excludes
all remaining cancelling pairs. In a three-term zero sum of nonzero
integers no proper nonempty subsum can vanish. The heights are below
$2^{3q}$ by (2), since $g_i\le y_i$, $R,S\le p/q\le2$ and
$2^{qA_j}g_j=y_j-x_j$. The gcd is odd by (3). It is prime to 3
in the four-term case. In the three-term case its 3-part divides
the 3-part of $2^{qP_i}-1$, which is at most $3qP_i\le6q$.
Indeed for odd $n$ one has $3\nmid 2^n-1$, and for even $n$,
$v_3(2^n-1)=1+v_3(n)$ by lifting the exponent.

Comparing the left side of (9) with (8), and cancelling $Z_i$,
we obtain
$$
 \alpha a_i\le Z_j+2X_j+\delta,\qquad
 \alpha a_i\le Z_j+X_j+P_i+\delta .                           \tag{10}
$$
Two consequences will be used repeatedly.

* By the second inequality, (3) and (4),
  $$
        \gamma a_i+A_j\le X_i+Y_i-2E_i+\delta+2\varepsilon.
                                                               \tag{11}
  $$
  At a mark the right side is at most $D_i+\delta+2\rho$.
* Suppose an arc from one mark to the next mark $k$ has normalized
  length $U$ and its last block has normalized length $b$. Applying
  the first inequality in (10) to that last block and using (3),
  (5), (7) at $k$ gives
  $$
                b+a_k\le\beta(U-b)+X_k+\delta+2\rho.          \tag{12}
  $$

If two marks $i,k$ are adjacent in either direction, choose the
arc $U=a_i$. By (7) and (12),
$\gamma a_i\le\delta+3\rho<t$, so $a_i<0.033$ and $Y_k<0.020$.
For any block $l$,
$a_l\le Y_l$ and $Y_{l+1}\le\alpha Y_l+\varepsilon$.
Starting at $k$, the at most five remaining lengths are bounded
successively by $0.020,0.032,0.051,0.081,0.129$. Together with
$a_i$ these sum to less than 1. Thus both arcs have at least
two blocks.

## 4. A two-block arc

We now label blocks by their normalized lengths in lowercase letters,
using the labels as subscripts. If a length is repeated, the labels
still refer to the indicated positions. Let an arc have blocks
$(a,b)$, and let $c$ be the mark following $b$. Write $X=X_a$
and $Y=X_c$ for the smaller starting logs at the two marks.
We claim
$$
                         2a+c+X\le\beta+2t .                  \tag{13}
$$

Use (3) at $a$ with the original ordering. The output $v$ on
the row starting lower satisfies
$$
           s'+L(v)\le X+\beta a-E_a+\varepsilon
                         \le\beta a+\rho .                    \tag{14}
$$
Use (3) as a three-term sum. Its height is $2^{qr}u<2^{3q}$,
the gcd is prime to 6 by oddness of $g_a$ and $3\nmid u$,
and all three terms are nonzero. Hence (8) gives
$$
             r\le Z_a+L(v)+\delta
                 \le D_a-\gamma a+\delta+2\rho .             \tag{15}
$$

The row starting higher at $a$ must reach the smaller start $x_c$
at $c$, since the marks lie on opposite rows. This holds whether
or not the order changes at the end of $a$. If its exponent sum
in $b$ is $qS_b$, then
$$
       2^{qS_b}x_c=3^{qb}u+C_b,\qquad
       0<C_b<3^{qb}2^{qE_b}.
$$
In fact each prefix of length $j<qb$ has exponent sum at most
$j+qE_b$ since the two rows match on that prefix. The affine
expansion gives the bound by summing
$3^{qb-1-j}2^{j+qE_b}$ for $0\le j<qb$.

Eliminate $u$ to get
$$
 \begin{aligned}
 2^{q(r+S_b)}x_c-3^{q(a+b)}g_a
     &=3^{qb}2^{qs'}v+2^{qr}C_b=:\Theta>0 .
 \end{aligned}                                                 \tag{16}
$$
Treat $\Theta$ as one integer. Again the three terms are nonzero.
The gcd is prime to 6 by the second and first terms on the left,
respectively. The height is $2^{q(r+S_b)}x_c<2^{3q}$ since
$q(r+S_b)$ is at most the exponent sum on one row over the two
blocks, hence at most $p$. Now
$$
 L(\Theta)\le\alpha b+\max\{\beta a+\rho,r+E_b\}+1/q .
$$
Apply (8) using $T\ge3^{q(a+b)}g_a$ and cancel $Z_a$ to obtain
$$
             \alpha a\le Y+\max\{\beta a,r+E_b\}
                                   +\delta+\rho+1/q .         \tag{17}
$$
If the maximum is $\beta a$, then $a\le Y+\delta+\rho+1/q$.
Adding this to $a+c+X+Y\le\beta+4\rho$ proves (13).
Otherwise (15) gives
$$
             2a\le Y+D_a+E_b+2\delta+3\rho+1/q,
$$
since $\alpha+\gamma=2$. By (5) and (6),
$$
              Y+D_a+E_b+c+X\le\beta+3\mu+2\varepsilon.
$$
This proves (13) also in this case, as
$2\delta+6\rho+1/q<2t$.

## 5. The two possible shapes

### Three blocks on each arc

Label the arcs $(a,b,c)$ and $(d,e,f)$ with marks at $a,d$,
and put $X=X_a,\ Y=X_d$. Inequality (11) at both marks and
(5)–(6) give
$$
          \gamma(a+d)+b+e\le\beta-X-Y+2t ,
$$
using $2\delta+6\rho<2t$. Inequality (12) gives
$$
       c+d\le\beta(a+b)+Y+t,\qquad
       f+a\le\beta(d+e)+X+t.
$$
Adding these and using $\sum a_i=1$,
$$
 \begin{aligned}
 1 &\le\beta(a+d)+\alpha(b+e)+X+Y+2t\\
   &\le\alpha\beta+(\beta-\alpha\gamma)(a+d)
                   -\beta(X+Y)+2(\alpha+1)t\\
   &\le\alpha\beta+2(\alpha+1)t<1 .
 \end{aligned}
$$
Indeed $\beta-\alpha\gamma=\beta+\beta^2-1<0$ and
$\alpha\beta+2(\alpha+1)t<0.928+5.2/75<1$.

### Two blocks on one arc and two to four on the other

Label the arcs $(a,b)$ and $(c,d,e,f)$ with marks at $a,c$,
and write $X=X_a,\ Y=X_c$. Use $e=0$ for the arc $(c,d,f)$
and $d=e=0$ for $(c,f)$. Zeroes are for summation only.
By (7), $Y_c\le\beta(a+b)+\rho$. We claim
$$
 \begin{aligned}
 d&\le\beta(a+b)-Y-\gamma c+t,\\
 e&\le\beta(a+b)+2\beta c-Y-\gamma d+t.                       \tag{18}
 \end{aligned}
$$
For the first inequality apply (11) at the mark $c$ and use
$D_c=Y_c-Y$. This works also when $d=0$, since the actual next
block has nonnegative length. For the second, when $e>0$ use
(11) at $d$ and (4) at $c$. In detail,
$$
 \begin{aligned}
 \gamma d+e
   &\le X_d+Y_d+\delta+2\varepsilon\\
   &\le Y+Y_c+2\beta c-2E_c+\delta+4\varepsilon\\
   &\le\beta(a+b)+2\beta c-Y+\delta+5\rho .
 \end{aligned}
$$
Here $\delta+5\rho<t$. If $e=0$, the first inequality in (18)
shows that the right side of the second is at least
$\beta d+(\gamma+2\beta)c\ge0$.

Since (12) gives $b+c\le\beta a+Y+t$, (18) implies
$$
 \begin{aligned}
 c+d+e
  &\le\alpha\beta(a+b)+(\alpha+\beta^2)c-\alpha Y+\alpha t\\
  &\le 2\alpha\beta a-\alpha\gamma b+\beta^2c+2\alpha t.
 \end{aligned}
$$
On the other arc (12) gives $f+a\le\beta(c+d+e)+X+t$. Thus
$$
 \begin{aligned}
 1&\le b+\alpha(c+d+e)+X+t\\
  &\le 2\alpha^2\beta a+(1-\alpha^2\gamma)b
                               +\alpha\beta^2c+X+(2\alpha^2+1)t\\
  &\le\alpha^2\beta(2a+c+X)+(2\alpha^2+1)t\\
  &\le\alpha^2\beta^2+(2\alpha^2\beta+2\alpha^2+1)t<1 .
 \end{aligned}
$$
The penultimate line uses $\alpha^2\gamma>1$ and
$\alpha^2\beta>1$. The last uses (13), $\alpha^2\beta^2<0.862$
and $2\alpha^2\beta+2\alpha^2+1<9$.

Both cases are impossible. This proves (1).

## 6. Primitive tuples and finiteness

Let $D$ be the positive gcd of the terms in a sum satisfying (1)
and put $K=T/D$. Write $D=D_0D_1$ where $D_1=[D]$. The preceding
gcd checks give $D_0\le6q<2^{q/2000}$ for $q\ge2^{22}$. Dividing
out $D$ preserves the nonvanishing of proper subsums and gives
$$
 1\le\prod_{j=1}^l[w_j/D]
    <2^{-q/80}\frac{D_0}{D_1^{l-1}}K
    <2^{-3q/250}K .
$$
In particular $2^{3q/250}<K<2^{3q}$ and the product is smaller
than $K^{249/250}$. Apply [Evertse, Corollary 1, p. 227](https://www.numdam.org/item/CM_1984__53_2_225_0/)
with $S_0=\{2,3\}$, $n=l-1\in\{2,3\}$, $c=1$, $d=249/250$.
There are only finitely many primitive tuples of this kind.
The lower bound on $K$ then bounds $q$ ineffectively. For bounded
$q$, including $q<2^{22}$, the constraint $p\le2q$ leaves finitely
many exponent words, and each full affine word has at most one
fixed point. This proves the theorem.

## Sources and status

* J.-H. Evertse, [*On sums of S-units and linear recurrences*](https://www.numdam.org/item/CM_1984__53_2_225_0/),
  Compositio Mathematica **53** (1984), 225–244, Corollary 1.
  This supplies the published finiteness theorem for integer tuples.
* [Two logarithms with a uniform constant](approximations.md)
  supplies the estimate on the minimum in (2). No convergence
  verification up to a large starting value is assumed.
* The [Armstrong research notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/questions/rotation-distance-finite-exceptions.md)
  asks about each fixed mismatch bound. See its
  [three- and four-term relations](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-six-mismatch-local-law/README.md),
  [half-turn case with six mismatches](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-six-mismatch-finiteness.md),
  and [chain identity](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/mismatch-chain-ridout-criterion/README.md).
  These are AI-assisted research notes. Equations (9) and (16)
  use those ideas. Here the two actual occurrences of the minimum
  and the estimate (13) handle arbitrary rotations. The argument
  above is a research manuscript pending independent review.

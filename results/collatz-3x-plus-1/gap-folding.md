# Comparing sparse divisors across many cuts of a pair of Collatz paths

This note strengthens the effective obstruction in [Simultaneous sparse divisibility conditions for a long delay](gap-diagonal.md), denoted GD, and [Rigidity of the lengths](gap-slopes.md), denoted GS. We retain the number of odd inputs of a single transition **bounded in terms of the delay parameter alone**. We obtain a logarithmic saving in the spread of the adjusted lengths and consequently in the logarithm of the product of the pairwise gcds. All arguments are unconditional.

Use $T(2z)=z$ and $T(2z+1)=3z+2$. Let $u_i(z)$ count the odd inputs before step $i$. Set $\gamma=\log_2 3$ and use $\log$ for binary logarithms, $\ln$ for natural logarithms. Put
$$
                 N(M)=\frac{\ln M}{\ln\ln M}\qquad (M\ge3).
$$

## 1. Statement

Fix a rational $0<\delta\le1$. Suppose positive integer starts $x,y$ and nonnegative integers $b,t,M$ satisfy
$$
 \begin{gathered}
   |x-y|\le2^b,\quad u_t(x),u_t(y)\le M,\quad
      (T^t x,u_t(x))\ne(T^t y,u_t(y)),\qquad
      t-b\ge\delta M^2.                                          \tag{1}
 \end{gathered}
$$

**Theorem 1.** For sufficiently large $M$ all conclusions of GD, Theorem 1 hold, with the following additional estimates on the *same* transition:
$$
 \begin{split}
     W&:=\max_i\ell_i-\min_i\ell_i
              \ll_\delta \frac{M}{N(M)},\\
     \log D_0&:=\log\prod_{i<j}\gcd(2^{\ell_i}-3^k,\,2^{\ell_j}-3^k)
              \ll_\delta\sqrt{\frac{M}{N(M)}} .
 \end{split}                                                       \tag{2}
$$
Here $k\ll_\delta1$ and the threshold and constants are effective. The bounds apply to any identity transition obtained at success in GD, §2.3, with the original choice of its fixed batch size. No further refinement depending on a target saving is needed.

We describe the two ingredients. First, we assign two rational numbers to each cut of the successful type. Their linear combination is the actual integer difference at that cut. Along the interval between two cuts the rational numbers satisfy the individual affine recurrences unless the number of odd inputs is at least a fixed multiple of $N(M)$. Second, on any interval of exact recurrences, reducing modulo each of the large divisors in GD puts a constraint on its length. A common translation of the binary positions makes the congruence an equality of two positive sums with uniquely determined orders at three.

## 2. Rational coordinates on all cuts of one type

Write $s,\beta,\theta$ for the constants of GD, §1. Apply GD through the identity transition. There is a set $\mathcal C$ of at least $c_\delta M$ cuts of the same type with a fixed positive difference $h$ of the two odd counts, after orienting the rows as in GD. We have
$$
  \beta M/3\le h\le M,\qquad
   g_a=3^h Y_a-X_a=\sum_l A_l2^{p_{al}},\quad
             0\le p_{al}\le\theta M\quad(a\in\mathcal C),          \tag{3}
$$
where $X_a,Y_a$ are the actual states, the row $X$ having the higher count. Distinct cuts are at least $20M$ apart.

Choose the identity transition of GD with initial cut $a_0$, length $L_0$, and $k\le K_\delta$ odd inputs per row. Its two full ordered lists have positions $u_r,v_r$ for $1\le r\le k$, each at least $\beta M$ and less than $L_0-\beta M$. Each event is assigned to one label $l$, each label has at least one event of each row, and the labels are grouped into classes $i=1,\ldots,m$ with equal adjusted length $\ell_i$ in each class. Thus
$$
        19M\le\ell_i\le C_\delta M,\qquad
          |\ell_i-L_0|\le\theta M,\qquad Q_i=2^{\ell_i}-3^k.
$$
Use $I_i,J_i$ for the two index sets in class $i$, and write $l_X(r),l_Y(r)$ for the labels assigned to the two events with index $r$. Define integers at every cut $a\in\mathcal C$ by
$$
 \begin{split}
   U_i(a)&=\sum_{r\in I_i}2^{u_r+p_{a,l_X(r)}-p_{a_0,l_X(r)}}3^{k-r},\\
   V_i(a)&=\sum_{r\in J_i}2^{v_r+p_{a,l_Y(r)}-p_{a_0,l_Y(r)}}3^{k-r}.
 \end{split}
$$
All the binary exponents lie in $[0,\ell_i)$ by the margins and $2\theta<\beta$. They need not be in order at an arbitrary cut. By GD (10) for each individual label, multiplied by $2^{p_{al}-p_{a_0 l}}$,
$$
   \widehat X_a=\sum_i\frac{U_i(a)}{Q_i},\qquad
   \widehat Y_a=\sum_i\frac{V_i(a)}{Q_i},\qquad
        3^h\widehat Y_a-\widehat X_a=g_a.                         \tag{4}
$$

Take any two cuts $a<a'$ in $\mathcal C$, set $L=a'-a$, and let $n$ be the number of odd steps in either row between them. These counts agree because $h$ is fixed. We have
$$
             1\le n\le M,\qquad 20M\le L\le3(2n+1)M              \tag{5}
$$
by the simultaneous halving bound in [GO, §2](gap-obstruction.md#2-cuts-with-few-nearby-odd-inputs). Write $C_X,C_Y$ for the two affine constants of the actual words between these cuts. Each is a sum of $n$ terms $2^p3^{n-r}$, $1\le r\le n$. Define
$$
  E_X=2^L\widehat X_{a'}-3^n\widehat X_a-C_X,\qquad
  E_Y=2^L\widehat Y_{a'}-3^n\widehat Y_a-C_Y .
$$
The actual affine recurrences and (4) give
$$
                              E_X=3^h E_Y.                       \tag{6}
$$
We call the pair exact if both errors vanish. Exactness composes at an intermediate cut by the affine recurrence.

### 2.1. The cost of failure of exactness

**Lemma 2.** Every pair which is not exact has $n\gg_\delta N(M)$.

*Proof.* Multiply (6) by $\prod_i Q_i$ and expand. Each side after removal of $3^h$ on the right is a signed sum of at most
$$
                     q\le 2^m(k+n)
$$
binary powers with nonzero integer coefficients of modulus at most $H=3^{n+mk}$. In fact the two endpoint expressions in one row have $2k$ terms multiplied by products of $m-1$ binomials, and the actual word contributes $n$ terms multiplied by $m$ binomials. Positions are nonnegative integers. For $3^h V=U\ne0$ with these data, the proof of [GS, Lemma 2](gap-slopes.md#1-a-separation-lemma) gives, for an effective absolute $C$,
$$
             \gamma h\le(1+\log(2qH))[C\ln(3h)]^{2q}.             \tag{7}
$$
Indeed on a minimal mixed vanishing part with ordered positions $0=r_1\le\cdots\le r_j$ after translation, each next position satisfies
$$
      1+\log(2qH)+r_{i+1}
        \le C\ln(3h)\big(1+\log(2qH)+r_i\big)
$$
by the two-base estimate of Yu there. The part has at most $2q$ terms and its two nonzero totals have ratio $3^h$ in absolute value. This proves (7) uniformly for growing $q,H$. Since $m\le k\le K_\delta$, $q\ll_\delta n$ and $1+\log(2qH)\ll_\delta n$. Taking logs of (7), with $h$ between $\beta M/3$ and $M$, gives
$$
                      \ln M\ll_\delta n\ln\ln M
$$
for all sufficiently large $M$. This proves the lemma. $\square$


## 3. Reducing the exponents at an exact pair

Let $\rho=(100 K_\delta^2)^{-1}$ with $K_\delta\ge1$.

**Lemma 3.** At an exact pair with $n\le\rho M$,
$$
                   |n-kL/\ell_i|\le3k\qquad(1\le i\le m).       \tag{8}
$$
In particular $n W\ll_\delta M$.

*Proof.* Use just $E_Y=0$. On multiplying by $\prod_j Q_j$ and reducing modulo $Q_i$ we obtain
$$
     2^L V_i(a')\equiv 3^n V_i(a)\pmod{B_i},\qquad
     B_i=\frac{Q_i}{\gcd(Q_i,\prod_{j\ne i}Q_j)} .
$$
The product of the pairwise gcds in GD (5) bounds the denominator in this expression for $B_i$, by considering valuations separately. Thus
$$
                  \log B_i\ge\ell_i-1-O_\delta(\sqrt M).         \tag{9}
$$
Moreover $2^{\ell_i}\equiv3^k\bmod B_i$.

Write $\ell=\ell_i$ temporarily. There are at most $2k$ binary positions on both sides of the congruence together, counting $L$ on the left. Choose a common integer shift $0\le z<\ell$ so that after adding $z$ all residues modulo $\ell$ avoid
$$
                 [\ell-G,\ell),\qquad G=\lfloor\ell/(4k)\rfloor .
$$
Each position forbids just $G$ possible shifts and $2kG\le\ell/2$. Multiply both sides by $2^z$. For each resulting binary position $e$ replace $2^e$ by
$$
                    2^{e\bmod\ell}3^{k\lfloor e/\ell\rfloor}.
$$
This operation respects the congruence. On the left $\lfloor e/\ell\rfloor$ is between $L/\ell-1$ and $L/\ell+2$, and on the right it is zero or one. By (5) and $\ell\ge19M$ one has $L/\ell\le n$. Thus every new ternary exponent is at most $k(n+3)$ on either side, and both resulting integers are positive and at most
$$
                         k\,2^{\ell-G}3^{k(n+3)} .
$$
This is strictly less than $B_i$ for sufficiently large $M$. Indeed $G\ge19M/(4K_\delta)-1$, while $\gamma k n\le\gamma M/(100 K_\delta)$. The remaining terms of (9) and of the logarithm of the bound are $O_\delta(\sqrt M+1)$.

We have obtained equality in the integers. On each side the ternary exponents are pairwise distinct modulo $k$, because the original exponents $k-r$ for $r\in J_i$ are distinct, the replacements add multiples of $k$, and $n$ is common on the right. Hence each side has a unique term of least order at three and the two minima agree. The minimum lies in
$$
              [kL/\ell-k,\,kL/\ell+3k)\quad\text{on the left},
            \qquad [n,n+2k)\quad\text{on the right}.
$$
This proves (8). For any two classes,
$$
     n|\ell_i-\ell_j|
           \le |n\ell_i-kL|+|n\ell_j-kL|
           \le3k(\ell_i+\ell_j)\ll_\delta M .                    \tag{10}
$$
This finishes the proof. $\square$

## 4. Counting disjoint failures

Let $b_*$ be the number of consecutive pairs in the ordered set $\mathcal C$ which are not exact. We have the more precise estimates
$$
                      W\ll_\delta 1+b_*,
             \qquad b_*\ll_\delta M/N(M).                         \tag{11}
$$
For the second estimate, such consecutive intervals have disjoint interiors and their odd counts in one row sum to at most $M$. Apply Lemma 2.

For the first, split $\mathcal C$ at every nonexact pair. Subdivide each resulting list according to which of at most $1+\lfloor1/\rho\rfloor$ intervals of width $\rho M$ contains the absolute odd count in row $X$ at the cut. These counts increase strictly by (5). The number of nonempty lists after both operations is at most $(1+b_*)(1+\lfloor1/\rho\rfloor)$. A largest list contains at least
$$
              \frac{c_\delta M}{(1+b_*)(1+\lfloor1/\rho\rfloor)}
$$
cuts. By the second estimate of (11) this tends to infinity with an effective threshold. Its first and last cuts form an exact pair by composition, with $n\le\rho M$ and $n\gg_\delta M/(1+b_*)$. Now (10) proves the first estimate. By GD (5) we have $\log D_0\ll_\delta 1+\sqrt W$, proving Theorem 1. $\square$

Thus a large spread of lengths forces many disjoint failures of the two rational recurrences. For example, if every consecutive pair has fewer than $c'_\delta N(M)$ odd inputs in one row for a sufficiently small fixed $c'_\delta>0$, then $W$ and the denominators of the classes are bounded in terms of $\delta$ alone. In general the argument leaves open how many failures can occur and whether one can always take a single length. The one-class multiplicative order obstruction of GD is still present.

## Sources

* [GD, Simultaneous sparse divisibility conditions for a long delay](gap-diagonal.md), §§1–3. We use the transition before combining its labels as well as the pairwise gcd bound.
* [GS, Rigidity of the lengths in simultaneous divisibility conditions](gap-slopes.md), §1, and [GO, A sparse divisibility obstruction to long delays before a Collatz meeting](gap-obstruction.md), §2.
* K. Yu, [*p-adic logarithmic forms and group varieties III*](https://doi.org/10.1515/forum.2007.009), as specialized in Y. Bugeaud, [*On the digital representation of integers with bounded prime factors*, Theorem 2.3](https://arxiv.org/pdf/1609.07926#page=4).
* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, [*Linear equations in variables which lie in a multiplicative group*](https://arxiv.org/abs/math/0409604), Annals of Mathematics **155** (2002), 807–836, Theorem 1.1, used in GD.

This is a research manuscript pending independent review. Its bounds are necessary conditions at a given budget. No effective upper bound on the last budget satisfying (1) is claimed.

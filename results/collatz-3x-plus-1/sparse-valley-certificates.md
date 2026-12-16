# Short certificates using two kinds of valley

Consider a closed walk of the shortcut Collatz map $T(2x)=x$, $T(2x+1)=3x+2$, with positive minimum $z$, length $p>0$, odd count $d$ and at most $k$ even-to-odd transitions. Starting at $z$, group its parity word in pairs $1^a0^c$. The first input is odd and the last is even. There is precisely one pair for each transition, including the last edge to $z$. A repeated lap is allowed.

Write
$$
 h(x)=\log_2(x+1),\qquad \Gamma=46/29,\qquad
 g=p\ln 2-d\ln 3 .
$$
The [elementary bounds for the valley search](sparse-valley-search.md#2-logarithmic-charge-and-period) give $0<zg\le k$, $29p<46d+42k$ and $z<2^{148+32k}$. For the second inequality use $g\le k$, $\log_2 3<46/29$ and $29<42\ln 2$. These facts are independent of the interval theorem. We develop a short certificate which may apply even when the inequality $zg\le k$ alone is too weak.

## 1. The low sources have two effects

Choose an integer $n$ such that $z<Y=2^n$. Call a pair *low* if its initial value is below $Y$, and *high* otherwise. Let $\ell$ and $j$ be the numbers of low and high pairs. Then
$$
 1\le\ell,\qquad \ell+j\le k,\qquad
 zYg\le\ell Y+jz,\qquad
 17d+46n\le17\ell n+46n\Gamma^j. \tag{1}
$$
Indeed, the initial source is low. For a pair from $v$ to $w$, the exact identity
$$
 2^a(2^cw+1)=3^a(v+1)
$$
gives
$$
 (a+c)\ln2-a\ln3+\ln w-\ln v\le\ln(1+1/v)\le1/v.
$$
The sum telescopes, with the low terms at most $1/z$ and the high terms at most $1/Y$.

Also $2^a\mid v+1$, so $a\le h(v)$ and $h(w)\le h(v)+17a/29\le\Gamma h(v)$. After any initial sequence of pairs with $j'$ high sources the current height is at most $n\Gamma^{j'+1}$. This holds initially, a low source resets the next bound to $n\Gamma$, and a high source raises the exponent by one. A low source therefore contributes at most $n$ odd inputs. High sources in chronological order contribute at most $n\Gamma,n\Gamma^2,\ldots,n\Gamma^j$. This proves the last inequality of (1). The count and charge inequalities use the very same $\ell,j$.

Let $1\le L\le\ell\le R\le k$. Put
$$
 D(n,s)=\left\lfloor\frac{29n(46^s-29^s)}{17\cdot 29^s}\right\rfloor,\qquad
 D_L=D(n,k-L+1)+(L-1)n .
$$
Then
$$
 d\le D_L,\qquad g\le R/X+(k-R)/Y\quad\text{if }0<X\le z<Y. \tag{2}
$$
To verify the first estimate, use $j\le k-\ell$ and bound $d$ by $\ell n+n\sum_{u=1}^{k-\ell}\Gamma^u$. Replacing $\ell$ by $L$ removes $\ell-L$ terms equal to $n$ and adds the same number of terms at least $n$. Summing the resulting geometric progression gives $D_L$ after rounding down. For the second estimate, use $1/X\ge1/Y$ and the upper endpoint $R$. Thus each interval of counts needs just one row with two different endpoints.

## 2. Integer rows for a lower gap

Take positive $H$ and nonnegative $A$ such that
$$
 A\ln2\le H\ln3\le(A+2)\ln2 .
$$
For example, the [binary enclosure](sparse-valley-search.md#4-exact-comparisons-with-short-integers) gives $H=2^s$ and $A=\operatorname{binary}(s)$. Given an upper bound $D$ on $d$, a row consists of four nonnegative integers $(q,a,r,b)$ satisfying
$$
 \begin{gathered}
 qb=ra+1,\qquad 0<r,\qquad b\le r,\\
 a(A+2)<qH,\qquad rH<bA,\qquad 46D+42k<29(q+r).
 \end{gathered} \tag{3}
$$
Define $B=693(qH-a(A+2))$. Then
$$
 g> B/(1000H). \tag{4}
$$
In fact $a/q<\log_3 2<b/r$ and $p<q+r$. For any $d$ with $p\ln2>d\ln3$, we have $pb-dr\ge1$. If $dq-pa\ge1$ then $p=q(pb-dr)+r(dq-pa)\ge q+r$, a contradiction. Hence
$$
 g=(pb-dr)(q\ln2-a\ln3)+(pa-dq)(b\ln3-r\ln2)
   \ge q\ln2-a\ln3.
$$
The last quantity is at least $(qH-a(A+2))\ln 2/H$ and $\ln2>693/1000$. No assumption about consecutive convergents, and no check of every denominator up to $p$, is needed.

## 3. Two certificate operations

* **Decrease the upper bound.** With $z<2^n$ apply (3) at $D=D(n,k)$. If $1000Hk\le ZB$, then (4) and $zg\le k$ imply $z<Z$. This is `Minimum.shrink`, with boolean test `shrinkTest`.
* **Discard an interval of counts.** With $z<Y=2^n$ and $L\le\ell\le R$, apply (3) at $D=D_L$. If $X>0$, $X\le Y$ and
  $$
   1000H(RY+(k-R)X)\le XYB, \tag{5}
  $$
  then $z<X$ by (2) and (4). The strict lower bound in (4) allows equality in (5). This is `Minimum.mass_cut` with test `massTest`. The same reasoning applies with any separately proved upper bound on $d$.

Covering $1\le\ell\le k$ in this way proves that any walk with at most $k$ valleys has minimum below $X$. To rule out a nontrivial walk, combine this statement with `Verified X`, meaning that every positive integer strictly below $X$ eventually reaches 1 under the ordinary map. A nontrivial closed walk avoids 1, and the ordinary and shortcut maps agree on whether 1 is reached. See `Minimum.above` and `Verified.by_minimum`. The library supplies `proved_floor : Verified 3145728` via the [formal range proof](../../ConjectureLab/CollatzRoundRange.lean). Larger numerical ranges require their own evidence.

The Lean statements can be used with hand-selected fractions. The tests check all strict inequalities, so any method of discovering the fractions is admissible. See the [list of formal results](sparse-valley-roots.md) and the modules [Mass](../../ConjectureLab/CollatzSparseValleyMass.lean) and [Rows](../../ConjectureLab/CollatzSparseValleyRows.lean). The use of local minima in bounds on Collatz cycles has a long history. Relevant comparisons include [Simons and de Weger](https://doi.org/10.4064/aa117-1-3), [Hercher](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf) and the [corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf).

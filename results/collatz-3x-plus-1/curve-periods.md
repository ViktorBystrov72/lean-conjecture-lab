# The ratio of two logarithms as a curve period

13 December 2026 · [Lean audit](Audit.lean) · [Check the external statement](check_curve_input.py)

Set $\alpha=\log 2/\log 3$ and let $\mu(\alpha)$ denote its irrationality exponent. The three results below are **conditional on $\mu(\alpha)=2$**, the proposition `CurveBounds.Sharp` in this library.

* For all sufficiently large integers $H$, for each fixed choice of coefficients the number of distinct [period readings](windows.md) in any interval of $H$ consecutive nonnegative integers is at most $203 H^{19/39}$. The threshold is uniform in the left endpoint and the choice of reading.
* For any fixed $\delta>0$, the minimum in a [return forced by escape](markers.md) is at most $\frac23 p^{2+\delta}$ at every sufficiently large record of binary length $p$. This controls one coordinate of the search.
* If for **some** $\beta>1/2$ the [harmonic sums](harmonic.md) satisfy $B_d=O(d^{-\beta})$ along powers of two, every positive orbit repeats and the question of extra cycles reduces to a finite check.

We have neither a proof of the power bound on $B_d$ nor a numerical threshold from the external estimate. These implications do not settle the Collatz conjecture.

## External input and local verification

[OpenAI, family 382](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) includes a [Lean theorem on rational approximation of curve periods](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L58-L63). The statement gives irrationality exponent two for every irrational real element of the field generated over $\overline{\mathbb Q}$ by iterated integrals on smooth affine curves with algebraic endpoints. This quantitative estimate is the relevant input here. Algebraic independence of the logarithms by itself would give no such rate of approximation.

Here is the specialization. Take $A=\overline{\mathbb Q}[X,1/X]$. It is smooth, and its differential module has rank one at every point by base change from the polynomial ring. For a positive real algebraic $a$, evaluate along $X(t)=\exp(t\log a)$. Each regular function is a polynomial divided by a power of $X$. Its evaluation is continuously differentiable for all real $t$ and takes algebraic values at $0$ and $1$. We have

$$
 \int_0^1 X(t)^{-1}X'(t)\,dt=\log a .
$$

One form $X^{-1}dX$ and a single path interval suffice. The field therefore contains $\log 2$, $\log 3$ and their ratio. The ratio is irrational by our [unconditional two-logarithm estimate](approximations.md).

[The curve](../../ConjectureLab/CollatzCurveLine.lean) · [Evaluation and integration](../../ConjectureLab/CollatzCurvePath.lean) · [Irrationality and specialization](../../ConjectureLab/CollatzCurveRatio.lean)

The external project uses Lean 4.34.1 and this library uses 4.36.0. We checked the above argument locally and left the external theorem as a parameter. We have not rebuilt its proof or dependencies. No new axiom or dependency on that project enters this library.

To repeat the comparison, download the [pinned Lean source](https://raw.githubusercontent.com/openai/math/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean) and run the following from the repository root.

~~~sh
lake build
python3 results/collatz-3x-plus-1/check_curve_input.py /path/to/ApproximationAndSubspace.lean
~~~

The script checks the source digest and extracts the definitions and the types of two theorems. It checks in Lean that the field meets our single-integral condition and that the irrationality theorem implies `Sharp`. It separately checks that the integer subspace theorem implies the rational case used for [repeated parity words](sparse-blocks.md). Each comparison takes the corresponding external result as a hypothesis. The standard [audit](Audit.lean) separately checks the local declarations.

## Uniform approximation in the numerator

The exponent here is the supremum of all $w$ for which $0<|\alpha-u/p|<p^{-w}$ holds for infinitely many positive integer denominators $p$ with some integer numerator $u$. For any $\delta>0$, the hypothesis $\mu(\alpha)<2+\delta$ therefore gives, for all sufficiently large $p$ and all $u\ge0$,

$$
 1\le p^{1+\delta}|g(p,u)|,\qquad
 g(p,u)=p\log 2-u\log 3.
 \tag{1}
$$

Indeed $|g(p,u)|=p\log 3\,|\alpha-u/p|$ and $\log 3>1$. The threshold depends on $\delta$. The proof in [CurveGap](../../ConjectureLab/CollatzCurveGap.lean) works with the supremum directly.

## Period readings

Use $p$ for a least shortcut period and $u$ for its odd count. Read $ap+bu$ with nonnegative integer coefficients, at least one positive. Count distinct values separately for each pair $(a,b)$. This includes the ordinary period $p+u$. A violation of the stated count at length $H$ would give [integers](../../ConjectureLab/CollatzGoodWindows.lean) $P>0,U\ge0$ with

$$
 (8P)^{39}<H^{20},\qquad 8H|g(P,U)|<1 .
$$

Choose $m$ so (1) holds from $m$ onward with $\delta=1/2$. If $P\ge m$, then $P^3\le H^2$ and $1\le P^3|g(P,U)|^2$, a contradiction. For $P<m$, the unconditional estimate $1\le16P^{15}|g(P,U)|$ suffices as soon as $H\ge2m^{15}$. Thus $\mu(\alpha)<5/2$ already suffices for this argument. The [original estimates](windows.md) remain unconditional on their stated ranges.

[Uniformity over clocks and translates](../../ConjectureLab/CollatzCurveWindows.lean)

## Return searches

For $2^p>3^u$ write $h=2^p-3^u$. Every return has a minimum $m$ on its true shortcut segment with $m\le M=\lfloor u2^p/(3h)\rfloor$. Since $3^u g(p,u)\le h$, (1) gives $2^p\le 2p^{1+\delta}h$, and $u<p$ implies $3M\le 2p^{2+\delta}$. On an escaping orbit the return test at each sufficiently late record includes a successful triple with just such an $m$, where $m$ is itself on the orbit. The end of the return can use optional binary deletions. It need not be a true cycle.

[Search bound and the same-orbit witness](../../ConjectureLab/CollatzCurveReturns.lean)

## The exponent one half

Recall [the sampling depth](cycle-rows.md) $D=u\lceil1/g\rceil$ of a cycle. For a cycle satisfying (1),

$$
 D\le2p^{2+\delta}.
$$

Take $d\le D\le2d$. Then $d^{1/(2+\delta)}\le2p$ and $p\le4e^{268}dB_d$, so

$$
 1\le 8e^{268}d^\gamma B_d
 \qquad\left(\gamma\ge1-\frac1{2+\delta}\right).
 \tag{2}
$$

There is always a power of two in the interval. The unconditional bound $D\le16p^{16}$ ensures that $d\ge16m^{16}$ puts the cycle above any denominator threshold $m$ in (1). In particular, if (1) holds for $p\ge m$, $2^k\ge16m^{16}$ and the strict reverse of (2) holds at every $d=2^j$ with $j\ge k$, every cycle has $D<2^k$.

This also gives an implication **without** the external input. If the depths are unbounded and $d^\gamma B_d\to0$ along powers of two, then $\mu(\alpha)\ge 2+\delta$ for each $\delta\ge0$ with $\gamma\ge1-1/(2+\delta)$.

Finally assume $\mu(\alpha)=2$ and the power bound in the third result. Choose $1/2<\gamma<\beta$ and then $\delta>0$ small enough for (2). We have $d^\gamma B_d\to0$ along powers of two. This excludes escape by [the limit theorem](harmonic.md), independently of the value of $\mu(\alpha)$. Now (2) gives a finite depth cutoff. For some $k$ the conjecture is equivalent to testing odd starts $y>2$ with $3y<2^k$ for returns in fewer than $2^{k+1}$ positive shortcut steps. This argument supplies no numerical threshold $k$. At $\beta=1/2$ the assumed power bound would still exclude escape, since $B_d$ would tend to zero along powers of two. The step bounding the cycle depths uses $\beta>1/2$.

[Depth estimate](../../ConjectureLab/CollatzCurveDepth.lean) · [Thresholds and the converse obstruction](../../ConjectureLab/CollatzCurveScale.lean) · [Finite reduction](../../ConjectureLab/CollatzCurveReduction.lean)

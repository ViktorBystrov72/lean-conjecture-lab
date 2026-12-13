# The first return test for all starts up to a given bound

13 December 2026 · [Returns](markers.md) · [Lean audit and examples](Audit.lean)

Fix an integer $n\ge1$ before choosing a starting point. Set $N=3n+1$. Choose the **least** $p$ for which some nonnegative integer $u$ satisfies

$$
  0<2^p-3^u,\qquad 3n(2^p-3^u)\le 3^u .
  \tag{1}
$$

The pair exists and is unique. Set $M=\lfloor u2^p/(3(2^p-3^u))\rfloor$. We prove

$$
 p<32(2N)^{15},\qquad M\le6(4N)^{16}.
 \tag{2}
$$

There are stronger bounds on a finite range. If $N\le 2^{2047}$, then

$$
 p^2<1024(2N)^3,\qquad M^2\le33(4N)^5.
 \tag{3}
$$

Under the [additional hypothesis](curve-periods.md) that $\log 2/\log 3$ has irrationality exponent two, for each $\delta>0$ and all sufficiently large $n$,

$$
 p<2(2N)^{1+\delta},\qquad M\le(4N)^{2+\delta}.
 \tag{4}
$$

The bounds (2) and (3) are unconditional. Each bound applies to **one list of triples** $(m,j,\ell)$ with $m\le M$ and $j,\ell\le p$. Every escaping orbit starting at $1\le x\le n$ would contain a minimum $m$ from a successful triple in this same list, satisfying

$$
 n<m,\qquad N\le2(m+1).
$$

In a [successful triple](../../ConjectureLab/CollatzMarkerSearch.lean), $j$ counts true shortcut steps from $m$ to the odd departure point $y=T^j m$. The true segment starts at $\lfloor y/2^\ell\rfloor$ and ends at $y$. Its last $\ell$ steps discard binary digits and can leave the true orbit. Empty lists of successful triples would exclude escape from the indicated range. A successful triple alone proves neither escape nor the existence of a cycle. These estimates do not bound the time needed for the orbit of $x$ to reach $m$.

## One modular inverse identifies the predecessor

Write $g(p,u)=p\log2-u\log3$. A [record](markers.md#records-and-simplicity) has positive gap smaller than every positive gap of shorter length. For any record $(p,u)$ with $p>1$, the integers $p,u$ are coprime. A common divisor greater than one would divide both length and gap and leave the gap positive. Choose $0<q<p$ and $v\ge0$ with $uq=pv+1$ by inverting $u$ modulo $p$. Then $v<u$. Put $g=g(p,u)$ and $g_0=g(q,v)$. We have

$$
 p g_0-qg=\log3 .
 \tag{5}
$$

Thus $g_0>0$ and the record property gives $g_0>g$. In fact $(q,v)$ is the previous record. To see this, take any $0<s<p$ and $w\ge0$ with $G=g(s,w)>0$. Put $k=su-pw$ and $t=sv-qw$. Then

$$
 k\log3=pG-sg>0,\qquad s=kq-tp,\qquad w=kv-tu .
$$

Consequently $k\ge1$ and $t<k$. This gives

$$
 G=k(g_0-g)+(k-t)g\ge g_0 .
$$

Gaps at distinct lengths cannot be equal by multiplicative independence of 2 and 3. In particular no other record lies strictly between $q$ and $p$.

[Positive gaps and coprimality](../../ConjectureLab/CollatzRecordStepGaps.lean) · [Determinant and minimality](../../ConjectureLab/CollatzRecordStepNeighbor.lean) · [Predecessor](../../ConjectureLab/CollatzRecordStepPrevious.lean)

Put $A(s,w)=\lfloor 3^w/(3(2^s-3^w))\rfloor$ for a positive gap. The pair $(p,u)$ is first for exactly the integers

$$
 A(q,v)<n\le A(p,u).
$$

Indeed, if any shorter pair met (1), the previous record would also meet it. At the same length the admissible $3^u$ lies within a factor $1+1/(3n)$ of $2^p$, giving uniqueness. Existence follows from [arbitrarily close records](markers.md#records-and-simplicity).

| Record | Previous record | $p-q$ | Integers $n$ for which the record is first |
| --- | --- | --- | --- |
| $(27,17)$ | $(8,5)$ | 19 | $7,8$ |
| $(65,41)$ | $(46,29)$ | 19 | $14,\ldots,28$ |

The first example has a [return from 47](markers.md#examples-and-scope) even though 47 eventually reaches 1. Both intervals are checked in Lean.

[First record](../../ConjectureLab/CollatzRecordStepFirst.lean) · [Exact interval and uniqueness](../../ConjectureLab/CollatzRecordStepInterval.lean)

## Use the gap of the opposite sign

Let $r=p-q$ and $b=g_0-g=|g(r,u-v)|>0$. Equation (5) becomes

$$
 pb+rg=\log3<11/10 .
 \tag{6}
$$

At the first record for $n$, failure of (1) at $q$ gives $1<N(1-3^v/2^q)\le Ng_0$. By (5), $r g_0<\log3$, so $r<2N$. Apply the [unconditional bounds](approximations.md) to the **negative** gap at length $r$. Since $pb<2$,

$$
 1\le16r^{15}b\ \Longrightarrow\ p<32r^{15},\qquad
 1\le256r^3 b^2\ \Longrightarrow\ p^2<1024r^3 .
$$

The second premise holds when $r<2^{2049}$. This yields both length estimates, with the second valid up to $N\le2^{2048}$.

For the cap, split into two cases.

* If $1\le2Ng$, then $3^u g\le2^p-3^u$ gives $2^p\le(2N+1)(2^p-3^u)$. Hence $M\le pN$ and the preceding bounds apply.
* Otherwise $1<2Nb$ by $Ng_0>1$. Equation (6) gives $p<4N$. Apply the [cap estimates](markers.md#a-finite-search-with-polynomially-many-triples) $M\le6p^{16}$ and, for $p<2^{2049}$, $M^2\le33p^5$.

Thus either the length or the cap can use an elementary estimate. Only one needs the two-logarithm bound. This gives (2) and (3).

[Length](../../ConjectureLab/CollatzRecordStepPeriod.lean) · [Cap dichotomy](../../ConjectureLab/CollatzRecordStepCap.lean)

## The minimum of an actual return

At **any** record with $p>1$, a return minimum satisfies $1\le2(m+1)(1-3^u/2^p)\le2(m+1)g$ by the [minimum band](markers.md#a-finite-search-with-polynomially-many-triples). Thus $5r<11(m+1)$ by (6). At a [sharp record](separation.md#a-uniform-margin) we have $2g<g_0$, equivalently $b>g$. Then $(p+r)g<\log3$ and

$$
 5(p+r)<11(m+1).
$$

At a first record, (1) gives $N(2^p-3^u)\le2^p$, hence $N\le2(m+1)$. Each escaping orbit from $x\le n$ supplies a successful triple by the [same-orbit minimum theorem](../../ConjectureLab/CollatzMarkerTests.lean). The minimum is itself on that escaping orbit. For $n\ge2$ the bound implies $m>n$, and $x=1$ repeats.

## Conditional exponents

Assume the irrationality exponent in (4). Then $1\le r^{1+\delta}b$ for all sufficiently large $r$. By $p<32r^{15}$ this holds at all sufficiently large records. Hence $p<2r^{1+\delta}$. Together with the [positive-gap estimate](curve-periods.md#return-searches), this implies at every such record and for every return minimum

$$
 p<2(3(m+1))^{1+\delta},\qquad 3m\le2p^{2+\delta}.
$$

As $n$ tends to infinity the first length tends to infinity by (1). For (4) use $r<2N$, then the same dichotomy $M\le pN$ or $p<4N$. In the latter case use $3M\le2p^{2+\delta}$. The irrationality exponent hypothesis here concerns all sufficiently large denominators and both signs. It is separate from sharpness of a particular record.

[Return minima](../../ConjectureLab/CollatzRecordStepLower.lean) · [Conditional estimates](../../ConjectureLab/CollatzRecordStepSharp.lean) · [Common list for all starts](../../ConjectureLab/CollatzRecordStepSearch.lean)

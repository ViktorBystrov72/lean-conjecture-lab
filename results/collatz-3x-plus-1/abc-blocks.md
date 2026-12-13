# Odd runs, repeated words and an explicit abc inequality

13 December 2026 · [Lean audit](Audit.lean) · [External statement check](check_abc_input.py)

Use the shortcut map $T(2z)=z$, $T(2z+1)=3z+2$. An input is the value **before** a step. All starts are positive integers. Count the entrances to odd runs by
$$
K(t,x)=\#\{0\le i<t:T^i x\text{ is even and } T^{i+1}x\text{ is odd}\}.
$$
This includes the last edge even when the odd value at its end is outside the input word. On a full cycle this counts the local minima once each.

## Results under an explicit hypothesis

Assume the logarithmic radical inequality `ABC.LogInput` below. The estimates are independent of the [subspace theorem and finite-state estimates](sparse-blocks.md).

* If the parity word from $x$ starts with $1^a0^b1^j$, then for each positive integer $d$ and $x+1$ above the [explicit threshold](#the-external-inequality),
  $$(2^{a+\max(b,j)})^d\le (x+1)^{d+1}. \tag{1}$$
  Zero lengths and nonmaximal runs are allowed. For $x=2^a-1$ this gives $d\max(b,j)\le a$ once $2^a$ reaches the threshold.
* Two powers of words of arbitrary positive lengths, even with an arbitrary word between them, satisfy [(5)](#two-repeated-words). The first copy of each repeated word must change the current state.
* For all sufficiently long segments in the following table,
  $$p^3<2^{K(t,x)}. \tag{2}$$
  The [limits](#explicit-limits) are given by formulas. The first applies even to a start that reaches one.

| Segment beginning at $x$ | True steps $t$ | Length $p$ | Limit |
| --- | --- | --- | --- |
| Prefix of any one fixed orbit | $t$ | $t$ | Depends on $x$ |
| Lap of a positive cycle | Least period | $t$ | Uniform |
| True part of a [record return](markers.md) | Steps before deleting digits | $t$ plus the number of deletions | Uniform |

For instance, $47,71,107,161,242,121,182$ give $a=4,b=1,j=1$. The return $T^{24}(47)=377$ followed by deletion of three low bits has $K(24,47)=6$. Its $p=27$ is below the limit and (2) fails there. For a longer run, $x=255$ gives $T^8 x=6560=2^5\cdot205$ with $j=1$. The [audit](Audit.lean) checks these examples.

The limits are far too large for enumeration. Frequent changes of parity are compatible with (2). The results exclude neither a second cycle nor an escaping orbit.

## The external inequality

[OpenAI, family 383](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/383.md) includes the statement [`log_radical_bound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L22-L30). For coprime positive integers $a,b$ with $a+b=c$ and $0<\eta<1/2$, its hypothesis and conclusion are
$$
\log c\ge R(\eta) \quad\Longrightarrow\quad
(1-\eta)\log c<\log\operatorname{rad}(abc).
$$
The logarithm here is natural. The [radical](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Basic.lean#L12) is the product of the distinct prime factors. The [height threshold](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Statement.lean#L32-L38) is given by
$$
W(\eta)=2^{\lceil64000/\eta\rceil},\qquad
D(\eta)=2^{W(\eta)^{50}},\qquad R(\eta)=2^{D(\eta)^3}.
$$

Our Lean proofs take this statement as a **parameter**. The [check](check_abc_input.py) verifies the SHA-256 digests of those three files, extracts the radical, the three constants and the theorem type, and checks that a proof of that type supplies `LogInput`. It does not check the external proof. To repeat the comparison after `lake build`, use the linked revision of the external repository.

~~~sh
python3 results/collatz-3x-plus-1/check_abc_input.py /path/to/openai/math/lean/OAI/NumberTheory/ABC
~~~

For integers $m\ge3$ put $L_m=3^{R(1/m)}$. Since $\log 3>1$, the hypothesis with $\eta=1/m$ gives
$$
c^m\le \operatorname{rad}(abc)^m c \qquad (c\ge L_m).
$$
Below this cutoff replace the last factor $c$ by $L_m^m$. Write
$$
P_m(A,B)=A^m\max(B,L_m^m).
$$
The threshold in (1) is $x+1\ge P_{3d}(6,2)$.

[Input and integer specialization](../../ConjectureLab/CollatzABCInput.lean) · [Prime support and small heights](../../ConjectureLab/CollatzABCSupport.lean)

## Two nearby multiples

Suppose $U=2^t v$, $V=3^u w$ with $v,w>0$ and $|U-V|\le D$, $D\ge1$. Then
$$
(2^t)^m\le (6wD)^m \max(V+D,L_m^m). \tag{3}
$$

If $U=V$, coprimality gives $2^t\mid w$. Otherwise divide the triple $\min(U,V)+|U-V|=\max(U,V)$ by its gcd $g$. Its radical is at most $6\operatorname{rad}(vw)|U-V|/g$. The factor $g$ cancels when restoring the original height. Use $\operatorname{rad}(vw)\le vw$, bound the original height above by $V+D$ and below by $2^t v$, then cancel $v^m$.

If $2^r w\le X$ and $u\le r$, then $3^u w\le X^2$. In (3) we can use $V=3^{u+s}w$ and multiply by $(2^r)^m$, giving
$$
(2^{r+t})^m \le (6XD)^m \max(3^s X^2+D,L_m^m). \tag{4}
$$
Throughout, a bound of the form $(2^N)^m\le (AX)^m\max(BX^2,L_m^m)$ implies $(2^N)^d\le X^{d+1}$ when $m=3d$ and $X\ge P_m(A,B)$, $X>0$. Indeed the right side is at most $X^{m+3}$.

[Primitive triple](../../ConjectureLab/CollatzABCPrimitive.lean) · [Distance estimate](../../ConjectureLab/CollatzABCDistance.lean) · [Scaling and threshold](../../ConjectureLab/CollatzABCScale.lean)

## Odd runs and ternary prefixes

Write $y=T^{a+b}x$. The parity word $1^a0^b1^j$ gives
$$
x+1=2^a w,\qquad 3^a w=2^b y+1,\qquad y+1=2^j v.
$$
Use (4) with $r=u=a$, $s=0$ and $X=x+1$. For $a+b$ take $U=2^b y$, $D=1$. For $a+j$ use
$$
2^{b+j}v-3^a w=2^b-1.
$$
Take $D=2^b$ and cancel $(2^b)^m$ from the two sides of (4). Since $2^b\le 3^a w\le X^2$, the same constants $A=6,B=2$ work in both cases. This proves (1). More generally, if $w\le2^h$ and $2^a\ge P_{3d}(6,2)$, we obtain $d\max(b,j)\le a+(d+1)h$.

For [consecutive copies of a ternary prefix](prefix-forest.md), fix the displacement and require a copy at every time $0,\ldots,t$. The code there gives $x+1=2^b w$, $3^{b+e}w=2^a z+1$ with $t=a+b$, $e\in\{0,1\}$ and $z>0$. Use (4) with $r=u=b$, $s=e$, $U=2^a z$ and $D=1$. Thus $(2^t)^d\le(x+1)^{d+1}$ for $x+1\ge P_{3d}(6,4)$.

[Two run estimates](../../ConjectureLab/CollatzABCRuns.lean) · [Odd cofactor](../../ConjectureLab/CollatzABCHeads.lean) · [Consecutive copies](../../ConjectureLab/CollatzABCCopies.lean)

## Two repeated words

Consider a true parity word $U^n M V^k$, with $p=|U|,q=|V|,g=|M|$, where $p,q,n,k\ge1$. Require the first copy of $U$ and the first copy of $V$ each to move its own starting point. The middle word $M$ may be empty. Put $X=3^{2(p+q)+g}(x+1)$. Then
$$
(2^{pn+g+qk})^d\le X^{d+1}\qquad (X\ge P_{3d}(18,4)). \tag{5}
$$
For example, the first 16 input bits from 47 are $1^4\,0101\,(1011)^2$. The exception is needed because $x=1$ admits arbitrarily many copies of $10$ without changing state after one copy.

For an input word of length $p$ with $i$ odd bits, the affine identity has the form $2^p T^p x=3^i x+c_U$ with $0\le c_U\le3^p$. Let $A$ be the product of the absolute differences $|3^i-2^p|$ and $|3^{i'}-2^q|$ for $U$ and $V$. Use the integer shift $\alpha=A c_U/(3^i-2^p)$ and the corresponding $\beta$ for $V$. All of $A,|\alpha|,|\beta|$ are at most $B=3^{p+q}$. A shifted source equal to zero would give a return after one copy.

Set $r=pn$, $u=in$, $t=qk$, $y=T^r x$ and $z=T^g y$. Repeating the shifted identities and cancelling coprime powers gives $w,v>0$ such that
$$
2^r w=|Ax+\alpha|,\quad 3^u w=|Ay+\alpha|,\quad 2^t v=|Az+\beta|.
$$
Across the gap we have $2^g z=3^s y+c$ with $s\le g$, $c\le3^g$. The reverse triangle inequality yields
$$
|2^{t+g}v-3^{s+u}w|\le D=Ac+(2^g+3^s)B\le 3B3^g.
$$
Use (4) with $Ax+B$ as its size bound and $t+g$ as its second length. Since $6(Ax+B)D\le18X$ and $3^s(Ax+B)^2+D\le4X^2$, this proves (5) uniformly over all patterns and lengths.

[Shifts](../../ConjectureLab/CollatzABCDenominators.lean) · [Intervening steps](../../ConjectureLab/CollatzABCBridge.lean) · [Distance](../../ConjectureLab/CollatzABCSeparated.lean) · [Constants](../../ConjectureLab/CollatzABCWindow.lean) · [Word estimate](../../ConjectureLab/CollatzABCPair.lean)

## Counting entrances on an arbitrary orbit

Take $m=900$ and $d=300$. Let $h\ge20000$ be any integer with $2^h\ge\max(x+1,P_{900}(6,2))$. One can replace $x+1$ by $2^h$ on the right of the estimate **before** absorbing constants in (1). Thus $300(a+j)\le301h$ even for small starts.

Group consecutive pieces $1^a0^b$ and $1^j0^c$. If $v=a+j$ and $z$ is the value after both pieces, then $2^v(z+1)\le3^v(x+1)$. The inequality $3^{200}\le2^{317}$ gives
$$
(z+1)^{200}\le 2^{200h+117v},\qquad
200h+117v\le 200h',\qquad h'=\lfloor1587h/1000\rfloor.
$$
The last inequality allows for rounding because $h\ge20000$. We can now take $h'$ as the next bit bound.

Put $n=1000$ and $q=3n+1=3001$. An exact integer comparison gives $1587^q\le2^{2n}1000^q$, so $(200h')^q\le2^{2n}(200h)^q$. If the segment has $u$ odd inputs and $l$ pieces, induction in pairs gives
$$
(200h+117u)^q\le 2^{n(l+1)}(200h)^q .
$$
The extra piece pays for the last run if it is unpaired. A cover exists with $l\le K(t,x)+1$, allowing zero odd inputs in the first piece and zero halvings in the last. Since $2^tT^t x\le4^u x$ and $T^t x\ge1$, we have $t\le2u+h$. Hence
$$
t^q\le2^{n(K(t,x)+2)}(4h)^q. \tag{6}
$$

[Growth in two runs](../../ConjectureLab/CollatzABCCapacity.lean) · [Integer certificate](../../ConjectureLab/CollatzABCRate.lean) · [Induction](../../ConjectureLab/CollatzABCHills.lean) · [Edge count](../../ConjectureLab/CollatzABCValleys.lean) · [Total time](../../ConjectureLab/CollatzABCLength.lean)

For a cycle or record return put $r=p-t$. Then $2^r x\le T^t x$ and $p\le2u$. Suppose $T^s x+1\le2^h$ at some $0\le s\le t$, where $h\ge20000$ and $2^h\ge P_{900}(6,2)$. Let $u_1,u_2$ be the odd counts before and after this cut. The endpoint bounds $x+1\le T^t x+1\le 2^{h+u_2}$. Use the induction bound on the initial arc with $h+u_2$ bits and on the final arc with $h$ bits. Indeed,
$$
200p\le4(200(h+u_2)+117u_1),\qquad 200(h+u_2)\le2(200h+117u_2).
$$
The two edge counts add exactly. The result is
$$
p^q\le2^{n(K(t,x)+4)}(8h)^q. \tag{7}
$$

[Two arcs](../../ConjectureLab/CollatzABCArcs.lean)

## Explicit limits

Write $\ell(z)=\lfloor\log_2 z\rfloor+1$ for $z\ge1$ and $H=\max(20000,\ell(P_{900}(6,2)))$.

* At a fixed start $x$ take $h=\max(H,\ell(x+1))$. The strict conclusion (2) holds for $p=t>2^{2000}(4h)^{3001}$.
* For all least-period laps and record returns the same conclusion holds for
  $$p>2^{8001}\big(8(H+21)\cdot6002\big)^{6002}.$$

Indeed if $2^{K(t,x)}\le p^3$, then (6) or (7) allows cancellation of $p^{3n}$. The first bound follows immediately. For (7), use a vertex at most $16p^{16}$ on the [lap](../../ConjectureLab/CollatzSparseCycles.lean) or [true segment](../../ConjectureLab/CollatzSparseReturns.lean). This allows $h=(H+21)\ell(p)$, so
$$
p\le2^{4000}(8(H+21)\ell(p))^{3001}.
$$
For every $d\ge1$ we have $\ell(p)^d\le d^d\cdot2p$. To see this, take $j=\lfloor\ell(p)/d\rfloor$ and use $\ell(p)\le d(j+1)\le d2^j$ and $2^{dj}\le 2^{\ell(p)}\le 2p$. Square the last bound on $p$, take $d=6002$ and cancel a factor of $p$ to obtain the stated limit.

[Cancellation](../../ConjectureLab/CollatzABCAbsorption.lean) · [Thresholds](../../ConjectureLab/CollatzABCThresholds.lean) · [Three final implications](../../ConjectureLab/CollatzABCGrowth.lean)

# A three-term abc bound for integers near a Collatz start

Let $T(2n)=n$, $T(2n+1)=3n+2$. Suppose a segment from an odd $x>1$ to an odd $y>0$ has input parities

$$
 1^{a_1}0^{b_1}\cdots 1^{a_k}0^{b_k},\qquad a_i,b_i\ge1 .
$$

Here $y$ may be an arbitrary odd endpoint. We give a fully specified conditional estimate from the **three-term** hypothesis [`ABC.LogInput`](abc-blocks.md). In particular no effective exceptional-set computation in higher dimension is used.

Let
$$
 W(\eta)=2^{\lceil64000/\eta\rceil},\qquad
 D(\eta)=2^{W(\eta)^{50}},\qquad
 H(\eta)=2^{D(\eta)^3}.
$$
The assumption states that for every $0<\eta<1/2$ and coprime positive $a,b$ with $a+b=c$,
$$
 \log c\ge H(\eta)\quad\Longrightarrow\quad
 (1-\eta)\log c<\log\operatorname{rad}(abc).
$$

This is the [logarithmic inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L22-L30) with the [threshold](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ABC/Effective/Statement.lean#L32-L38) in OpenAI [family 383](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/383.md). We use it as a hypothesis. This note does not verify the external manuscript or its Lean proof. All logarithms without a base are natural.

## The estimate

Fix $0<\delta<1$ and put
$$
 \eta=\frac{\delta}{8k\,2^k},\qquad
 C(k,\delta)=k\big(\log(k+1)+H(\eta)\big).
$$

**Theorem.** Under the stated hypothesis, for every integer $1\le z\le2x$ simultaneously one has

$$
 \boxed{\displaystyle
 (1-\delta)\log x\ \le\ \log y+\log\max(1,|x-z|)
         +k\log\operatorname{rad}(6z)+C(k,\delta).} \tag{1}
$$

The cost of the distance occurs once. For the particular choice $z=x+1$ one can add $a_1\log(3/2)$ to the left side. The cost of the radical is proportional to the number of odd runs. No condition on the sizes of the individual lengths or on the number of primes of $z$ is required.

For a visit to 1 this excludes small neighborhoods of integers with small radical. For instance, if $z>0$ is an $m$th power with $m>k$ and $z\le2x$, then
$$
 \max(1,|x-z|)\ \ge\
 \frac{\exp(-C(k,\delta))}{6^k\,2^{k/m}}\,
 x^{1-\delta-k/m}. \tag{2}
$$
This holds more generally if every prime factor of $z$ occurs to order at least $m$. For fixed $k$ and $\epsilon>0$, all sufficiently large such $x$ satisfy $|x-z|\ge x^{1-k/m-\epsilon}$ simultaneously for all $m>k$ and all positive $z$ of this type. For the nontrivial case take $\delta<\min(\epsilon,1/(k+1))$ and absorb the constants. At $z>2x$ the distance already exceeds $x$.

For $z=x+1$ write $q=(x+1)/2^{a_1}$. A convenient consequence for $y=1$ is
$$
 a_1\log3+\log q
 \le k\log\operatorname{rad}(6q)+C(k,\delta)+\delta\log x+\log2. \tag{3}
$$
In particular $a_1\log3$ and the whole part of $\log q$ coming from repeated prime factors are charged to the same radical. The separate [conditional estimate on simple prime divisors](run-prime-support.md) uses the stronger truncated Vojta statement. An [unconditional estimate using logarithmic forms](smooth-shift-runs.md) controls distances to integers with a large part supported on a few small primes.

## 1. Integer triples at every cut

Write $A_i=\sum_{h\le i}a_h$, $S_i=\sum_{h\le i}(a_h+b_h)$, $A_0=S_0=0$. Set $y_i=T^{S_{i-1}}x$ and $y_{k+1}=y$. The affine identity for a run is
$$
 3^{a_i}(y_i+1)=2^{a_i}(1+2^{b_i}y_{i+1}).
$$
It gives
$$
 2^{S_i}y_{i+1}=3^{A_i}x+E_i,\qquad
 E_i=\sum_{h=1}^i 2^{S_{h-1}}3^{A_i-A_h}(3^{a_h}-2^{a_h}).
 \tag{4}
$$
Thus $E_i>0$ and $3\nmid E_i$ by the last summand. For the given $z$ put $\beta=z-x$, $\Delta=\max(1,|\beta|)$ and use the triple
$$
 X_i=3^{A_i}z,\qquad V_i=2^{S_i}y_{i+1},\qquad
 P_i=X_i-V_i=3^{A_i}\beta-E_i .
$$
Here $P_i$ never vanishes for an integer $\beta$ by its order at 3. The maximum $M_i=\max(X_i,V_i)$ is at most $2V_i$ since $z\le2x$ and $V_i\ge3^{A_i}x$.

Divide the relation by $g=\gcd(X_i,V_i)$. The resulting three absolute values form a primitive positive abc triple. Its radical is bounded by
$$
 \operatorname{rad}(6z)\,\frac{|P_i|}{g}\,y_{i+1}.
$$
Indeed the prime factors of $X_i/g$ divide $3z$ and those of $V_i/g$ divide $2y_{i+1}$. This bound does not require $g$ to be odd. At every height the assumed inequality gives
$$
 \log(M_i/g)\le
 \log\operatorname{rad}(6z)+\log(|P_i|/g)+\log y_{i+1}
             +\eta\log M_i+H(\eta),
$$
using the last term to cover $\log(M_i/g)<H(\eta)$. Restore $g$ and use $M_i\ge V_i$. The endpoint factor cancels, leaving
$$
 S_i\log2\le
 \log\operatorname{rad}(6z)+\log|P_i|+\eta\log M_i+H(\eta). \tag{5}
$$

## 2. Summing the cuts

Define
$$
 F_i=S_i\log2-A_i\log3,\quad F_0=0,\qquad
 M'_i=\max(\log\Delta,F_0,\ldots,F_i).
$$
Equation (4) gives
$$
 \frac{|P_i|}{3^{A_i}}
 =\left|\beta-\sum_{h=1}^i
       \exp(F_{h-1})(1-(2/3)^{a_h})\right|
 \le (i+1)\exp(M'_{i-1}).
$$
Consequently
$$
 M'_i\le M'_{i-1}+\log\operatorname{rad}(6z)
                +\log(k+1)+\eta\log M_i+H(\eta). \tag{6}
$$
The distance is part of $M'_0$ and never has to be charged again. At the end $\log x\le F_k+\log y$ by (4).

For the explicit error put $\gamma=\log_2 3$. The bound $a_h\le\log_2(y_h+1)$ and the run formula give $y_{h+1}+1\le(y_h+1)^\gamma$. Hence
$$
 A_i\le\frac{\gamma^k-1}{\gamma-1}\log_2(x+1).
$$
Each odd step uses $3n+1\le4n$ for $n\ge1$, so $V_i\le4^{A_i}x$. It follows that
$$
 \log M_i\le\log2+\log x+2\frac{\gamma^k-1}{\gamma-1}\log(x+1)
 \le 8\cdot 2^k\log x .
$$
For the last inequality use $1/2<\gamma-1<1$, $x>1$ and $x+1\le x^2$. With the stated $\eta$ we have $\sum_{i=1}^k\eta\log M_i\le\delta\log x$. Summing (6) proves (1).

## 3. The extra term for $x+1$

When $\beta=1$ the contribution of $h=1$ in the formula for $P_i/3^{A_i}$ combines with $\beta$ to give $(2/3)^{a_1}$. Thus
$$
 \frac{|P_i|}{3^{A_i}}\le
 \exp(-a_1\log(3/2))+\sum_{h=2}^i\exp(F_{h-1}).
$$
The same induction starts with $M'_0=-a_1\log(3/2)$, and for $i>0$ uses $M'_i=\max(M'_0,F_1,\ldots,F_i)$, omitting $F_0$. This gives the claimed improvement. Since $\log(x+1)-\log x\le\log2$, it implies (3). This proof never uses a statement for sums of more than three terms.

## 4. Varying the number of runs

All constants have been given as functions of $k,\delta$. For instance take $y=1$ and suppose $q$ has all prime orders at least $k+1$ outside $\{2,3\}$. Then $\log\operatorname{rad}(6q)\le\log6+(\log q)/(k+1)$. With $\delta=1/(2(k+1))$, (1) for $z=x+1$ and $\log q\le\log x$ give the explicit bound
$$
 \log x\le 2(k+1)\big(k\log 6+C(k,\delta)\big).
$$
Here $q\le(x+1)/2\le x$. This restricts even varying $k$, although the height threshold is extremely large. It yields an effective finite list for each fixed $k$ under the three-term hypothesis alone. The estimate gives no upper bound on the run count of an arbitrary first visit and does not exclude an escaping orbit.

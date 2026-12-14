# The mass that survives first exits

13 December 2026 · [Lean audit](Audit.lean) · [Maximum slopes](peaks.md) · [Excursion bounds](excursions.md)

**Partial results.** For the shortcut map $T(2x)=x$, $T(2x+1)=3x+2$, let $d_t(x)$ count the odd inputs in the first $t$ steps, excluding the endpoint. Write $w_t(x)=3^{d_t(x)}/2^t$ and let $G$ denote the maximal function $g$ from [the balance equations](balance.md). It is positive precisely on escaping orbits. Two starts belong to the same component if their orbits ever meet, possibly at different times.

In each escaping component let $r$ be the least start maximizing $G$ there. Such a start exists by the [ray theorem](peaks.md). Define

$$
 \Phi=\sum_{r}G(r)^2.
$$

Each escaping component contributes once. We give a variational formula for $\Phi$, strictly decreasing computable upper bounds, and a finite calculation of an exact maximum over an infinite tail. The statement $\Phi=0$ is equivalent to the absence of escape and remains open. Additional positive cycles would contribute zero.

## Transport and loss

At every $x\ge1$ put $s(x)=1/[x(x+1)]$, so $\sum_x s(x)=1$. Set $s(0)=0$. The mass of the path of length $t$ from $x$ is

$$
 a_t(x)=w_t(x)^2 s(T^t x).
$$

It starts at $s(x)$ and decreases strictly to $G(x)^2$. Indeed the two factors $w_t(x)/T^t x$ and $w_t(x)/(T^t x+1)$ both tend to $G(x)$. For $z>0$ the one-step multiplier is

$$
 r(z)=\frac{w_1(z)^2s(Tz)}{s(z)}
     =1-\frac1{2Tz+2\mathbf1_{2\mid z}}.
$$

Set $r(0)=0$. For a nonnegative function $f$ define

$$
 U f(y)=\max\big(\{s(y)\}\cup\{r(z)f(z):Tz=y\}\big),
 \qquad c_f(y)=s(y)+\sum_{Tz=y} f(z)-U f(y).
$$

The parents are $2y$ and, for $y\equiv2\bmod3$, $(2y-1)/3$. Both $U f$ and the loss $c_f$ increase weakly with $f$. A strict increase at a single parent forces a strict increase in the loss at its destination because its multiplier is below one.

Starting at $f_0=0$, iterate $f_{n+1}=U f_n$. For $n\ge1$ this takes the largest mass among paths of length less than $n$ to each target. At each fixed $y>0$ it eventually equals

$$
 v(y)=J(y)^2 s(y),\qquad J(y)=\max_{x,t:T^t x=y}w_t(x),
$$

since a maximizing path exists. Thus $Uv=v$. Every $f_n$ is summable, with $S_n=\sum_y f_n(y)$. We prove

$$
 \sum_y c_v(y)=1-\Phi,\qquad
 S_{n+1}-S_n\downarrow\Phi,\qquad S_n/n\longrightarrow\Phi.
 \tag{1}
$$

[Mass](../../ConjectureLab/CollatzFluxSupply.lean) · [Path limits](../../ConjectureLab/CollatzFluxPaths.lean) · [Parents](../../ConjectureLab/CollatzFluxParents.lean) · [Update](../../ConjectureLab/CollatzFluxUpdate.lean) · [Finite times](../../ConjectureLab/CollatzFluxArrivals.lean) · [Stationarity](../../ConjectureLab/CollatzFluxStationary.lean)

### Proof of the conservation law

The two sums of $v$ in the formal expression for total loss may diverge. Instead select the least maximizing source at each vertex. Every prefix wins with the same choice, so the selected paths partition positive vertices into disjoint chains. Let $I(y)=v(y)=s(y)$ at the start of a chain and $I(y)=0$ elsewhere. Write $L(z)=v(Tz)$ when the chain continues along this edge and zero when it ends. Then

$$
 I(y)+\sum_{Tz=y}L(z)=v(y),\qquad
 c_v(y)=s(y)-I(y)+\sum_{Tz=y}(v(z)-L(z)).
$$

All terms on the right are nonnegative. On one chain the drops telescope to its initial mass minus the limit of its mass, using zero after a finite chain ends. Infinite chains start exactly at the selected representatives of escaping components. Their final contributions are $G(r)^2$. Summing by chains gives the first identity of (1). For finite $n$ direct summation gives $S_{n+1}-S_n=1-\sum_y c_{f_n}(y)$. As $c_{f_n}$ increases to $c_v$, the increments converge as claimed. Taking Cesàro means gives the last limit.

[Routing](../../ConjectureLab/CollatzFluxRouting.lean) · [Chain limits](../../ConjectureLab/CollatzFluxChains.lean) · [Reindexing](../../ConjectureLab/CollatzFluxDrops.lean) · [Identity](../../ConjectureLab/CollatzFluxIdentity.lean) · [Growth](../../ConjectureLab/CollatzFluxSpeed.lean)

### Two independent cutoffs

The quantities $1-\sum_{1\le y\le B} c_{f_n}(y)$ exceed $\Phi$ and tend to it when $B,n\to\infty$ independently. Indeed any fixed initial block of losses stabilizes. On the diagonal $B=n$ the decrease is strict. Only starts up to $2B$ are required, as a path beating the empty path has source at most its endpoint. Intermediate states may be larger. At infinite time the same cutoff equals

$$
 \frac{1}{B+1}+\sum_{x\le B<Tx}v(x)-\sum_{Tx\le B<x}v(x).
$$

This decreases strictly to $\Phi$ as $B$ increases. We give a different finite computation below that needs no test for whether a given vertex ever reaches another.

[Cutoffs](../../ConjectureLab/CollatzFluxCutoff.lean) · [Sources](../../ConjectureLab/CollatzFluxSources.lean) · [Boundary](../../ConjectureLab/CollatzFluxCrossing.lean)

## The least total deficit

For nonnegative summable $f$ put

$$
 P(f)=\sum_y\max(0,Uf(y)-f(y)).
$$

We have the exact formula

$$
 \Phi=\inf_{f\ge0,\ \sum f<\infty}P(f)
      =\inf_{f\ge0,\ \mathrm{supp}(f)\ \mathrm{finite}}P(f).
 \tag{2}
$$

For a fixed finite set $A$, restrict the support to $A$. Let $v_A(y)$ be the maximum mass of a path lying entirely in $A$ and ending at $y$, with zero outside $A$. This is the **pointwise least minimizer** on this support. Iterating $U$ from zero with the values off $A$ set back to zero each time yields $v_A$ after $|A|$ iterations. A later visit from the same start loses to the first visit, so a maximizing path can be taken without repeated vertices. Hence $Uv_A=v_A$ on $A$.

For the proof put $\Delta(f)=\sum Uf-\sum f=1-\sum c_f$. This decreases strictly for comparable, distinct nonnegative summable functions. Clip $f$ at $v_A$ by taking $h=\min(f,v_A)$. Wherever $h=f$, monotonicity gives $Uh-h\le Uf-f$. Wherever $h<f$, the vertex is in $A$ and $Uh-h\le Uv_A-v_A=0$. Therefore

$$
 P(v_A)=\Delta(v_A)\le\Delta(h)\le P(f).
$$

Equality forces $h=v_A$, or $v_A\le f$. Clipping at $v$ instead works without the support restriction, since $h$ stays summable and $c_h\le c_v$. In that case $\Phi\le\Delta(h)\le P(f)$. Finally, $P(v_A)$ tends to $\Phi$ on any sequence of finite sets eventually containing every fixed positive integer. This follows by domination of the losses by $c_v$ and eventual agreement at every vertex. Adding any positive vertex to a support strictly decreases the minimum.

[Strict comparison](../../ConjectureLab/CollatzFluxVariation.lean) · [Clipping](../../ConjectureLab/CollatzFluxDeficit.lean) · [Short paths](../../ConjectureLab/CollatzFluxShortening.lean) · [Finite profiles](../../ConjectureLab/CollatzFluxProfiles.lean) · [Minimum](../../ConjectureLab/CollatzFluxMinimum.lean) · [Exhaustion](../../ConjectureLab/CollatzFluxExhaustion.lean)

## First exits from a box

Take $A=[1,B]$ with $B\ge0$ integral, $v_B=v_A$ and $K_B=P(v_B)$. The only outgoing vertices are

$$
 D_B=\{x\le B: x\text{ odd},\ 3x>2B\}.
$$

Their images are distinct. At $y=Tx$ for $x\in D_B$, the arriving value $r(x)v_B(x)$ is at least $(9/4)s(y)$ since $v_B(x)\ge s(x)$. Elsewhere above $B$ the update simply gives $s(y)$. This proves

$$
 K_B=\frac1{B+1}+\sum_{x\in D_B}\big(r(x)v_B(x)-s(Tx)\big).
 \tag{3}
$$

For each $x\in D_B$ follow both parents backwards from $x$, keeping only vertices in $[1,B]$. Each visited vertex has one forward path to its first exit, determining both the outgoing vertex and the time. The trees are disjoint and contain at most $B$ vertices in total. For a path exiting at $y$ in $t$ steps with $d$ odd inputs, the possible extra term in (3) is

$$
 \frac{9^d-4^t}{4^t y(y+1)}.
$$

Use the largest one per tree. It is positive, although some discarded paths can have negative extra terms. If $m_B$ is the **least positive start ever exceeding** $B$ (allowing time zero), the maximizing starts in (3) are distinct members of $[m_B,B]$. Bound each extra term by the supply at its start and telescope. Thus
$\Phi<K_B\le1/m_B$.

[Exit rule](../../ConjectureLab/CollatzFluxExits.lean) · [Evaluation](../../ConjectureLab/CollatzFluxExitSum.lean) · [Trees](../../ConjectureLab/CollatzFluxForest.lean) · [Packing](../../ConjectureLab/CollatzFluxPacking.lean)

## A finite maximum on an infinite tail

The same calculation gives the exact value

$$
 E_B=\max_{y>B}v(y)
  =\max\big(\{s(B+1)\}\cup\{r(x)v_B(x):x\in D_B\}\big).
 \tag{4}
$$

Every path ending above $B$ had at least as much mass at its first crossing, strictly more if that crossing was earlier. If it started above $B$, its initial mass was at most $s(B+1)$. Otherwise the first crossing belongs to a tree in (3). All the candidates in (4) are attained, and every path attaining the maximum crosses for the first time at its endpoint. In particular $E_B\le K_B$ and $E_B=\max(v(B+1),E_{B+1})$.

Write $g_*=\max_{x>0}G(x)$ as in the [harmonic sum](harmonic.md). Then $E_B>g_*^2$ for every $B$ and $E_B\downarrow g_*^2$, allowing flat portions. If $g_*=0$, we have $E_B\ge s(B+1)>0$. If $g_*>0$, a path from a maximizer of $G$ crosses any cutoff with mass strictly above its limit. For the upper bound use $v(y)\le (J(y)/y)^2$ and the [classification of high values](peaks.md). For any $c>g_*$ it leaves only finitely many $y$ with $J(y)/y\ge c$.

The [excursion report](excursions.md) compares $E_B$ with $1/m_B^2$, gives a certificate for whole ranges of $B$, and proves an obstruction to power bounds using Mersenne starts.

[First crossing](../../ConjectureLab/CollatzFluxFirstExit.lean) · [Exact maximum](../../ConjectureLab/CollatzFluxCrest.lean) · [All winners](../../ConjectureLab/CollatzFluxMaximizers.lean) · [Limit](../../ConjectureLab/CollatzFluxCrestLimit.lean)

## Numerical checks

At $B=5$, only 5 leaves on the next step. The path $3,5,8$ beats the direct exit. Lean proves $m_5=3$, $E_5=9/128$ and $K_5=257/1152$. For larger boxes the following are **Python results**. Each displayed upper bound rounds upwards to 13 decimal places.

| $B$ | Trees | Vertices | Upper bound on $K_B$ | Upper bound on $E_B$ | Maximizing path, start to endpoint |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 128 | 21 | 45 | 0.0111595510779 | 0.0012436386962 | 27 to 161 |
| 2048 | 341 | 1238 | 0.0019662541756 | 0.0011734830081 | 27 to 2429 |
| 32768 | 5461 | 13331 | 0.0000539122966 | 0.0000020165763 | 703 to 34262 |
| 524288 | 87381 | 212357 | 0.0000037939516 | 0.0000003017304 | 1819 to 638468 |
| 8388608 | 1398101 | 3402303 | 0.0000002431793 | 0.0000000107073 | 9663 to 9038141 |

The script evaluates (4) exactly. For (3) it encloses each term, including $1/(B+1)$, between multiples of $2^{-84}$ using integer division. The width of the final interval is at most $(1+|D_B|)2^{-84}$. Only the upper endpoint bounds $\Phi$. The lower endpoint concerns the **finite** optimum $K_B$.

Run from the repository root with Python 3.9 or later.

```sh
cd results/collatz-3x-plus-1
python3 -B test_flux.py
python3 -B verify_flux.py --exact 0 1 2 5 7 27
python3 -B verify_flux.py --bits 84 128 512 2048 8192 32768 131072 524288 2097152 8388608
```

[Small Lean example](../../ConjectureLab/CollatzFluxExamples.lean) · [Inverse calculation](verify_flux.py) · [Forward tests](test_flux.py)

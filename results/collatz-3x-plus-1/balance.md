# Balance equations and a Green function for Collatz

12 December 2026 · [Lean audit and examples](Audit.lean) · [Orbit bounds](meetings.md) · [Problem](README.md)

**The Collatz conjecture remains open here.** A linear recurrence on the positive integers detects escape. The associated inverse equation distinguishes visits to 1 from visits to other possible cycles. We prove that no periodic function, with any period or choice of signs, can give a nonzero one-sided test for this inverse equation.

## A probability distribution on the integers

Use the shortcut $T(2n)=n$, $T(2n+1)=3n+2$ and let $a_t(n)$ count odd inputs up to time $t$, excluding time $t$ itself. Include the state 0 for convenience. For a positive integer $p$, consider the system

$$
2^p f(2n)=f(n),\qquad 2^p f(2n+1)=3^p f(3n+2).
$$

Every solution has $f(0)=0$. Along a path of length $t$,

$$
f(n)=\left(\frac{3^{a_t(n)}}{2^t}\right)^p f(T^t n).
$$

A full lap of a positive cycle has slope strictly below 1, so every solution vanishes at any start with a repeated state. To prove the converse, put

$$
g(n)=\inf_{t\ge 0}\frac{3^{a_t(n)}}{2^t(T^t n+1)}.
$$

The terms decrease to their infimum. Removing the first step gives the equations for $p=1$. The [reciprocal sum estimate](meetings.md#a-criterion-for-escape) gives $g(n)\ge e^{-1300}/(n+1)$ on every escaping orbit. We have $g(n)\le 1/(n+1)$ everywhere. Iterating the equation proves that $g$ is the greatest solution for $p=1$ under this upper bound.

Thus **for every positive integer $p$, no escape is equivalent to uniqueness of the zero solution**. No regularity, sign or decay need be imposed. If any start escapes, $g^p$ is a nonzero solution. In particular $g^2$ is summable and can be normalized to give a probability on $\mathbb N$ satisfying the system with $p=2$. Conversely such a probability is impossible if every orbit repeats. Summing over the two parities shows that its even mass is $1/4$ and its mass at $2\bmod 3$ is $1/3$.

[Lean definitions and proofs](../../ConjectureLab/CollatzBalance.lean)

## The inverse equation

Write

$$
D b(v)=4b(v)-b(2v)-9\,\mathbf1_{v\equiv 2\bmod3}b((2v-1)/3).
$$

Only evaluate the last term on the indicated class. If $f$ solves the system at $p=2$ and $\sum_n |f(n)b(n)|<\infty$, splitting by parity gives $\sum_n f(n)D b(n)=0$. Call $b$ admissible when

$$
\sum_{v\ge0}\frac{|b(v)|}{(2v+1)^2}<\infty.
$$

This suffices for $f=g^2$. If $D b\ge0$ and $D b(n)>0$, then $g(n)=0$, so the orbit of $n>0$ repeats.

Here is a comparison principle. Put $m(v)=(2v+1)^{-2}$ and $s(v)=(2v+1+3^{-a_1(v)})^{-2}$. Then $s<m$ everywhere, $4s(2v)=m(v)$ and $4s(2v+1)=9m(3v+2)$. For admissible $c\ge0$ the splitting identity now gives

$$
\sum_v m(v)D c(v)=4\sum_v (m(v)-s(v))c(v).
$$

Hence $D c\le0$ forces $c=0$. Apply this to the negative part of any admissible $b$ with $D b\ge0$ to obtain $b\ge0$. In particular, prescribing $D b$ determines at most one admissible $b$.

[Duality](../../ConjectureLab/CollatzDual.lean) · [Comparison principle](../../ConjectureLab/CollatzPotentials.lean)

## An exact test for the visit to 1

Let $\delta_n$ be the unit mass at $n$, $W_t(n)=(3^{a_t(n)}/2^t)^2$ and

$$
G_{n,k}=\sum_{t<k}W_t(n)\delta_{T^t n}.
$$

Each interior atom cancels in the inverse equation, giving $D G_{n,k}=4(\delta_n-W_k(n)\delta_{T^k n})$. If $y=T^i n$ and $T^k y=y$ for some $k>0$, then $W_k(y)<1$. The finite function

$$
b=G_{n,i}+\frac{W_i(n)}{1-W_k(y)}G_{y,k}
$$

satisfies $D b=4\delta_n$. Its positive support is exactly the orbit from $n$. Conversely, any admissible solution implies repetition by the argument with $g^2$. Uniqueness then forces the displayed formula for every choice of the entry time and loop.

For each $n>0$, the following are equivalent.

1. The orbit of $n$ repeats.
2. Some admissible $b$ has $D b\ge0$ and $D b(n)>0$.
3. Some finitely supported $b$ has $D b=4\delta_n$.

To test **Collatz**, require an admissible solution to $D b=4\delta_n$ with $b(1)>0$ for every $n>0$. If the first visit to 1 occurs at time $t$, the value there is $16 W_t(n)/7$, since the two-step loop at 1 has weight $9/16$. For example, $3,5,8,4,2,1$ gives $b(1)=81/448$. The formula constructs a solution given a repetition. It does not supply a repetition at every start.

[Green function, support and equivalences](../../ConjectureLab/CollatzGreen.lean)

## Why finite congruence tests fail

Suppose $b$ has period $q=2^r d$ with $d$ odd. Then $D b$ has period $3q$ and

$$
\sum_{v<3q}3^{a_r(v)}D b(v)=0,\qquad
\sum_{v<q}3^{a_r(v)}=4^r d.
$$

At a binary lift, the two weights of classes $v$ and $v+q$ at level $r+1$ sum to four times the weight at level $r$. Indeed the first $r$ decisions agree and the next parities differ. Splitting the lifted sum by parity gives the first identity. Equal weights suffice for odd periods. Even periods require the correction in the displayed formula.

All weights are positive. If $D b\ge0$, then $D b=0$ and the comparison principle gives $b=0$. The normalized residue weights are consistent under refinement but the weight of any single binary class is at most $(3/4)^r$. They cannot themselves be the residues of a probability measure on the nonnegative integers. This fact does not rule out a different solution on the integers.

There is also an obstruction without periodicity. For any $|b|\le C$ with $D b\ge0$, every progression $a+qj$, every $k\ge0$ and every $B\ge0$, there exists $B\le t<B+2^k$ such that

$$
b(a+q(t+2^k j))\le4^r(4/9)^k C\qquad(j\ge0).
$$

The affine formula for $T^r$ on the progression has odd coefficient $3^{a_r(a)}d$ in $j$. Choose $t$ to make $T^r$ congruent to $-1\bmod 2^k$, forcing the next $k$ inputs odd. The inverse inequalities cost at most 4 at each of the first $r$ steps and $4/9$ at each forced odd step. Thus **every** progression contains an entire subprogression of arbitrarily small values. At a point of strict positivity such a bounded test must be discontinuous in the topology of congruences.

This rules out periodic tests for this particular operator. Other operators or arguments that use the sizes of representatives may behave differently.

## Reproduction

From the repository root, with its pinned dependencies, run

~~~sh
lake build
lake env lean --trust=0 -DwarningAsError=true results/collatz-3x-plus-1/Audit.lean
lake env leanchecker --fresh ConjectureLab.CollatzGreen
~~~

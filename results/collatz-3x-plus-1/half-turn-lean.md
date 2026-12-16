# A whole-bit proof of the half-turn bound

The [half-turn theorem](half-turn.md) has two Lean entry points in `ConjectureLab.Collatz.Returns`.

* [`High.half_turn` and `High.exists_half_turn`](../../ConjectureLab/CollatzHalfTurn.lean) start from a return after $355504839929$ ordinary steps, with every value at least $H=2^{71}$. The first theorem works for any odd rotation. The second constructs one, even when the starting value is even.
* [`Half.word_six`](../../ConjectureLab/CollatzHalfWord.lean) uses only a finite word. For $0\le i<q=137528045312$, assume $X_i$ is odd, $X_i\ge H$, and $3X_i+1=2^{e_i}X_{(i+1)\bmod q}$. Assume $\sum_{i<q}e_i=p=217976794617$. Then
  $$
  \#\{0\le i<q:e_i\ne e_{(i+n)\bmod q}\}\ge6,\qquad n=q/2.
  $$

The proof gives a necessary condition on the word. Existence of a return with these counts remains open. Here is how the formal argument differs from the argument in the paper.

## Clocks, bits and prefixes

Write $F=(p-1)/2=108988397308$ and $L=10^9$. Write $[x]=\lfloor\log_2 x\rfloor$. The clock of a block is the sum of its exponents. If the inputs at the start and end of a block of length $a$ and clock $s$ are $x,t_0$, then $3^a x\le 2^s t_0$. Using $2^{19}\le3^{12}$ gives
$$
12[x]+19a\le 12(s+[t_0])+11.
$$
For a half-lap from $x$ to $y$ of clock $m$, [`Circuit.lower` and `Circuit.upper`](../../ConjectureLab/CollatzHalfScale.lean) give
$$
2^F x<2^m y<2^{F+1}x,\qquad m+[y]\le F+[x]+1.
$$
The first inequality uses $2^F<3^n$ from [`cost_box`](../../ConjectureLab/CollatzReturnTimes.lean). The other half-lap gives the upper bound.

The [mismatch indicator](../../ConjectureLab/CollatzHalfCount.lean) has period $n$. It cannot vanish everywhere since $p$ is odd. Cut immediately after each mismatch. Opposite blocks have the same length and agree up to their last exponent. With clocks $s,s'$ and $A=\min(s,s')$, [`Block.factor`](../../ConjectureLab/CollatzHalfBlocks.lean) proves that the difference of the two starting inputs is $2^A$ times an odd integer. Thus $A\le\max([x],[y])$.

Use weight $3H\ln(1+1/(3x))$ at an odd input $x$. The full weight is at least $6.3L$ by `cost_box`. A segment of length $k$ has weight at most $0.7222k+185$ by [`High.upper`](../../ConjectureLab/CollatzHeightEstimate.lean). In each block take the prefix through the last input at most $2^{120}$, of length zero if none exists. The remaining tail weighs at most one, since each of its terms is at most $10^{-12}$ and its length is at most $q$. For at most four blocks, [`Circuit.cover`](../../ConjectureLab/CollatzHalfWeight.lean) gives total prefix length $K\ge8.7L$.

For a nonempty prefix of length $k$, apply the bit inequality at offset $k-1$. The common clock up to that offset is at most $A-(a-k+1)$, since each remaining exponent is positive. Hence
$$
12([x]+a)+7k\le12A+1500.
$$
If $k>120$, then $[x]<A\le[y]$, so the opposite prefix has length at most $120$.

## Concentration in one block

Call a pair active if at least one of its prefixes has length greater than $120$. For such a pair let $K_A$ be their combined length and put $W_A=12a+7K_A$. If both half-lap clocks starting at the two inputs are at least $d$, orient the long prefix first. The preceding bounds and $d+A\le F+[x]+1$ imply
$$
W_A\le12A+2500,\qquad W_A+12d\le12F+2500.
$$
With only one pair, $a=d=n$ is already impossible. With two pairs of lengths $a,b$ and clock minima $A,B$, use $d=A+B$. If both pairs are active, then $W=W_A+W_B=12n+7K$ satisfies
$$
W\le12(A+B)+5000,\qquad W+24(A+B)\le24F+5000.
$$
Thus $3W\le24F+15000$, contradicting $K\ge8.7L$. The inactive pair and the opposite short prefix contribute at most $360$ in total. Consequently [`Cuts.huge`](../../ConjectureLab/CollatzHalfCuts.lean) gives a prefix of length $k\ge8.6L$.

## Separation and the odd integer

Rotate that prefix to the first block. Write $x,t_0,y,z$ for the successive block starts, $X,T,Y,Z$ for their whole-bit logarithms, and $s,t,s',t'$ for their clocks. Put $P=s'-A$, $R=s-A$. The first prefix gives $X+a+5L\le A\le Y$. The half-lap bounds give
$$
s+t+Y\le F+X+1,\qquad t+s'+Z\le F+T+1.
$$
In particular $a\le31L$. The complementary block of length $2n-a$ gives
$$
12(s+T)+19(2n)\le12(2F+1+X)+19a+11,
$$
so $T+R\le14L$. Therefore $a\le b$ and $T<b\le B\le Z$.

Set $U=F-s-t$, $V=F-t-s'$ and $M=F-A-t$. Then $U\ge a+5L-1$, $V\ge b-T-1$, and $Q=t'-t=U+V+1>0$. Thus $B=t$. For $C=B+P=F-A-V$ one has $Q-C\ge2n-18L-F-2>0$. Choose $j=V-R-1=U-P-1\ge0$. The [integer separation lemma](../../ConjectureLab/CollatzHalfArithmetic.lean) proves
$$
j+F+1\le Q+s+t,\qquad j+R+1+t+s'\le F,\qquad 2Q+2X+3\le j+F.
$$
For the last inequality use $2Q-j=3M-P-R+3$ and $M\le F-n-X-5L$. By the two half-lap comparisons, $x<2^{X+1}$ and $2^F<3^n$, these give
$$
2^j y\le2^Qx,\qquad 2^{j+R}t_0+t_0\le z,\qquad 2(2^Qx)^2<2^j3^{a+b}.
$$

[`Cuts.no_long`](../../ConjectureLab/CollatzHalfPairs.lean) supplies the three exact equations
$$
3^a h+2^R t_0=2^P z,\qquad 3^b k'+y=2^Q x,\qquad z=2^B k'+t_0
$$
with $k'$ odd. Let $v=2^{Q-C}x$ and $D=3^{b-a}(k')^2-vh$. Then $D$ is odd. The [integer proof](../../ConjectureLab/CollatzHalfDefect.lean) gives
$$
3^aD=v2^R t_0-(yk'+v2^P t_0).
$$
After multiplication by $2^j$ each of the three nonnegative terms is at most $2^Qxk'$. Indeed $2^{j+R}t_0\le2^Bk'$ handles both powers of two, since $P,R\le P+R$. The difference has absolute value at most twice the bound. Multiplying by $3^b$ yields
$$
2^j3^{a+b}|D|\le2(2^Qx)^2<2^j3^{a+b}.
$$
This contradicts oddness for either sign of $s'-s$. All large powers stay symbolic. The exact logarithmic estimates enter only in the full weight, its segment bounds, and the comparison $2^F<3^n$.

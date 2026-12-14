# The ordinary first-visit time from the odd count

14 December 2026 · [First visits](delay.md) · [Lean audit](Audit.lean) · [Integer implementation](verify_residue.py)

**Partial result.** For every positive integer $x$ whose orbit first reaches 1 after $d$ odd steps and $t$ halvings, the ordinary hitting time is

$$
 D=t+d=\left\lceil \log_2(x\,6^d)\right\rceil .
\tag{1}
$$

We also give a nondecreasing sequence of lower estimates for $d$. It becomes constant on every orbit that repeats, including any hypothetical nontrivial cycle. The value of the orbit at the predicted time distinguishes that case. **Whether the estimates stabilize at a visit to 1 for every positive start remains open.**

Write $T(2m)=m$, $T(2m+1)=3m+2$, and let $u_s$ count odd inputs in the first $s$ applications of $T$. One such application includes exactly one halving. We prove

$$
 1\le R=\frac{2^t}{x3^d}<2,
 \qquad x3^d\le2^t<2x3^d.
\tag{2}
$$

Multiplying the last window by $2^d$ gives (1), including $x=1$ and powers of two. The integer formula is the bit length of $x6^d-1$, taking zero to have bit length zero.

[Residue proof](../../ConjectureLab/CollatzResidueCeiling.lean) · [Integer formula](../../ConjectureLab/CollatzResidueOutcome.lean)

## Determining the unknown count

Set

$$
 s_x(j)=\lceil\log_2(x3^j)\rceil,\qquad
 f_x(j)=u_{s_x(j)},\qquad
 d_0=0,\quad d_{n+1}=f_x(d_n).
$$

The two functions are nondecreasing in $j$. Hence the sequence is nondecreasing. If $f_x(j)\le j$, induction gives $d_n\le j$ for every $n$. There can be at most $j$ strict increases before the first equality, and the stabilized value is the least fixed point.

For a terminating orbit the following **exact comparison** holds for every $j$.

$$
 f_x(j)\le j\quad\Longleftrightarrow\quad d\le j .
\tag{3}
$$

Indeed $x3^{u_s}\le2^s$ first holds at $s=t$. The ratio $T^s(x)2^s/(x3^{u_s})$ is nondecreasing, since an odd input $v$ multiplies it by $1+1/(3v)$ and an even input leaves it unchanged. At any earlier crossing the ratio would be at least $T^s(x)\ge2$, contradicting (2). If $j<d$, the slot $s_x(j)$ is strictly earlier than $s_x(d)=t$ and $f_x(j)\le j$ would give such a crossing. Conversely $s_x(d+k)\le t+2k$, and the next $2k$ shortcuts after the first visit add exactly $k$ odd inputs. This proves (3).

For $x=27$ the guesses are $0,4,9,15,21,29,35,39,41,41$, giving $t=70$ and $D=111$. For $1723519$ the last guesses are $196,202,206,207,207$, giving $t=349$ and $D=556$. The implementation extends each prefix only to the next requested slot and uses an affine lift for blocks of up to ten shortcuts. The guesses use actual parity data, so (1) alone gives no running-time bound in terms of $x$.

[Monotonicity](../../ConjectureLab/CollatzResidueSlot.lean) · [First crossing](../../ConjectureLab/CollatzResidueThreshold.lean) · [Comparison and recovery](../../ConjectureLab/CollatzResidueFixed.lean)

### What a counterexample would do

* A positive orbit tends to infinity if and only if $f_x(j)>j$ for every $j$. In this case $d_n\ge n$ for every $n$.
* Suppose $d_{n+1}=d_n$ and put $s=s_x(d_n)$. If $T^s(x)=1$, this is the first visit. If $T^s(x)\ne1$, two inputs at indices $i<j<s$ coincide and yield a nontrivial cycle in ordinary time. This conclusion uses a fixed point reached **from zero**.

To see the first claim, an orbit with a repeated state has a positive-length lap. Its slope $3^a/2^b$ is strictly below 1 by the positive affine correction and the distinct powers of two and three. Repeating the lap eventually gives $x3^{u_s}\le2^s$, so $f_x(u_s)\le u_s$. Conversely, an injective orbit never visits 1. The small table below shows all its states are at least 16384. The high-segment bound (4) excludes a crossing on every such simple prefix. Injectivity is equivalent to leaving every finite set for a deterministic orbit of integers.

For the second claim, if the orbit reaches 1, (3) gives $d_n=d$. Otherwise every input is at least 16384. A fixed point gives a crossing, so (4) forces a repeated input before the slot. The return from that input takes $j-i$ shortcuts plus the odd count along the return in ordinary steps. A finite list of strict increases proves neither type of counterexample. For example, at $x=1$ iteration from zero stops immediately. The same map has another fixed point at $j=3$, whose slot is 5 and whose endpoint is 2. Testing that fixed point in isolation would give the wrong verdict.

[Repeated orbits](../../ConjectureLab/CollatzResidueReturnTest.lean) · [Cycle witness](../../ConjectureLab/CollatzResidueFixed.lean) · [Two failure cases](../../ConjectureLab/CollatzResidueOutcome.lean)

### If only a later visit is given

Suppose $T^b(x)=1$ and $r=u_b$. The cycle $1\to2\to1$ gives $b+2d=t+2r$. Let $j$ be the least nonnegative integer with

$$
 x3^j4^r\le 2^b4^j .
$$

Then $j\le d\le j+2$. In fact $d$ passes by (2). The test at $j$ and $b+2d=t+2r$ give $2^t\ge x3^j4^{d-j}$. If $d-j\ge3$, then $2\cdot3^{d-j}\le4^{d-j}$, contradicting the strict side of (2). Testing (3) at $j$ and, if necessary, at $j+1$ resolves the three possibilities.

[Three-count window](../../ConjectureLab/CollatzResidueWindow.lean)

## Proof of the strict residue bound

The argument uses the shift idea in [Sharp residue extrema for simple signed Collatz segments](https://rstation.ai/problems/collatz/papers/196), especially its section on sliding minima. That report discusses the stronger $4/3$ bound and prior work of Nikzad, Frinkle and Bagherzadeh. Here we prove the threshold needed for (1) with a backward recurrence, a rational potential and finite checks in the Lean kernel. We use no external delay record. The stricter threshold needed for the [second rounding rule](delay.md) remains separate.

For a segment $v_i=T^i(x)$, $0\le i\le s$, let $w_s=3^{u_s}/2^s$ and $E_s=\log(v_s/(x w_s))$, with natural logarithms. The error adds under concatenation. We show

$$
 E_s\le 461/1000
 \quad\text{if the inputs }v_0,\ldots,v_{s-1}
 \text{ are distinct and all at least }16384 .
\tag{4}
$$

The final vertex can repeat or fall below the cutoff. The proof starts with an arbitrary finite segment and later uses distinctness to bound a sum.

### Transport from the endpoint

Set $r_s=2$. Work backward from $r=r_{i+1}$. For an even input take $r_i=2r$ and $c_i=0$. For an odd input take

$$
 r_i=B(r)=\max(2,(2r-1)/3),\qquad
 c_i=C(r)=\max(0,(7-2r)/3).
$$

In both cases $v_{i+1}-r_{i+1}=a_i(v_i-r_i+c_i)$, with $a_i=1/2$ or $3/2$. A positive $c_i$ forces $r_i=2$. For $s>0$ the endpoint is at least 8192, hence $v_i-r_i>0$ by backward induction. Taking logarithms, applying $\log(1+z)\le z$, and using $r_0\ge2$ gives

$$
 E_s\le 2/8190 + \sum_{i<s}\frac{c_i}{v_i-2}.
\tag{5}
$$

Write $c_i=F_k(v_i)$ with $k=s-i-1$ further steps after the charged input. Then $0\le F_k\le1$. Extending the suffix can only increase the offsets since both backward branches are increasing and preserve the lower bound 2. Hence $F_k(v)$ is nonincreasing in $k$. Its period divides $2^{k+1}$.

[Offsets and periods](../../ConjectureLab/CollatzResidueOffsets.lean) · [Logarithmic transport](../../ConjectureLab/CollatzResidueTransport.lean)

### Averaging over a binary period

Let $P(r)=27/(2r+4)$. For $r\ge2$,

$$
 P(2r)+P(B(r))+C(r)\le2P(r).
\tag{6}
$$

When $2r\ge7$, clearing positive denominators reduces this to $r\ge2$. For $2r\le7$ the difference after clearing denominators is

$$
 16r^3-89r^2+107r+50
 =16(r-2)(r-3)^2+39(r-3)^2+5(r-3)+2\ge0.
$$

Let $M_k$ be the average of $P$ at the initial offset of all length-$k$ words, and $A_k$ the mean of $F_k$ over a full period. Splitting sources into $2z$ and $2z+1$ gives endpoints $z$ and $3z+2$. The latter permutes residues modulo $2^k$. Thus (6) gives

$$
 M_{k+1}+A_k\le M_k,\qquad \sum_{k=m}^{m+n-1}A_k\le M_m .
$$

The bound is on **future** charges starting at $m$. This inequality comes from averaging over full residue classes. No probabilistic assumption on the orbit is used.

We certify $M_{17}\le853/1000$ by a binary tree beginning at $2/1$. From $n/d$ the children are $2n/d$ and $\max(6d,2n-d)/(3d)$. The integer upper sum uses $\lfloor1350000d/(n+2d)\rfloor+1$ at each leaf, even in the divisible case. It gives $11179331229/(100000\cdot2^{17})$ as an upper bound.

[Potential](../../ConjectureLab/CollatzResiduePotential.lean) · [Period average](../../ConjectureLab/CollatzResidueAverage.lean) · [Integer upper sum](../../ConjectureLab/CollatzResidueTree.lean) · [Certificate](../../ConjectureLab/CollatzResidueTreeTable.lean)

### Summing on a single path

For $\ell\ge18$ put $p=2^\ell$ and group values in $[6p,12p)$. Once the path has had an odd input, subsequent values are coprime to three. For each residue $a<p$ the possible values are $mp+a$, $6\le m<12$. Each triple $m=6,7,8$ and $m=9,10,11$ contains one multiple of three. The sum of $p/(v-2)$ over the others is at most

$$
 \frac{10001}{10000}\left(\frac16+\frac17+\frac19+\frac1{10}\right)<\frac{521}{1000}.
$$

For $k\ge\ell-1$ we may charge $F_{\ell-1}(v)$ instead of $F_k(v)$. By distinctness of the inputs the contribution for this interval, excluding multiples of three, is at most $(521/1000)A_{\ell-1}$. Summing over the finitely many intervals needed gives at most $(521/1000)M_{17}$. The one possible odd multiple of three costs at most $1/16382$.

The remaining inputs are covered as follows.

1. Below $2^{21}$ a finite certificate proves $F_{255}(v)=0$. For an odd start, apply its actual affine branches to the auxiliary starting value 2. A return to 2 or below within 256 steps suffices. The first auxiliary value after an odd step is $7/2$, and inverting up to the return gives an offset at least $7/2$ there. This makes the first charge zero. The certificate splits a family $y+m q$ into its two lifts, stopping the entire subtree at a return. This covers every value below $6\cdot 2^{18}$.
2. If $k<255$, use the trivial bound $1/16382$. If $k\ge255$ and $k<\ell-1$ in a large interval, the value is at least $16384\cdot2^{k-255}$. A common allowance is $1/(16382\cdot 2^{\max(k-255,0)})$ for each suffix length. Its sum is at most $257/16382$.

Consequently the right side of (5) is bounded by

$$
 2/8190+(521/1000)(853/1000)+258/16382 < 461/1000.
$$

[Triples](../../ConjectureLab/CollatzResidueWeights.lean) · [Intervals](../../ConjectureLab/CollatzResidueShell.lean) · [Sum](../../ConjectureLab/CollatzResidueBands.lean) · [Auxiliary test](../../ConjectureLab/CollatzResidueShadow.lean) · [Certificate](../../ConjectureLab/CollatzResidueShadowTable.lean) · [End of the path](../../ConjectureLab/CollatzResidueLate.lean) · [High bound](../../ConjectureLab/CollatzResidueHigh.lean)

### The final visit

Cut the path at its first value $y<16384$. The high inputs are distinct since a repetition would preclude the first visit to 1. The [small test](../../ConjectureLab/CollatzResidueSmall.lean) and [its certificate](../../ConjectureLab/CollatzResidueSmallTable.lean) check every $1\le y<16384$ through the first visit, with at most 174 shortcuts and residue at most $251/200$. Thus

$$
 \log R\le461/1000+\log(251/200)<\log2.
$$

For the strict inequality, $(401/400)^{186}<400/251$ by integer comparison and $186\log(401/400)\ge186/401>461/1000$. This completes (2).

## Reproduction

Run these commands at the repository root.

~~~sh
lake build
lake env lean --trust=0 -DwarningAsError=true results/collatz-3x-plus-1/Audit.lean
lake env leanchecker --fresh ConjectureLab
python3 -B results/collatz-3x-plus-1/verify_residue.py --tables 27 1723519
python3 -B -m unittest discover -s results/collatz-3x-plus-1
~~~

The independent finite calculations attain the latest auxiliary return at 256 for $1394431$. The maximum residue below 16384 is $2^{61}/(993\cdot 3^{32})$. The Lean arguments use only the certified inequalities. No axiom about the finite calculations is added.

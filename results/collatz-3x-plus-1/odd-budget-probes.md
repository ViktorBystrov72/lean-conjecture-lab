# Reading arbitrary bits under a Collatz odd-count bound

16 December 2026 · Research manuscript · [Odd budget](odd-budget.md) (OB) · [Linear routing](linear-routing.md) (LR)

Let $T(2x)=x$, $T(2x+1)=3x+2$, and let $u_s(x)$ count odd inputs before shortcut time $s$. Put $\gamma=\log_2 3$ and $\lambda=2-\gamma$. For an $n$-bit input $X$ that reaches 1, write $t$ for the first shortcut time, $d=u_t(X)$ and $D=t+d$ for the ordinary first-visit time. We assume the promise $d\le M$. We also consider
$$
 U=u_{n-1}(X),\qquad Z=T^{n-1}X,\qquad V_Z=\log_2 Z .
$$
The weak promise $U\le M$ suffices when asking only for these intermediate data.

A probe reads **one input bit** at any chosen address. The algorithm receives $n,M$ and the indicated initial and final strings of bits for free. Computation between probes is unrestricted. In one round, all addresses are chosen before seeing any of the answers in that round. We count individual bits even when many are read together. A list of size $l$ succeeds if it contains at least one answer within the stated additive error, or the exact answer in an exact problem. The bounded-error randomized bounds allow an error probability of $1/3$ on each promised input. Unless a tradeoff with the list size is stated, the implicit constants may depend on the fixed list size.

## 1. Results

Each bound applies separately to any one of $d,t,D,U,V_Z$ and hence also to exact $Z$ or the pair $(U,Z)$. The first three quantities use the strong promise. The lower bounds for the last two hold even on the strongly promised domain. For just the weak promise there are proofs without the analytic estimates on successful inputs.

| Free information | Access after receiving it | Lower bound | Admissible additive error |
| --- | --- | --- | --- |
| A prefix of length $\Omega(m)$ and a suffix of length $n-O(m)$, $m=\min(M,n)$ | Randomized, fully adaptive | $\Omega(m)$ | $c m$ |
| A prefix of length $\Omega(M\log M)$ and a suffix of length $n-O(M\log M)$ | Randomized, one round | $\Omega(\sqrt M\log M)$ | $c\sqrt M$ |
| The same lengths as in the second row | Certificates and zero-error algorithms, fully adaptive | $\Omega(\sqrt{M\log M})$ | $cM$ |

The first row holds for all sufficiently large $m$. The other rows hold for all sufficiently large $M$ and **every** $n\ge C M\log_2 M$. Here and below $c>0$ is sufficiently small and $C$ sufficiently large, and the implied constants in the bounds in rounds are independent of $s$. Each row asserts existence of hard instances with the stated free information, with the indicated additional uniformity in the suffix below. The first two bounds apply to the worst-case **expected** number of probes. They remain valid for any fixed error probability strictly below one, with constants depending on that probability. The last row bounds the number of bits needed to certify even one valid list on a fixed promised input. It holds for deterministic algorithms and almost surely for zero-error randomized algorithms on that same input. In fact, on each of $2^{\Omega(M)}$ such inputs, every smaller set of probes leaves $\Omega(\sqrt M)$ possible answers separated by $\Omega(\sqrt M)$. In particular, when $M\gtrsim n$, the first row and the strategy reading all bits give order $n$.

For $s$ rounds in the second row the lower bound becomes
$$
                \Omega\!\left(s\left[(1+c\sqrt M\log M)^{1/s}-1\right]\right).
 \tag{1}
$$
The distinction between the two prefix lengths matters. In the first row the uncertain region itself has just $O(m)$ bits. The last two rows concern information **beyond** a superlinear prefix. They do not assert an $\Omega(M\log M)$ lower bound on individually addressed probes.

All three rows hold for odd inputs. More generally we can prescribe the free suffix in advance, provided the number of odd inputs fixed by this suffix is sufficiently small. In the first row the allowance is $cm$, in the second it is $\sqrt M$ and in the last it is $\sqrt{M\log_2 M}$. Section 5 gives a tradeoff for larger allowances. One admissible odd choice at every positive length $b$ is $-1/3\bmod 2^b$, whose first $b$ parities are a one followed by zeros.

### 1.1. Two supplies of starts

The only analytic fact about arrival used here is the following consequence of [Prefix error](prefix-error.md) (PE), (2a), and [Integer clocks](integer-clocks.md) (IC), §10.2, (34a). For suitable absolute $\delta,\kappa>0$ and $C_0$, on every sufficiently large real octave $[Y,2Y)$, in **each** class of each odd modulus $m_0\le Y^\kappa$, at least a fraction $\delta$ of the integers $y$ reach 1 with
$$
               |d(y)-\log_2 Y/\lambda|\le C_0\sqrt{\log_2Y}.
 \tag{2}
$$
Indeed PE supplies a positive fraction before conditioning. At the IC cut of depth $\lfloor\log_2 Y/8\rfloor$ an earlier visit is impossible, since $T^a y\ge y/2^a$. Thus the indicator is a function of the cut labels. The conditional error in (34a) tends to zero uniformly after decreasing $\kappa$. Moving either endpoint by $O(m_0)$ loses only $O(1)$ members of the class. This is the same use of IC as in OB §6. In particular no independence between events at different moduli, target sizes or counts is assumed.

For the intermediate data we use only an elementary supply. A complete interval of $2^a$ consecutive indices in an odd-step arithmetic progression gives a uniform residue modulo $2^a$. The parity vector of length $a$ is also uniform. In fact, if the first $j$ low bits are $b<2^j$, then
$$
       T^j(b+2^j h)=T^j b+3^{u_j(b)}h,\qquad 0\le T^j b<3^{u_j(b)} .
 \tag{3}
$$
The equality follows by retaining the first $j$ parities. For the strict bound induct from length $j$ to length $j+1$, adjoining one more input bit to $b$. Before the new last step the value is at most $2\cdot3^{u_j(b)}-1$. Each branch gives the asserted new bound. The odd coefficient gives a bijection between input bits and parities, one bit at a time. On intervals of at least a fixed positive fraction of a period the distribution of $u_a$ is dominated by a constant times $\mathrm{Bin}(a,1/2)$. Hence a sufficiently large constant in a window of width $O(\sqrt a)$ makes the exceptional probability arbitrarily small.

We also use two deterministic inequalities from OB §§1–2. At $n$ bits, on success,
$$
 n-1\le t-\gamma d<n+1,\qquad D=t+d .
$$
For the finite data, OB (2) implies
$$
           3^U\le Z<\tfrac94\,3^U .
 \tag{4}
$$
Thus differences tending to infinity in $d$ or in $U$ imply comparable separation on their respective time or logarithmic scales.

## 2. A linear bound for arbitrary adaptive probes

We first prove a stronger geometric statement. For any fixed integer $B\ge2$, there are $B$ groups of $\gg_B m$ inputs each, all obtained by flipping **one different bit** of a common binary string. Every input in the groups reaches 1 with $d\le M$. Between any two groups all five answers of §1 are separated by $\gg_B m$. The center string is allowed to lie outside the promise. Exponentially many such families can be chosen with disjoint vertices and common free ends.

### 2.1. A biased parity experiment

Fix $\ell\ge0$ and a low residue $b<2^\ell$. Above these low bits construct a random block of $k$ bits by drawing the next $k$ shortcut parities of the center independently, each equal to one with probability $p=3/4$. Use (3) to set the corresponding input bits. For a fixed $0\le i<k$ compare the center with the string obtained by flipping its input bit at position $\ell+i$, numbering positions from zero at the **least** significant end. The still higher input bits agree. Put $G$ equal to the center count minus the count of the flipped string, at the same shortcut time.

There are absolute $c_1,c_2>0$ such that for $k-i$ sufficiently large,
$$
       \Pr\{ c_1(k-i)\le G_{\ell+k}\le k-i\}\ge c_2 .
 \tag{5}
$$
In particular this is uniform in the initially prescribed low bits.

The counts agree through time $\ell+i$. At that time the parities are opposite by (3), so the first change is $+1$ with probability $p$. Thereafter condition on the lower input bits revealed so far. Both positions are affine in the same unused input digits with odd coefficients. Whether their parities differ is already determined. On a step where they differ, called active, the gap moves by $+1$ with probability $p$ and by $-1$ otherwise. On other steps the gap stays fixed. The biased **parity** of the center is fresh in either case.

Here are details controlling the waits. We can extend the biased experiment indefinitely for this estimate. At a positive gap $g$ write $Y$ for the center position, $Y'$ for the other position and $F=Y-3^g Y'$. The unused high digits cancel in $F$. An active step occurs exactly when $F$ is odd. On an inactive step
$$
     F\longmapsto F/2\quad\text{or}\quad (3F+1-3^g)/2
$$
according to the center parity. Put $\delta_g=v_2(3^g-1)$, allowing $v_2(0)=\infty$ when applied to $F$. Below $\delta_g$ the positive valuation drops by one. At the cap the capped valuation drops with probability at least $1-p$. The expected wait including the next active step is at most $1+\delta_g+(1-p)^{-1}$. As in PE (8), $\delta_g=1$ for odd $g$ and $\delta_g=2+v_2(g)$ for even $g$, so their sum through $h$ is $O(h)$.

Starting at gap one, stop at zero or $h$. In active steps this is a biased simple random walk. Write $\rho=(1-p)/p<1$. Its chance of reaching $h$ first is at least $1-\rho$. Its expected number of visits to any one interior level is at most $1/(2p-1)$, since after leaving it the probability of a return on the whole line is $p\rho+1-p$. Both facts follow by stopping the martingale $\rho^G$ between two levels, then taking limits for a one-sided passage. Summing the wait bounds over these visits gives expected elapsed time $O(h)$. Choose $h=\lfloor c_3(k-i)\rfloor$ for sufficiently small $c_3>0$. Markov's inequality shows that, including the initial positive step, there is a fixed positive chance to reach $h$ by time $\ell+k$. The chance of subsequently descending to $\lfloor h/2\rfloor$ by that time is at most $\rho^{h-\lfloor h/2\rfloor}$. The upper bound in (5) is automatic. This proves (5).

### 2.2. Many separated groups on the same string

Take $N$ large, $n=\ell+N+1$, $k=\lfloor\eta N\rfloor$ and require $u_\ell(b)\le\eta N$ with sufficiently small fixed $\eta>0$. Put a uniform integer $H$ in $[2^{N-k},2^{N+1-k})$ above the biased block, independently of the lower bits. For **any** fixed completion $b'<2^{\ell+k}$ of the low block, with $a=u_{\ell+k}(b')\le2\eta N$, the state after $\ell+k$ steps is
$$
            y=3^a H+T^{\ell+k} b'.
$$
The first visit cannot have taken place by this time since $\ell+k<n-1$. Formula (3) shows that $y$ fills one class modulo $3^a$ on the octave starting at $Y=3^a2^{N-k}$. Choose $\eta$ small enough for $3^{2\eta N}\le (2^{N-k})^\kappa$. By (2) a fixed positive fraction of $H$ gives a first visit with
$$
                d=\frac{N-k+2a}{\lambda}+O(\sqrt N).
 \tag{6}
$$
In addition, $y$ is uniform modulo $2^{N-k}$. By the elementary supply in §1.1 we can require simultaneously
$$
                   U=a+(N-k)/2+O(\sqrt N)
 \tag{7}
$$
and retain a fixed positive fraction. All constants are uniform in $b'$, including a completion obtained by a single flip.

Let $a_0$ be the center count at $\ell+k$. Use a fixed number $R$ of disjoint bands of indices $i$, given by
$$
       \theta_j N\le k-i\le 2\theta_j N,\qquad 1\le j\le R,
$$
where $2\theta_1<\eta$ and $0<2\theta_{j+1}<c_1\theta_j/2$. They have sizes $\gg_R N$. In band $j$, (5) gives a fixed positive chance that the flipped count $a$ lies in
$$
       [a_0-2\theta_j N,\ a_0-c_1\theta_j N].
$$
Condition on the entire low block and apply (6) and (7) to that flipped string. Thus the expected fraction of indices simultaneously satisfying all these conditions is at least some $\delta_1>0$ in every band. This constant does not depend on $R$.

A band has at least a $\delta_1/2$ fraction of such indices with probability at least $\delta_1/2$. Taking $R$ large enough in terms of $B$, the probability that at least $B$ bands have this property is bounded below by a positive constant. This follows by bounding the number of good bands by $B-1$ on the complementary event and by $R$ everywhere. The intervals for $a$ in different bands are separated by $\gg_R N$ on the same center. Equations (4), (6) and (7) give the simultaneous separation claimed above. In particular all retained $d$ are $O(N)$.

Choose $N=\lfloor m/C_1\rfloor$ with $C_1$ a sufficiently large absolute constant, so that all these $d$ are at most $M$ and $\ell=n-N-1\ge0$. Any given suffix of this length with $u_\ell(b)\le\eta N$ works. Fix one value of $H$ for which a positive fraction of the biased mass produces good centers. A specified block of $k$ bits has probability at most $p^k$. There are therefore at least $c p^{-k}$ different centers with those same $N-k+1$ high and $\ell$ low bits. Greedily retain centers at mutual Hamming distance at least three. Each retained center removes at most $1+k+\binom{k}{2}$ choices. This gives $2^{\Omega(m)}$ disjoint families as claimed.

For the weak promise alone omit (6) and use (7) by itself, which also bounds $U$ by $M$ for the choice of $C_1$ above.

### 2.3. Query lower bound

Take $B=4l$ and keep exactly $b_0\gg_l m$ leaves in each of $B$ groups in one family. Give these leaves equal probabilities. Choose the error radius less than half the minimum intergroup separation. For fixed coins and a cap of $q$ probes, follow the transcript of the center. At most $q$ leaves can depart from it, because each probe distinguishes at most one leaf. A single output list on the remaining transcript succeeds in at most $l$ groups. The success probability is bounded by
$$
                 \frac{q}{B b_0}+\frac lB .
 \tag{8}
$$
This argument uses no guarantee on the center. One can truncate the decision tree and define outputs arbitrarily on transcripts that are impossible under the promise.

If the worst-case expected number of probes is $Q_*$, truncate at $\lceil 6 Q_*\rceil$ queries. For a success guarantee of $2/3$, Markov's inequality leaves success at least $1/2$ on every promised input. Average (8) over the coins to obtain $Q_*\gg_l m$. The same proof using the average query cost on this distribution shows that every one of the disjoint families contains a hard input. A different fixed positive success guarantee is handled by increasing $B/l$ and the truncation factor. This proves the first row.

## 3. Many possible places for the missing information

We now use the family in OB §§5–6. The main change is to hold a single parameter $v$ fixed while moving the end of the known high part. We first describe the common arithmetic construction. Section 4 arranges the low bits, and §5 proves the query bounds.

Take a large integer $J$ and put
$$
 L=\left\lfloor\tfrac12\log_2 J-\log_2\log_2 J\right\rfloor,\qquad
 Q=2^L-3,\qquad h=\operatorname{ord}_Q(3),\qquad V=2^{C_2J}.
 \tag{9}
$$
Here $L\ge3$, $h\le Q\le\sqrt J/\log_2 J$ and $C_2$ is a sufficiently large fixed integer. The number $r$ of additional odd inputs is fixed in $[1,J]$ **before** any transcript is seen. Let $v$ range over the integers in $[V,2V)$ congruent to $-1\bmod Q$. Define
$$
 p=\lfloor\log_2(v/(Q3^r))\rfloor+1,\qquad
 Y_\alpha=(1+3^\alpha v)/Q .
$$
We use positive multiples $\alpha$ of $h$ in $(J,2J]$. Thus $Y_\alpha$ is a positive integer prime to three. For every such $\alpha$ a fraction at least $\delta_2>0$ of the **same** set of $v$ satisfies
$$
 \begin{aligned}
  &Y_\alpha\longrightarrow1,\qquad
  \alpha+d(Y_\alpha)=
       \frac{2\alpha+\log_2(V/Q)}{\lambda}+O(\sqrt J),\\
  &u_{p-1}(Y_\alpha)=(p-1)/2+O(\sqrt J).
 \end{aligned}
 \tag{10}
$$
The constants are independent of $r$.

The proof of the first line uses the same progression as OB (9)–(10) with $a+j=\alpha$. Only the sum matters here, so the narrower range of $a$ used for the final counting in OB is unnecessary. The values $Y_\alpha$ fill a progression of step $3^\alpha$ in
$[3^\alpha V/Q+1/Q,2\cdot3^\alpha V/Q+1/Q)$, and $3^{2J}\le (V/Q)^\kappa$ for large $J$ by choice of $C_2$. This proves the required positive fraction by (2). The integer $p-1$ takes at most two values, and for each one the sample of $V/Q+O(1)$ terms contains at least a fixed fraction of a full binary period $2^{p-1}$. Apply §1.1 on the whole sample for both possible values, discarding the union of the two exceptional events. This costs as small a constant as desired, and proves (10).

Choose $A_0$ sufficiently large compared with the error constants in (10), and put
$$
       H_0=h\lceil A_0\sqrt J/h\rceil,\quad N_0=\lfloor J/H_0\rfloor,
       \qquad \alpha_i=(N_0+i)H_0,\quad 1\le i\le N_0.
$$
All these indices are admissible. We have $H_0\asymp\sqrt J$, $N_0\asymp\sqrt J$. Averaging the number of successes in (10) selects a single $v$ with at least $\delta_2 N_0$ successful indices. No independence is used.

### 3.1. The positions and sizes of the windows

Here is a version allowing many answers and larger errors. Fix integers $B\ge2$ and $F\ge1$ with $BF\le c_4\sqrt J$ for a sufficiently small absolute $c_4$. The same choice of $v$ works for all these parameters at the fixed $r$. Let
$$
        b=\lceil 4BF/\delta_2\rceil,\qquad w=bH_0 .
$$
Then $b\le\delta_2 N_0/4$ by decreasing $c_4$. Partition the indices into consecutive full blocks of $b$ and a possible remainder. Retain those full blocks containing at least $BF$ successes. The omitted full blocks account for at most $N_0 BF/b\le\delta_2 N_0/4$ successes, and the remainder for at most $\delta_2 N_0/4$. Thus $\gg N_0/b$ blocks are retained. Inside each, choose $B$ successful indices at pairwise distance at least $F$, for example by taking every $F$-th success.

For a retained block write $(\beta,\beta+w]$ for the corresponding interval of $\alpha$ values. Every multiple $j$ of $h$ in
$$
                 [\beta-2w,\ \beta-w)
 \tag{11}
$$
has $j\asymp J$ and $a=\alpha-j\in(w,3w]$ for all the selected $\alpha$ in that block. The intervals (11) are disjoint. Take
$$
                 k=18w+2r,\qquad P_j=Lj+p,\qquad S_j=n-P_j-k .
$$
Let $R$ be an extra length of order $O(r+1)$, independent of $j$, to be specified in §4. All $S_j$ exceed $R$ once $n\ge C_3 J\log_2 J$ for a sufficiently large constant. Number bit positions **from one at the most significant end** in §§3–5. We will use the windows
$$
                        I_j=[P_j+1,P_j+k+R].
 \tag{12}
$$

There is a selection of at least
$$
                   W_*\gg\frac{J\log J}{w+r}
 \tag{13}
$$
pairwise disjoint windows. Indeed the intervals (11) have total length $\gg J$ and each contains $w/h$ multiples of $h$. Their left endpoints are multiples of $h$. Sort those candidates and greedily take the first available $j$, dropping all later candidates with $L(j'-j)<k+R$. Each selection removes at most $1+(k+R)/(Lh)$ candidates including itself, up to rounding. Since $Lh\ll\sqrt J\ll w$, the bound follows. This counting also covers $r\gg w$, when successive selected windows can be in different blocks. All windows lie strictly between positions $c_5 J\log_2 J$ and $C_3 J\log_2 J-1$ after adjusting the constants.

### 3.2. Controlling the entire high prefix

For a selected $j$ and one of its selected $\alpha$ use $a=\alpha-j$. We have $j\equiv a\equiv0\bmod h$, so $1+2^{Lj}v\equiv0\bmod Q$ and OB (7)–(8) apply. Write $W_j=\lfloor2^{Lj}v/Q\rfloor$. They give at least $2^a$ distinct positive integers $x$ prime to three such that
$$
 T^{k+Lj}x=Y_\alpha,\qquad u_{k+Lj}(x)=\alpha,\qquad
            W_j+\tfrac12<x/2^k<W_j+1 .                          \tag{14}
$$
For the strict lower bound use the proof of OB (8), where the two losses are less than $1/Q$ and $1/4$, and $Q\ge5$.

Suppose $T^{S_j}X=x$ and $u_{S_j}(X)=r$. Put $S=S_j$. By OB (2) there is an offset $E$ with
$$
   3^r X=2^S(x-E),\qquad 0\le E\le(3^r-1)/4.
$$
Since $k\ge\lceil\gamma r\rceil$, we have $E/2^k<1/4$. Subtracting this term from $x/2^k$ leaves more than $1/4$ above $W_j$ in (14) and cannot increase the upper endpoint. Thus
$$
       \frac{W_j}{3^r}<\frac{X}{2^{S+k}}<\frac{W_j+1}{3^r}.
$$
This open interval does not cross any integer, including when its upper endpoint is integral. Consequently
$$
 \left\lfloor\frac{X}{2^{S+k}}\right\rfloor
   =\left\lfloor\frac{W_j}{3^r}\right\rfloor
   =\left\lfloor\frac{2^{Lj}v}{Q3^r}\right\rfloor .
 \tag{15}
$$
This last integer has length $P_j$. In particular $X$ has length exactly $n$, and its first $P_j$ bits agree with the single $n$-bit string
$$
                   \left\lfloor\frac{2^{n-p}v}{Q3^r}\right\rfloor .
 \tag{16}
$$
The normalization in (16) is fixed across all chosen windows.

The common time $S+k+Lj=n-p$ is strictly before $n-1$. Thus no earlier first hit can intervene. Every such $X$ has
$$
 \begin{aligned}
      d(X)&=r+\alpha+d(Y_\alpha),&
      t(X)&=n-p+t(Y_\alpha),\\
      U(X)&=r+\alpha+u_{p-1}(Y_\alpha),&
      Z(X)&=T^{p-1}Y_\alpha .
 \end{aligned}
 \tag{17}
$$
Equations (4) and (10) show that within each window the $B$ selected values of $\alpha$ yield $B$ different answers, separated by $\gg F\sqrt J$ for each of the five quantities in §1. The constants in the spacing $H_0$ were chosen to absorb the errors even when $F=1$. Every $d(X)$ is at most $C_4 J$ for a fixed $C_4$. For the weak promise alone, the second line of (10) suffices and the bound $U(X)\le C_4 J$ also follows directly from $p=O(J)$.

## 4. Filling the low positions

### 4.1. An elementary odd lift

For a first application take $r=2$ and $R=7$. We can impose a common suffix congruent to $-1/3$ on the last $S-7$ bits of every $X$ in its window. Given $x$ in (14), choose $e\in\{2,\ldots,7\}$ with $2^e x\equiv4$ or $7\bmod9$. The two possibilities have the same parity, and $y=(2^e x-1)/3$ takes the two possible nonzero residues modulo three. Hence exactly one choice makes
$$
   f=S-e\ge1,\qquad
   X=(2^f y-1)/3=\frac{2^S x-2^f-3}{9}
 \tag{18}
$$
integral. Both $X$ and $y$ are odd. The two forward blocks reach $x$ in $S$ shortcuts with two odd inputs. Also $X\equiv-1/3\bmod2^f$. There is no restriction to a common class of $x\bmod9$. Distinct $x$ give distinct $X$ by applying $T^S$.

In particular all starts associated with one $j$ coincide **outside** $I_j$, and each answer in that window is realized by at least $2^a\ge2^w$ different odd starts. Bits to the left of the window follow (16), and bits to the right follow the same low pattern $-1/3$. These patterns are common to all windows. Taking $B\asymp\sqrt J$ with a sufficiently small constant and $F=1$ gives $\gg\log J$ windows, each with $\gg\sqrt J$ answers and $2^{\Omega(J)}$ odd inputs per answer. For fixed $B,F$ the count of disjoint windows is instead $\gg\sqrt J\log J$.

### 4.2. A specified suffix and arbitrary lower probes

We give a separate construction for the certificate bound and for prescribed suffixes. Use the integer $A\ge1$ in [LR (2)](linear-routing.md#main-results) with its parameter $q=1$. The precise consequence used here is the following. Given $i'\ge1$, $d_0\ge A i'$ and
$$
           8d_0+A i'\le R\le103d_0-A i',
 \tag{19}
$$
every prescribed class modulo $3^{i'}$ contains at least $2^{d_0-Ai'}$ distinct positive starts reaching any prescribed positive unit $x$ at time $R$ with $d_0$ odd inputs. See the Lean theorem [multiplicity](../../ConjectureLab/CollatzLinearRouteGrowth.lean). Unit here means prime to three.

Let $b_*$ be the length of the free suffix, represented by $c_*<2^{b_*}$. Fix an integer $b_1\ge u_{b_*}(c_*)$ and a probe allowance $q_0\ge0$. Before choosing $v$ in §3 set
$$
       m_0=b_1+q_0+1,\qquad r=(A+2)m_0,\qquad R=20r .
 \tag{20}
$$
We require $r\le J$ and $K=S-R\ge b_*$ for every selected $j$. The choices below ensure these inequalities. For each such $j$, **arbitrary** prescriptions at up to $q_0$ other bit positions among the last $K$ bits can be met in addition to the suffix, for every $x$ in (14).

To see this, form a low residue $c<2^K$ extending $c_*$. Work from the low end upwards. At a prescribed position give the bit its required value. At each other new position set the bit to make the next shortcut parity zero, possible by (3). Then $i=u_K(c)\le b_1+q_0$, and write $b'=T^K c<3^i$. To reach $x$ it suffices to find a positive $y$ in class $b'\bmod3^i$ with $T^R y=x$ and $u_R(y)=d_0=r-i$. Use (19) with $i'=\max(1,i)$, lifting the class arbitrarily if $i=0$. Indeed
$$
      A i'\le d_0,\qquad r/2\le d_0\le r,\qquad
      8d_0+A i'\le 9r<20r\le40d_0\le103d_0-A i'.
$$
Now $z=(y-b')/3^i$ is a nonnegative integer. By (3), $X=c+2^K z$ has exactly the desired path, length and prescribed bits. The classes, chosen residues and $i$ can depend on the queries. The value of $r$ used in (15)–(17) is unchanged.

Distinct $x$ still give distinct $X$ because $T^S X=x$. For fixed $x$ the choices of $y$ also give different $X$. Since $d_0-Ai'\ge m_0$, even after these prescriptions every answer from (17) is realized by at least $2^{a+m_0}$ inputs. When $q_0=0$ the low residues for all $K$ are truncations of one fixed binary string counted from the right. This follows from the unique extension by zero shortcut parities. Hence all the windows then have the common high and low patterns used in §4.1, with the new choices (20) and a possibly different low pattern.

## 5. Consequences for a long free prefix

Take $J=\lfloor M/C_4\rfloor$ in §3, increasing $C_4$ if necessary to bound all counts there. Then $J\asymp M$. Choose $n\ge C M\log_2 M$ and take
$$
 b_* = n-\lceil C M\log_2 M\rceil,\qquad
 u_{b_*}(c_*)\le b_1\le c_8 M,
$$
with $c_8$ sufficiently small. We may increase $C$ so that $S_j-R\ge b_*+1$ uniformly in the constructions below. When the suffix is empty and odd starts are desired, prescribe the last bit as one instead and take $b_1\ge1$. We can give the first $\lfloor c M\log_2 M\rfloor$ bits for free as well, since every window lies strictly after this prefix for small enough $c$. All these free data are the same across the possible answers in each construction.

### 5.1. Randomized algorithms in rounds

Use §4.1 for the elementary odd example, or §4.2 with $q_0=0$ for an arbitrary allowed suffix. First suppose $b_1\le\lceil\sqrt M\rceil$. Since $r\ll\sqrt J\ll w$, the number of disjoint windows is
$$
               W_*\gg \frac{\sqrt M\log M}{BF},
       \qquad |I_j|=O(BF\sqrt M).
 \tag{21}
$$
Take one representative per answer in each window. For definiteness set $B=4l$ and $F=1$ first. Sample a window uniformly, and then a representative uniformly in it. Until an address in its own window is probed, all its representatives are indistinguishable. The error radius may be any sufficiently small constant times $\sqrt M$.

For fixed coins, say that a window is hit if the algorithm probes inside it on its common transcript up to the first hit. With at most $s$ rounds and a total cap of $Q_*$ probes per path, the number hit is at most
$$
                    (1+Q_*/s)^s-1 .
 \tag{22}
$$
For a first round using $q$ addresses at most $q$ windows are hit directly. Each unhit window is entirely in a gap between the addresses, including the two exterior gaps. For all windows in the same gap, every probe to their left reads the same high pattern and every probe to their right reads the same low pattern. Hence there are at most $q+1$ groups of unhit windows with a common transcript in each. In one round (22) is immediate. For $s>1$ induction bounds the number hit plus one by
$$
       (q+1)\left(1+\frac{Q_*-q}{s-1}\right)^{s-1}
          \le (1+Q_*/s)^s
$$
by the arithmetic-geometric mean inequality. This induction allows the number of queries in a round to depend on earlier answers.

For an unhit window at most $l/B$ of its answers can be correct. Thus success averaged over the sample and coins is at most $l/B$ plus (22) divided by $W_*$. If the worst-case expected cost is $Q_{\mathrm{av}}$, truncation as in §2.3 gives
$$
 \lceil 6Q_{\mathrm{av}}\rceil
    \ge s\left((1+W_*/4)^{1/s}-1\right)
    \ge \ln(1+W_*/4).
$$
The last expression tends to infinity uniformly in $s$. This proves (1). For one round it gives $\Omega(\sqrt M\log M)$. More generally the same argument with $B\ge 4l$ and any $BF\le c_6\sqrt M$ gives
$$
        \Omega\!\left(s\left[\left(1+c\frac{\sqrt M\log M}{BF}\right)^{1/s}-1\right]\right)
 \tag{23}
$$
with error radius $c'F\sqrt M$. The multiplicity in each window remains at least $2^{\Omega(BF\sqrt M)}$ per answer. For the choices with fixed $r$, the common patterns can be used simultaneously for all such $B,F$. For the full range $b_1\le c_8 M$ we can replace $\sqrt M\log M/(BF)$ in (23) by $M\log M/(BF\sqrt M+b_1)$, directly by (13) with $r=O(1+b_1)$.

### 5.2. Certificates and unrestricted adaptivity

A certificate for a list at an input is a set of positions whose values, together with the free data, make the list valid on **every** promised completion. Its size counts only the additional positions. The list itself need not be specified in advance.

Here we retain many different answers even after an arbitrary set of positions has been fixed. For $b_1\le c_8M$ the certificate lower bound is
$$
   \Omega\!\left(\frac{M\log_2 M}{\sqrt{M\log_2 M}+b_1}\right).
 \tag{24}
$$
It holds for lists of size $l$ and error radius $e\ge0$ whenever
$$
                 l(1+e/\sqrt M)\le c_9\sqrt M                       \tag{25}
$$
with $c_9>0$ sufficiently small. This includes both $e=cM$ for fixed $l$ and $l\le c\sqrt M$ for $e=c\sqrt M$.

**Choice before any probes.** Use (9) and put
$$
   w=h\left\lceil\frac{\sqrt{J\log_2 J}+b_1}{h}\right\rceil,
   \qquad q_0=\left\lfloor c_7\frac{J\log_2 J}{w}\right\rfloor.
$$
This replaces the choice of $w$ in §3.1. Fix $m_0,r,R$ by (20) before choosing $v$. Taking $c_7\le1$ and $c_8$ small gives $q_0\le w$, $r=O(w)$, $r\le J$ and $w\le J/8$ for large $J$. The constants in these bounds are uniform in $c_7$. Choose $v$ by (10) on the grid of §3. Keep the first and last quarters of its successful grid points, rounding down. Write $\mathcal A_-$ and $\mathcal A_+$ for these two sets of values of $\alpha$. Each has size $\gg\sqrt J$. Their distance is $\gg J$ because the discarded middle points have spacing $H_0\asymp\sqrt J$. By (10) and (17), the answers associated with **all** these points have pairwise separation $\gg\sqrt J$ for each of the five quantities. In particular the two sets of answers are separated by $\gg J$. These comparisons use the same $n,p,r$ throughout.

**Promised inputs to certify.** Take $j_+$ a multiple of $h$ nearest the midpoint of the gap between the sets. For each $\alpha\in\mathcal A_+$ we have $a=\alpha-j_+\asymp J$. Apply (14)–(17) with $k_+=12J+2r$, so $k_+\ge6a$ and $2^{k_+}\ge3^r$. The proofs of those formulas use only these inequalities on $k$, the divisibility of $j_+$ and $a$ by $h$, and sufficient room for the suffix. Use §4.2 with no extra prescriptions. This gives at least $2^{\Omega(M)}$ promised inputs per answer, all with the same first $P_{j_+}$ bits of (16) and the prescribed suffix. Fix **any one** of them as $X_0$.

**Alternative completions.** For each $\alpha\in\mathcal A_-$ use all multiples $j$ of $h$ in
$$
                  [\alpha-2w,\alpha-w).
$$
Here $j\asymp J$ and $w<a=\alpha-j\le2w$. Use $k=18w+2r$ and the windows $I_j$ of (12). The hypotheses for (14)–(17) again hold. All these windows lie to the left of position $P_{j_+}$, since $L(j_+-j)\gg J\log J$ and $k+R=O(w)$. For each fixed $\alpha$ choose pairwise disjoint windows greedily as in (13). Their number is at least
$$
          \frac{w/h}{1+(k+R)/(Lh)}
                      \gg L ,
$$
because $w$ is a multiple of $h$, $Lh=O(\sqrt J)$ and $k+R=O(w)$. Windows belonging to **different** values of $\alpha$ may overlap.

A single probed position can meet selected windows for only $O(w/\sqrt J)$ different values of $\alpha$. Indeed the formula $P_j=Lj+p$ confines their $j$ to an interval of length at most $(k+R)/L$. Since $\alpha-j\in(w,2w]$, their $\alpha$ lie in an interval of length $O(w)$ on the grid of spacing $H_0$. At most one selected window is met for each such $\alpha$. A set of at most $q_0$ probes therefore meets **all** selected windows for at most
$$
           O\!\left(\frac{q_0w}{L\sqrt J}\right)=O(c_7\sqrt J)
$$
values of $\alpha$. Choose $c_7$ sufficiently small. At least half of $\mathcal A_-$ retains a missed window.

For each retained $\alpha$ take a missed window $I_j$. Every probed bit of $X_0$ to its left agrees with (16) because $X_0$ has a longer common prefix. All probes to the right lie among the last $S_j-R$ bits. Section 4.2 matches these arbitrary bits of $X_0$, together with the free suffix, for at least $2^{w+m_0}$ promised inputs giving the answer associated with $\alpha$. Hence **every** set of at most $q_0$ bits of $X_0$ leaves $\gg\sqrt M$ possible answers with pairwise gaps $\gg\sqrt M$. A list of $l$ entries covers at most $O(l(1+e/\sqrt M))$ of them. This proves (24) under (25).

The transcript of a correct deterministic algorithm on $X_0$ certifies its output, even with fully adaptive addresses. A zero-error randomized algorithm on a finite domain is correct and terminates on all promised inputs simultaneously for almost every fixed choice of its random tape. Thus (24) holds almost surely on the same $X_0$. Even if an algorithm can abstain but never give a wrong list, it must meet the bound whenever it returns a list, outside a null set of tapes.

The alternative completions can depend on the set of probed positions, even though $X_0$ is fixed. This argument does not prove (24) for bounded-error randomized algorithms. In (22) the representatives are fixed before the coins are drawn, which permits bounded error.

## 6. Scope and sources

The family (14) and the use of the progression comparison in (10) come from [OB §§5–6](odd-budget.md). [Late meetings](late-meetings.md) already uses the repeated word $10^{L-1}$ and $Q=2^L-3$ for separation at an intermediate time. [Binary ends](binary-ends.md) treats prescribed high and low blocks in inverse problems. The extra questions here concern separated **actual** first visits, individual random-access probes and the number of rounds. [Adaptive runs](adaptive-runs.md) works with a different promise on the number of runs. The biased experiment (5) uses the waiting argument of [PE §3.1](prefix-error.md) and the two-branch comparison of [Synchronization](synchronization.md). Its purpose here is a linear number of distinct single-bit alternatives in the same family.

For a comparison with earlier complexity measures, [J. C. Lagarias, *The 3x+1 Problem: An Annotated Bibliography, II*, entry 23](https://arxiv.org/abs/math/0608208v6) describes the tree complexity studied by M. del P. Canales Chacón and M. Vielhaber for the parity map $Q_\infty$. That quantity measures local branching in a representation of an isometry. Here the cost counts the input coordinates needed for one numerical statistic under an odd-count promise.

The routing input (19) is part of the project, with a Lean proof linked in §4.2. The first-arrival supply (2) uses research manuscripts, in particular [PE](prefix-error.md), [IC](integer-clocks.md), [Mixed moduli](mixed-moduli.md) and the results cited there. One published analytic source underlying this chain is T. Tao, [*Almost all orbits of the Collatz map attain almost bounded values*](https://doi.org/10.1017/fmp.2022.8), Forum of Mathematics, Pi **10** (2022), e12. Formula (2) is the consequence of the project estimates described in §1.1. It is not attributed to that paper.

These are paper proofs. The new probe arguments have not been formally verified or externally refereed. No priority claim or assumption of universal convergence is made. The constructions concern access to the input under a promise. They give no way to decide that promise for every unknown input from the free bits.

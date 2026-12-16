# How many starts have the same leading bits and the same Collatz times?

[Prefix clocks](prefix-clocks.md) recovers the first-visit times under a promise on the parity word. How much can the word itself vary when the leading bits and both times are fixed? Here we count the possible completions, first with a prescribed number of runs and then uniformly in a growing number of odd inputs. The second result uses the project's [sparse inverse count](sparse-counts.md).

Use $T(2v)=v$, $T(2v+1)=3v+2$. Let $t$ be the shortcut time of the first visit to 1 and $d\ge1$ the number of odd inputs before it. Each count below fixes both $t$ and $d$, hence also the ordinary time $t+d$. Write
$$
 I_a(r)=[a2^r,(a+1)2^r),\qquad
 W_d=2\cdot3^{d-1},\quad W_0=1,\qquad \gamma=\log_2 3 .
$$
For integers $r,a\ge1$, specifying $I_a(r)$ fixes the bit length and all but the last $r$ bits. Set $\epsilon=1$ to count only odd starts and $\epsilon=0$ to count all starts. Throughout we use
$$
 s=r+\lceil\gamma d\rceil,\qquad t\ge s+2,\qquad
 w=\left\lfloor\frac{2^{t-r}}{3^d}\right\rfloor,\quad
 R=2^{t-r}-3^d w,\quad p=r+\ell(R),
 \tag{1}
$$
where $\ell$ denotes bit length. Here $1\le R<3^d$, $w\ge4$ and $r+1\le p\le s$.

For positions $0\le v_1<\cdots<v_d<t$ of the odd inputs, numbered from zero, put
$$
       C=\sum_{i=1}^d 3^{d-i}2^{v_i},\qquad
       x=(2^t-C)/3^d.
 \tag{2}
$$
The [affine parity identity](delay.md) shows that a positive integer $x$ given by (2) follows this word to 1. One can check each parity by reduction modulo 2 and cancellation. Requiring the last two input parities to be even gives a first visit, since they realize $4\to2\to1$ and the orbit of 1 stays in $\{1,2\}$. The quantity $C$ is positive, so every start lies in or below $I_w(r)$, with membership in that top cell equivalent to $C\le2^r R$.

## 1. Fixed run count and fixed odd count

**Theorem 1.** Fix $1\le k\le d$, write $q=k-\epsilon$ and suppose $q\ge1$. Among starts with exactly $k$ maximal runs of ones, the number in $I_w(r)$ is
$$
       \frac{\binom{d-1}{k-1}}{W_d\,q!}\,r^q
                 +O_d(r^{q-1}).
 \tag{3}
$$
Every other cell separately contains $O_d(r^{q-1})$ such starts. The errors are uniform in $t$ satisfying (1). Both assertions remain valid with at most $k$ runs. If $k=1$ and $\epsilon=1$ there is at most one start for the given pair $(t,d)$, since the word must be $1^d0^{t-d}$.

**Proof.** Fix a composition $a_1+\cdots+a_k=d$ with positive parts. Write $u_i$ for the first position in run $i$ and $A_i=a_1+\cdots+a_i$. Grouping (2) gives
$$
       C=\sum_{i=1}^k 3^{d-A_i}(3^{a_i}-2^{a_i})2^{u_i}.
 \tag{4}
$$
Require first that all runs end before position $r$, with a gap of at least one zero between consecutive runs and $u_1=0$ when $\epsilon=1$. There are $r^q/q!+O_d(r^{q-1})$ placements. Indeed, choosing increasing free starts yields $\binom{r-\epsilon}{q}$ before the gap and end conditions, which exclude only $O_d(r^{q-1})$ choices.

For each fixed choice of the earlier starts, the permitted last start $u_k$ ranges over an interval. Its coefficient in (4) is prime to 3, and the other coefficients are divisible by 3. Thus $C\equiv2^t\bmod 3^d$ singles out one class of $u_k$ modulo $W_d$. The order of 2 modulo $3^d$ is $W_d$ by $\nu_3(4^j-1)=1+\nu_3(j)$, so its powers exhaust all units. The count for this composition is the number of placements divided by $W_d$, up to one per choice of the earlier starts, or $O_d(r^{q-1})$ in total.

Discarding placements with $v_d>r-\lceil\gamma d\rceil$ costs another $O_d(r^{q-1})$. Every remaining placement has
$$
        C\le 2^{v_d}(3^d-1)/2<2^r,
$$
so the integral inverse is positive, lies in $I_w(r)$ and gives a first visit. Different placements have different starts by determinism.

To bound the remaining possibilities with $v_d\ge r$, fix any one cell. The first $r$ parity bits identify the start in that cell, because equality of the bits forces $3^u(x-x')\equiv0\bmod 2^r$ for their common odd count $u$. These first $r$ bits either use fewer than $k$ runs, or use $k$ with the final run continuing past the boundary. For a fixed composition, the first case leaves at most $q-1$ free run starts. In the second case the last start is within $d$ positions of the boundary, again leaving at most $q-1$ free choices. This proves the error bound per cell. Summing over the $\binom{d-1}{k-1}$ compositions proves (3), and all smaller run counts contribute only to the error. $\square$

For example, taking $d=k$ forces all the ones to be isolated. Taking $t/r\to\infty$ with $r\to\infty$ then gives families in which a fraction tending to one of the leading bits agree and the times agree exactly, yet the number of different words grows like $r^{k-\epsilon}$ for $k>\epsilon$.

## 2. A residue estimate for the inverse count

Let $A(v,u,y)$ count positive starts reaching $y\ge1$ in $v$ shortcut steps with $u$ odd inputs, without a first-visit restriction. Let $A_\rho(v,u,y)$ impose the extra condition that the start is $\rho\bmod 3^h$.

**Lemma.** For every $h\ge1$, $1\le u\le v$ and $y\ge1$,
$$
     \left| A_\rho(v,u,y)-3^{-h}A(v,u,y)\right|
            \le A(v,u-1,y).
 \tag{5}
$$

**Proof.** Fix all odd positions except the first. Through the position just before the second odd operation there are $m$ steps, or $m=v$ if there is no second odd operation. The state $z$ reached after $m$ steps is fixed by the remaining positions and $y$, if those positions admit any solution. A possible first odd position $i<m$ must give
$$
                 x=(2^m z-2^i)/3 .
$$
This is positive, and its integrality suffices for the first $m$ parities. There are no choices if $3\mid z$. Otherwise the allowed $i$ have one parity. As $i$ advances by two, $2^i\bmod 3^{h+1}$ cycles through the entire class of units with its fixed reduction modulo 3. Thus $x\bmod 3^h$ runs through a permutation of all residues in each period, with discrepancy at most one for each specified residue on the interval. The number of possible fixed suffixes is at most $A(v,u-1,y)$, since replacing the first odd operation by a zero and using the start $2^m z$ realizes the other positions. This proves (5). $\square$

Let $A^{(\epsilon)}$ impose the start convention of §1. For $u\ge2$,
$$
      A^{(1)}(v,u,y)=A_{2\bmod3}(v-1,u-1,y).
$$
Indeed $T$ maps the positive odd integers bijectively onto the positive integers congruent to 2 modulo 3. Define
$$
      M_\epsilon(v,u)=\frac{\binom{v-\epsilon}{u-\epsilon}}{W_u},
      \qquad u\ge\epsilon.
$$
Fix $0<\delta<1$ and let $1\le d\le r^{1-\delta}$. Uniformly for $v\ge r-2d$, $\epsilon+1\le u\le d$ and $3\nmid y$, we have
$$
 A^{(\epsilon)}(v,u,y)
      = M_\epsilon(v,u)\left(1+O_\delta(u/r)\right).
 \tag{6}
$$
For $\epsilon=0$ this is the [sparse inverse estimate](sparse-counts.md). Its hypotheses hold for large $r$ by taking a fixed integer $a>1/\delta$, since $d^a\le (r-2d-1)^{a-1}$ eventually. For $\epsilon=1$ apply (5) at $h=1$ and the same estimate at $v-1$ and degrees $u-1,u-2$, using $A(v-1,0,y)=1$. The main term divides by 3 and $W_u=3W_{u-1}$ for $u\ge2$. The relative error from (5) is at most a constant times $(u-1)/(v-u+1)$ since $W_u/W_{u-2}\le9$.

For every $y$ the upper bound $A^{(\epsilon)}(v,u,y)\le 2M_\epsilon(v,u)$ holds for large $r$ in this range and also for $u=\epsilon$. In fact nonunits give zero when $u>0$, and an odd start with one odd operation must use it at the first step, giving at most one possibility. When $\epsilon=1$, the case $u=0$ is empty for $v\ge1$.

## 3. Two neighboring cells for a growing odd count

Let $N_a$ count starts in $I_a(r)$ under (1) with fixed first-visit clocks $t,d$ and the convention $\epsilon$. There is now no run restriction.

**Theorem 2.** Fix $0<\delta<1$. Uniformly for $\epsilon+1\le d\le r^{1-\delta}$ and $t\ge s+2$,
$$
\begin{aligned}
 N_w &= M_\epsilon(p,d)\left(1+O_\delta(d/r)\right),\\
 N_{w-1} &= M_\epsilon(s,d)-M_\epsilon(p,d)
                        +O_\delta(d/r)\,M_\epsilon(s,d),\\
 N_a &= O_\delta(d/r)\,M_\epsilon(s,d) \quad (a\ne w,w-1).
\end{aligned}
 \tag{7}
$$
The last bound is for each cell individually. The theorem permits a large number of small cells. The cells $I_w(r)$ and $I_{w-1}(r)$ may lie in different binary octaves if $w$ is a power of two.

**Short final intervals.** In a word of length $v\in\{p,s\}$ with $u\le d$ odd inputs let $b_i$ denote their positions and put
$$
 E=\sum_{i=1}^u 3^{u-i}2^{b_i-v},\qquad
 T^v x=3^u 2^{-v}x+E .
$$
Let $q$ be the largest $1\le j\le u$ such that the last $2j$ positions contain at least $j$ ones, taking $q=0$ if no such $j$ exists. For $j>q$ we have $b_{u-j+1}\le v-2j-1$. For $j\le q$ use $b_{u-j+1}\le v-j$. Hence
$$
 E\le\sum_{j=1}^q3^{j-1}2^{-j}
      +\sum_{j=q+1}^u3^{j-1}2^{-2j-1}
   <(3/2)^q-1/2 .
 \tag{8}
$$
In particular $q=0$ implies $E<1/2$.

We need two versions of the same bound on words with $q\ge1$ and fixed $u$. In one version the target $y=T^v x$ is fixed. In the other $v=s$ and the initial cell $I_a(r)$ is fixed. In this second version $3^u2^{-s}x$ ranges over an interval of length at most one, and (8) gives at most $3(3/2)^q$ possible integer targets for a given $q$. This upper bound works for either version.

For each target there are at most $4^q$ final words of length $2q$. Such a word with $j\ge q$ ones specifies at most one intermediate target at time $v-2q$. The initial segment has positive length for large $r$, so its start convention is unchanged. If $u-j<\epsilon$ it contributes nothing. Otherwise (6) and the subsequent upper bound give at most
$$
 2M_\epsilon(v-2q,u-j)
 \ \le\ 2M_\epsilon(v,u)
       \left(\frac{3u}{v-u+1}\right)^j
$$
possibilities, by the binomial ratio and $W_u/W_{u-j}\le 3^j$. Summing over $q\ge1$ gives a geometric majorant with ratio $18u/(v-u+1)$. Thus in either version the exceptional count is
$$
                   O_\delta(u/r)\,M_\epsilon(v,u).
 \tag{9}
$$
When $u=0$ there are no exceptional words.

**Top cell.** By (2), membership in $I_w(r)$ requires $C\le 2^rR<2^p$, forcing every odd position to be strictly below $p$. Hence all these starts occur in $A^{(\epsilon)}(p,d,2^{t-p})$. Conversely each start in this inverse count has first-visit time $t$, since the target is at least 4 and is followed by pure halvings. If $q=0$ at $v=p$, then $C<2^{p-1}\le 2^r R$. The fixed-target bound (9) and (6) prove the first line of (7).

**Other cells.** Split at time $s$. For fixed $u<d$ and a fixed cell, the part with $q=0$ can have at most two targets by (8). By the upper bound after (6) and (9), the count in that cell is $O_\delta(M_\epsilon(s,u))$. Summing over $\epsilon\le u<d$ gives $O_\delta(d/r)M_\epsilon(s,d)$ since successive downward ratios are at most $3d/(s-d+1)$.

For $u=d$ the target is $2^{t-s}$, so (6) counts all these starts and they all have first-visit time $t$. Those with $q=0$ satisfy
$$
                0<\frac{2^t}{3^d}-x
                     <\frac{2^{s-1}}{3^d}<2^r.
$$
Hence they can occur only in $I_w(r)$ and $I_{w-1}(r)$. All starts in $I_w(r)$ have $u=d$ since $p\le s$. Subtracting the first line of (7) and using (9) with the fixed target proves the other two lines. $\square$

### The second cell can be the larger one

When $d=o(\sqrt r)$ the ratio $M_\epsilon(p,d)/M_\epsilon(s,d)$ is $1-O(d^2/r)$ by the binomial product. For $\sqrt r\ll d\le r^{1-\delta}$ with $d/\sqrt r\to\infty$, either of the top two cells can dominate. For example choosing $t-r$ a sufficiently large multiple of $W_d$ gives $R=1$, $p=r+1$ and
$$
         M_\epsilon(p,d)/M_\epsilon(s,d)
             \le \exp\big(-(s-p)(d-\epsilon)/s\big)\to0 .
$$
More generally every limiting fraction $\rho\in[0,1]$ in the top cell, relative to $M_\epsilon(s,d)$, is possible in this regime. For $0<\rho\le1$ put $j=\lfloor(-\log\rho)s/d\rfloor$. Then $j=o(d)$ and $p'=s-j\ge r+1$ eventually. Take $t-r\equiv p'-r-1\bmod W_d$ large. We have $R=2^{p'-r-1}<3^d$ and $p=p'$. The log of the binomial ratio is
$$
 \sum_{i=0}^{d-\epsilon-1}\log\left(1-\frac{j}{s-\epsilon-i}\right)
       =-\frac{jd}{s}+O_\rho(d/s+1/d)\longrightarrow\log\rho .
$$
This proves the assertion by (7). The construction concerns cells of width $2^r$ with fixed clock pairs. It makes no assumption on the distribution of labels in a typical octave.

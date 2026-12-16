# False terminal values in a finite Collatz descent test

## 1. A limit when the cap grows exponentially

Let $T(2k)=k$, $T(2k+1)=3k+2$, $y_i=T^i x$ and let $u_i$
count odd inputs before time $i$. Use $R=4/3$, $s=2d$,
$d\to\infty$. Write
$$
 h(y)=\inf\{k\ge1:T^k y<y\},\qquad
 r_L(x)=\min\{i\ge0:h(y_i)>L\}
$$
with $\inf\varnothing=\infty$. Use the notation of
[Critical descent](critical-descent.md), CD, for the reference
walk from independent fair bits $B_i$,
$$
 \begin{gathered}
  \nu=\log_2 3,\quad q=1/\nu,\quad
  V_j=\nu\sum_{i=1}^j B_i-j,\qquad
  \tau=\min\{j\ge1:V_j<0\},\\
  p_L=\Pr(\tau>L),\quad \mu=\mathbb E\tau,\quad
  I=q\log(2q)+(1-q)\log(2(1-q)),\\
  l_d=(\log d-\tfrac32\log\log d)/I,\qquad
              \theta_d=2d p_L/\mu .
 \end{gathered}
 \tag{1}
$$
Unsubscripted logs are natural. Assume $L$ is an integer with
$L-l_d=O(1)$. In particular $p_L\asymp d^{-1}$ by CD (9).

At one odd modulus $Q$ with $\log Q=o(d)$ and any class $b\bmod Q$
put
$$
 \mathcal H_d(A;j)=
 \frac{2Q\sqrt{\pi d}}{\log R}
 \sum_{\substack{x>0,\ x\equiv b\bmod Q,\ u_s=d,\ r_L(x)=s\\
             a=y_s\in A,\ h(a)>L+j}}\frac1x .
 \tag{2}
$$
Use bounded sets $A$ of positive integers, possibly changing with
$d$. For $j=0$ the last test is redundant. For $j=\infty$ interpret
it as $h(a)=\infty$, and put $p_{L+\infty}=0$. At finite $j$
the two tests amount to $r_L(x)=r_{L+j}(x)=s$. At $j=\infty$
they retain exactly the candidates that are the first global
minimum, by the strict record property in
[Local descent](local-descent.md), LD §2. For $a\le A_0$ the
sum has only $x\le A_0 R^d$.

**Theorem.** For fixed $G>0$, uniformly in $0\le v\le w\le G$,
the class, and $j\in\mathbb Z_{\ge0}\cup\{\infty\}$,
$$
 \mathcal H_d\big((\max(d,R^{vd}),R^{wd}];j\big)
   =(w-v)\theta_d e^{-\theta_d}
                 \frac{p_{L+j}}{p_L}+o(1).
 \tag{3}
$$
Use the empty set for a reversed interval. On the small part,
for any set $E$ of positive integers,
$$
   \mathcal H_d(E\cap[1,d];j)=e^{-\theta_d}\xi(E)+o(1),
 \tag{4}
$$
uniformly also in $E$. Here $\xi$ is the natural distribution
of the first global minimum in
[Exact dates, paths and local times](minimum-local-time.md),
ML (26)–(28).

Consequently with a cap $R^{wd}$ at fixed $w>0$ the original
finite test has mass
$$
       \mathcal H_d([1,R^{wd}];0)=e^{-\theta_d}(1+w\theta_d)+o(1).
 \tag{5}
$$
Of that mass, $w\theta_d e^{-\theta_d}+o(1)$ consists of
**false terminal values**, at which a later strict descent
does occur. Their scaled logarithms $\log_R(a)/d$ are
asymptotically uniform on $[0,w]$. The fraction among them
still passing after $j$ more steps is $p_{L+j}/p_L+o(1)$,
uniformly in $j$. In particular a number of additional steps
tending to infinity removes this contribution. The small
part in (4) is unchanged. A cap at least $d$ with logarithm
$o(d)$ gives just the small-part limit.

[Prefix projection](prefix-projection.md), §6.1, gives
(3)–(5) on the larger range of odd $Q\le e^{\kappa d}$
with one sufficiently small $\kappa>0$. For the integer
selected at a high terminal see [Candidate law](candidate-law.md).
The path and local times under the high part of (2) are
treated in [Stopped local time](stopped-local-time.md), §6.2.

The claims are for the weights and first failure in (2).
They do not classify the global minima or presume convergence
of any unspecified orbit. The extra mass in (5) is present
even if every orbit eventually reaches 1.

## 2. Two truncation bounds on actual paths

Use [Record cuts](record-cuts.md), RC, and ML §§2–3.
Fix $0<\delta<(2-\nu)/2$. A positive value $v\ge2$ passes
the first record test if
$$
       T^i v\le v^{1-\delta}
       \quad\text{for some }1\le i\le b_v=\lfloor\log_2 v\rfloor .
 \tag{6}
$$
A stronger version requires in addition
$$
          \max_{i\le b_v}|2u_i(v)-i|\le\epsilon b_v
 \tag{7}
$$
for a sufficiently small fixed $\epsilon>0$. Declare 1 a
failure. For either test the set $\mathcal V$ of failing
values satisfies
$$
             \sum_{v\in\mathcal V,\ v>Y}
                         (1+\log v)^2/v\ll Y^{-\eta}
 \tag{8}
$$
for some $\eta>0$, by RC §§2, 4.2. Constants for (7) may
depend on $\epsilon$. A strict record is smaller than every
preceding value, with time zero included.

Consider a path in (2) with $a\le R^{Gd}$, enlarging $G$ if
needed. Mark the first failing strict record up to and including
time $s$, or time $s$ itself if there is no such record.
Write $v$ for its value and $s',D$ for the clocks to it.
All strict records preceding it passed (6). As in LD (10)
the suffix clocks are fixed given $v$,
$$
                s'=s-r_L(v),\qquad D=d-u_{r_L(v)}(v).
 \tag{9}
$$
This is valid also at the final time when $r_L(v)=0$.
All values before the marked one exceed it. In particular
$v\ge a$. RC §2 implies that the word to $v$ after the
initial halvings satisfies ML (9), and ML (10) gives
$$
           c_\delta v\,2^{s'-\nu D}\le x\le v\,2^{s'-\nu D}.
 \tag{10}
$$

For a failing mark, or a passing mark with $v\le\exp(d^{1/8})$,
the following bound holds. Apart from a total $O(e^{-c d})$
in the normalization of (2), each such $v$ contributes at most
$$
                            C(1+\log v)^2/v
 \tag{11}
$$
even with any additional restrictions. To check the discarded
terms split the candidates into dyadic ranges $Y\le a<2Y$,
using powers of two $Y\ge1$. In each use $X=2Y R^d$.
By LD §3 every candidate satisfies $X/4<x\le X$ for large $d$.
Indeed $a$ is a strict record, the first-visit estimate covers
1, the deterministic high-segment estimate covers $a\ge16384$,
and the finitely many other values fail the final test eventually.

Choose a small $\epsilon_1>0$. A **failing** mark
$v>X^{\epsilon_1}$ costs $O(X^{1-c_1})$ starts without the
congruence, by RC §4.1 summed over (8). The initial parity
exception of ML §2.3 also costs $O(X^{1-c_1})$, decreasing
$c_1$ if necessary. The total normalized cost over $O_G(d)$
ranges is exponentially small since $\log X\gg d$ and
$\log Q=o(d)$. For a remaining failing mark $v\le X^{\epsilon_1}$,
the first $\lfloor(\log_2 X)/8\rfloor$ steps precede the mark
and give $D\gg\log X$. Take $\epsilon_1$ small enough for
$D\ge C_0(1+\log_2 v)$ in ML (11). At the fixed clocks (9)
that estimate, summed over possible initial halvings with
geometric weights, bounds the count times $Q$ by
$$
             C(1+\log v)^2\,2^{s'-\nu D}/\sqrt d .
$$
After (10) this gives (11) **once per value**. The bound
uses the union of its retained starts over all dyadic ranges.
If the marked terminal is itself a passing value, the same
conclusion applies when $a\le\exp(d^{1/8})$, since then
$D=d$ and the size condition of ML (11) holds directly.
We only use (11) for such passing values in this smaller
range. No bound by (11) for larger passing values is required.

It follows first that
$$
                 \mathcal H_d((d,\exp(d^{1/8})];0)=o(1).
 \tag{12}
$$
Use test (6) alone. Failing marks have $v>d$, so their cost
is small by (8). A passing terminal $a$ in (12) must exceed
$2^L$, since otherwise (6) would supply a strict descent within
$L$ steps. At such an $a$ the no-drop test gives
$$
       \nu u_i(a)-i\ge-1\qquad(1\le i\le L).
$$
Indeed the multiplicative corrections have product at most
$\exp(L/(3a))<2$ while every input is at least $a$.
The fair probability of this relaxed barrier is at most $4p_L$,
since prepending two odd bits raises the height by
$2(\nu-1)>1$ and gives survival through $L+2$ steps.
Each dyadic range starting at $Y\ge2^L$ is a union of periods
of the first $L$ input parities. Hence it contains
$O(Yp_L)$ such candidates. Sum (11) over those values to get
$O((1+d^{1/8})^3 p_L)=o(1)$. This proves (12).

Second, for $a\ge\exp(d^{1/8})$, outside total normalized mass
$o(1)$, **all** earlier records pass (6), (7). Otherwise the
first failing mark is at least $a$, so use (8), (11). We may
choose $\epsilon$ in (7) as small as needed depending on $G$.
These assertions also hold for the smaller sums with the
extra test at $L+j$.

## 3. Binary words at a high terminal value

In the rest of the proof first keep $j\ge0$ fixed. Consider
a range $[Y,Y')$ with
$$
              \exp(d^{1/8})\le Y<Y'\le2Y,\qquad
                          Y'\le 2 R^{Gd}.
 \tag{13}
$$
Use either endpoint convention throughout. At such a terminal
$a$ the extra no-drop requirement is exactly the event
$\mathcal B_{L+j}$ that its next $L+j$ parity bits satisfy
$V_i>0$ for $1\le i\le L+j$. Indeed $a\ge3^{L+j}$ for
large $d$. For a $k$-step comparison from $z\ge3^k$ one has
$$
                T^k z<z\quad\Longleftrightarrow\quad
                             3^{u_k(z)}<2^k
 \tag{14}
$$
by CD §5 and the deterministic bound there. The exponents
cannot tie for $k\ge1$. In one period of length $2^{L+j}$
the set $\mathcal B_{L+j}$ has proportion $p_{L+j}$.

For a binary word of length $s=2d$ with $d$ ones use the
walk $V$ of (1) along that word, with $V_0=0$, and define
$$
 \begin{aligned}
 \mathcal R&=\{V_s<V_i\text{ for every }i<s\},\\
 \mathcal E_i&=\{V_{i+k}>V_i\text{ for }1\le k\le L\},
                                 \qquad 0\le i\le s-L,\\
 \mathcal G&=\mathcal R\cap\bigcap_{0\le i\le s-L}\mathcal E_i^c .
 \end{aligned}
 \tag{15}
$$
Equivalently on $\mathcal G$, every $i<s$ has a strict descent
of $V$ in the next $\min(L,s-i)$ positions. For the reverse
implication, chaining these descents reaches $s$ and proves
$\mathcal R$. Along any actual counted path, all earlier
positions have this property by (14), since the terminal is
a strict record and at least $3^L$.

For the converse, write the reverse word as in
[Window comparison](window-comparison.md), WC §2,
$$
       0^{g_1-1}1\,\cdots\,0^{g_d-1}1\,0^l,\qquad
       U_i=\sum_{h\le i}g_h,\quad W_i=3^i2^{-U_i},\quad
                         \beta_i=\tfrac13\sum_{h\le i}W_h.
$$
Then $\mathcal R$ is exactly $W_i<1$ for $1\le i\le d$.
In reverse order any suffix multiplier decreases on each
zero and can increase only upon reaching one of these
letter boundaries. Thus $\beta_d\le d/3$ on $\mathcal R$.
Given the atom
$$
                  \beta_d\equiv a-3^d2^{-s} b
                                            \pmod {3^d Q},
 \tag{16}
$$
there is an actual integer start in the class, with this
word and value $a$ at time $s$, namely
$$
                           x=R^d(a-\beta_d).
$$
This follows by inverse integrality and the initial $l$
halvings, as in WC (3), (4). On $\mathcal G$, backwards
induction from $a$ shows $y_i>a$ for all $i<s$.
Indeed take a strict multiplier descent to $i+k\le s$
with $k\le L$. By induction $y_{i+k}\ge a$. The affine
identity gives $2^k y_{i+k}=3^{u_{i+k}-u_i} y_i+C_k$
with $0\le C_k<3^k\le a$, while $2^k-3^{u_{i+k}-u_i}\ge1$.
Hence $y_i>y_{i+k}$. This also proves the required local
descent at each $i<s$. Together with the terminal test this
is exactly the event of (2). A start determines its unique word.

### 3.1. A regularity condition on the reverse multipliers

Put $\sigma=1-\nu/2$, $c_2=\sigma/2$ and choose
$0<\zeta<c_2/(16(\nu+c_2))$. Write
$$
 m_0=\left\lfloor\frac{\min(\log_2 Y,d)}{16}\right\rfloor,\quad
 i_0=\lfloor m_0/2\rfloor,\qquad m_*=\lfloor(1-2\zeta)d\rfloor .
$$
For $m_0\le m\le m_*$ impose the nested restrictions
$$
       \mathcal P_m=\{W_i<1\ (1\le i<i_0),\
                     W_i\le2^{-c_2 i}\ (i_0\le i\le m)\}.
 \tag{17}
$$
On $\mathcal P_{m_*}$ all later $W_i$ are below one as well,
since each additional multiplier is at most $3/2$ and
$(3/2)^{d-m_*}2^{-c_2 m_*}$ is exponentially small.
Thus $\mathcal P_{m_*}$ implies $\mathcal R$.

On the actual paths in §3 for which all earlier records pass
(6), (7), condition (17) holds through $m_*$, for suitable
$\epsilon$. Here are the details from RC §4.2. At a position
with $t$ steps remaining to $a$, let $z$ be its value and
$w\le z$ its most recent record. Starting at $w$, take stages
to the first drop to at most the power $1-\delta$ of the
current stage value or to $a$ if earlier. Every new stage
starts at a strict record and uses at most its binary rank
in steps. The sum of the ranks is at most $\log_2 w/\delta$.
By (7) the discrepancy $2u-t$ of the suffix of length $t$
is at most $2\epsilon\log_2 w/\delta$ in absolute value,
using differences of two partial sums on a stage.
Since $w\le z\le 2^t a$,
$$
       \nu u-t\le-(\sigma-\omega)t+\omega\log_2 a,
                          \qquad\omega=\nu\epsilon/\delta .
$$
In (13), $i_0\gg_G\log_2 a$ uniformly for large $d$.
Choose $\epsilon$ so that $\omega\le\sigma/4$ and
$\omega\log_2 a\le\sigma i_0/4$. At $t=U_i\ge i\ge i_0$
the bound is at most $-c_2 i$. The shorter restrictions in
(17) already hold by (15). By §2 the total normalized loss
from imposing (17) in all the ranges together is $o(1)$.

## 4. A comparison after averaging the terminal value

Write $\Pr_*$ for the uniform binary bridge with the specified
$s,d$. In reverse letters this is the law of independent
$\Pr(g_i=k)=2^{-k}$, $k\ge1$, given $U_{d+1}=s+1$, using
$l=g_{d+1}-1$. This is WC (3). For any event $E$ on the bits,
define a finite measure by
$$
 \mathcal M(E)=
 \sum_{\substack{a\in[Y,Y')\\a\ {\rm passes}\ \mathcal B_{L+j}}}
   \frac{3^d Q}{a}\Pr_*\big(\text{atom (16)},\ \mathcal P_{m_*},E\big).
 \tag{18}
$$

**Comparison.** Fix $r\ge1$ and $A>0$. For any $E$ determined by
at most $r$ specified bit windows of lengths at most $3L$ each,
$$
 \mathcal M(E)=p_{L+j}\log(Y'/Y)\Pr_*(\mathcal R,E)
                                    +O_{r,A}(d^{-A}).
 \tag{19}
$$
The empty observation is included. The constants may depend
on $G$, the band in (1) and the fixed $j$. The bound is
uniform in (13) and the windows. For an odd modulus range
$\log Q=o(d)$ the threshold for sufficiently large $d$ can
depend on that range. Any given order $r,A$ needs only a
sufficiently small fixed exponential range.

The important feature is the absolute error to arbitrary powers.
We compare individual lift errors with the **growth restriction**
of (17), leaving only a short unrestricted depth over which the
terminal parity test can be averaged exactly.

### 4.1. The lifts

Put $q_m=m+\lfloor\zeta m\rfloor$. Start at depth $q_{m_0}$
with $\mathcal P_{m_0}$ imposed. The atom at depth $q\le d$
is $\beta_q\equiv a\bmod3^q$, normalized by $3^q$. Increase
depth one digit at a time to $q_{m+1}$ holding $\mathcal P_m$
fixed, then impose $\mathcal P_{m+1}$. At the last $m_*$ lift
to depth $d$ holding $\mathcal P_{m_*}$ fixed, and then
compare to (16) with normalization $3^d Q$.
We justify a cost $O_{r,A}(d^{-A})$ for the whole comparison
at **each** $a$, prior to its weight $1/a$.

First take observations of a bounded number of fixed letter
intervals of length $O_r(L+1)$, the sums at their left edges
and the final $l$. Keep the full clock. At the new depth $q$
of a lift, the restriction in force is $\mathcal P_m$ with
$q-m\gg_\zeta q$. Also $q\ge m_0\gg d^{1/8}$. At any boundary
$m\le e<q$ we have, by (17),
$$
             \beta_e\le d,\qquad
            Q'3^{q-e}W_e\le Q'3^{q-m}2^{-c_2m}\le1 ,
 \tag{20}
$$
where $Q'=1$ except for $Q'=Q$ at the last comparison.
Indeed $q\le(1+\zeta)(m+1)$ or $m=m_*$, and
$W_e\le(3/2)^{e-m}2^{-c_2m}$ for $e\ge m$.
These bounds are independent of $a$.

For clarity we give the placement of the free group in this
lift. Use WC §3.1 at a sufficiently large exponent $B$ and a
fixed number of totals exceeding twice the number of observed
intervals plus six. This gives a small allowed disclosure
fraction $0<c_3<1/4$. As in [Cut fluctuations](cut-fluctuations.md),
§5, choose $r'+1$ lengths $N_h=\lfloor c_4(c_3/8)^h q\rfloor$,
$0\le h\le r'$, where $r'$ bounds the number of letter intervals
and $c_4>0$ is small enough that $N_0\le q-m$. Take
$t_h=\lfloor c_3N_h/2\rfloor$. The disjoint intervals
$[q-N_h+1,q-t_h]$ have intervening gaps $\gg_{r',B,\zeta}q$.
Since $L=O(\log d)=o(q)$, one interval meets no individually
observed letter. Set $e=q-N_h$ for that choice. Disclose the
last $t_h$ letters of the free group and the intervening
anchor totals as in WC §3.1. It gives $O(q^{-B})$ for the
sum over the observations of the $L^1$ differences of the
free densities, including the total. At the final $q=d$
the requirement $\log Q\le c_3N_h$ holds eventually.
The sizes of the comparison groups in that assertion are
$3^{q-e}$ and $3^{q-e-1}$, or $3^{q-e}Q$ and $3^{q-e}$
for this last lift.

Transfer through the $e$ preceding letters as in WC §3.2.
By (20) the coefficient per prefix total is at most $d+1$.
There are at most $s+2$ prefix totals, because we keep
$U_{d+1}=s+1$. The unused letters contribute probability
at most one and normalization by $\Pr(U_{d+1}=s+1)$
costs $O(\sqrt d)$. This is a total error
$O(d^{5/2}q^{-B})$ per lift even in the sum of absolute
errors over all observed labels. In particular one can
take $B$ large enough for any prescribed polynomial saving
after all $O(d)$ lifts.

For the cost of additionally imposing $\mathcal P_i$ at
$i=m+1$, put $e=\lfloor(1-\zeta)i\rfloor$. Now $i_0\le e<i$
and the preceding restriction ensures
$3^{q_i-e}W_e\le1$, since $q_i-e\le2\zeta i+1$.
Failure at $i$ forces
$$
                   U_i-U_e<(\nu+c_2)(i-e).
$$
Indeed $U_e\ge(\nu+c_2)e$. The probability of this free
tail event is $O(e^{-c_5 i})$ by the geometric sum estimate
of [Exact clocks](local-clocks.md) (7), since $\nu+c_2<2$.
Its positive tail density has the same $L^1$ norm. Transfer
at $e$ as above, dropping any intermediate restrictions after
$e$, observations and the clock condition in the numerator
after bounding the possible prefix totals. The cost at this
atom is $O(d^{5/2}e^{-c_5 i})$. These costs too sum to less
than any prescribed inverse power.

Finally for a deterministic bit window fix the number $h$
of ones strictly preceding it in reverse time. There are at
most $d+1$ choices. From $U_h$ and the next at most $3L+1$
letters or the remaining letters and $l$ one knows both
whether this choice is correct and every bit in the window.
In detail, for a window starting at reverse position $k$ the
test is $U_h<k\le U_{h+1}$ for $h<d$, and $U_d<k$ for $h=d$.
Here $U_0=0$ and the latter case uses $l=s-U_d$. An anchor
at $d$ is fixed by $l$. Thus after splitting by at most
$(d+1)^r$ choices we have just the preceding fixed-letter
observations, permitting overlaps. Choose $B$ with these
extra powers allowed. This proves the asserted lift cost
for every bit event in (19).

### 4.2. Averaging at the first depth

The weights $1/a$ in (18) sum to $O(1)$ on this range.
After §4.1 we may replace the spatial atom and restrictions
by those at $q_0=q_{m_0}$, with the same error as in (19).
For every fixed word the spatial atom at this first depth
is a single residue modulo $3^{q_0}$. The terminal parity
requirement specifies $2^{L+j}p_{L+j}$ residues modulo
$2^{L+j}$. By the Chinese remainder theorem and summation
by parts, uniformly in the word,
$$
 3^{q_0}\sum_{\substack{a\in[Y,Y'),\ a\ {\rm passes}\ \mathcal B_{L+j}\\
                      a\equiv\beta_{q_0}\bmod3^{q_0}}}\frac1a
       =p_{L+j}\log(Y'/Y)+O(3^{q_0}2^{L+j}/Y).
$$
The error is smaller than any inverse power of $d$ by the
choice of $m_0$ and (13). This also handles singleton
endpoints. It remains to replace $\mathcal P_{m_0}$ by
$\mathcal R$ in the reference probability. Their symmetric
difference requires $U_i<(\nu+c_2)i$ for some $i\ge i_0$
up to a harmless equality at the threshold. Its probability
is $O(\sqrt d\,e^{-c_6 i_0})$ by the independent geometric
tails and the conditioning cost. This proves (19).

## 5. Avoiding all failures in the binary word

For $0\le i\le s-L$ use
$$
 \mathcal A_i=\{V_i<V_t\text{ for }\max(0,i-L)\le t<i\},\qquad
 N=\sum_{i=0}^{s-L}\mathbf1_{\mathcal A_i\cap\mathcal E_i}.
$$
The event $N=0$ is exactly absence of all $\mathcal E_i$.
If some $\mathcal E_i$ occurs, let $h$ be the unique time
of the minimum of $V$ through $i$. All subsequent values
through $i+L$ exceed $V_h$, so both $\mathcal A_h$ and
$\mathcal E_h$ occur. This uses irrationality of $\nu$
to exclude ties. Also two counted indices have distance
strictly greater than $L$. The future test at the first
one would otherwise contradict the past test at the second.

Use $u_n^-=\Pr(V_i<0\text{ for }1\le i\le n)$ under the
independent law, $u_0^-=1$. Then
$$
                 u_n^-\longrightarrow 1/\mu .
 \tag{21}
$$
Indeed partition at the position of the minimum over
$0,\ldots,n$. Reversing the past gives
$\sum_{i=0}^n u_i^- p_{n-i}=1$. The sequence $u_i^-$
decreases and $\sum_{j\ge0}p_j=\mu<\infty$, so dominated
convergence gives (21).

In the uniform binary bridge, for every fixed $r\ge0$,
$$
               \mathbb E_*\left[\mathbf1_{\mathcal R}
                                     \binom Nr\right]
                     =\frac1\mu\,\frac{\theta_d^r}{r!}+o(1).
 \tag{22}
$$
To check this, on any prescribed $O_r(L)$ positions the
likelihood ratio relative to the independent bits is $1+o(1)$
uniformly in **all** bit assignments. This follows by the
complementary binomial formula, since $s=2d$ and
$L=O(\log d)$. The $r$ future tests at indices separated by
more than $L$ use disjoint bits and have joint fair probability
$p_L^r$. Thus every fixed factorial moment of $N$ is bounded
by $O_r((s p_L)^r)$, also giving bounded ordinary moments.

Replace $\mathcal R$ by the strict record test using just
the final $L$ bits. The discrepancy has probability at most
$O(\sqrt d\,e^{-IL})=o(1)$ by a union bound over longer
suffixes with nonnegative increment, Chernoff and the central
conditioning cost. Cauchy–Schwarz with the bounded moments
shows this replacement is valid in (22). Of the ordered
increasing $r$-tuples, all but $O_r(Ls^{r-1})$ have disjoint
past and future windows, each of full length $L$, also disjoint
from the final $L$ bits. For $r\ge1$ the exceptional tuples
cost $O_r(Ls^{r-1}p_L^r)=o(1)$ by the separation observation.
The remaining tuples have number $(1+o(1))s^r/r!$ and joint
probability $(1+o(1))u_L^-(u_L^-p_L)^r$, including the final
record test. At $r=0$ use just that final test. This proves
(22) by (21).

Each product of $r$ indicators in $\binom Nr$ uses at most
$r$ windows of length at most $2L$. Apply (19) with a power
$A>r+2$, summing the errors over at most $s^r$ terms. By
(22) and $p_{L+j}\le p_L\ll 1/d$ we have, uniformly in (13),
$$
       \mathcal M\left(\binom Nr\right)=
            \frac{p_{L+j}}{\mu}\log(Y'/Y)
                           \frac{\theta_d^r}{r!}+o(1/d).
$$
Here a measure applied to a function denotes its integral.
The Bonferroni upper and lower sums in $r$ now give
$$
      \mathcal M(N=0)=\frac{p_{L+j}}{\mu}\log(Y'/Y)
                                  e^{-\theta_d}+o(1/d).
 \tag{23}
$$
Indeed the next main term after multiplication by $d$ tends
uniformly to zero as the truncation order grows, since
$\theta_d$ stays bounded. Each order is fixed while taking
the limit in $d$. This explains the subexponential range of
odd moduli. On the support of $\mathcal M$ we already have
$\mathcal R$, so $N=0$ there is exactly $\mathcal G$.

## 6. Returning to the weighted test

On all the retained words $0\le\beta_d\le d/3$, so uniformly
in (13),
$$
             \frac1x=\frac{1+O(d/Y)}{aR^d}.
$$
The reference probability of each word is
$\binom{2d}{d}^{-1}$. Therefore in (2) the contribution
from the paths with (17) in this range is
$$
 \begin{aligned}
 &\left(1+O(d/Y)\right)
       \frac{2\sqrt{\pi d}\binom{2d}{d}}{4^d\log R}
                                   \mathcal M(N=0)\\
 &\hspace{12mm}
   =\frac{2 p_{L+j}}{\mu\log R}
                     \log(Y'/Y)e^{-\theta_d}+o(1/d).
 \end{aligned}
 \tag{24}
$$
We used Stirling's formula in the second line. All occurrences
of $Q$ are included in (18).

Sum (24) on a partition into at most $O_G(d)$ ranges of the
form (13), allowing arbitrary last endpoints. The total loss
of genuine candidates through the restriction (17) is $o(1)$
by §3.1. By (12) the part between $d$ and $\exp(d^{1/8})$
is negligible, and this part also has logarithmic length
$o(d)$. Thus the sum of the logarithmic lengths in (24) is
$(w-v)d\log R+o(d)$ uniformly in the specified endpoints.
This proves (3) for each fixed $j$.

The estimate extends uniformly to larger $j$, including
infinity. Indeed the left side of (3) is nonincreasing in $j$
and the main term is bounded by $C_G e^{-I j}$ by CD (9).
Use the result at a fixed large $j$ and then let that fixed
value increase. For the small part CD (20) gives (4) at
$j=0$. At a bounded terminal $a$ the base test for large $d$
already excludes it if $h(a)<\infty$. For the other values
use the uniform tail LD (9), then increase the fixed terminal
cutoff. This proves (4) for every $j$, including infinity.
The claims after (5) follow by subtraction and division,
since $\theta_d$ is bounded above and away from zero in
the transition band.

## 7. Sources and limitations

The scalar estimates and the record argument are from
[RC](record-cuts.md), [ML](minimum-local-time.md) and
[LD](local-descent.md). The joint projection, including
its use with a disclosed set of letters, is proved in
[Mixed moduli](mixed-moduli.md), [WC](window-comparison.md)
and [Cut fluctuations](cut-fluctuations.md). For $p_L$
and its arithmetic oscillation see [CD](critical-descent.md)
(5)–(9), using
[E. Sparre Andersen, *On the fluctuations of sums of random
variables II*](https://doi.org/10.7146/math.scand.a-10407).
The mixing arguments and their published antecedent
[T. Tao, *Almost all orbits of the Collatz map attain almost
bounded values*](https://doi.org/10.1017/fmp.2022.8) are
discussed in WC §5.2. The deterministic short comparison
(14) is formalized as `short_iff` in
[CollatzRecordGaps.lean](../../ConjectureLab/CollatzRecordGaps.lean).

The theorem uses bounded logarithmic cap ratios and the
critical descent band. In particular taking an unrestricted
harmonic sum at a fixed horizon is outside its scope. The
estimates on distributions are paper proofs. They neither
estimate the limiting probability of a minimum above one
numerically nor assert a resolution of the open orbit problem.

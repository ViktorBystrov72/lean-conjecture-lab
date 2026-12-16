# A compound Poisson law for two long Collatz runs

Use $T(2x)=x$ and $T(2x+1)=3x+2$. For odd $0<x<2^n$ write $1^a0^c1^b$ for the first three complete runs of input parities. Continue the parity word through a visit to 1. We sample an input width $n$ uniformly from $[m,m+N)$ and consider **all** such $x$ at that width. Let $M_A(n)$ be the maximum of $a+b$ for $a\le A$, with value zero for the empty set.

The [finite width estimates](sparse-two-run-widths.md) give tightness of $M_A(n)-n-\log_2 A$ when $A$ is about $\log_3 N$. We determine the law at that scale. There are two sources of dependence. A single congruence can account for several different intervening zero lengths. Also, moving along an odd predecessor chain can give several starts at different first lengths. Both effects will be included in one finite random multiset.

## 1. Statement

Let $k,A\ge1$ be integers, $\epsilon=2^{-k}$, $m\ge3A$, and $N\ge 2\cdot3^A$. Put
$$
 j_c=\nu_3(2^c-1),\qquad w_c=(2^c-1)/3^{j_c},\qquad
 e_c=c-j_c,\qquad D_c=2^{j_c}w_c .
$$
For $d$ prime to 6 let $o(d)$ be the order of 2 modulo $d$, with $o(1)=1$. Define
$$
 \mathcal D_c=\{d:d\mid w_c,\ o(d)=c\},\qquad
 \gamma_c=\frac{1}{3\cdot2^c w_c}\sum_{d\in\mathcal D_c}\varphi(d),
 \qquad \Gamma=\sum_{c\ge1}\gamma_c.                           \tag{1}
$$
These are explicit constants. The identity $\sum_{d\mid w_c}\varphi(d)=w_c$ follows by grouping fractions with denominator $w_c$ by reduced denominator. Thus $\gamma_1=1/6$, $\gamma_2=0$, $1/6\le\Gamma\le1/4$, and dropping terms with $c>C$ costs at most $2^{-C}/3$.

For every odd start with $a\le A$ and $a+b>n+k$, record the tuple
$$
 \left(c,\ \nu_3(x+1),\ a+b-n-k-1,\ [x+1>2^{n-1}]\right).
                                                                    \tag{2}
$$
Let $\mathcal H$ be the multiset of these records. Define a comparison multiset $\mathcal P$ by taking a Poisson number of independent groups with mean number $\Lambda=\Gamma A\epsilon$. Generate one group as follows.

1. Draw $c_0$ with probability $\gamma_{c_0}/\Gamma$, $U$ uniform in $(0,1)$ and $R\ge0$ with probability $2^{-R-1}$, independently.
2. For every positive multiple $c$ of $c_0$ and every $h\ge0$, set
   $$
    r=R+e_{c_0}-e_c-h,\qquad
    u=U\frac{D_c}{D_{c_0}}\left(\frac32\right)^h.
   $$
   Include $(c,h,r,[u>1/2])$ once if $r\ge0$ and $u<1$.

The group contains $(c_0,0,R,[U>1/2])$. It is finite since $j_c<c\log_3 2$ and hence $e_c\to\infty$.

**Theorem.** In total variation distance,
$$
 d_{\rm TV}(\mathcal H,\mathcal P)
   \ll k\epsilon(1+A\epsilon),                                 \tag{3}
$$
with an absolute implied constant. In particular
$$
 \Pr\{M_A(n)\le n+k\}
  =\exp(-\Gamma A 2^{-k})+O\!\left(k2^{-k}(1+A2^{-k})\right).    \tag{4}
$$
Here total variation is the supremum of the differences in probabilities of the same event in the two laws. The bound is most useful when $k$ is large and $A2^{-k}$ is bounded. For example, take $m=N$, $A=\lfloor\log_3(N/2)\rfloor$. Along any sequence with $A2^{-k}\to\tau\in(0,\infty)$ the right-hand probability in (4) tends to $e^{-\Gamma\tau}$. This formulation retains the rounding of the integer threshold.

A second consequence concerns the counts $V(n,k+i,A)$ of primitive upper-half starts with $c=1$ and exact total $n+k+i+1$, $i\ge0$, from the [finite theorem](sparse-two-run-widths.md#1-finite-bounds). Jointly they have, up to the error in (3), the law of **independent** Poisson variables of means $A2^{-k-i}/24$. Indeed (2) must have $c=1$, $h=0$, $U>1/2$ and $R=i$. The different values of $i$ select disjoint types of groups. Independent classification of a Poisson variable of mean $\lambda$ into types of probabilities $p_i$ gives independent Poisson counts of means $\lambda p_i$, by expanding $\exp(\lambda(\sum_i p_i z_i-1))$ on every finite set of types, with the unused $z_i$ set to 1.

The proof is elementary. It estimates sums of dependent events on the nested residue classes of the width. The restriction $a\le A$ is used throughout. No law for the unrestricted maximum is asserted.

## 2. Grouping the arithmetic solutions

Write $P_z=2\cdot3^z$. The elementary facts needed from [the width calculation](sparse-two-run-widths.md#2-one-unit-per-width-class) are recalled here. Put $X=x+1$. Any record in (2) has $c<2a$, so $a+c<n$. Set $j=j_c$, $w=w_c$, $\ell=a-j$. Then $\ell\ge1$. A record with indices $(a,c)$ exists exactly when a positive integer $v$ prime to 3 satisfies
$$
 v<\frac{3^\ell}{2^{k+c+1}},\qquad
 2^{n+k+c+1}v\equiv2^a w\pmod{3^\ell}.                       \tag{5}
$$
The unit $v$ and the start are unique for fixed $(a,c,n,k)$. In fact
$$
 3^\ell X=2^{n+k+c+1}v-2^a w,\qquad a+b=n+k+1+\nu_2(v).
                                                                    \tag{6}
$$
This follows from $3^a X=2^a(2^c y+1)$, $y=T^{a+c}x$, by writing $y+1=2^{n+k+1-a}3^j v$. Conversely (5) and (6) give positive integers $X$ and $y$ with $2^a\mid X\le2^n$, and the displayed pair identity realizes the required parities. Positivity follows from $2^a(2^c-1)<2^n$. For fixed $(a,c)$ a complete period of widths gives probability at most $3\epsilon\,2^{-c-2}$ by (9) in the finite note. The period divides $P_A$, so on our interval the probability is at most twice that bound.

Define a positive rational number $z=2^{e_c}v/w_c$. It has numerator and denominator prime to 3. Write
$$
 L=\ell+h,\qquad Z=2^h z,\qquad h=\nu_3(X).
$$
Equations (5) and (6) give
$$
 \nu_3(2^{n+k+1}Z-2^L)=L.                                    \tag{7}
$$
The valuation of a rational with denominator prime to 3 has its usual meaning. If the difference vanishes, (7) is false. The pair $(L,Z)$ will index a group. Put $\theta=2^{k+1}Z/3^L$, let $d$ be the reduced denominator of $Z$, and write $\rho=\nu_2(Z)$. Since $d\mid w_c$, $d$ is prime to 6. For the original record,
$$
       d\mid w_c,\qquad e_c+h\le\rho,\qquad
       u=\theta D_c(3/2)^h<1.                                 \tag{8}
$$
Indeed $u=2^{k+c+1}v/3^\ell$. Conversely, for any $(L,Z)$ as in (7) with denominator prime to 6, if (8) holds, take
$$
       v=Z w_c/2^{e_c+h},\qquad \ell=L-h,\qquad a=\ell+j_c.
$$
Then $v$ is a positive integer prime to 3 and $2^{k+c+1}v<3^\ell$, forcing $\ell\ge1$. Equation (7) gives (5) and the exact valuation $h$ of $X$ in (6). Provided $a\le A$ and $a+c<n$, the pair is realized. Its third coordinate in (2) is $\rho-e_c-h$. For the last coordinate observe
$$
     X/2^n = u-\frac{2^a(2^c-1)}{2^n3^a}.
$$
The subtracted quantity is smaller than $1/(2\cdot3^a)$. Whenever $u>1/2$, the excess is at least $1/(2\cdot3^\ell)$, giving exactly the test $u>1/2$ in (2).

The possible $c$ for a fixed denominator $d$ are the multiples of $c_0=o(d)$, before the other restrictions in (8). Along these multiples both $e_c$ and $D_c$ are nondecreasing, and $D_c$ increases strictly. To see this, for $c'>c$ with $c\mid c'$ write
$$
    Q=\frac{2^{c'}-1}{2^c-1}<2^{c'-c+1},
    \qquad j_{c'}-j_c=\nu_3(Q)\le c'-c.
$$
Also $D_{c'}/D_c=2^{\nu_3(Q)}Q/3^{\nu_3(Q)}>1$. Thus every group admitting any record satisfies (8) at $(c_0,0)$. We can write uniquely
$$
  Z=2^{e_{c_0}}t/d,\qquad
  d\in\mathcal D_{c_0},\quad (t,3d)=1,\quad
  1\le t<B_{L,c_0,d}
       =\frac{3^L d}{2^{k+c_0+1}w_{c_0}}.                   \tag{9}
$$
The normalized marks are $U=t/B_{L,c_0,d}=\theta D_{c_0}$ and $R=\nu_2(t)$. Equations (8) now give exactly the rule in Section 1. Conversely, (7) and (9) specify a group for which that rule lists all possible records, subject to the first-length cutoff and width conditions.

## 3. Removing the boundary

Set $C=k$ and $B=\max(0,A-k)$. First keep only $c\le C$ and group levels $1\le L\le B$. Use the rule of Section 1 at each level satisfying (7) and (9), with all multiples restricted to $c\le C$. Every listed record is valid, since $a=L-h+j_c\le B+k\le A$ whenever $B>0$, and $a+c<n$ by $c<2a$ from (5). The latter inequality already follows from $2^{k+c+1}v<3^\ell\le3^a$. Distinct records in this listing correspond to distinct starts, allowing the same tuple in (2) to have multiplicity. In fact a given start fixes $a,c,v,h$, and hence $(L,Z)$.

The probability that any original record is lost is $O(k\epsilon+A\epsilon^2)$. Dropping $c>k$ costs $O(A\epsilon^2)$ by summing the fixed-pair probabilities from Section 2. For a record with $L>B$, success at some first length $a'\in(B,A]$ follows. This is immediate if $a>B$. Otherwise increase $a$ one unit at a time as far as $\min(A,a+h)$. Each increment replaces $X$ by $2X/3$ and preserves $c$ and $y$ in the pair identity. These values are integral along the $h$ available increments. They are positive, divisible by $2^{a'}$, and still at most $2^n$. Thus every intermediate start gives another excess, and $a+h=L+j_c>B$. Sum the fixed-pair bounds over at most $k$ possible $a'$ and all $c$ to obtain $O(k\epsilon)$. This also treats $A\le k$.

For $B>0$ the remaining groups depend only on $n\bmod P_B$, since 2 has order $P_L$ modulo $3^{L+1}$. Replacing the interval law by the uniform law modulo $P_B$ costs at most $P_B/N\le3^{-k}$ in total variation by division into complete periods and a remainder. We use this uniform law until Section 6.

## 4. Exclusion at nearby levels

Denote by $E_{L,c}$ the event that (7) and (9) hold at level $L$ with $c_0=c\le k$. Write $E_L$ for the union. A useful constraint on two such events is
$$
   3^q\,2^{\max(e_c-e_{c'},0)}\le 2^{k+1}.                    \tag{10}
$$
If (10) holds, simultaneous occurrences at levels $L,L+q$ with respective first types $c,c'$ force $q=0$ and the same group.

To prove this, write the two parameters as $Z=2^e v/w$ and $Z'=2^{e'}v'/w'$, using $e=e_c$ and $w=w_c$ and the primed analogues. Here $v=t w/d$ for (9), so $v<3^L/2^{k+c+1}$. Reducing (7) modulo $3^L$ shows that
$$
         \Delta=2^{e'}v'w-2^{q+e}v w'
$$
is divisible by $3^L$. It is also divisible by $2^p$, $p=\min(e',q+e)$. Using $w<2^e$ and $w'<2^{e'}$, the two positive terms are strictly less than
$$
     3^L\,3^q 2^{e-k-1},\qquad 3^L\,2^{q+e'-k-1}
$$
respectively. Both bounds are at most $3^L2^p$. For $p=e'$ this follows from (10) and $2^q\le3^q$. For $p=q+e$ use $3^q\le2^{k+1}$ and $e'\le k$. Therefore $\Delta=0$, so $Z'=2^q Z$. Both differences in (7) then have the same valuation, giving $q=0$. The reduced denominator uniquely fixes $c_0$. Since (10) holds for $q=0$, **each level contributes at most one group**.

Write $\mathcal F_s$ for the information $n\bmod P_s$. For $0\le s<L$,
$$
 \Pr(E_{L,c})\le\epsilon 2^{-c-1},\qquad
 \Pr(E_{L,c}\mid\mathcal F_s)\le
              \epsilon 2^{-c}/3+2\cdot3^{s-L}.               \tag{11}
$$
Indeed one may ignore the reduced-denominator condition and use all positive $v<3^L/2^{k+c+1}$ prime to 3. Each gives exactly two classes modulo $P_L$ by the unit order and the requirement in (7) to avoid one of the three lifts. In a fixed parent class at level $s$, a necessary condition is one residue of $v$ modulo $3^{s+1}$. There are at most $3^L/(2^{k+c+1}3^{s+1})+1$ possible $v$, with at most two child classes each among $3^{L-s}$.

For the next step take $g=3k$. Uniformly in $L$,
$$
 \sum_{1\le q<g,\ q<L}\Pr(E_{L-q}\cap E_L)\ll k\epsilon^2.   \tag{12}
$$
For given $c,c'$ use (11) with $s=L-q$ and apply (10) for the earlier and later type. The first term of the conditional estimate contributes $O(g\epsilon^2)$ in all. For the second term we may restrict to $3^q>2^{k+1}/2^{\max(e_c-e_{c'},0)}$ since all closer pairs are impossible. Summing the remaining geometric series over $q$ bounds its contribution by a constant times
$$
  \epsilon^2\sum_{c,c'\le k} 2^{-c}
                \bigl(1+2^{e_c-e_{c'}}\bigr)=O(k\epsilon^2).
$$
For the last estimate use $e_c\le c$ and $\sum_{c'\ge1}2^{-e_{c'}}<\infty$ by $e_{c'}>(1-\log_3 2)c'$. The factor $2^p$ in the divisibility of $\Delta$ is important for this bound.

## 5. The conditional mark distribution

Let $X_L$ be the entire group of records at level $L$, or the empty multiset. Here and below the construction of $X_L$ uses the truncation $c\le k$ of Section 3. Let $Y$ be empty with probability $1-\Gamma\epsilon$ and have one independent group from Section 1 otherwise. We claim uniformly for $L>g$ that
$$
   d_{\rm TV}\bigl(\mathcal L(X_L\mid\mathcal F_{L-g}),
                         \mathcal L(Y)\bigr)\ll\epsilon^2.     \tag{13}
$$

First restrict $Y$ to records with $c\le k$. The expected number of removed records is $\epsilon^2/2$. More generally, the expected number for any given pair $(c,h)$ in $Y$ is
$$
  \frac{\epsilon}{3\cdot2^c}\,3^{-h}.                         \tag{14}
$$
For a primary type $c_0\mid c$ the conditional probability of including $(c,h)$ is
$$
   2^{-(e_c-e_{c_0}+h)}
           \frac{D_{c_0}}{D_c}(2/3)^h
       =2^{c_0-c}\frac{w_{c_0}}{w_c}3^{-h}.
$$
Multiply by $\epsilon\gamma_{c_0}$ and sum over $c_0\mid c$. The denominators in these types partition the divisors of $w_c$, giving (14) by the divisor sum in Section 1. In particular $\mathbb E|Y|=\epsilon/2$.

For a fixed parent class at $s=L-g$, (7) with $Z=2^{e_c}t/d$ requires one fixed unit residue of $t$ modulo $3^{s+1}$. This condition is sufficient for both admissible lifts at level $L$ to be in the chosen parent. In detail, modulo $3^{L+1}$ the target for $2^{n+k+1}Z$ is one of $2^L+i3^L$, $i=1,2$. Each is a unit, obtained once per $P_L$ exponents, and reduction modulo $3^{s+1}$ locates each solution in precisely the parent class. Thus each eligible $t$ has conditional weight $2/3^g$.

Fix $d\in\mathcal D_c$, $c\le k$, $R=r\le k$ and an interval $J\subseteq(0,1)$, allowing either convention at its endpoints. The number of $t$ with $t/B_{L,c,d}\in J$, the specified parent residue, $(t,d)=1$ and $\nu_2(t)=r$ is
$$
  \frac{|J|B_{L,c,d}\varphi(d)}{3^{s+1}d\,2^{r+1}}
           +O(\varphi(d)).
$$
Indeed the three coprime moduli are $3^{s+1}$, $d$ and $2^{r+1}$, with $\varphi(d)$ residue classes in their product. Endpoints change the count by at most a constant per class. After multiplication by $2/3^g$ the main term is
$$
         \epsilon\frac{\varphi(d)}{3\cdot2^c w_c}
                    |J|\,2^{-r-1}.                           \tag{15}
$$
This is the required uniform and geometric law. For $R>k$ the same counting argument with $2^{k+1}\mid t$ and the whole interval bounds the aggregate probability by $O(\epsilon^2+2^k 3^{-g})$.

For fixed $c\le k$, $d\in\mathcal D_c$ and $r\le k$, the group in (2) is constant on $O(1+k^2)$ intervals and endpoint singletons in $U$. Indeed only $h\le r$ is possible, and each of at most $k(r+1)$ potential entries has two comparison points, for admission and for the upper-half flag. Summing the errors for these sets, the possible $r$ and all $c,d$ gives
$$
  O\left(k^3 3^{-g}\sum_{c\le k}w_c\right)
    = O(k^3 2^k 3^{-3k})=O(\epsilon^2).
$$
Disjointness from Section 4 permits this summation of probabilities. The mass of the empty multiset is determined by the other masses. This proves (13).

## 6. Replacing the dependent groups

We give the argument directly to keep track of the conditional information in (13). Let $Y_1,\ldots,Y_B$ be independent copies of $Y$, independent also of the width. Compare the unions of all $X_L$ and all $Y_L$ by replacing one level at a time, with the earlier variables still $X$ and later ones already $Y$. For any function $f$ of the resulting multiset with $0\le f\le1$, fix the independent future and absorb it into $f$. If $S$ denotes the multiset of earlier records and $\sqcup$ means addition of multiplicities, the difference at level $L$ is the difference in the expectations of
$$
    f(S\sqcup X_L)-f(S),\qquad f(S\sqcup Y_L)-f(S).
$$
For $L\le g$ the two nonempty probabilities are $O(\epsilon)$ by (11) and (1). At $L>g$ temporarily discard the last $g-1$ levels of $S$ in both expressions. The first cost is bounded by twice the sum in (12), because the increment vanishes if the added group is empty. For $Y_L$ independence and (11) give cost $O(g\epsilon^2)$. The remaining past is $\mathcal F_{L-g}$-measurable, so (13) bounds the difference of the modified expectations by $O(\epsilon^2)$. Summing proves a total variation bound $O(k\epsilon+Ak\epsilon^2)$.

The number of nonempty independent groups is binomial with parameters $B,\Gamma\epsilon$. Allowing $A-B$ more levels costs at most $k\Gamma\epsilon$. Replacing a Bernoulli variable of mean $p=\Gamma\epsilon$ by a Poisson variable of mean $p$ costs $p(1-e^{-p})\le p^2$ in total variation, by direct comparison of the masses at 0, 1 and above 1. The new groups always have the same conditional law. Replacing at each level costs at most $Ap^2$, and the sum of the Poisson counts has mean $A p$ and is Poisson. Combining the boundary, interval and replacement errors proves (3).

## 7. Ties and first-visit times

Within a group the largest third coordinate of (2) is $R$. Its multiplicity is two precisely for $c_0=1$ and $U<1/2$, and otherwise it is one. Indeed equality requires $h=0$ and $e_c=e_{c_0}$. For $c>c_0$, $c_0\mid c$, writing $q=c-c_0$, this would require $3^q\le(2^c-1)/(2^{c_0}-1)<2^{q+1}$. For $q\ge2$ we have $2^{q+1}\le3^q$. The only remaining possibility is $(c_0,c)=(1,2)$, with $D_2=2D_1$.

There is also a deterministic identity for these double maxima. For the two corresponding sources $x,x'$, (6) gives $x'+1=2(x+1)$. Let $y$ be the next odd value after the first run of $x$ and its only intervening halving. Then
$$
 T^a x=2y,\qquad
 T^{a+1}(2x+1)=3(2y+1)-1=4T(y).
$$
Consequently $T^{a+2}x=T^{a+3}(2x+1)$. Before that common value the costs in ordinary Collatz steps are $2a+3$ and $2a+4$, respectively. Here $b\ge n+k+1-a>1$, so $y>1$ and $x>1$. The initial odd runs are increasing and all intermediate values on both paths exceed 1. Thus if either start first reaches 1, so does the other, with
$$
                \operatorname{time}(2x+1)=\operatorname{time}(x)+1.
$$
The same proof works whenever $x>1$ has $c=1$ and $y>1$. This identity does not presuppose that all starts reach 1.

**A binary deletion rule.** More generally let $z>5$. If $z$ is even, or if $z$ is odd with at least two even inputs after its first odd run, then
$$
  \operatorname{Arrival}(z,D)
   \quad\Longleftrightarrow\quad
  \exists d,\ \operatorname{Arrival}(\lfloor z/2\rfloor,d)
                   \ \text{and}\ D=d+1 .
$$
Here arrival means the first ordinary visit to 1. For the odd case write $z+1=2^{a+1}v$ with $v$ odd. The test is $3^{a+1}v\equiv1\bmod4$. It uses only the parity of $a+1$ and the two low bits of $v$. Put $x=\lfloor z/2\rfloor$. Then $x+1=2^a v$ and $3^a v\equiv3\bmod4$. Thus $y=(3^a v-1)/2$ is odd and $T^a x=2y$, also when $a=0$. Since $3^a v\ge x+1\ge4$, we have $y>1$. Apply the preceding meeting calculation. The even case is immediate. In particular this test reduces the query by one bit without computing either trajectory. It is sufficient for this reduction and gives no converse from coincident first-visit times.

For instance define $\beta=\gamma_1/(2\Gamma)=1/(12\Gamma)$. For $i\ge0$ and $t\ge1$ the probability that $M_A(n)=n+k+1+i$ and that exactly $t$ starts attain it is, up to the error of (3),
$$
   e^{-\Lambda 2^{-i}}\!
    \sum_{p+2q=t}
    \frac{(\Lambda(1-\beta)2^{-i-1})^p}{p!}
    \frac{(\Lambda\beta 2^{-i-1})^q}{q!}.                     \tag{16}
$$
This follows by Poisson classification according to $R$ and the within-group multiplicity. In particular there is a positive limiting probability that the maximum above the threshold occurs in exactly one doubled group when $\Lambda$ tends to a finite positive constant. To retain the grouping itself in (3), apply the same replacement argument to multisets of nonempty groups, retaining each group as a single object. The estimates in Sections 3–6 apply to that observation as well. This states a frequency of exact clock **relations**, without making a termination claim.

## 8. Formal statements and sources

Eight Lean modules follow [the finite width estimates](sparse-two-run-widths.md#7-formal-statements-and-sources). In dependency order they are [Double](../../ConjectureLab/CollatzSparseLiftDouble.lean), [Roots](../../ConjectureLab/CollatzSparseLiftRoots.lean), [Cells](../../ConjectureLab/CollatzSparseLiftCells.lean), [Groups](../../ConjectureLab/CollatzSparseLiftGroups.lean), [Orders](../../ConjectureLab/CollatzSparseLiftOrders.lean), [Primary](../../ConjectureLab/CollatzSparseLiftPrimary.lean), [Members](../../ConjectureLab/CollatzSparseLiftMembers.lean) and [Ties](../../ConjectureLab/CollatzSparseLiftTies.lean).

~~~lean
import ConjectureLab.CollatzSparseLiftTies
open ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

#check low_clock
#check Root.separate
#check group_of_start
#check Cell.belongs
#check Primary.separate
#check admitted_iff
#check Member.record
#check Member.maximal
#check twin_iff
#check twin_clock

#print axioms low_clock
#print axioms group_of_start
#print axioms Cell.belongs
#print axioms Primary.separate
#print axioms admitted_iff
#print axioms Member.record
#print axioms Member.maximal
#print axioms twin_iff
#print axioms twin_clock
~~~

The types `Cell` and `RootPhase` encode (6) and (7) by integer arithmetic. The positive unit in a primary group satisfies (9), with a weak upper bound in `Primary.interval` that is strict by parity. The statements `group_of_start` and `Cell.belongs` place a given start in a group. The criterion `admitted_iff` assumes space for $j_c+(L-h)+c\le n$, where subtraction of natural numbers is truncated. It recovers the start for each admissible $(c,h)$. Theorem `Member.unique` gives uniqueness within the group. The statements `Primary.separate` and `Member.maximal` prove the close-level exclusion and the restriction on ties. Theorems `twin_iff`, `twin_clock` and `low_clock` give the exact test, clock transfer and binary deletion rule. For `twin_clock` the explicit size assumption is $2L\le n$, valid in the interior range of Section 3.

See the [combined dependency checks](Audit.lean). In Lean 4.36.0 the reported axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`.

The underlying finite identities and counts are in [How often two odd runs exceed the input width](sparse-two-run-widths.md), [The exact maximum length of two odd runs](sparse-two-run-exact.md) and the [predecessor-chain analysis](sparse-two-run-clocks.md). The order calculation is proved in [CollatzUnitPeriods.lean](../../ConjectureLab/CollatzUnitPeriods.lean) and the congruence specialization in [CollatzCoalescenceProgressions.lean](../../ConjectureLab/CollatzCoalescenceProgressions.lean). For background on the parity map see D. J. Bernstein and J. C. Lagarias, [*The $3x+1$ conjugacy map*](https://doi.org/10.4153/CJM-1996-060-X), *Canadian Journal of Mathematics* **48** (1996), 1154–1169.

The total variation estimate and its probabilistic consequences are paper proofs. They concern variation over widths, counting very sparse starts at each width. They do not assume a Subspace Theorem, a verification range for the Collatz conjecture or a random parity model.

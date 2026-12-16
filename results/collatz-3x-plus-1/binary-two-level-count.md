# Counting a common ternary exponent in signed binary relations

The unit equations in [A sparse divisibility obstruction to long delays before a Collatz meeting](gap-obstruction.md), denoted GO, have a special form. There is only one varying exponent of three shared by a subset of the coordinates. This allows a direct uniform count using the weighted two-base logarithmic estimate of Yu and elementary determinants. The general theorem of Evertse, Schlickewei and Schmidt already implies an effective uniform bound for the nondegenerate case. Here we give a separate proof adapted to these equations. It also bounds the number of ternary exponents when some subsums vanish within the two groups.

Let $n\ge2$, $c_i\in\mathbb Q^\times$ and $\sigma_i\in\{0,1\}$ be fixed. Consider
$$
                  \sum_{i=1}^n c_i2^{p_i}3^{\sigma_i h}=0,
                       \qquad p_i,h\in\mathbb Z .                 \tag{1}
$$
A solution is nondegenerate if no proper nonempty subsum vanishes. Projective ratios mean the ratios of the terms, or equivalently the ratios of the monomials, to one chosen coordinate. We use $\log$ for $\log_2$ and $\ln$ for the natural logarithm.

**Theorem 1.** Define
$$
       \Lambda_m=(2^{54}m)^{2m},\qquad
       B_n=64(n+1)n!\,\Lambda_{n!}.
$$

1. Among the solutions of (1) for which
   $$
                     \sum_{\sigma_i=1} c_i2^{p_i}\ne0,            \tag{2}
   $$
   there are at most $B_n^{\,n-1}$ distinct $h$. This includes all nondegenerate solutions when both labels occur.
2. For each fixed $h$ the number of distinct lists of projective ratios in nondegenerate solutions is at most
   $$
                       \prod_{j=2}^n\binom j2\le(n!)^2 .
   $$
   Hence a bound uniform in all the coefficients and labels for nondegenerate lists with variable $h$ is $(n!)^2B_n^{n-1}$. When all labels coincide the common power of three cancels from the ratios and the smaller bound $(n!)^2$ suffices.

The count does not bound the heights of the coefficients or the location of any of the solutions.

## 1. A weighted separation estimate

For $z>0$ put $\Psi(z)=1+\max(0,\ln z)$. For nonzero integers $A,B$ with $|A|,|B|\le2^H$, $H\ge1$, and $a\ge1$ integral with $3^a A+B\ne0$, one has
$$
                  \nu_2(3^a A+B)\le 2^{52}H\Psi(a/H).           \tag{3}
$$
For $H>a$ this follows from absolute size. Otherwise take the rational logarithmic form with bases $3,-A/B$ and exponents $a,1$. Apply the estimate of Yu as given in [Y. Bugeaud, Theorem 2.3](https://arxiv.org/pdf/1609.07926#page=4). Use $\ln A_1=2,\ \ln A_2=H$, the theorem's parameters $B_{\rm Yu}=4a,\ B_2=1,\ \delta=H/(2a)$ and the prime two. The last exponent has valuation zero and the bound on the numerator and denominator of the last base is sufficient. The prefactor is
$$
             (16e)^6 2^{3/2}(\ln4)^2\,2/(\ln2)^2<2^{43},
$$
and the two entries in the maximum are $2H\ln(64e^{51}a/H)$ and $2H$. Adding $\nu_2(B)\le H$ gives (3).

**Lemma 2.** Suppose $3^a V=U\ne0$ with $a$ a positive integer, where $U,V$ together are sums of at most $m$ terms $c2^r$ with $r\in\mathbb Z$, $c\in\mathbb Z$ and $0<|c|\le2^b$, $b\ge0$. Then
$$
                 a\le\Lambda_m(1+\log m+b).                     \tag{4}
$$

*Proof.* Partition the equality into minimal zero subsums. At least one part uses both kinds of terms, since their separate totals are nonzero. In such a part neither kind sums to zero. Translate the binary positions by the minimum in the part and sort to obtain
$$
                    0=r_1\le\cdots\le r_j,\qquad j\le m.
$$
Put $W=1+\log m+b$. Each proper nonempty prefix through $r_i$ gives a nonzero multiple of $2^{r_{i+1}}$ of the form $3^a A+B$ with $|A|,|B|\le2^{W+r_i}$. If $AB=0$ use the size of the nonzero coefficient and oddness of three. Otherwise use (3). Since $\Psi$ is nondecreasing,
$$
       W+r_{i+1}\le 2^{53}\Psi(a/W)(W+r_i).
$$
In the whole part the terms without $3^a$ sum to a nonzero multiple of $3^a$ of modulus at most $2^{W+r_j}$. Hence
$$
             a/W\le [2^{53}\Psi(a/W)]^m.                        \tag{5}
$$
For $z\ge1$, $1+\ln z\le 2m z^{1/(2m)}$ by the exponential series. Substituting in (5) gives (4). $\square$

## 2. Localizing the possible values of the ternary exponent

Take any finite collection of solutions satisfying (2), and let $d$ be the rank over $\mathbb Q$ of their rows
$$
                 x=(2^{p_i}3^{\sigma_i h})_{1\le i\le n}.
$$
Since $c\cdot x=0$, $d\le n-1$. We prove that there are at most $B_n^d$ values of $h$ in this collection, by induction on $d$. An empty collection is harmless. If the diameter $D$ of its $h$-values is less than $B_n$, then integrality gives at most $B_n$ values.

Suppose $D\ge B_n$. Divide the range of $h$ into $B_n$ intervals of equal length with endpoints assigned to just one interval. We claim that the rows from any one interval have rank less than $d$. Suppose instead that we can choose $d$ independent rows there. Take one more row from an endpoint of the full range at distance at least $D/2$ from the midpoint of that interval. Such an endpoint exists. We can assume it lies on the high side. Indeed replacing $h$ by $-h$ and $\sigma_i$ by $1-\sigma_i$ multiplies each entire row by $3^{-h}$, preserves rank and preserves the nonvanishing of both group totals.

Let $h_0$ be the minimum exponent of the chosen $d$ rows after this possible replacement. Apply the common invertible column rescaling $3^{-\sigma_i h_0}$, so that the exponents of the $d$ rows lie in $[0,D/B_n]$ and that of the additional row is
$$
                             a\ge D/4.
$$
Every $(d+1)$-column minor of this matrix vanishes. Expand it into permutations, collecting terms according as the additional row contributes a coordinate of label zero or one. This gives
$$
                              U+3^a V=0,
$$
where $U,V$ together have at most $(d+1)!\le n!$ signed binary terms, and each coefficient has modulus at most $3^{dD/B_n}$. If the two totals are nonzero, Lemma 2 gives
$$
              a\le\Lambda_{n!}\big(1+\log(n!)+2dD/B_n\big)
                                     <D/4 .                      \tag{6}
$$
Indeed $D\ge B_n=64(n+1)n!\Lambda_{n!}$, $1+\log(n!)\le 2n!$ and $d<n$. This contradicts $a\ge D/4$.

Therefore both groups vanish separately in every minor. By linearity in the last row, each projection of that row onto its coordinates of a single label also lies in the span of the $d$ independent rows. Undoing the column scaling commutes with these projections. Thus the original coefficient vector $c$ annihilates each projected row, contradicting (2). This proves the rank drop.

Each interval now has at most $B_n^{d-1}$ values of $h$ by induction. This proves the bound for every finite collection, hence for the whole set of solutions. No lower bound on the gaps between the individual binary positions is required.

## 3. Projective ratios at a fixed ternary exponent

For fixed $h$ absorb all powers of three into the rational coefficients. In a nondegenerate relation $\sum_i d_i 2^{p_i}=0$ there must be two terms of equal least order at two, say $i,j$. Their binary position difference is fixed by
$$
                       p_j-p_i=\nu_2(d_i)-\nu_2(d_j) .
$$
If $n=2$ the ratio is known. If $n>2$, merge the two terms into a single nonzero rational multiple of $2^{p_i}$. The resulting relation is nondegenerate, since any vanishing proper subsum would lift to one before merging. Every projective ratio list after the merge determines the list before it, given the pair. Choosing the unordered pair in at most $\binom n2$ ways and iterating proves the second assertion of the theorem. $\square$

## 4. Application and scope

In [GO, §4.1](gap-obstruction.md#41-how-many-ratios-need-to-be-considered), a minimal part of the transition equation has precisely the form (1). The coefficients may depend on the given paths and the type. Theorem 1 permits the use of
$$
                  R(N)=(N!)^2 B_N^{\,N-1}
$$
for all parts of size at most $N$. A part with both labels determines $h$ from its ratios by the order at three. This replaces the application of the general unit equation theorem in GO and in [the identity transition argument](gap-diagonal.md). The constants later obtained from the number of ratios are to be recalculated with this $R(N)$. For [the effective bound for every budget](gap-quarter.md), this gives an alternative derivation using only the logarithmic form estimates of Yu and Matveev as external Diophantine inputs.

The argument does not give an effective largest exceptional budget. In particular it counts the number of possible $h$ for a fixed coefficient list, while the list itself may vary from path to path.

## Sources

* K. Yu, [*p-adic logarithmic forms and group varieties III*](https://doi.org/10.1515/forum.2007.009), Forum Mathematicum **19** (2007), via Y. Bugeaud, [*On the digital representation of integers with bounded prime factors*](https://arxiv.org/abs/1609.07926), Theorem 2.3.
* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, [*Linear equations in variables which lie in a multiplicative group*](https://arxiv.org/abs/math/0409604), Annals of Mathematics **155** (2002), 807–836, Theorem 1.1, for the general nondegenerate count.

This is a research manuscript pending independent review.

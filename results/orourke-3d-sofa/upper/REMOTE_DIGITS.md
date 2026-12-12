# Signed binary digits for the distant-turn supremum

There is an absolutely convergent series with coefficients in a fixed
three-element set. Both the rule for its digits and the identification
of its sum with the **physical** least upper bound are proved in
[RemoteArithmetic.lean](../../../ConjectureLab/Orourke/RemoteArithmetic.lean). This representation
shows how to request any prescribed absolute accuracy without testing
the existence of an optimal motion.

## Finite arithmetic

Use the [integer grid and graph tests](REMOTE_GRID.md#definition-of-the-integers).
For $n\ge1$, let $N=6n^3$, $b_n=2^N+1$. Assign a nonnegative integer to
each of the $2^N$ subsets of the site box by
$$
s_n(S)=
\begin{cases}
|S| &\text{if the tests accept }S,\\
0   &\text{otherwise.}
\end{cases}
$$
Form
$$
Z_n=\sum_{S\subseteq G_n} b_n^{s_n(S)},\qquad
a_n=\lfloor\log_{b_n} Z_n\rfloor .
$$
Here the integer logarithm counts the positive powers of $b_n$ that
do not exceed $Z_n$. The formula can use repeated integer division.
[Finite reachability](../../../ConjectureLab/Orourke/RemoteFinite.lean) in the tests uses a bounded
number of expansions and comparisons. These prescriptions require only
the input integer $n$.

Since the number of subsets is smaller than the base, the leading
nonzero place of $Z_n$ gives exactly the [grid coefficient](../../../ConjectureLab/Orourke/RemoteSeries.lean)
$A_n$. Indeed $b_n^{A_n}\le Z_n\le 2^N b_n^{A_n}<b_n^{A_n+1}$.
[The version with height words](REMOTE_HEIGHTS.md#a-finite-arithmetic-coefficient)
uses a different base, counts only successful components, and gives
the same $a_n$ with a smaller asymptotic search space.

## Digits and a certified tail

For $k=0,1,\ldots$, put
$$
n_k=2^{k+5},\qquad
q_k=\left\lfloor\frac{2^k a_{n_k}}{8n_k^3}\right\rfloor,\qquad
d_k=q_{k+1}-2q_k .
$$
Then
$$
\boxed{\displaystyle V=8\sum_{k=0}^\infty \frac{d_k}{2^{k+1}},
\qquad d_k\in\{-1,0,1\}.}
$$
To see this, abbreviate $U_k=a_{n_k}/n_k^3$. The
[geometric bounds](REMOTE_GRID.md) give $V\le U_k\le6$,
$U_{k+1}\le U_k$ and $U_k-V\le72/n_k$. Hence
$$
8q_k\le 2^k U_k < 8(q_k+1),\qquad
8q_k-\frac94\le 2^k V < 8(q_k+1). \tag{1}
$$
The constant $9/4$ here is $72/32$. No numerical upper certificate
is needed. Monotonicity gives $q_{k+1}<2q_k+2$. Applying the second
interval in (1) at successive indices gives
$2q_k<q_{k+1}+1+9/16$. Integrality proves the claimed digit range.
As $q_0=0$, the sum through the first $k$ digits is $P_k=8q_k/2^k$.
Equation (1) yields
$$
P_k-\frac{9}{4\cdot 2^k}\le V<P_k+\frac8{2^k},
\qquad |P_k-V|<8\cdot 2^{-k}.
$$
Thus $p+3$ digits suffice for absolute error strictly below $2^{-p}$.
At the same grid level one may extract a successful selection and walk
yielding an ordinary continuous passage of volume $a_{n_k}/(n_k+4)^3$,
within $9/(4\cdot 2^k)$ of the supremum. The partial sum itself need not
be a passing volume.

This is a signed representation. It does not decide a tie for the usual
unsigned binary expansion. The subset sums start at $n=32$ and are much
too large for practical numerical evaluation. Use the
[geometric enclosure](../README.md#numerical-bounds) for numerical bounds.

## Verification

From the repository root with the [pinned prerequisites](REMOTE_LEAN.md#reproduce-the-proof):

```sh
python3 results/orourke-3d-sofa/verify.py
```

The additional theorems are `arithmetic_count`, `digit_range`, `expansion`,
`binary_lub` and `binary_error` in `OrourkeSofa.Remote.Arithmetic`.
They use the full subset sum, independent of the proof of the height
word reduction and of any numerical counts except the proved base case.

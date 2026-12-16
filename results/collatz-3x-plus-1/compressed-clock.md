# Exact Collatz clocks from a compressed binary numerator

16 December 2026 · Finite theorem

Take a positive odd integer $B$, a binary string for $A\ge B$ with
no leading zeroes, and $M\ge0$. The string may be given by a binary
straight-line program. Its terminals are the bits 0 and 1. Each new
node concatenates two earlier nodes, which may coincide. A root
represents $A$ in the usual order with the high bit first. Put

$$
 x=\lfloor A/B\rfloor,\qquad n=\operatorname{bitlength}(x).
$$

**Theorem.** In time polynomial in the number $g$ of grammar nodes,
the bit length of $B$ and the **value** of $M$, one can decide whether
$x$ first reaches 1 using at most $M$ odd inputs. On success the
algorithm gives the exact ordinary time, the shortcut time and the odd
count. It verifies the count bound on the compressed data. No promise
about the orbit is needed. The expanded numerator may have exponentially
many bits in $g$.

This is an output-sensitive algorithm on every successful input.
Try $M=0,1,2,4,\ldots$ and stop at the first positive answer. The
cost through success is polynomial in $g$, the divisor length and
the actual odd count plus one. A finite negative answer excludes
only the counts through the supplied bound. The method gives no
general termination theorem for the unbounded search.

[Program](verify_compressed_clock.py) · [Tests](test_compressed_clock.py) ·
[Lean](../../ConjectureLab/CollatzCompressedScan.lean) ·
[Prefix-only version with a promise](odd-budget.md)

## 1. The carry

Use $T(2v)=v,\ T(2v+1)=3v+2$ and write $y_i=T^i x$. Let $a_i$
count odd inputs among $y_0,\ldots,y_{i-1}$. In $n-1$ shortcuts the
trajectory cannot pass its first hit of 1 since $2^i y_i\ge x$.
We will process just the low $n-1$ bits of the **numerator**. Put

$$
 c=3^M,\quad L=Bc,\quad A_i=\lfloor A/2^i\rfloor,\quad
 b_i=A_i\bmod 2,\quad K_a=B3^{M-a}.
$$

The shifted carry $r_i$ has the invariant

$$
 r_i+cA_i=K_{a_i}y_i+L,\qquad 0\le r_i<3L .                     \tag{1}
$$

Start at $r_0=c\big(B-(A\bmod B)\big)$.
The factor $K_{a_i}$ is odd. Hence $y_i$ has the parity of
$r_i+cb_i+L$. On an even input keep the count and set

$$
 r_{i+1}=(r_i+cb_i+L)/2 .
$$

On an odd input at count $M$ report the first excess. Otherwise
increment $a=a_i$ to $a+1$ and set

$$
 r_{i+1}=(r_i+cb_i+L+K_{a+1})/2 .                              \tag{2}
$$

Both divisions are exact. Substituting $A_i=b_i+2A_{i+1}$ into
(1) proves the invariant by the two shortcut equations. Since
$c,K_{a+1}\le L$, the numerator in either update is below $6L$.

In particular the coefficient $c$ is **fixed** across all counts
up to the cap. A single table suffices for the entire scan.

## 2. A single pair summarizes a long block

For a block of $s$ digits with binary value $w<2^s$, define a partial
map from $r$ to $u$ by

$$
 0\le r,u<3L,\qquad r+cw+(2^s-1)L=2^s u .                      \tag{3}
$$

The map succeeds exactly when all $s$ shortcut inputs are even.
Indeed writing $A_i=w+2^s A_{i+s}$ in (1) shows divisibility in (3)
is equivalent to $2^s\mid K_{a_i} y_i$, hence to $2^s\mid y_i$.
When the quotient is integral it belongs to the stated range by
$c\le L$ and $w<2^s$. It is exactly the new carry.

At a concatenation with low child $(s,w)$ and high child $(t,v)$,
the map for $(s+t,w+2^s v)$ is the composition of their maps, low
child first. This follows by splitting the right shifts in (3).
In particular an empty child map forces an empty parent map.

Put $h=\lceil\log_2(3L)\rceil$. For $s\ge h$, (3) forces $r$ into
one residue class modulo $2^s$, so there is at most one possible
$r$ in the entire carry range. Both input and output are then fixed.
For $s<h$ retain the literal value of the block. These are all the
summaries required. The following rules construct them in grammar
order.

* For two short children combine their values. If the parent has
  reached length $h$, try $r=(L-cw_{\rm parent})\bmod 2^{s+t}$
  and use (3) if $r<3L$.
* A long low child supplies the only possible input and an intermediate
  carry. Apply the high child's map to that carry.
* If only the high child is long with requisite incoming carry $p$,
  solve the low child's equation backwards. The only possible initial
  carry is $L+2^s(p-L)-cw$. Check it lies in $[0,3L)$.

In the first rule $s+t<2h$. In the third $s<h$. Thus the shifts
used by the table never grow with an expanded long block. The length
of a node is stored separately as an ordinary binary integer.

## 3. Traversal and first visit

If $m$ and $b$ are the binary lengths of $A$ and $B$, then

$$
 H=n-1=m-b-\mathbf1_{\{\lfloor A/2^{m-b}\rfloor<B\}}.
$$

Read the first $b$ or $b+1$ numerator digits to get $H$ and $A_H$.
The remainder in the initialization is also available from the
grammar. Store $2^s\bmod B$ and $w\bmod B$ at each node and use
the concatenation identity.

Visit the low $H$ digits starting from the right. Whenever a node
fits in the remaining interval and its map accepts the incoming
carry, take the whole node in one operation. Otherwise visit its
low child and then its high child, stopping exactly at $H$. A failed
map on a single bit forces the odd rule (2) or an excess at that
position. An excess excludes arrival under the cap. On completion
read off

$$
 y_H=(r_H-L+c A_H)/K_{a_H}.
$$

The [offset bound](odd-budget.md) gives $0<y_H<3^{M+1}$.
Test $y_H$ by a [marked block](marked-jump.md) for
$3M+1-a_H$ ordinary steps. A first visit there at $(k,d')$ with
$a_H+d'\le M$ gives the exact answer

$$
              t=H+k,\qquad d=a_H+d',\qquad D=t+d .              \tag{4}
$$

Conversely every arrival under the cap is found by this test, by
[Odd budget §1](odd-budget.md). In particular $H=0$ is allowed.

**Cost.** Write $D_g$ for the maximum depth of a grammar node and
$J$ for the maximum bit length of any node length. Both are at most
$g+1$. At most $M+1$ failed single-bit maps are processed before
the scan stops. Every expanded internal occurrence is an ancestor
of such a bit or contains the final boundary. Otherwise the whole
occurrence had only even inputs and its map would have succeeded.
This also holds if the traversal stops at an excess. Thus
$O(1+(M+2)D_g)$ occurrences are visited, counting their siblings.
Reading the leading digits takes $O((b+1)(D_g+1))$ further visits
in a simple traversal. All other table work uses $O(g)$ operations
on $O(h+J)$-bit integers, with $h=O(M+b+1)$. Even schoolbook
arithmetic gives polynomial cost, as does the small final test.
For a balanced representation of a repeated block, $D_g$ depends
logarithmically on the number of copies. No table indexed by the
$3L$ possible carries is built.

## 4. Two examples

The first command takes the quotient by three of 41 followed by
$K=2^{160}+1$ binary zeroes. The second uses $2^{160}$ copies
of the two-bit word $10$.

~~~sh
python3.13 -B verify_compressed_clock.py 101001 0^1461501637330902918203684832716283019655932542977 --divisor 3 --budget 41
python3.13 -B verify_compressed_clock.py 10^1461501637330902918203684832716283019655932542976 --budget 1
python3.13 -B -m unittest -v test_compressed_clock
~~~

| Numerator and divisor | Nodes | Input length | Odd count | Ordinary time |
|---|---:|---:|---:|---:|
| $41\cdot 2^K$, $B=3$ | 169 | $K+4$ | 41 | $K+110$ |
| $(10)^j$ in binary, $B=1$, $j=2^{160}$ | 163 | $2j$ | 1 | $2j+2$ |

For every positive odd $K$, $41\cdot2^K\equiv1\bmod3$, so
$3x+1=41\cdot2^K$. The first $K$ shortcuts have one odd input
and end at 41, the state after one shortcut from 27. This gives
$t=K+69$ and $d=41$. At $H=K+3$ the state is 47, with odd inputs
at precisely $0,K,K+2$. Changing the first command to `--budget 40`
excludes a hit within that budget after the small final test.
At `--budget 2` the carry scan already stops at position $K+2$.

For $j\ge2$, the second input is $2(4^j-1)/3$. One halving and
one odd shortcut give $2^{2j-1}$. The implementation uses no formula
specific to either family. The tests also use a number of odd runs
that grows without bound, by encoding the numerator
$4^j(2^v-1)+3^j$ with divisor $3^j$ from [Odd budget §7](odd-budget.md).

## 5. Formal scope

* [Link](../../ConjectureLab/CollatzCompressedLink.lean) proves
  uniqueness for long blocks and the exact composition equivalence
  `link_iff`.
* [Carry](../../ConjectureLab/CollatzCompressedCarry.lean) proves
  initialization, the carry invariant, the all-even test in both
  directions, and the odd update.
* [Scan](../../ConjectureLab/CollatzCompressedScan.lean) defines an
  arithmetic certificate and proves its soundness and completeness,
  including `reading_iff`, `none_iff` and `answer_iff`. An arbitrary
  number of consecutive even steps is allowed in one certificate rule.
* [Example](../../ConjectureLab/CollatzCompressedExample.lean) proves
  the first family for all odd shifts and the ordinary time
  $2^{160}+111$ at the specified shift without expanding the integer.

The traversal code, its complexity estimate and the parsing of binary
expressions are outside these Lean proofs. For a literal uncompressed
integer the size of a straightforward grammar is linear in the input
length. The benefit is greatest for succinct input and sparse odd
positions. Reading an ordinary binary input in full can still be
necessary, as [the probe bounds](odd-budget-probes.md) illustrate.

## 6. A converse for the representation

Every start that first arrives in $t$ shortcuts with $d$ odd inputs
admits such a description with divisor of $O(d+1)$ bits and
$$
                g=O\big(1+d^2+(d+1)\log(t+2)\big).
$$
The numerator can be chosen so division has zero remainder. This
existence statement uses the successful word and gives no procedure
for discovering its parameters from an arbitrary succinct input.

Indeed take $B=3^d$ and $A=2^t-w=3^d x$, where the
[positions identity](positions.md) writes $w$ as a sum of $d$ shifted
powers $3^j$ with $0\le j<d$. Ordinary binary addition never increases
the total number of ones. Hence the binary weight of $w$ is at most
$\sum_{j<d}(2j+1)=d^2$. More usefully, with
$L=\operatorname{bitlength}(3^d)$ the integer $w$ has at most $2d$
nonzero base-$2^L$ digits by [the occupied-digit bound](offset-graph.md)
and [its Lean proof](../../ConjectureLab/CollatzOffsetDigits.lean).
This second bound controls the number of addresses to store.

If $w>0$, the $t$-bit string for $A$ with possible leading zeroes is
the bitwise complement of $w-1$. Subtracting one changes the lowest
nonzero digit and fills all lower zero digits with ones. After
complementation there are $O(d)$ literal blocks of length at most $L$
and $O(d+1)$ constant runs, allowing for a partial top digit. Trim
leading zeroes. Each literal block takes $O(L)$ nodes, each run
$O(1+\log(t+2))$ by doubling and concatenating. If $w=0$ then $d=0$
and $A=2^t$ has the same bound. This proves the claim.

Even the literal-block term can be reduced to
$O(1+d^2/\log(d+2))$ by making a shared dictionary of all strings
of lengths up to $\max(1,\lfloor\log_2(d+1)\rfloor)$. Construct each
by appending a bit to its prefix and concatenate dictionary entries
to form the blocks. If addresses and a sparse numerator are already
available, [the one-product test](offset-graph.md) gives another
way to handle long binary gaps.

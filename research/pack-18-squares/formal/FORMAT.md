# Reading a certificate

The proof of a class is independent of the numbering in the search program.
[OrbitData](../../../ConjectureLab/Pack18/OrbitData.lean) fixes the 187 triples
of unused marks. [PartitionData](../../../ConjectureLab/Pack18/PartitionData.lean)
fixes the ordered list of regions within each class. Both indices start at zero.

## Plans

Each entry of [plan.json](plan.json) has the form

```text
[region_indices, recipe, parent_or_null, sparse]
```

The recipe contains the following fields, in order.

| Field | Meaning |
| --- | --- |
| Class | Index in the list of representatives |
| First region | First member of the group, also used in the module name |
| Mask | Hexadecimal integer, bit i requires a tile assigned to mark i |
| Initial grid | Number of closed intervals of the half-angle parameter at the start |
| Final grid | Maximum number of intervals after successive doublings |
| Early rounds | Search limit at each intermediate resolution |
| Final rounds | Search limit at the final resolution |
| Tolerance | Heuristic threshold for proposing further cuts |
| Cuts | Flat list of triples restricting tile centres and orientations |
| Optional guard | Symmetry, row marks at the two ends, two middle marks, and either `chord` or `faces` |

The mask recipes in [masks.json](masks.json) use only the grid sizes, round
limits, and tolerance. The key gives the mask. A [seed](seeds.json) has a
mask, the same five search settings, and its own cuts. A branch starts with
the seed's final rows. The theorem `Cells.inheritRow` requires equality of
masks and a proof that the branch cuts imply the seed cuts. The `sparse`
flag selects the representation of rows. Both representations have the
same geometric meaning.

A cut triple is `[mark, code, n]`. Its interpretation is given below.

| Code | Constraint |
| ---: | --- |
| 0 | $x \le n/10^6$ |
| 1 | $x \ge n/10^6$ |
| 2 | $y \le n/10^6$ |
| 3 | $y \ge n/10^6$ |
| 4 | $t \le n/128$ |
| 5 | $t \ge n/128$ |

The parameter $t$ represents the unit vector
$((1-t^2)/(1+t^2),2t/(1+t^2))$. A region may use a different denominator
in the Lean partition. The check in `Guard.leaf` compares the rational
thresholds and proves that all required cuts follow from that region.

## Trace data

[emit.py](emit.py) writes a sequence of unsigned integers. Each integer is
preceded by one byte giving its byte length, followed by that many bytes in
little-endian order. Zero may have length zero. Each variable-length list
starts with its number of elements.

The header contains a mask, a list of cut triples, the initial grid size and
a proposed empty mark plus one. Zero in the last field means that the trace
ends in enclosures or provides rows for other traces. A list of events follows.

| Tag | Data and effect |
| --- | --- |
| 0 | Empty job list. Double the grid, splitting every interval into closed halves. |
| 1 | One job. Apply the local inequalities of the specified mark. |
| $m+2$ | Column length, two columns of that length, and the jobs using mark $m$ as a source. Both columns are checked against the current source polygons. |

Each job gives the mark to update and a list of edits. An edit selects an
angular interval and lists integer instructions. The first fields encode
the rule, its argument, the first affected vertex and the number removed.
A proposed new halfplane is included when needed. The fields for the
halfplane coefficients are unsigned translations of signed integers.
[Poly](../../../ConjectureLab/Pack18/Poly.lean) defines the operations
and [Step](../../../ConjectureLab/Pack18/Step.lean) proves preservation of
all admissible real poses. Empty-cell claims require a proof that no pose
survives. A tag or a mark number alone cannot close a case.

## Following one proof

In [Leaf53_14](../../../ConjectureLab/Pack18/Verified/Leaf53_14.lean),
the command `#corners18` starts from
[Seed53Low](../../../ConjectureLab/Pack18/Verified/Seed53Low.lean).
The command builds the proofs of the enclosures for the indicated marks.
The theorem `ready` links them to a specific geometric witness, and
`checked` proves the interval inequalities by kernel reduction. The theorem
`done` applies the witness to the actual region. In
[Class53](../../../ConjectureLab/Pack18/Verified/Class53.lean) this theorem
is one entry of `CheckedLeaves`.

[Leaf53_1](../../../ConjectureLab/Pack18/Verified/Leaf53_1.lean) illustrates
a different route. The contradiction from a single trace is applied to four
regions. The required implications between cuts are proved at each use.

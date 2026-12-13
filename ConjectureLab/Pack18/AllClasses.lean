module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Maskfff00
public import ConjectureLab.Pack18.Verified.Mask1ffe00
public import ConjectureLab.Pack18.Verified.Mask1dfd2a
public import ConjectureLab.Pack18.Verified.Mask1aefda
public import ConjectureLab.Pack18.Verified.Mask1bfde2
public import ConjectureLab.Pack18.Verified.Mask1adf7c
public import ConjectureLab.Pack18.Verified.Mask15bfaf
public import ConjectureLab.Pack18.Verified.Mask167dfe
public import ConjectureLab.Pack18.Verified.Mask1df6de
public import ConjectureLab.Pack18.Verified.Mask1effe2
public import ConjectureLab.Pack18.Verified.Maskffdf8
public import ConjectureLab.Pack18.Verified.Mask1cb7fb
public import ConjectureLab.Pack18.Verified.Mask1fbf6a
public import ConjectureLab.Pack18.Verified.Mask1fdfd4
public import ConjectureLab.Pack18.Verified.Mask1ebfdb
public import ConjectureLab.Pack18.Verified.Mask1ef7fa
public import ConjectureLab.Pack18.Verified.Mask1effba
public import ConjectureLab.Pack18.Verified.Mask1f7fce
public import ConjectureLab.Pack18.Verified.Mask1fbff4
public import ConjectureLab.Pack18.Verified.Mask1fdfbc
public import ConjectureLab.Pack18.Verified.Mask1fe7f6
public import ConjectureLab.Pack18.Verified.Mask1ff7bc
public import ConjectureLab.Pack18.Verified.Mask1ffcbe
public import ConjectureLab.Pack18.Verified.Mask1bfbfe
public import ConjectureLab.Pack18.Verified.Mask1dfbfe
public import ConjectureLab.Pack18.Verified.Mask1effaf
public import ConjectureLab.Pack18.Verified.Mask1f77fe
public import ConjectureLab.Pack18.Verified.Mask1f7bfe
public import ConjectureLab.Pack18.Verified.Mask1fb7fe
public import ConjectureLab.Pack18.Verified.Mask1fbfde
public import ConjectureLab.Pack18.Verified.Mask1ff3fb
public import ConjectureLab.Pack18.Verified.Mask1ff3fe
public import ConjectureLab.Pack18.Verified.Mask1ff5bf
public import ConjectureLab.Pack18.Verified.Mask1ff5fe
public import ConjectureLab.Pack18.Verified.Mask1ff7af
public import ConjectureLab.Pack18.Verified.Mask1ff9fe
public import ConjectureLab.Pack18.Verified.Mask1ffbaf
public import ConjectureLab.Pack18.Verified.Mask1ffbbb
public import ConjectureLab.Pack18.Verified.Mask1ffbbe
public import ConjectureLab.Pack18.Verified.Mask1ffbdb
public import ConjectureLab.Pack18.Verified.Mask1ffbeb
public import ConjectureLab.Pack18.Verified.Mask1ffbee
public import ConjectureLab.Pack18.Verified.Mask1ffbf3
public import ConjectureLab.Pack18.Verified.Mask1ffbfa
public import ConjectureLab.Pack18.Verified.Mask1ffbfc
public import ConjectureLab.Pack18.Verified.Class0
public import ConjectureLab.Pack18.Verified.Class8
public import ConjectureLab.Pack18.Verified.Class22
public import ConjectureLab.Pack18.Verified.Class53
public import ConjectureLab.Pack18.Verified.Class54
public import ConjectureLab.Pack18.Verified.Class55
public import ConjectureLab.Pack18.Verified.Class82
public import ConjectureLab.Pack18.Verified.Class85
public import ConjectureLab.Pack18.Verified.Class86
public import ConjectureLab.Pack18.Verified.Class92
public import ConjectureLab.Pack18.Verified.Class100
public import ConjectureLab.Pack18.Verified.Class115
public import ConjectureLab.Pack18.Verified.Class130
public import ConjectureLab.Pack18.Verified.Class132
public import ConjectureLab.Pack18.Verified.Class133
public import ConjectureLab.Pack18.Verified.Class137
public import ConjectureLab.Pack18.Verified.Class139
public import ConjectureLab.Pack18.Verified.Class143

/-! # Exhaustion of the canonical classes
169 classes are excluded by common subsets of the rack.
The other 18 use all 250 entries in their region lists.
The final coverage computation is checked by kernel reduction.
-/
@[expose] public section
namespace ConjectureLab.Pack18
open Verified

private def families : List Block := [
  ⟨imagesfff00.map Prod.fst, coveredfff00⟩,
  ⟨images1ffe00.map Prod.fst, covered1ffe00⟩,
  ⟨images1dfd2a.map Prod.fst, covered1dfd2a⟩,
  ⟨images1aefda.map Prod.fst, covered1aefda⟩,
  ⟨images1bfde2.map Prod.fst, covered1bfde2⟩,
  ⟨images1adf7c.map Prod.fst, covered1adf7c⟩,
  ⟨images15bfaf.map Prod.fst, covered15bfaf⟩,
  ⟨images167dfe.map Prod.fst, covered167dfe⟩,
  ⟨images1df6de.map Prod.fst, covered1df6de⟩,
  ⟨images1effe2.map Prod.fst, covered1effe2⟩,
  ⟨imagesffdf8.map Prod.fst, coveredffdf8⟩,
  ⟨images1cb7fb.map Prod.fst, covered1cb7fb⟩,
  ⟨images1fbf6a.map Prod.fst, covered1fbf6a⟩,
  ⟨images1fdfd4.map Prod.fst, covered1fdfd4⟩,
  ⟨images1ebfdb.map Prod.fst, covered1ebfdb⟩,
  ⟨images1ef7fa.map Prod.fst, covered1ef7fa⟩,
  ⟨images1effba.map Prod.fst, covered1effba⟩,
  ⟨images1f7fce.map Prod.fst, covered1f7fce⟩,
  ⟨images1fbff4.map Prod.fst, covered1fbff4⟩,
  ⟨images1fdfbc.map Prod.fst, covered1fdfbc⟩,
  ⟨images1fe7f6.map Prod.fst, covered1fe7f6⟩,
  ⟨images1ff7bc.map Prod.fst, covered1ff7bc⟩,
  ⟨images1ffcbe.map Prod.fst, covered1ffcbe⟩,
  ⟨images1bfbfe.map Prod.fst, covered1bfbfe⟩,
  ⟨images1dfbfe.map Prod.fst, covered1dfbfe⟩,
  ⟨images1effaf.map Prod.fst, covered1effaf⟩,
  ⟨images1f77fe.map Prod.fst, covered1f77fe⟩,
  ⟨images1f7bfe.map Prod.fst, covered1f7bfe⟩,
  ⟨images1fb7fe.map Prod.fst, covered1fb7fe⟩,
  ⟨images1fbfde.map Prod.fst, covered1fbfde⟩,
  ⟨images1ff3fb.map Prod.fst, covered1ff3fb⟩,
  ⟨images1ff3fe.map Prod.fst, covered1ff3fe⟩,
  ⟨images1ff5bf.map Prod.fst, covered1ff5bf⟩,
  ⟨images1ff5fe.map Prod.fst, covered1ff5fe⟩,
  ⟨images1ff7af.map Prod.fst, covered1ff7af⟩,
  ⟨images1ff9fe.map Prod.fst, covered1ff9fe⟩,
  ⟨images1ffbaf.map Prod.fst, covered1ffbaf⟩,
  ⟨images1ffbbb.map Prod.fst, covered1ffbbb⟩,
  ⟨images1ffbbe.map Prod.fst, covered1ffbbe⟩,
  ⟨images1ffbdb.map Prod.fst, covered1ffbdb⟩,
  ⟨images1ffbeb.map Prod.fst, covered1ffbeb⟩,
  ⟨images1ffbee.map Prod.fst, covered1ffbee⟩,
  ⟨images1ffbf3.map Prod.fst, covered1ffbf3⟩,
  ⟨images1ffbfa.map Prod.fst, covered1ffbfa⟩,
  ⟨images1ffbfc.map Prod.fst, covered1ffbfc⟩,
  Block.one 0 excluded0,
  Block.one 8 excluded8,
  Block.one 22 excluded22,
  Block.one 53 excluded53,
  Block.one 54 excluded54,
  Block.one 55 excluded55,
  Block.one 82 excluded82,
  Block.one 85 excluded85,
  Block.one 86 excluded86,
  Block.one 92 excluded92,
  Block.one 100 excluded100,
  Block.one 115 excluded115,
  Block.one 130 excluded130,
  Block.one 132 excluded132,
  Block.one 133 excluded133,
  Block.one 137 excluded137,
  Block.one 139 excluded139,
  Block.one 143 excluded143]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem all_exclusions : ∀ i, Excluded i :=
  Block.complete (all:=families) (by decide +kernel)

theorem all_terminals (i : ClassId) (cs : Region) : Terminal i cs :=
  fun L p large small h _ => all_exclusions i L p large small h

end ConjectureLab.Pack18

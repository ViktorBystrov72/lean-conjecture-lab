module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf132_0
public import ConjectureLab.Pack18.Verified.Leaf132_1

/-! All 2 terminal regions of class 132. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded132 : Excluded 132 :=
  checked_class (i:=132) (n:=2)
    ⟨⟨trivial,
      Leaf132_0.done⟩,
      Leaf132_1.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

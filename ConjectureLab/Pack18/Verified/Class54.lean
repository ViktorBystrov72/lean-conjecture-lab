module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf54_0
public import ConjectureLab.Pack18.Verified.Leaf54_1

/-! All 2 terminal regions of class 54. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded54 : Excluded 54 :=
  checked_class (i:=54) (n:=2)
    ⟨⟨trivial,
      Leaf54_0.done⟩,
      Leaf54_1.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

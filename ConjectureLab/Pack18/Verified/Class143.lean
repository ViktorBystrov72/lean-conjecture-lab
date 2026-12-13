module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf143_0
public import ConjectureLab.Pack18.Verified.Leaf143_1

/-! All 2 terminal regions of class 143. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded143 : Excluded 143 :=
  checked_class (i:=143) (n:=2)
    ⟨⟨trivial,
      Leaf143_0.done⟩,
      Leaf143_1.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

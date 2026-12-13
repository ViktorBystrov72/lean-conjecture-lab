module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf130_0
public import ConjectureLab.Pack18.Verified.Leaf130_1

/-! All 2 terminal regions of class 130. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded130 : Excluded 130 :=
  checked_class (i:=130) (n:=2)
    ⟨⟨trivial,
      Leaf130_0.done⟩,
      Leaf130_1.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

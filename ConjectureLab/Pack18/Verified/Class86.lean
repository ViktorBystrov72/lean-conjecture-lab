module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf86_0
public import ConjectureLab.Pack18.Verified.Leaf86_1

/-! All 2 terminal regions of class 86. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded86 : Excluded 86 :=
  checked_class (i:=86) (n:=2)
    ⟨⟨trivial,
      Leaf86_0.done⟩,
      Leaf86_1.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

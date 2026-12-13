module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf22_0
public import ConjectureLab.Pack18.Verified.Leaf22_1

/-! All 2 terminal regions of class 22. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded22 : Excluded 22 :=
  checked_class (i:=22) (n:=2)
    ⟨⟨trivial,
      Leaf22_0.done⟩,
      Leaf22_1.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

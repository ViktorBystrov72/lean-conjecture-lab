module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf100_0
public import ConjectureLab.Pack18.Verified.Leaf100_1
public import ConjectureLab.Pack18.Verified.Leaf100_2

/-! All 3 terminal regions of class 100. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded100 : Excluded 100 :=
  checked_class (i:=100) (n:=3)
    ⟨⟨⟨trivial,
      Leaf100_0.done⟩,
      Leaf100_1.done⟩,
      Leaf100_2.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

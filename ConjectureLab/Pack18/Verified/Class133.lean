module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf133_0
public import ConjectureLab.Pack18.Verified.Leaf133_1
public import ConjectureLab.Pack18.Verified.Leaf133_2
public import ConjectureLab.Pack18.Verified.Leaf133_3

/-! All 4 terminal regions of class 133. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded133 : Excluded 133 :=
  checked_class (i:=133) (n:=4)
    ⟨⟨⟨⟨trivial,
      Leaf133_0.done⟩,
      Leaf133_1.done⟩,
      Leaf133_2.done⟩,
      Leaf133_3.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

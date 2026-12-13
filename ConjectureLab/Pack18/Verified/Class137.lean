module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf137_0
public import ConjectureLab.Pack18.Verified.Leaf137_1
public import ConjectureLab.Pack18.Verified.Leaf137_2
public import ConjectureLab.Pack18.Verified.Leaf137_3
public import ConjectureLab.Pack18.Verified.Leaf137_4
public import ConjectureLab.Pack18.Verified.Leaf137_5

/-! All 6 terminal regions of class 137. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded137 : Excluded 137 :=
  checked_class (i:=137) (n:=6)
    ⟨⟨⟨⟨⟨⟨trivial,
      Leaf137_0.done⟩,
      Leaf137_1.done⟩,
      Leaf137_2.done⟩,
      Leaf137_3.done⟩,
      Leaf137_4.done⟩,
      Leaf137_5.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

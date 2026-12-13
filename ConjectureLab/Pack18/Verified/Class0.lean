module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf0_0
public import ConjectureLab.Pack18.Verified.Leaf0_1
public import ConjectureLab.Pack18.Verified.Leaf0_2
public import ConjectureLab.Pack18.Verified.Leaf0_3
public import ConjectureLab.Pack18.Verified.Leaf0_4
public import ConjectureLab.Pack18.Verified.Leaf0_5
public import ConjectureLab.Pack18.Verified.Leaf0_6
public import ConjectureLab.Pack18.Verified.Leaf0_7

/-! All 8 terminal regions of class 0. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded0 : Excluded 0 :=
  checked_class (i:=0) (n:=8)
    ⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      Leaf0_0.done⟩,
      Leaf0_1.done⟩,
      Leaf0_2.done⟩,
      Leaf0_3.done⟩,
      Leaf0_4.done⟩,
      Leaf0_5.done⟩,
      Leaf0_6.done⟩,
      Leaf0_7.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

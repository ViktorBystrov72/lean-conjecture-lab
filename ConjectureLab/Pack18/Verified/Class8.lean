module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf8_0
public import ConjectureLab.Pack18.Verified.Leaf8_1
public import ConjectureLab.Pack18.Verified.Leaf8_2
public import ConjectureLab.Pack18.Verified.Leaf8_3
public import ConjectureLab.Pack18.Verified.Leaf8_4
public import ConjectureLab.Pack18.Verified.Leaf8_5
public import ConjectureLab.Pack18.Verified.Leaf8_6

/-! All 7 terminal regions of class 8. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded8 : Excluded 8 :=
  checked_class (i:=8) (n:=7)
    ⟨⟨⟨⟨⟨⟨⟨trivial,
      Leaf8_0.done⟩,
      Leaf8_1.done⟩,
      Leaf8_2.done⟩,
      Leaf8_3.done⟩,
      Leaf8_4.done⟩,
      Leaf8_5.done⟩,
      Leaf8_6.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

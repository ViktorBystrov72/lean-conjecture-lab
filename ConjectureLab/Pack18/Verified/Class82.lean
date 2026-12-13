module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf82_0
public import ConjectureLab.Pack18.Verified.Leaf82_1
public import ConjectureLab.Pack18.Verified.Leaf82_2
public import ConjectureLab.Pack18.Verified.Leaf82_3
public import ConjectureLab.Pack18.Verified.Leaf82_4
public import ConjectureLab.Pack18.Verified.Leaf82_5
public import ConjectureLab.Pack18.Verified.Leaf82_6
public import ConjectureLab.Pack18.Verified.Leaf82_7
public import ConjectureLab.Pack18.Verified.Leaf82_8
public import ConjectureLab.Pack18.Verified.Leaf82_9
public import ConjectureLab.Pack18.Verified.Leaf82_11
public import ConjectureLab.Pack18.Verified.Leaf82_12
public import ConjectureLab.Pack18.Verified.Leaf82_13
public import ConjectureLab.Pack18.Verified.Leaf82_14
public import ConjectureLab.Pack18.Verified.Leaf82_15
public import ConjectureLab.Pack18.Verified.Leaf82_16
public import ConjectureLab.Pack18.Verified.Leaf82_17
public import ConjectureLab.Pack18.Verified.Leaf82_18
public import ConjectureLab.Pack18.Verified.Leaf82_19

/-! All 20 terminal regions of class 82. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded82 : Excluded 82 :=
  checked_class (i:=82) (n:=20)
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      Leaf82_0.done⟩,
      Leaf82_1.done⟩,
      Leaf82_2.done⟩,
      Leaf82_3.done⟩,
      Leaf82_4.done⟩,
      Leaf82_5.done⟩,
      Leaf82_6.done⟩,
      Leaf82_7.done⟩,
      Leaf82_8.done⟩,
      Leaf82_9.done⟩,
      Leaf82_7.done10⟩,
      Leaf82_11.done⟩,
      Leaf82_12.done⟩,
      Leaf82_13.done⟩,
      Leaf82_14.done⟩,
      Leaf82_15.done⟩,
      Leaf82_16.done⟩,
      Leaf82_17.done⟩,
      Leaf82_18.done⟩,
      Leaf82_19.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

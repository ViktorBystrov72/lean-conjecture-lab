module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf85_0
public import ConjectureLab.Pack18.Verified.Leaf85_1
public import ConjectureLab.Pack18.Verified.Leaf85_2
public import ConjectureLab.Pack18.Verified.Leaf85_3
public import ConjectureLab.Pack18.Verified.Leaf85_4
public import ConjectureLab.Pack18.Verified.Leaf85_5
public import ConjectureLab.Pack18.Verified.Leaf85_6
public import ConjectureLab.Pack18.Verified.Leaf85_7
public import ConjectureLab.Pack18.Verified.Leaf85_8
public import ConjectureLab.Pack18.Verified.Leaf85_9
public import ConjectureLab.Pack18.Verified.Leaf85_10
public import ConjectureLab.Pack18.Verified.Leaf85_11
public import ConjectureLab.Pack18.Verified.Leaf85_12
public import ConjectureLab.Pack18.Verified.Leaf85_13
public import ConjectureLab.Pack18.Verified.Leaf85_14
public import ConjectureLab.Pack18.Verified.Leaf85_15
public import ConjectureLab.Pack18.Verified.Leaf85_16

/-! All 17 terminal regions of class 85. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded85 : Excluded 85 :=
  checked_class (i:=85) (n:=17)
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      Leaf85_0.done⟩,
      Leaf85_1.done⟩,
      Leaf85_2.done⟩,
      Leaf85_3.done⟩,
      Leaf85_4.done⟩,
      Leaf85_5.done⟩,
      Leaf85_6.done⟩,
      Leaf85_7.done⟩,
      Leaf85_8.done⟩,
      Leaf85_9.done⟩,
      Leaf85_10.done⟩,
      Leaf85_11.done⟩,
      Leaf85_12.done⟩,
      Leaf85_13.done⟩,
      Leaf85_14.done⟩,
      Leaf85_15.done⟩,
      Leaf85_16.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

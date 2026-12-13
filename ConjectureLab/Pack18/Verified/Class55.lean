module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf55_0
public import ConjectureLab.Pack18.Verified.Leaf55_1
public import ConjectureLab.Pack18.Verified.Leaf55_2
public import ConjectureLab.Pack18.Verified.Leaf55_3
public import ConjectureLab.Pack18.Verified.Leaf55_4
public import ConjectureLab.Pack18.Verified.Leaf55_5
public import ConjectureLab.Pack18.Verified.Leaf55_6
public import ConjectureLab.Pack18.Verified.Leaf55_7
public import ConjectureLab.Pack18.Verified.Leaf55_8
public import ConjectureLab.Pack18.Verified.Leaf55_9
public import ConjectureLab.Pack18.Verified.Leaf55_10
public import ConjectureLab.Pack18.Verified.Leaf55_11
public import ConjectureLab.Pack18.Verified.Leaf55_12
public import ConjectureLab.Pack18.Verified.Leaf55_13
public import ConjectureLab.Pack18.Verified.Leaf55_14

/-! All 15 terminal regions of class 55. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded55 : Excluded 55 :=
  checked_class (i:=55) (n:=15)
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      Leaf55_0.done⟩,
      Leaf55_1.done⟩,
      Leaf55_2.done⟩,
      Leaf55_3.done⟩,
      Leaf55_4.done⟩,
      Leaf55_5.done⟩,
      Leaf55_6.done⟩,
      Leaf55_7.done⟩,
      Leaf55_8.done⟩,
      Leaf55_9.done⟩,
      Leaf55_10.done⟩,
      Leaf55_11.done⟩,
      Leaf55_12.done⟩,
      Leaf55_13.done⟩,
      Leaf55_14.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

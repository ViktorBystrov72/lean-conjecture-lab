module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf115_0
public import ConjectureLab.Pack18.Verified.Leaf115_1
public import ConjectureLab.Pack18.Verified.Leaf115_2
public import ConjectureLab.Pack18.Verified.Leaf115_3
public import ConjectureLab.Pack18.Verified.Leaf115_4
public import ConjectureLab.Pack18.Verified.Leaf115_5
public import ConjectureLab.Pack18.Verified.Leaf115_6
public import ConjectureLab.Pack18.Verified.Leaf115_7
public import ConjectureLab.Pack18.Verified.Leaf115_8
public import ConjectureLab.Pack18.Verified.Leaf115_9
public import ConjectureLab.Pack18.Verified.Leaf115_10
public import ConjectureLab.Pack18.Verified.Leaf115_11
public import ConjectureLab.Pack18.Verified.Leaf115_12
public import ConjectureLab.Pack18.Verified.Leaf115_13
public import ConjectureLab.Pack18.Verified.Leaf115_14
public import ConjectureLab.Pack18.Verified.Leaf115_15
public import ConjectureLab.Pack18.Verified.Leaf115_16
public import ConjectureLab.Pack18.Verified.Leaf115_17
public import ConjectureLab.Pack18.Verified.Leaf115_18

/-! All 19 terminal regions of class 115. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded115 : Excluded 115 :=
  checked_class (i:=115) (n:=19)
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      Leaf115_0.done⟩,
      Leaf115_1.done⟩,
      Leaf115_2.done⟩,
      Leaf115_3.done⟩,
      Leaf115_4.done⟩,
      Leaf115_5.done⟩,
      Leaf115_6.done⟩,
      Leaf115_7.done⟩,
      Leaf115_8.done⟩,
      Leaf115_9.done⟩,
      Leaf115_10.done⟩,
      Leaf115_11.done⟩,
      Leaf115_12.done⟩,
      Leaf115_13.done⟩,
      Leaf115_14.done⟩,
      Leaf115_15.done⟩,
      Leaf115_16.done⟩,
      Leaf115_17.done⟩,
      Leaf115_18.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

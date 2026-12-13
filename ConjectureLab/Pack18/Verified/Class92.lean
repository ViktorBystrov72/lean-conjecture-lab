module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf92_0
public import ConjectureLab.Pack18.Verified.Leaf92_1
public import ConjectureLab.Pack18.Verified.Leaf92_2
public import ConjectureLab.Pack18.Verified.Leaf92_3
public import ConjectureLab.Pack18.Verified.Leaf92_4
public import ConjectureLab.Pack18.Verified.Leaf92_5
public import ConjectureLab.Pack18.Verified.Leaf92_6
public import ConjectureLab.Pack18.Verified.Leaf92_7
public import ConjectureLab.Pack18.Verified.Leaf92_8
public import ConjectureLab.Pack18.Verified.Leaf92_9
public import ConjectureLab.Pack18.Verified.Leaf92_10
public import ConjectureLab.Pack18.Verified.Leaf92_11
public import ConjectureLab.Pack18.Verified.Leaf92_12
public import ConjectureLab.Pack18.Verified.Leaf92_13
public import ConjectureLab.Pack18.Verified.Leaf92_14
public import ConjectureLab.Pack18.Verified.Leaf92_15
public import ConjectureLab.Pack18.Verified.Leaf92_16
public import ConjectureLab.Pack18.Verified.Leaf92_17
public import ConjectureLab.Pack18.Verified.Leaf92_18

/-! All 19 terminal regions of class 92. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded92 : Excluded 92 :=
  checked_class (i:=92) (n:=19)
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,
      Leaf92_0.done⟩,
      Leaf92_1.done⟩,
      Leaf92_2.done⟩,
      Leaf92_3.done⟩,
      Leaf92_4.done⟩,
      Leaf92_5.done⟩,
      Leaf92_6.done⟩,
      Leaf92_7.done⟩,
      Leaf92_8.done⟩,
      Leaf92_9.done⟩,
      Leaf92_10.done⟩,
      Leaf92_11.done⟩,
      Leaf92_12.done⟩,
      Leaf92_13.done⟩,
      Leaf92_14.done⟩,
      Leaf92_15.done⟩,
      Leaf92_16.done⟩,
      Leaf92_17.done⟩,
      Leaf92_18.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

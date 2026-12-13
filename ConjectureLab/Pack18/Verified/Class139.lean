module

public import ConjectureLab.Pack18.Complete
public import ConjectureLab.Pack18.Verified.Leaf139_0
public import ConjectureLab.Pack18.Verified.Leaf139_1
public import ConjectureLab.Pack18.Verified.Leaf139_2
public import ConjectureLab.Pack18.Verified.Leaf139_3
public import ConjectureLab.Pack18.Verified.Leaf139_4
public import ConjectureLab.Pack18.Verified.Leaf139_5

/-! All 6 terminal regions of class 139. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem excluded139 : Excluded 139 :=
  checked_class (i:=139) (n:=6)
    ⟨⟨⟨⟨⟨⟨trivial,
      Leaf139_0.done⟩,
      Leaf139_1.done⟩,
      Leaf139_2.done⟩,
      Leaf139_3.done⟩,
      Leaf139_4.done⟩,
      Leaf139_5.done⟩
    (by decide +kernel)

end ConjectureLab.Pack18.Verified

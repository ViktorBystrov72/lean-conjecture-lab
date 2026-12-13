module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 10 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proof1effe2 "research/pack-18-squares/formal/certificates/1effe2.p18"

def images1effe2 : List (ClassId × Nat) := [
  (63,0), (64,0), (65,0), (66,0), (75,4), (78,4), (181,0), (182,0),
  (183,0), (185,0)]

theorem covered1effe2 : ∀ i ∈ images1effe2.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1effe2) (cases:=images1effe2) proof1effe2 (by decide +kernel)

end ConjectureLab.Pack18.Verified

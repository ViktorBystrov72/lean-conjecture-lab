module

public import ConjectureLab.Pack18.Shared128
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 4 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proof1effba "research/pack-18-squares/formal/certificates/1effba.p18"

def images1effba : List (ClassId × Nat) := [
  (59,0), (60,0), (66,0), (175,0)]

theorem covered1effba : ∀ i ∈ images1effba.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1effba) (cases:=images1effba) proof1effba (by decide +kernel)

end ConjectureLab.Pack18.Verified

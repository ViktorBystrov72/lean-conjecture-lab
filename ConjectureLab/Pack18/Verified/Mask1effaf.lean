module

public import ConjectureLab.Pack18.Shared128
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 1 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proof1effaf "research/pack-18-squares/formal/certificates/1effaf.p18"

def images1effaf : List (ClassId × Nat) := [
  (58,0)]

theorem covered1effaf : ∀ i ∈ images1effaf.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1effaf) (cases:=images1effaf) proof1effaf (by decide +kernel)

end ConjectureLab.Pack18.Verified

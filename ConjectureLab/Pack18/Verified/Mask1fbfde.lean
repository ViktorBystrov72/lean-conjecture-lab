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

#check18 proof1fbfde "research/pack-18-squares/formal/certificates/1fbfde.p18"

def images1fbfde : List (ClassId × Nat) := [
  (94,0)]

theorem covered1fbfde : ∀ i ∈ images1fbfde.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1fbfde) (cases:=images1fbfde) proof1fbfde (by decide +kernel)

end ConjectureLab.Pack18.Verified

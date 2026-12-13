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

#check18 proof1f7bfe "research/pack-18-squares/formal/certificates/1f7bfe.p18"

def images1f7bfe : List (ClassId × Nat) := [
  (70,0)]

theorem covered1f7bfe : ∀ i ∈ images1f7bfe.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1f7bfe) (cases:=images1f7bfe) proof1f7bfe (by decide +kernel)

end ConjectureLab.Pack18.Verified

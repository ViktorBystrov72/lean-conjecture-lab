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

#check18 proof1ffbaf "research/pack-18-squares/formal/certificates/1ffbaf.p18"

def images1ffbaf : List (ClassId × Nat) := [
  (134,0)]

theorem covered1ffbaf : ∀ i ∈ images1ffbaf.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1ffbaf) (cases:=images1ffbaf) proof1ffbaf (by decide +kernel)

end ConjectureLab.Pack18.Verified

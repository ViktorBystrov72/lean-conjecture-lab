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

#check18 proof1bfbfe "research/pack-18-squares/formal/certificates/1bfbfe.p18"

def images1bfbfe : List (ClassId × Nat) := [
  (23,0)]

theorem covered1bfbfe : ∀ i ∈ images1bfbfe.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1bfbfe) (cases:=images1bfbfe) proof1bfbfe (by decide +kernel)

end ConjectureLab.Pack18.Verified

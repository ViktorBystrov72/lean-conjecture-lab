module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 1 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proof1f77fe "research/pack-18-squares/formal/certificates/1f77fe.p18"

def images1f77fe : List (ClassId × Nat) := [
  (69,0)]

theorem covered1f77fe : ∀ i ∈ images1f77fe.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1f77fe) (cases:=images1f77fe) proof1f77fe (by decide +kernel)

end ConjectureLab.Pack18.Verified

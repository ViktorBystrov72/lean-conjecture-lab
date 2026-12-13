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

#check18 proof1ffbf3 "research/pack-18-squares/formal/certificates/1ffbf3.p18"

def images1ffbf3 : List (ClassId × Nat) := [
  (142,0)]

theorem covered1ffbf3 : ∀ i ∈ images1ffbf3.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1ffbf3) (cases:=images1ffbf3) proof1ffbf3 (by decide +kernel)

end ConjectureLab.Pack18.Verified

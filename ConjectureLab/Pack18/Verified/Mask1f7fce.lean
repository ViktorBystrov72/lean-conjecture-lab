module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 4 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proof1f7fce "research/pack-18-squares/formal/certificates/1f7fce.p18"

def images1f7fce : List (ClassId × Nat) := [
  (74,0), (76,0), (77,0), (178,0)]

theorem covered1f7fce : ∀ i ∈ images1f7fce.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1f7fce) (cases:=images1f7fce) proof1f7fce (by decide +kernel)

end ConjectureLab.Pack18.Verified

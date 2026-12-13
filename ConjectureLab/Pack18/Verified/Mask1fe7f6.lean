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

#check18 proof1fe7f6 "research/pack-18-squares/formal/certificates/1fe7f6.p18"

def images1fe7f6 : List (ClassId × Nat) := [
  (20,3), (88,3), (112,0), (128,0)]

theorem covered1fe7f6 : ∀ i ∈ images1fe7f6.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1fe7f6) (cases:=images1fe7f6) proof1fe7f6 (by decide +kernel)

end ConjectureLab.Pack18.Verified

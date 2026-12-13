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

#check18 proof1ff7bc "research/pack-18-squares/formal/certificates/1ff7bc.p18"

def images1ff7bc : List (ClassId × Nat) := [
  (123,0), (149,4), (157,4), (176,0)]

theorem covered1ff7bc : ∀ i ∈ images1ff7bc.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1ff7bc) (cases:=images1ff7bc) proof1ff7bc (by decide +kernel)

end ConjectureLab.Pack18.Verified

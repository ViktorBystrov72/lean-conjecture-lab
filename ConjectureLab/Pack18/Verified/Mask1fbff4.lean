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

#check18 proof1fbff4 "research/pack-18-squares/formal/certificates/1fbff4.p18"

def images1fbff4 : List (ClassId × Nat) := [
  (97,0), (98,4), (99,0), (186,4)]

theorem covered1fbff4 : ∀ i ∈ images1fbff4.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1fbff4) (cases:=images1fbff4) proof1fbff4 (by decide +kernel)

end ConjectureLab.Pack18.Verified

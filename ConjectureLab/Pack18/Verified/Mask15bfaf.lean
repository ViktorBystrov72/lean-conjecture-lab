module

public import ConjectureLab.Pack18.Shared128
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 10 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proof15bfaf "research/pack-18-squares/formal/certificates/15bfaf.p18"

def images15bfaf : List (ClassId × Nat) := [
  (67,2), (73,2), (80,2), (89,0), (90,2), (91,2), (98,2), (124,3),
  (151,3), (175,2)]

theorem covered15bfaf : ∀ i ∈ images15bfaf.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x15bfaf) (cases:=images15bfaf) proof15bfaf (by decide +kernel)

end ConjectureLab.Pack18.Verified

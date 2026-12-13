module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 10 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proof167dfe "research/pack-18-squares/formal/certificates/167dfe.p18"

def images167dfe : List (ClassId × Nat) := [
  (9,0), (12,2), (13,2), (49,0), (56,0), (71,0), (150,2), (152,2),
  (153,2), (178,2)]

theorem covered167dfe : ∀ i ∈ images167dfe.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x167dfe) (cases:=images167dfe) proof167dfe (by decide +kernel)

end ConjectureLab.Pack18.Verified

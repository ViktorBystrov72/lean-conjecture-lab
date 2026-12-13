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

#check18 proof1fdfbc "research/pack-18-squares/formal/certificates/1fdfbc.p18"

def images1fdfbc : List (ClassId × Nat) := [
  (103,0), (109,4), (114,4), (176,0)]

theorem covered1fdfbc : ∀ i ∈ images1fdfbc.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1fdfbc) (cases:=images1fdfbc) proof1fdfbc (by decide +kernel)

end ConjectureLab.Pack18.Verified

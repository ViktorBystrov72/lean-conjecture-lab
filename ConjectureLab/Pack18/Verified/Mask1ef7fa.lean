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

#check18 proof1ef7fa "research/pack-18-squares/formal/certificates/1ef7fa.p18"

def images1ef7fa : List (ClassId × Nat) := [
  (51,0), (52,0), (66,0), (129,0)]

theorem covered1ef7fa : ∀ i ∈ images1ef7fa.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1ef7fa) (cases:=images1ef7fa) proof1ef7fa (by decide +kernel)

end ConjectureLab.Pack18.Verified

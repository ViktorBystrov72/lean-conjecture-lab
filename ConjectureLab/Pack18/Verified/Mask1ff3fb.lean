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

#check18 proof1ff3fb "research/pack-18-squares/formal/certificates/1ff3fb.p18"

def images1ff3fb : List (ClassId × Nat) := [
  (116,0)]

theorem covered1ff3fb : ∀ i ∈ images1ff3fb.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1ff3fb) (cases:=images1ff3fb) proof1ff3fb (by decide +kernel)

end ConjectureLab.Pack18.Verified

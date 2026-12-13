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

#check18 proof1ff5bf "research/pack-18-squares/formal/certificates/1ff5bf.p18"

def images1ff5bf : List (ClassId × Nat) := [
  (118,0)]

theorem covered1ff5bf : ∀ i ∈ images1ff5bf.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1ff5bf) (cases:=images1ff5bf) proof1ff5bf (by decide +kernel)

end ConjectureLab.Pack18.Verified

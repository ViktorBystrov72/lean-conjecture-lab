module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 1 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proof1ff5fe "research/pack-18-squares/formal/certificates/1ff5fe.p18"

def images1ff5fe : List (ClassId × Nat) := [
  (119,0)]

theorem covered1ff5fe : ∀ i ∈ images1ff5fe.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1ff5fe) (cases:=images1ff5fe) proof1ff5fe (by decide +kernel)

end ConjectureLab.Pack18.Verified

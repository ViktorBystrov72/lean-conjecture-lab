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

#check18 proof1ff7af "research/pack-18-squares/formal/certificates/1ff7af.p18"

def images1ff7af : List (ClassId × Nat) := [
  (121,0)]

theorem covered1ff7af : ∀ i ∈ images1ff7af.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1ff7af) (cases:=images1ff7af) proof1ff7af (by decide +kernel)

end ConjectureLab.Pack18.Verified

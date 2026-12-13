module

public import ConjectureLab.Pack18.Access256
public import ConjectureLab.Pack18.SparseRead
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 1 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#exclude18 proof1ffbee "research/pack-18-squares/formal/certificates/1ffbee.p18"

def images1ffbee : List (ClassId × Nat) := [
  (141,0)]

theorem covered1ffbee : ∀ i ∈ images1ffbee.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1ffbee) (cases:=images1ffbee) proof1ffbee (by decide +kernel)

end ConjectureLab.Pack18.Verified

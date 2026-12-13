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

#exclude18 proof1ff3fe "research/pack-18-squares/formal/certificates/1ff3fe.p18"

def images1ff3fe : List (ClassId × Nat) := [
  (117,0)]

theorem covered1ff3fe : ∀ i ∈ images1ff3fe.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1ff3fe) (cases:=images1ff3fe) proof1ff3fe (by decide +kernel)

end ConjectureLab.Pack18.Verified

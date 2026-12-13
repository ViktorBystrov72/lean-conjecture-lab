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

#exclude18 proof1fb7fe "research/pack-18-squares/formal/certificates/1fb7fe.p18"

def images1fb7fe : List (ClassId × Nat) := [
  (84,0)]

theorem covered1fb7fe : ∀ i ∈ images1fb7fe.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1fb7fe) (cases:=images1fb7fe) proof1fb7fe (by decide +kernel)

end ConjectureLab.Pack18.Verified

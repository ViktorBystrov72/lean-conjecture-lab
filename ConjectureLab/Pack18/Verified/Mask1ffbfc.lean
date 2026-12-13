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

#exclude18 proof1ffbfc "research/pack-18-squares/formal/certificates/1ffbfc.p18"

def images1ffbfc : List (ClassId × Nat) := [
  (145,0)]

theorem covered1ffbfc : ∀ i ∈ images1ffbfc.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1ffbfc) (cases:=images1ffbfc) proof1ffbfc (by decide +kernel)

end ConjectureLab.Pack18.Verified

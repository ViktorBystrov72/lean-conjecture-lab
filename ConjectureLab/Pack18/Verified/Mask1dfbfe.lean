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

#exclude18 proof1dfbfe "research/pack-18-squares/formal/certificates/1dfbfe.p18"

def images1dfbfe : List (ClassId × Nat) := [
  (39,0)]

theorem covered1dfbfe : ∀ i ∈ images1dfbfe.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1dfbfe) (cases:=images1dfbfe) proof1dfbfe (by decide +kernel)

end ConjectureLab.Pack18.Verified

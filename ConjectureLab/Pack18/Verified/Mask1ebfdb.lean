module

public import ConjectureLab.Pack18.Shared128
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 4 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proof1ebfdb "research/pack-18-squares/formal/certificates/1ebfdb.p18"

def images1ebfdb : List (ClassId × Nat) := [
  (51,1), (61,0), (93,0), (150,7)]

theorem covered1ebfdb : ∀ i ∈ images1ebfdb.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1ebfdb) (cases:=images1ebfdb) proof1ebfdb (by decide +kernel)

end ConjectureLab.Pack18.Verified

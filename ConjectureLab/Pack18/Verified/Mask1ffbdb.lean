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

#check18 proof1ffbdb "research/pack-18-squares/formal/certificates/1ffbdb.p18"

def images1ffbdb : List (ClassId × Nat) := [
  (138,0)]

theorem covered1ffbdb : ∀ i ∈ images1ffbdb.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1ffbdb) (cases:=images1ffbdb) proof1ffbdb (by decide +kernel)

end ConjectureLab.Pack18.Verified

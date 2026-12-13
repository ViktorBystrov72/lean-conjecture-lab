module

public import ConjectureLab.Pack18.Shared256
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 1 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proof1ffbeb "research/pack-18-squares/formal/certificates/1ffbeb.p18"

def images1ffbeb : List (ClassId × Nat) := [
  (140,0)]

theorem covered1ffbeb : ∀ i ∈ images1ffbeb.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1ffbeb) (cases:=images1ffbeb) proof1ffbeb (by decide +kernel)

end ConjectureLab.Pack18.Verified

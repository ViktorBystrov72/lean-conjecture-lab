module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 9 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proof1fdfd4 "research/pack-18-squares/formal/certificates/1fdfd4.p18"

def images1fdfd4 : List (ClassId × Nat) := [
  (104,0), (106,0), (111,4), (113,4), (114,4), (179,0), (183,4), (184,4),
  (186,4)]

theorem covered1fdfd4 : ∀ i ∈ images1fdfd4.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1fdfd4) (cases:=images1fdfd4) proof1fdfd4 (by decide +kernel)

end ConjectureLab.Pack18.Verified

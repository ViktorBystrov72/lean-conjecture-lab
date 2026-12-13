module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 20 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proof1bfde2 "research/pack-18-squares/formal/certificates/1bfde2.p18"

def images1bfde2 : List (ClassId × Nat) := [
  (24,0), (26,1), (30,0), (31,0), (32,0), (33,0), (45,4), (51,6),
  (78,5), (96,5), (124,4), (153,0), (154,0), (155,0), (156,0), (171,1),
  (181,0), (182,0), (183,0), (185,0)]

theorem covered1bfde2 : ∀ i ∈ images1bfde2.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1bfde2) (cases:=images1bfde2) proof1bfde2 (by decide +kernel)

end ConjectureLab.Pack18.Verified

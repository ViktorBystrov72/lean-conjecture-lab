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

#check18 proof1aefda "research/pack-18-squares/formal/certificates/1aefda.p18"

def images1aefda : List (ClassId × Nat) := [
  (18,0), (28,0), (29,0), (30,6), (33,0), (34,3), (35,3), (41,3),
  (46,3), (49,3), (61,0), (62,0), (65,3), (66,0), (72,3), (79,3),
  (110,0), (113,0), (177,7), (180,0)]

theorem covered1aefda : ∀ i ∈ images1aefda.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1aefda) (cases:=images1aefda) proof1aefda (by decide +kernel)

end ConjectureLab.Pack18.Verified

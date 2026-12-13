module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 19 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proof1adf7c "research/pack-18-squares/formal/certificates/1adf7c.p18"

def images1adf7c : List (ClassId × Nat) := [
  (4,7), (6,7), (18,0), (25,0), (35,4), (41,4), (48,4), (57,0),
  (72,4), (81,4), (102,0), (105,7), (107,7), (108,4), (114,4), (160,7),
  (161,7), (167,0), (183,7)]

theorem covered1adf7c : ∀ i ∈ images1adf7c.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1adf7c) (cases:=images1adf7c) proof1adf7c (by decide +kernel)

end ConjectureLab.Pack18.Verified

module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 27 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proof1dfd2a "research/pack-18-squares/formal/certificates/1dfd2a.p18"

def images1dfd2a : List (ClassId × Nat) := [
  (40,0), (42,0), (44,0), (47,0), (122,3), (124,3), (147,0), (148,0),
  (149,0), (153,0), (154,1), (155,1), (156,0), (162,0), (164,0), (165,1),
  (166,0), (169,3), (171,0), (172,0), (173,1), (174,1), (175,0), (181,1),
  (182,1), (183,0), (185,1)]

theorem covered1dfd2a : ∀ i ∈ images1dfd2a.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1dfd2a) (cases:=images1dfd2a) proof1dfd2a (by decide +kernel)

end ConjectureLab.Pack18.Verified

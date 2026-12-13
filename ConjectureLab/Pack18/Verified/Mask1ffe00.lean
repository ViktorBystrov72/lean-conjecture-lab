module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 43 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proof1ffe00 "research/pack-18-squares/formal/certificates/1ffe00.p18"

def images1ffe00 : List (ClassId × Nat) := [
  (9,1), (13,1), (15,1), (35,1), (40,1), (44,1), (47,1), (71,1),
  (77,1), (80,1), (111,1), (113,1), (153,1), (156,1), (158,0), (159,0),
  (160,0), (161,0), (162,0), (163,0), (164,0), (165,0), (166,0), (167,0),
  (168,0), (169,0), (170,0), (171,0), (172,0), (173,0), (174,0), (175,0),
  (176,0), (177,0), (178,0), (179,0), (180,0), (181,0), (182,0), (183,0),
  (184,0), (185,0), (186,0)]

theorem covered1ffe00 : ∀ i ∈ images1ffe00.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1ffe00) (cases:=images1ffe00) proof1ffe00 (by decide +kernel)

end ConjectureLab.Pack18.Verified

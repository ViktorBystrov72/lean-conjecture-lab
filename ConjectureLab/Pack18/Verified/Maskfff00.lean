module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 66 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 prooffff00 "research/pack-18-squares/formal/certificates/fff00.p18"

def imagesfff00 : List (ClassId × Nat) := [
  (2,0), (3,0), (4,0), (5,0), (6,0), (10,4), (11,4), (12,4),
  (13,4), (14,4), (15,4), (16,4), (17,6), (18,6), (19,6), (20,6),
  (34,6), (35,1), (36,6), (37,1), (40,1), (44,1), (47,1), (49,6),
  (50,6), (67,6), (68,1), (71,1), (77,1), (80,1), (101,1), (102,1),
  (105,1), (107,1), (111,1), (113,1), (153,1), (156,1), (159,4), (160,4),
  (161,4), (162,0), (163,0), (164,0), (165,0), (166,0), (167,0), (168,0),
  (169,0), (170,0), (171,0), (172,0), (173,0), (174,0), (175,0), (176,0),
  (177,0), (178,0), (179,0), (180,0), (181,0), (182,0), (183,0), (184,0),
  (185,0), (186,0)]

theorem coveredfff00 : ∀ i ∈ imagesfff00.map Prod.fst, Excluded i :=
  exclude_many (mask:=0xfff00) (cases:=imagesfff00) prooffff00 (by decide +kernel)

end ConjectureLab.Pack18.Verified

module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 10 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proofffdf8 "research/pack-18-squares/formal/certificates/ffdf8.p18"

def imagesffdf8 : List (ClassId × Nat) := [
  (1,0), (6,0), (7,4), (14,4), (16,4), (21,6), (128,4), (156,0),
  (157,0), (186,0)]

theorem coveredffdf8 : ∀ i ∈ imagesffdf8.map Prod.fst, Excluded i :=
  exclude_many (mask:=0xffdf8) (cases:=imagesffdf8) proofffdf8 (by decide +kernel)

end ConjectureLab.Pack18.Verified

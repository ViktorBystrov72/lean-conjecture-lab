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

#check18 proof1df6de "research/pack-18-squares/formal/certificates/1df6de.p18"

def images1df6de : List (ClassId × Nat) := [
  (27,5), (31,5), (38,0), (41,0), (43,0), (51,2), (109,5), (111,5),
  (125,0), (172,5)]

theorem covered1df6de : ∀ i ∈ images1df6de.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1df6de) (cases:=images1df6de) proof1df6de (by decide +kernel)

end ConjectureLab.Pack18.Verified

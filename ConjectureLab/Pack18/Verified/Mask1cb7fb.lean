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

#check18 proof1cb7fb "research/pack-18-squares/formal/certificates/1cb7fb.p18"

def images1cb7fb : List (ClassId × Nat) := [
  (51,0), (78,3), (83,0), (96,1), (122,2), (124,2), (147,6), (154,3),
  (169,2)]

theorem covered1cb7fb : ∀ i ∈ images1cb7fb.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1cb7fb) (cases:=images1cb7fb) proof1cb7fb (by decide +kernel)

end ConjectureLab.Pack18.Verified

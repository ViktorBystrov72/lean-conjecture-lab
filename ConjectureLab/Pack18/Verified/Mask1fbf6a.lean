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

#check18 proof1fbf6a "research/pack-18-squares/formal/certificates/1fbf6a.p18"

def images1fbf6a : List (ClassId × Nat) := [
  (95,0), (98,0), (120,1), (126,1), (127,1), (129,1), (164,0), (166,0),
  (183,0)]

theorem covered1fbf6a : ∀ i ∈ images1fbf6a.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1fbf6a) (cases:=images1fbf6a) proof1fbf6a (by decide +kernel)

end ConjectureLab.Pack18.Verified

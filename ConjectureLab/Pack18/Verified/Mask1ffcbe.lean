module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for 4 rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 proof1ffcbe "research/pack-18-squares/formal/certificates/1ffcbe.p18"

def images1ffcbe : List (ClassId × Nat) := [
  (87,5), (146,0), (149,0), (159,0)]

theorem covered1ffcbe : ∀ i ∈ images1ffcbe.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x1ffcbe) (cases:=images1ffcbe) proof1ffcbe (by decide +kernel)

end ConjectureLab.Pack18.Verified

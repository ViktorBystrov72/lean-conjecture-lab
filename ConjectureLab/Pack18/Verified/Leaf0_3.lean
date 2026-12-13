module

public import ConjectureLab.Pack18.Access512
public import ConjectureLab.Pack18.Verified.Seed0

/-! Terminal domain 3 of rack class 0. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf0_3
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#branch18 ConjectureLab.Pack18.Verified.Seed0 bad "research/pack-18-squares/formal/certificates/Leaf0_3.p18"

theorem done : Leaf 0 3 :=
  leaf (i:=0) (cs:=(regions 0).getD 3 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf0_3

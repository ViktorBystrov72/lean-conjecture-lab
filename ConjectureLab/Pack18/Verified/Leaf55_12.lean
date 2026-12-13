module

public import ConjectureLab.Pack18.Access256
public import ConjectureLab.Pack18.Verified.Seed55End

/-! Terminal domain 12 of rack class 55. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf55_12
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#branch18 ConjectureLab.Pack18.Verified.Seed55End bad "research/pack-18-squares/formal/certificates/Leaf55_12.p18"

theorem done : Leaf 55 12 :=
  leaf (i:=55) (cs:=(regions 55).getD 12 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf55_12

module

public import ConjectureLab.Pack18.Access1024
public import ConjectureLab.Pack18.Verified.Seed53Tight

/-! Terminal domain 74 of rack class 53. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf53_74
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#branch18 ConjectureLab.Pack18.Verified.Seed53Tight bad "research/pack-18-squares/formal/certificates/Leaf53_74.p18"

theorem done : Leaf 53 74 :=
  leaf (i:=53) (cs:=(regions 53).getD 74 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf53_74

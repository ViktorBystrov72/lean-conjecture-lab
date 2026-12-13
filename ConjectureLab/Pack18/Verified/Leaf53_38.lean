module

public import ConjectureLab.Pack18.Access512
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 38 of rack class 53. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf53_38
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#exclude18 bad "research/pack-18-squares/formal/certificates/Leaf53_38.p18"

theorem done : Leaf 53 38 :=
  leaf (i:=53) (cs:=(regions 53).getD 38 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done53 : Leaf 53 53 :=
  leaf (i:=53) (cs:=(regions 53).getD 53 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done73 : Leaf 53 73 :=
  leaf (i:=53) (cs:=(regions 53).getD 73 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done93 : Leaf 53 93 :=
  leaf (i:=53) (cs:=(regions 53).getD 93 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf53_38

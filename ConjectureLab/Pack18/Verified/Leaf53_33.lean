module

public import ConjectureLab.Pack18.Access512
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 33 of rack class 53. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf53_33
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#exclude18 bad "research/pack-18-squares/formal/certificates/Leaf53_33.p18"

theorem done : Leaf 53 33 :=
  leaf (i:=53) (cs:=(regions 53).getD 33 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done47 : Leaf 53 47 :=
  leaf (i:=53) (cs:=(regions 53).getD 47 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done67 : Leaf 53 67 :=
  leaf (i:=53) (cs:=(regions 53).getD 67 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done87 : Leaf 53 87 :=
  leaf (i:=53) (cs:=(regions 53).getD 87 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf53_33

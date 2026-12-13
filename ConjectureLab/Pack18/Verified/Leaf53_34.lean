module

public import ConjectureLab.Pack18.Access1024
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 34 of rack class 53. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf53_34
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#exclude18 bad "research/pack-18-squares/formal/certificates/Leaf53_34.p18"

theorem done : Leaf 53 34 :=
  leaf (i:=53) (cs:=(regions 53).getD 34 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done49 : Leaf 53 49 :=
  leaf (i:=53) (cs:=(regions 53).getD 49 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done69 : Leaf 53 69 :=
  leaf (i:=53) (cs:=(regions 53).getD 69 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done89 : Leaf 53 89 :=
  leaf (i:=53) (cs:=(regions 53).getD 89 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf53_34

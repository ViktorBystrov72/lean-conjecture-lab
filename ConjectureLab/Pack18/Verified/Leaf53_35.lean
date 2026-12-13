module

public import ConjectureLab.Pack18.Access256
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 35 of rack class 53. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf53_35
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#exclude18 bad "research/pack-18-squares/formal/certificates/Leaf53_35.p18"

theorem done : Leaf 53 35 :=
  leaf (i:=53) (cs:=(regions 53).getD 35 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done50 : Leaf 53 50 :=
  leaf (i:=53) (cs:=(regions 53).getD 50 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done72 : Leaf 53 72 :=
  leaf (i:=53) (cs:=(regions 53).getD 72 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done92 : Leaf 53 92 :=
  leaf (i:=53) (cs:=(regions 53).getD 92 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf53_35

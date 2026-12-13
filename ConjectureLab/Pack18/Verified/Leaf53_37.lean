module

public import ConjectureLab.Pack18.Access1024
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 37 of rack class 53. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf53_37
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#exclude18 bad "research/pack-18-squares/formal/certificates/Leaf53_37.p18"

theorem done : Leaf 53 37 :=
  leaf (i:=53) (cs:=(regions 53).getD 37 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done52 : Leaf 53 52 :=
  leaf (i:=53) (cs:=(regions 53).getD 52 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done70 : Leaf 53 70 :=
  leaf (i:=53) (cs:=(regions 53).getD 70 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done90 : Leaf 53 90 :=
  leaf (i:=53) (cs:=(regions 53).getD 90 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf53_37

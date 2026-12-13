module

public import ConjectureLab.Pack18.Access512
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 32 of rack class 53. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf53_32
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#exclude18 bad "research/pack-18-squares/formal/certificates/Leaf53_32.p18"

theorem done : Leaf 53 32 :=
  leaf (i:=53) (cs:=(regions 53).getD 32 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done48 : Leaf 53 48 :=
  leaf (i:=53) (cs:=(regions 53).getD 48 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done68 : Leaf 53 68 :=
  leaf (i:=53) (cs:=(regions 53).getD 68 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done88 : Leaf 53 88 :=
  leaf (i:=53) (cs:=(regions 53).getD 88 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf53_32

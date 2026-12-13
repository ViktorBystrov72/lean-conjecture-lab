module

public import ConjectureLab.Pack18.Access256
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 112 of rack class 53. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf53_112
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#exclude18 bad "research/pack-18-squares/formal/certificates/Leaf53_112.p18"

theorem done : Leaf 53 112 :=
  leaf (i:=53) (cs:=(regions 53).getD 112 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf53_112

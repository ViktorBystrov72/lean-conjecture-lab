module

public import ConjectureLab.Pack18.Access128
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 0 of rack class 130. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf130_0
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#exclude18 bad "research/pack-18-squares/formal/certificates/Leaf130_0.p18"

theorem done : Leaf 130 0 :=
  leaf (i:=130) (cs:=(regions 130).getD 0 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf130_0

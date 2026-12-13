module

public import ConjectureLab.Pack18.Access768
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 7 of rack class 82. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf82_7
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#exclude18 bad "research/pack-18-squares/formal/certificates/Leaf82_7.p18"

theorem done : Leaf 82 7 :=
  leaf (i:=82) (cs:=(regions 82).getD 7 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

theorem done10 : Leaf 82 10 :=
  leaf (i:=82) (cs:=(regions 82).getD 10 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf82_7

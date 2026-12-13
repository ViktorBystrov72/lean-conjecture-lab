module

public import ConjectureLab.Pack18.Access128
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 3 of rack class 133. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf133_3
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#exclude18 bad "research/pack-18-squares/formal/certificates/Leaf133_3.p18"

theorem done : Leaf 133 3 :=
  leaf (i:=133) (cs:=(regions 133).getD 3 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf133_3

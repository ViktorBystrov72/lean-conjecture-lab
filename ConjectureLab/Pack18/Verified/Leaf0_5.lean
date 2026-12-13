module

public import ConjectureLab.Pack18.Access256
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 5 of rack class 0. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf0_5
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#exclude18 bad "research/pack-18-squares/formal/certificates/Leaf0_5.p18"

theorem done : Leaf 0 5 :=
  leaf (i:=0) (cs:=(regions 0).getD 5 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf0_5

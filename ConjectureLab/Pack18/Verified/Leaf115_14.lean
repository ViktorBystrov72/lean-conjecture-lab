module

public import ConjectureLab.Pack18.Access128
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 14 of rack class 115. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf115_14
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#exclude18 bad "research/pack-18-squares/formal/certificates/Leaf115_14.p18"

theorem done : Leaf 115 14 :=
  leaf (i:=115) (cs:=(regions 115).getD 14 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf115_14

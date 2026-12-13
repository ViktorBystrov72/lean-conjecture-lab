module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.GuardRead

/-! Terminal domain 5 of rack class 115. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf115_5
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 bad "research/pack-18-squares/formal/certificates/Leaf115_5.p18"

theorem done : Leaf 115 5 :=
  leaf (i:=115) (cs:=(regions 115).getD 5 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf115_5

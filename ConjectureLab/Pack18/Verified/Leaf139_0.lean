module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.GuardRead

/-! Terminal domain 0 of rack class 139. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf139_0
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 bad "research/pack-18-squares/formal/certificates/Leaf139_0.p18"

theorem done : Leaf 139 0 :=
  leaf (i:=139) (cs:=(regions 139).getD 0 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf139_0

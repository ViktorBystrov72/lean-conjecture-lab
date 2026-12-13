module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.GuardRead

/-! Terminal domain 0 of rack class 22. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf22_0
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 bad "research/pack-18-squares/formal/certificates/Leaf22_0.p18"

theorem done : Leaf 22 0 :=
  leaf (i:=22) (cs:=(regions 22).getD 0 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf22_0

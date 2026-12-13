module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.GuardRead

/-! Terminal domain 1 of rack class 143. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf143_1
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#check18 bad "research/pack-18-squares/formal/certificates/Leaf143_1.p18"

theorem done : Leaf 143 1 :=
  leaf (i:=143) (cs:=(regions 143).getD 1 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf143_1

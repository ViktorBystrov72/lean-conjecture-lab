module

public import ConjectureLab.Pack18.Access64
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 4 of rack class 139. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf139_4
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#exclude18 bad "research/pack-18-squares/formal/certificates/Leaf139_4.p18"

theorem done : Leaf 139 4 :=
  leaf (i:=139) (cs:=(regions 139).getD 4 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf139_4

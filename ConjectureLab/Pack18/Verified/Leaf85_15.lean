module

public import ConjectureLab.Pack18.Access128
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 15 of rack class 85. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf85_15
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#exclude18 bad "research/pack-18-squares/formal/certificates/Leaf85_15.p18"

theorem done : Leaf 85 15 :=
  leaf (i:=85) (cs:=(regions 85).getD 15 []) (empty_resolves bad)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf85_15

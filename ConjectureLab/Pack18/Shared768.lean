module

public import ConjectureLab.Pack18.Decode

/-! Shared support costs for 768 angular cells. -/
@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#grid18 24
#grid18 48
#grid18 96
#grid18 192
#grid18 384
#grid18 768

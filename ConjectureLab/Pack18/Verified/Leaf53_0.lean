module

public import ConjectureLab.Pack18.Access256
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 0 of rack class 53. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf53_0
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile0 : Ticket := ⟨0,256,[
  ⟨0,9,⟨499999998,1068168336,1499341194,1531252048⟩⟩,
  ⟨249,256,⟨499999998,1067350418,1498475154,1521252527⟩⟩]⟩

private def tile1 : Ticket := ⟨1,256,[
  ⟨0,9,⟨499999998,531244386,2493586408,2520797661⟩⟩,
  ⟨253,256,⟨499999998,506957791,2498467508,2515237138⟩⟩]⟩

private def tile2 : Ticket := ⟨2,256,[
  ⟨0,3,⟨499999998,510105196,499999998,525110815⟩⟩,
  ⟨253,256,⟨499999998,508762993,499999998,525662616⟩⟩]⟩

private def tile5 : Ticket := ⟨5,256,[
  ⟨41,66,⟨1457912494,1502151742,3116670996,3193935958⟩⟩]⟩

private def tile11 : Ticket := ⟨11,256,[
  ⟨42,67,⟨2426358005,2458949822,3420921932,3496943723⟩⟩]⟩

private def tile13 : Ticket := ⟨13,256,[
  ⟨0,4,⟨3312375965,3323301563,4297026238,4322876002⟩⟩,
  ⟨253,256,⟨3316057129,3322978020,4307789951,4322876002⟩⟩]⟩

private def tile18 : Ticket := ⟨18,256,[
  ⟨0,3,⟨4312553263,4322876002,4297110176,4322876002⟩⟩,
  ⟨253,256,⟨4313919683,4322876002,4296162378,4322876002⟩⟩]⟩

private def witness : Witness :=
  ⟨[],
    ⟨tile1,[tile2, tile0],[],⟨⟨963652709949,1031244386000,1000000000000⟩,⟨2992351971802,3055910512853,1000000000000⟩⟩,0,2012419228000,738642030804,false⟩,
    ⟨tile13,[tile18],[],⟨⟨994071556145,1041470948234,1000000000000⟩,⟨1983709169731,2012712575891,1000000000000⟩⟩,0,1002994358958,822505668742,false⟩,
    true,tile5,tile11,386824354481,470202664728,
    .chord⟩

private theorem checked : witness.span.check := by decide +kernel

#enclose18 "research/pack-18-squares/formal/certificates/Leaf53_0.p18" [0, 1, 2, 5, 11, 13, 18]

private def domain : Input := ⟨0x1efbef,[⟨.y 5 3250000,true⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered1,⟨covered2,⟨covered0,trivial⟩⟩,trivial⟩,⟨covered13,⟨covered18,trivial⟩,trivial⟩,covered5,covered11⟩

theorem done : Leaf 53 0 :=
  leaf (i:=53) (cs:=(regions 53).getD 0 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf53_0

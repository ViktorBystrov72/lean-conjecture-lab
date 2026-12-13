module

public import ConjectureLab.Pack18.Access512
public import ConjectureLab.Pack18.Verified.Seed55Start

/-! Terminal domain 4 of rack class 55. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf55_4
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile2 : Ticket := ⟨2,512,[
  ⟨0,4,⟨499999998,506955981,499999998,511117469⟩⟩,
  ⟨508,512,⟨499999998,506041723,499999998,513988009⟩⟩]⟩

private def tile7 : Ticket := ⟨7,512,[
  ⟨0,5,⟨1499942532,1507046037,499999998,516171763⟩⟩,
  ⟨508,512,⟨1499964251,1504961945,499999998,511098659⟩⟩]⟩

private def tile9 : Ticket := ⟨9,512,[
  ⟨104,127,⟨2269999998,2285000002,1559707593,1613232785⟩⟩]⟩

private def tile15 : Ticket := ⟨15,512,[
  ⟨93,127,⟨3451050978,3489147018,1386322205,1444527823⟩⟩]⟩

private def tile18 : Ticket := ⟨18,512,[
  ⟨0,4,⟨4316006741,4322876002,4309240625,4322876002⟩⟩,
  ⟨508,512,⟨4316007695,4322876002,4309241579,4322876002⟩⟩]⟩

private def tile19 : Ticket := ⟨19,512,[
  ⟨0,7,⟨4310596233,4322876002,2311051295,2324862477⟩⟩,
  ⟨509,512,⟨4318414274,4322876002,2313535618,2323553122⟩⟩]⟩

private def tile20 : Ticket := ⟨20,512,[
  ⟨0,7,⟨3888121455,4322876002,3309291824,3322943124⟩⟩,
  ⟨505,512,⟨3888857752,4322876002,3310969183,3323551198⟩⟩]⟩

private def witness : Witness :=
  ⟨[.flipX, .flipY],
    ⟨tile19,[tile18, tile20],[],⟨⟨986143792838,1012279767000,1000000000000⟩,⟨2996375974071,3025494024929,1000000000000⟩⟩,0,2005798849500,701013728229,false⟩,
    ⟨tile7,[tile2],[],⟨⟨996063111216,1025936456767,1000000000000⟩,⟨1990082479896,2008883453320,1000000000000⟩⟩,0,1002472466727,801240407289,false⟩,
    true,tile15,tile9,417754112712,460915260234,
    .chord⟩

private theorem checked : witness.span.check := by decide +kernel

#corners18 ConjectureLab.Pack18.Verified.Seed55Start "research/pack-18-squares/formal/certificates/Leaf55_4.p18" [2, 7, 9, 15, 18, 19, 20]

private def domain : Input := ⟨0x1efbfe,[⟨.x 9 2270000,false⟩, ⟨.x 9 2285000,true⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered19,⟨covered18,⟨covered20,trivial⟩⟩,trivial⟩,⟨covered7,⟨covered2,trivial⟩,trivial⟩,covered15,covered9⟩

theorem done : Leaf 55 4 :=
  leaf (i:=55) (cs:=(regions 55).getD 4 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf55_4

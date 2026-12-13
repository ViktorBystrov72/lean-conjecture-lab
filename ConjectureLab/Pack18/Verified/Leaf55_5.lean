module

public import ConjectureLab.Pack18.Access512
public import ConjectureLab.Pack18.Verified.Seed55Start

/-! Terminal domain 5 of rack class 55. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf55_5
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile2 : Ticket := ⟨2,512,[
  ⟨0,5,⟨499999998,508027469,499999998,514473113⟩⟩,
  ⟨508,512,⟨499999998,506895664,499999998,517477857⟩⟩]⟩

private def tile7 : Ticket := ⟨7,512,[
  ⟨0,6,⟨1499840094,1508178827,499999998,518286549⟩⟩,
  ⟨508,512,⟨1499177489,1505824652,499999998,514678998⟩⟩]⟩

private def tile9 : Ticket := ⟨9,512,[
  ⟨93,117,⟨2284999998,2300000002,1565454579,1625046469⟩⟩]⟩

private def tile15 : Ticket := ⟨15,512,[
  ⟨90,121,⟨3440928491,3484866197,1384666766,1454388248⟩⟩]⟩

private def tile18 : Ticket := ⟨18,512,[
  ⟨0,5,⟨4313767532,4322876002,4306197646,4322876002⟩⟩,
  ⟨507,512,⟨4313768486,4322876002,4306198600,4322876002⟩⟩]⟩

private def tile19 : Ticket := ⟨19,512,[
  ⟨0,9,⟨4306794531,4322876002,2308142575,2325761743⟩⟩,
  ⟨508,512,⟨4316631188,4322876002,2310716875,2324872692⟩⟩]⟩

private def tile20 : Ticket := ⟨20,512,[
  ⟨0,9,⟨3873340069,4322876002,3306419341,3323796771⟩⟩,
  ⟨503,512,⟨3874595638,4322876002,3308141605,3323894482⟩⟩]⟩

private def witness : Witness :=
  ⟨[.flipX, .flipY],
    ⟨tile19,[tile18, tile20],[],⟨⟨982118407762,1016081469000,1000000000000⟩,⟨2994066421216,3032306120205,1000000000000⟩⟩,0,2006785458000,703357430245,false⟩,
    ⟨tile7,[tile2],[],⟨⟨996063111216,1030003689896,1000000000000⟩,⟨1987985642859,2009746160320,1000000000000⟩⟩,0,1002956879932,806284716006,false⟩,
    true,tile15,tile9,410501783640,463396801753,
    .chord⟩

private theorem checked : witness.span.check := by decide +kernel

#corners18 ConjectureLab.Pack18.Verified.Seed55Start "research/pack-18-squares/formal/certificates/Leaf55_5.p18" [2, 7, 9, 15, 18, 19, 20]

private def domain : Input := ⟨0x1efbfe,[⟨.x 9 2285000,false⟩, ⟨.x 9 2300000,true⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered19,⟨covered18,⟨covered20,trivial⟩⟩,trivial⟩,⟨covered7,⟨covered2,trivial⟩,trivial⟩,covered15,covered9⟩

theorem done : Leaf 55 5 :=
  leaf (i:=55) (cs:=(regions 55).getD 5 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf55_5

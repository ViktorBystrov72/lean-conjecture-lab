module

public import ConjectureLab.Pack18.Access256
public import ConjectureLab.Pack18.Verified.Seed53Low

/-! Terminal domain 12 of rack class 53. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf53_12
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile2 : Ticket := ⟨2,256,[
  ⟨0,4,⟨499999998,513743100,499999998,527829075⟩⟩,
  ⟨252,256,⟨499999998,511784669,499999998,529063925⟩⟩]⟩

private def tile7 : Ticket := ⟨7,256,[
  ⟨0,5,⟨1499772184,1514105157,499999998,532087296⟩⟩,
  ⟨252,256,⟨1499799945,1509647223,499999998,521786078⟩⟩]⟩

private def tile9 : Ticket := ⟨9,256,[
  ⟨47,63,⟨2266056815,2312522053,1557248722,1575221385⟩⟩,
  ⟨63,70,⟨2250231646,2274077744,1548162207,1568071011⟩⟩]⟩

private def tile15 : Ticket := ⟨15,256,[
  ⟨52,68,⟨3427551693,3499201791,1383774221,1472876002⟩⟩,
  ⟨68,69,⟨3452236557,3500838699,1389069451,1472876002⟩⟩]⟩

private def tile18 : Ticket := ⟨18,256,[
  ⟨0,5,⟨4172296320,4322876002,4295390182,4322876002⟩⟩,
  ⟨241,256,⟨4172193584,4322876002,4292951251,4322876002⟩⟩]⟩

private def tile19 : Ticket := ⟨19,256,[
  ⟨0,10,⟨4288047882,4322876002,2299928325,2329921601⟩⟩,
  ⟨253,256,⟨4313548804,4322876002,2304571797,2324870939⟩⟩]⟩

private def tile20 : Ticket := ⟨20,256,[
  ⟨0,10,⟨3743013082,4322876002,3287993321,3324749737⟩⟩,
  ⟨248,256,⟨3744235624,4322876002,3299298601,3324796052⟩⟩]⟩

private def witness : Witness :=
  ⟨[.flipX, .flipY],
    ⟨tile19,[tile18, tile20],[],⟨⟨959473457686,1034828118000,1000000000000⟩,⟨2991430844852,3061950661167,1000000000000⟩⟩,0,2013918539000,738532876353,false⟩,
    ⟨tile7,[tile2],[],⟨⟨992064474131,1051611098261,1000000000000⟩,⟨1979867057476,2017520750589,1000000000000⟩⟩,0,1004802698102,829708006654,false⟩,
    true,tile15,tile9,379995894326,591068012402,
    .faces ⟨⟨203125000000,269531250000,1000000000000⟩,[⟨⟨1322037301000,1395324307000,1000000000000⟩,⟨3349999998000,3439101779000,1000000000000⟩⟩]⟩ ⟨⟨183593750000,273437500000,1000000000000⟩,[⟨⟨2510353947000,2572644354000,1000000000000⟩,⟨3247654615000,3274713793000,1000000000000⟩⟩]⟩⟩

private theorem checked : witness.span.check := by decide +kernel

#corners18 ConjectureLab.Pack18.Verified.Seed53Low "research/pack-18-squares/formal/certificates/Leaf53_12.p18" [2, 7, 9, 15, 18, 19, 20]

private def domain : Input := ⟨0x1efbef,[⟨.y 5 3350000,false⟩, ⟨.x 15 3350000,false⟩, ⟨.x 5 1472876,true⟩, ⟨.y 15 1472876,true⟩, ⟨.y 5 3355000,true⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered19,⟨covered18,⟨covered20,trivial⟩⟩,trivial⟩,⟨covered7,⟨covered2,trivial⟩,trivial⟩,covered15,covered9⟩

theorem done : Leaf 53 12 :=
  leaf (i:=53) (cs:=(regions 53).getD 12 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf53_12

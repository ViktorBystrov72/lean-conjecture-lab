module

public import ConjectureLab.Pack18.Access1024
public import ConjectureLab.Pack18.Verified.Seed53Tight

/-! Terminal domain 61 of rack class 53. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf53_61
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile2 : Ticket := ⟨2,1024,[
  ⟨0,4,⟨499999998,503474100,499999998,507569585⟩⟩,
  ⟨1020,1024,⟨499999998,503139915,499999998,507569346⟩⟩]⟩

private def tile7 : Ticket := ⟨7,1024,[
  ⟨0,5,⟨1499966884,1503496547,499999998,508062878⟩⟩,
  ⟨1020,1024,⟨1499837566,1502610424,499999998,506029582⟩⟩]⟩

private def tile9 : Ticket := ⟨9,1024,[
  ⟨223,231,⟨2255538969,2287790653,1573549977,1633097645⟩⟩,
  ⟨231,239,⟨2251588386,2279088033,1575736266,1625983593⟩⟩,
  ⟨239,247,⟨2247996332,2270502014,1577962385,1618641312⟩⟩,
  ⟨247,253,⟨2245534446,2256141315,1593154465,1611077043⟩⟩]⟩

private def tile15 : Ticket := ⟨15,1024,[
  ⟨190,198,⟨3449905298,3458490303,1390792748,1402876002⟩⟩,
  ⟨198,206,⟨3452830250,3463187856,1389359875,1402876002⟩⟩,
  ⟨206,214,⟨3455905018,3467752703,1388196096,1402876002⟩⟩,
  ⟨214,217,⟨3459132229,3469649358,1387947371,1402876002⟩⟩]⟩

private def tile18 : Ticket := ⟨18,1024,[
  ⟨0,4,⟨4319647437,4322876002,4315394255,4322876002⟩⟩,
  ⟨1021,1024,⟨4320242369,4322876002,4315275402,4322876002⟩⟩]⟩

private def tile19 : Ticket := ⟨19,1024,[
  ⟨0,8,⟨4315410590,4322876002,2316452515,2324522669⟩⟩,
  ⟨8,9,⟨4314822893,4315125011,2323879053,2324565179⟩⟩,
  ⟨1020,1024,⟨4320150432,4322876002,2317679728,2323821768⟩⟩]⟩

private def tile20 : Ticket := ⟨20,1024,[
  ⟨0,8,⟨3797785481,4322876002,3315007901,3322996753⟩⟩,
  ⟨8,9,⟨3798395313,3814942513,3314951739,3315240122⟩⟩,
  ⟨1016,1024,⟨3798228590,4322876002,3316373634,3323534594⟩⟩]⟩

private def witness : Witness :=
  ⟨[.flipX, .flipY],
    ⟨tile19,[tile18, tile20],[],⟨⟨992126943376,1007465410000,1000000000000⟩,⟨2997093462704,3014235508192,1000000000000⟩⟩,0,2003117541000,753724808263,false⟩,
    ⟨tile7,[tile2],[],⟨⟨998039228704,1012945574088,1000000000000⟩,⟨1995060346623,2004567363669,1000000000000⟩⟩,0,1001232182343,788358787737,false⟩,
    true,tile15,tile9,433458523433,457103793723,
    .chord⟩

private theorem checked : witness.span.check := by decide +kernel

#corners18 ConjectureLab.Pack18.Verified.Seed53Tight "research/pack-18-squares/formal/certificates/Leaf53_61.p18" [2, 7, 9, 15, 18, 19, 20]

private def domain : Input := ⟨0x1efbef,[⟨.y 5 3420000,false⟩, ⟨.x 15 3420000,false⟩, ⟨.x 5 1402876,true⟩, ⟨.y 15 1402876,true⟩, ⟨.y 5 3425000,true⟩, ⟨.x 15 3438000,false⟩, ⟨.x 5 1384876,true⟩, ⟨.y 15 1384876,false⟩, ⟨.angle 5 29 128,true⟩, ⟨.angle 11 29 128,true⟩, ⟨.angle 9 28 128,false⟩, ⟨.angle 15 27 128,true⟩, ⟨.angle 11 26 128,true⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered19,⟨covered18,⟨covered20,trivial⟩⟩,trivial⟩,⟨covered7,⟨covered2,trivial⟩,trivial⟩,covered15,covered9⟩

theorem done : Leaf 53 61 :=
  leaf (i:=53) (cs:=(regions 53).getD 61 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf53_61

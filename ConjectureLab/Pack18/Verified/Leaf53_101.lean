module

public import ConjectureLab.Pack18.Access1024
public import ConjectureLab.Pack18.Verified.Seed53Tight

/-! Terminal domain 101 of rack class 53. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf53_101
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile0 : Ticket := ⟨0,1024,[
  ⟨0,8,⟨499999998,1023808382,1499939611,1506970253⟩⟩,
  ⟨1017,1024,⟨499999998,1023402754,1499341288,1505597720⟩⟩]⟩

private def tile1 : Ticket := ⟨1,1024,[
  ⟨0,8,⟨499999998,507117883,2498277285,2505558857⟩⟩,
  ⟨1021,1024,⟨499999998,502342270,2499053362,2504331645⟩⟩]⟩

private def tile2 : Ticket := ⟨2,1024,[
  ⟨0,4,⟨499999998,504880707,499999998,506573875⟩⟩,
  ⟨1019,1024,⟨499999998,504320260,499999998,506656766⟩⟩]⟩

private def tile5 : Ticket := ⟨5,1024,[
  ⟨190,198,⟨1364325401,1369161792,3429999998,3432065835⟩⟩,
  ⟨198,206,⟨1359626124,1365965901,3429999998,3433463343⟩⟩,
  ⟨206,214,⟨1355059612,1362617692,3429999998,3434589407⟩⟩,
  ⟨214,217,⟨1353585868,1359004180,3429999998,3434789822⟩⟩]⟩

private def tile11 : Ticket := ⟨11,1024,[
  ⟨231,239,⟨2544268516,2572888702,3193961125,3246967038⟩⟩,
  ⟨239,247,⟨2554459148,2576465646,3201262148,3241128321⟩⟩,
  ⟨247,252,⟨2569726792,2578947779,3208785250,3223917727⟩⟩]⟩

private def tile13 : Ticket := ⟨13,1024,[
  ⟨0,4,⟨3320407821,3322901089,4316906299,4322876002⟩⟩,
  ⟨1021,1024,⟨3321075563,3323018223,4318811818,4322876002⟩⟩]⟩

private def tile18 : Ticket := ⟨18,1024,[
  ⟨0,3,⟨4320418800,4322876002,4315116141,4322876002⟩⟩,
  ⟨1021,1024,⟨4320563785,4322876002,4315116379,4322876002⟩⟩]⟩

private def witness : Witness :=
  ⟨[],
    ⟨tile1,[tile2, tile0],[],⟨⟨992126943376,1007117883000,1000000000000⟩,⟨2997584220429,3013370880192,1000000000000⟩⟩,0,2002623769000,752941561557,false⟩,
    ⟨tile13,[tile18],[],⟨⟨998530856429,1009875891397,1000000000000⟩,⟨1996053462047,2003267426508,1000000000000⟩⟩,0,1000727757020,785916315939,false⟩,
    true,tile5,tile11,435837547533,456146300491,
    .chord⟩

private theorem checked : witness.span.check := by decide +kernel

#corners18 ConjectureLab.Pack18.Verified.Seed53Tight "research/pack-18-squares/formal/certificates/Leaf53_101.p18" [0, 1, 2, 5, 11, 13, 18]

private def domain : Input := ⟨0x1efbef,[⟨.y 5 3430000,false⟩, ⟨.x 15 3430000,false⟩, ⟨.x 5 1392876,true⟩, ⟨.y 15 1392876,true⟩, ⟨.y 5 3435000,true⟩, ⟨.x 15 3438000,false⟩, ⟨.x 5 1384876,true⟩, ⟨.y 15 1384876,false⟩, ⟨.angle 9 33 128,true⟩, ⟨.angle 11 29 128,false⟩, ⟨.angle 9 28 128,true⟩, ⟨.angle 5 27 128,true⟩, ⟨.angle 15 26 128,true⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered1,⟨covered2,⟨covered0,trivial⟩⟩,trivial⟩,⟨covered13,⟨covered18,trivial⟩,trivial⟩,covered5,covered11⟩

theorem done : Leaf 53 101 :=
  leaf (i:=53) (cs:=(regions 53).getD 101 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf53_101

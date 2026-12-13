module

public import ConjectureLab.Pack18.Access128
public import ConjectureLab.Pack18.Verified.Seed92

/-! Terminal domain 15 of rack class 92. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf92_15
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile2 : Ticket := ⟨2,128,[
  ⟨0,2,⟨499999998,513427161,499999998,510257397⟩⟩,
  ⟨125,128,⟨499999998,513492234,499999998,510272656⟩⟩]⟩

private def tile7 : Ticket := ⟨7,128,[
  ⟨0,1,⟨1499881651,1511718328,499999998,505770380⟩⟩,
  ⟨125,128,⟨1499886599,1513411886,499999998,508910516⟩⟩]⟩

private def tile9 : Ticket := ⟨9,128,[
  ⟨75,81,⟨2002830473,2139797224,1491473036,1567423107⟩⟩]⟩

private def tile10 : Ticket := ⟨10,128,[
  ⟨75,79,⟨2691078952,2709897054,2317867231,2327796165⟩⟩]⟩

private def tile13 : Ticket := ⟨13,128,[
  ⟨126,128,⟨2495145818,2909035002,4316804620,4322876002⟩⟩]⟩

private def tile16 : Ticket := ⟨16,128,[
  ⟨125,128,⟨3311476674,3323629941,3314360719,3322906536⟩⟩]⟩

private def tile20 : Ticket := ⟨20,128,[
  ⟨0,1,⟨4311461399,4322876002,3229459953,3335994114⟩⟩,
  ⟨125,128,⟨4310743852,4322876002,3229444695,3328226915⟩⟩]⟩

private def witness : Witness :=
  ⟨[],
    ⟨tile7,[],[tile2],⟨⟨1992008596376,2025267926489,1000000000000⟩,⟨988003372051,1013582403192,1000000000000⟩⟩,1008541600314,-1000000000000,246518697796,true⟩,
    ⟨tile16,[tile13],[tile20],⟨⟨1999105473539,2023255366489,1000000000000⟩,⟨1987972838051,2008515281000,1000000000000⟩⟩,1005689103500,1001027986484,99722850554,true⟩,
    false,tile9,tile10,1784552467701,2110964063932,
    .faces ⟨⟨585937500000,632812500000,1000000000000⟩,[⟨⟨2002830473000,2139797224000,1000000000000⟩,⟨1491473036000,1567423107000,1000000000000⟩⟩]⟩ ⟨⟨585937500000,617187500000,1000000000000⟩,[⟨⟨2691078952000,2709897054000,1000000000000⟩,⟨2317867231000,2327796165000,1000000000000⟩⟩]⟩⟩

private theorem checked : witness.span.check := by decide +kernel

#corners18 ConjectureLab.Pack18.Verified.Seed92 "research/pack-18-squares/formal/certificates/Leaf92_15.p18" [2, 7, 9, 10, 13, 16, 20]

private def domain : Input := ⟨0x1fbfcf,[⟨.x 12 2909035,true⟩, ⟨.angle 16 68 128,false⟩, ⟨.x 13 2909035,true⟩, ⟨.angle 15 39 128,false⟩, ⟨.x 12 2887251,true⟩, ⟨.angle 9 67 128,false⟩, ⟨.angle 13 67 128,false⟩, ⟨.angle 12 67 128,false⟩, ⟨.angle 10 67 128,false⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered7,trivial,⟨covered2,trivial⟩⟩,⟨covered16,⟨covered13,trivial⟩,⟨covered20,trivial⟩⟩,covered9,covered10⟩

theorem done : Leaf 92 15 :=
  leaf (i:=92) (cs:=(regions 92).getD 15 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf92_15

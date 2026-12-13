module

public import ConjectureLab.Pack18.Access128
public import ConjectureLab.Pack18.Verified.Seed92

/-! Terminal domain 13 of rack class 92. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf92_13
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile2 : Ticket := ⟨2,128,[
  ⟨0,2,⟨499999998,513463936,499999998,510197318⟩⟩,
  ⟨125,128,⟨499999998,513536341,499999998,510212577⟩⟩]⟩

private def tile7 : Ticket := ⟨7,128,[
  ⟨0,1,⟨1499969464,1509505082,499999998,504782426⟩⟩,
  ⟨125,128,⟨1499892891,1513448662,499999998,508924595⟩⟩]⟩

private def tile9 : Ticket := ⟨9,128,[
  ⟨75,81,⟨2002895288,2129927460,1496897779,1567344835⟩⟩]⟩

private def tile10 : Ticket := ⟨10,128,[
  ⟨75,79,⟨2690440120,2709908565,2317870069,2328159184⟩⟩]⟩

private def tile13 : Ticket := ⟨13,128,[
  ⟨126,128,⟨2495531247,2909035002,4316610959,4322876002⟩⟩]⟩

private def tile16 : Ticket := ⟨16,128,[
  ⟨125,128,⟨3311483777,3324024702,3313992359,3322906536⟩⟩]⟩

private def tile20 : Ticket := ⟨20,128,[
  ⟨0,1,⟨4311468502,4322876002,3207791488,3335994114⟩⟩,
  ⟨125,128,⟨4310581982,4322876002,3207901020,3328226915⟩⟩]⟩

private def witness : Witness :=
  ⟨[],
    ⟨tile7,[],[tile2],⟨⟨1992096409376,2025304702489,1000000000000⟩,⟨988003372051,1012594449192,1000000000000⟩⟩,1008563133814,-1000000000000,246548170024,true⟩,
    ⟨tile16,[tile13],[tile20],⟨⟨1998710712539,2023248263489,1000000000000⟩,⟨1987972838051,2008883641000,1000000000000⟩⟩,1005572658000,1001124816984,99912013554,true⟩,
    false,tile9,tile10,1784552467701,2110964063932,
    .faces ⟨⟨585937500000,632812500000,1000000000000⟩,[⟨⟨2002895288000,2129927460000,1000000000000⟩,⟨1496897779000,1567344835000,1000000000000⟩⟩]⟩ ⟨⟨585937500000,617187500000,1000000000000⟩,[⟨⟨2690440120000,2709908565000,1000000000000⟩,⟨2317870069000,2328159184000,1000000000000⟩⟩]⟩⟩

private theorem checked : witness.span.check := by decide +kernel

#corners18 ConjectureLab.Pack18.Verified.Seed92 "research/pack-18-squares/formal/certificates/Leaf92_13.p18" [2, 7, 9, 10, 13, 16, 20]

private def domain : Input := ⟨0x1fbfcf,[⟨.x 12 2909035,true⟩, ⟨.angle 16 68 128,false⟩, ⟨.x 13 2909035,true⟩, ⟨.angle 15 39 128,false⟩, ⟨.x 12 2887251,true⟩, ⟨.angle 9 67 128,false⟩, ⟨.angle 13 67 128,false⟩, ⟨.angle 12 67 128,true⟩, ⟨.angle 10 67 128,false⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered7,trivial,⟨covered2,trivial⟩⟩,⟨covered16,⟨covered13,trivial⟩,⟨covered20,trivial⟩⟩,covered9,covered10⟩

theorem done : Leaf 92 13 :=
  leaf (i:=92) (cs:=(regions 92).getD 13 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf92_13

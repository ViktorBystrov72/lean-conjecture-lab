module

public import ConjectureLab.Pack18.Access128
public import ConjectureLab.Pack18.Verified.Seed92

/-! Terminal domain 11 of rack class 92. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf92_11
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile2 : Ticket := ⟨2,128,[
  ⟨0,2,⟨499999998,523962898,499999998,517287209⟩⟩,
  ⟨124,128,⟨499999998,524083108,499999998,517302468⟩⟩]⟩

private def tile7 : Ticket := ⟨7,128,[
  ⟨0,1,⟨1499815380,1520004044,499999998,510125278⟩⟩,
  ⟨124,128,⟨1499832978,1523947624,499999998,514392252⟩⟩]⟩

private def tile9 : Ticket := ⟨9,128,[
  ⟨73,83,⟨1997176944,2156018709,1485641354,1578353822⟩⟩]⟩

private def tile10 : Ticket := ⟨10,128,[
  ⟨73,79,⟨2681460419,2712047737,2317845794,2334896629⟩⟩]⟩

private def tile13 : Ticket := ⟨13,128,[
  ⟨0,4,⟨2494592956,2909035002,4297469790,4322876002⟩⟩]⟩

private def tile16 : Ticket := ⟨16,128,[
  ⟨124,128,⟨3301619427,3323673735,3313877682,3328167978⟩⟩]⟩

private def tile20 : Ticket := ⟨20,128,[
  ⟨0,2,⟨4301604152,4322876002,3228973854,3340957559⟩⟩,
  ⟨124,128,⟨4300844228,4322876002,3228958595,3328226915⟩⟩]⟩

private def witness : Witness :=
  ⟨[],
    ⟨tile7,[],[tile2],⟨⟨1991942325376,2039816641633,1000000000000⟩,⟨983879091198,1017937301192,1000000000000⟩⟩,1011958043000,-1000000000000,240415261195,true⟩,
    ⟨tile16,[tile13],[tile20],⟨⟨1998950375831,2037125590633,1000000000000⟩,⟨1978587115198,2008998318000,1000000000000⟩⟩,1010617018500,1017758881640,96258221156,true⟩,
    false,tile9,tile10,1690456806874,2237809373355,
    .faces ⟨⟨570312500000,648437500000,1000000000000⟩,[⟨⟨1997176944000,2156018709000,1000000000000⟩,⟨1485641354000,1578353822000,1000000000000⟩⟩]⟩ ⟨⟨570312500000,617187500000,1000000000000⟩,[⟨⟨2681460419000,2712047737000,1000000000000⟩,⟨2317845794000,2334896629000,1000000000000⟩⟩]⟩⟩

private theorem checked : witness.span.check := by decide +kernel

#corners18 ConjectureLab.Pack18.Verified.Seed92 "research/pack-18-squares/formal/certificates/Leaf92_11.p18" [2, 7, 9, 10, 13, 16, 20]

private def domain : Input := ⟨0x1fbfcf,[⟨.x 12 2909035,true⟩, ⟨.angle 16 68 128,false⟩, ⟨.x 13 2909035,true⟩, ⟨.angle 15 39 128,false⟩, ⟨.x 12 2887251,true⟩, ⟨.angle 9 67 128,false⟩, ⟨.angle 13 67 128,true⟩, ⟨.angle 12 67 128,false⟩, ⟨.angle 10 67 128,false⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered7,trivial,⟨covered2,trivial⟩⟩,⟨covered16,⟨covered13,trivial⟩,⟨covered20,trivial⟩⟩,covered9,covered10⟩

theorem done : Leaf 92 11 :=
  leaf (i:=92) (cs:=(regions 92).getD 11 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf92_11

module

public import ConjectureLab.Pack18.Access128
public import ConjectureLab.Pack18.Verified.Seed92

/-! Terminal domain 9 of rack class 92. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf92_9
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile2 : Ticket := ⟨2,128,[
  ⟨0,2,⟨499999998,524021417,499999998,517138793⟩⟩,
  ⟨124,128,⟨499999998,524146461,499999998,517154052⟩⟩]⟩

private def tile7 : Ticket := ⟨7,128,[
  ⟨0,1,⟨1499916512,1520062563,499999998,510103906⟩⟩,
  ⟨124,128,⟨1499833082,1524006142,499999998,514421434⟩⟩]⟩

private def tile9 : Ticket := ⟨9,128,[
  ⟨73,83,⟨1997216542,2146885486,1490874293,1578304361⟩⟩]⟩

private def tile10 : Ticket := ⟨10,128,[
  ⟨73,79,⟨2681049911,2712059609,2317845521,2335158090⟩⟩]⟩

private def tile13 : Ticket := ⟨13,128,[
  ⟨0,4,⟨2494744583,2909035002,4297270684,4322876002⟩⟩]⟩

private def tile16 : Ticket := ⟨16,128,[
  ⟨124,128,⟨3301618766,3324066017,3313305948,3328174108⟩⟩]⟩

private def tile20 : Ticket := ⟨20,128,[
  ⟨0,2,⟨4301603491,4322876002,3199394180,3340957559⟩⟩,
  ⟨124,128,⟨4300611244,4322876002,3199375705,3328226915⟩⟩]⟩

private def witness : Witness :=
  ⟨[],
    ⟨tile7,[],[tile2],⟨⟨1992043457376,2039875159633,1000000000000⟩,⟨983879091198,1017915929192,1000000000000⟩⟩,1011989771500,-1000000000000,240477629197,true⟩,
    ⟨tile16,[tile13],[tile20],⟨⟨1998558093831,2037126251633,1000000000000⟩,⟨1978580985198,2009570052000,1000000000000⟩⟩,1010537369500,1017855369640,96334365156,true⟩,
    false,tile9,tile10,1690456806874,2237809373355,
    .faces ⟨⟨570312500000,648437500000,1000000000000⟩,[⟨⟨1997216542000,2146885486000,1000000000000⟩,⟨1490874293000,1578304361000,1000000000000⟩⟩]⟩ ⟨⟨570312500000,617187500000,1000000000000⟩,[⟨⟨2681049911000,2712059609000,1000000000000⟩,⟨2317845521000,2335158090000,1000000000000⟩⟩]⟩⟩

private theorem checked : witness.span.check := by decide +kernel

#corners18 ConjectureLab.Pack18.Verified.Seed92 "research/pack-18-squares/formal/certificates/Leaf92_9.p18" [2, 7, 9, 10, 13, 16, 20]

private def domain : Input := ⟨0x1fbfcf,[⟨.x 12 2909035,true⟩, ⟨.angle 16 68 128,false⟩, ⟨.x 13 2909035,true⟩, ⟨.angle 15 39 128,false⟩, ⟨.x 12 2887251,true⟩, ⟨.angle 9 67 128,false⟩, ⟨.angle 13 67 128,true⟩, ⟨.angle 12 67 128,true⟩, ⟨.angle 10 67 128,false⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered7,trivial,⟨covered2,trivial⟩⟩,⟨covered16,⟨covered13,trivial⟩,⟨covered20,trivial⟩⟩,covered9,covered10⟩

theorem done : Leaf 92 9 :=
  leaf (i:=92) (cs:=(regions 92).getD 9 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf92_9

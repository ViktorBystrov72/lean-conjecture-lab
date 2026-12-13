module

public import ConjectureLab.Pack18.Shared64
public import ConjectureLab.Pack18.GuardRead

/-! Terminal domain 17 of rack class 92. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf92_17
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile3 : Ticket := ⟨3,64,[
  ⟨0,2,⟨499999998,520402366,3991150352,4322876002⟩⟩,
  ⟨63,64,⟨499999998,510460603,3991048565,4322876002⟩⟩]⟩

private def tile8 : Ticket := ⟨8,64,[
  ⟨0,2,⟨1489994961,1510399552,4303723051,4322876002⟩⟩]⟩

private def tile10 : Ticket := ⟨10,64,[
  ⟨18,20,⟨2687451991,2711547952,2501246215,2520835757⟩⟩]⟩

private def tile11 : Ticket := ⟨11,64,[
  ⟨16,20,⟨1969238851,2170357377,3216572768,3353424936⟩⟩]⟩

private def tile12 : Ticket := ⟨12,64,[
  ⟨0,1,⟨2649811105,2887251002,499999998,508513163⟩⟩,
  ⟨60,64,⟨2647436489,2887251002,499999998,527651083⟩⟩]⟩

private def tile15 : Ticket := ⟨15,64,[
  ⟨60,64,⟨3296766113,3323137548,1483252279,1505879743⟩⟩]⟩

private def tile19 : Ticket := ⟨19,64,[
  ⟨0,1,⟨4296705062,4322876002,1497232047,1651542775⟩⟩,
  ⟨61,64,⟨4296644026,4322876002,1485272155,1651894636⟩⟩]⟩

private def witness : Witness :=
  ⟨[.flipY],
    ⟨tile8,[],[tile3],⟨⟨1989019351243,2041619064196,1000000000000⟩,⟨967804876048,1019152949000,1000000000000⟩⟩,1005198663500,-1000000000000,202945374199,true⟩,
    ⟨tile15,[tile12],[tile19],⟨⟨1966474418735,2026109887000,1000000000000⟩,⟨1982212777960,2038104275225,1000000000000⟩⟩,1008846295650,1005451681000,159401811084,true⟩,
    false,tile11,tile10,1443750000000,1875000000000,
    .faces ⟨⟨523809523809,600000000000,1000000000000⟩,[⟨⟨1969238851000,2170357377000,1000000000000⟩,⟨1469451064000,1606303232000,1000000000000⟩⟩]⟩ ⟨⟨523809523809,560975609757,1000000000000⟩,[⟨⟨2687451991000,2711547952000,1000000000000⟩,⟨2302040243000,2321629785000,1000000000000⟩⟩]⟩⟩

private theorem checked : witness.span.check := by decide +kernel

#bound18 "research/pack-18-squares/formal/certificates/Leaf92_17.p18" [3, 8, 10, 11, 12, 15, 19]

private def domain : Input := ⟨0x1fbfcf,[⟨.x 12 2909035,true⟩, ⟨.angle 16 68 128,true⟩, ⟨.x 13 2887251,true⟩, ⟨.x 13 2909035,true⟩, ⟨.angle 15 39 128,false⟩, ⟨.x 12 2887251,true⟩, ⟨.angle 9 67 128,false⟩, ⟨.angle 10 53 128,true⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered8,trivial,⟨covered3,trivial⟩⟩,⟨covered15,⟨covered12,trivial⟩,⟨covered19,trivial⟩⟩,covered11,covered10⟩

theorem done : Leaf 92 17 :=
  leaf (i:=92) (cs:=(regions 92).getD 17 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf92_17

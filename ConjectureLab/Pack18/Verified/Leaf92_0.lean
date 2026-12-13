module

public import ConjectureLab.Pack18.Access256
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 0 of rack class 92. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf92_0
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile3 : Ticket := ⟨3,256,[
  ⟨0,4,⟨499999998,523271839,4301695662,4322876002⟩⟩,
  ⟨250,256,⟨499999998,523104014,4301699477,4322876002⟩⟩]⟩

private def tile8 : Ticket := ⟨8,256,[
  ⟨0,4,⟨1499857396,1523100184,4309229070,4322876002⟩⟩,
  ⟨253,256,⟨1499295546,1517894156,4315013591,4322876002⟩⟩]⟩

private def tile10 : Ticket := ⟨10,256,[
  ⟨42,68,⟨2616299080,2729563175,2453469206,2506092676⟩⟩]⟩

private def tile11 : Ticket := ⟨11,256,[
  ⟨42,67,⟨1978306069,2125699647,3241133554,3329406893⟩⟩]⟩

private def tile12 : Ticket := ⟨12,256,[
  ⟨0,4,⟨2909034998,3324340952,499999998,514625665⟩⟩,
  ⟨251,256,⟨2909034998,3323611161,499999998,509233552⟩⟩]⟩

private def tile15 : Ticket := ⟨15,256,[
  ⟨0,5,⟨3297268163,3324335999,1499717666,1515021810⟩⟩,
  ⟨251,256,⟨3301301124,3323616501,1496748550,1506455938⟩⟩]⟩

private def tile19 : Ticket := ⟨19,256,[
  ⟨0,6,⟨4295454961,4322876002,1499794572,1623661683⟩⟩,
  ⟨249,256,⟨4300216865,4322876002,1496743252,1623752306⟩⟩]⟩

private def witness : Witness :=
  ⟨[.flipY],
    ⟨tile8,[],[tile3],⟨⟨1993367104145,2038721370234,1000000000000⟩,⟨984134730731,1013756113891,1000000000000⟩⟩,1011564617500,-1000000000000,187044453232,true⟩,
    ⟨tile15,[tile12],[tile19],⟨⟨1989301276853,2045131639261,1000000000000⟩,⟨1979812539476,2016316911884,1000000000000⟩⟩,1014936359127,1005216721602,173553992270,true⟩,
    false,tile11,tile10,1749540441176,2965587797620,
    .faces ⟨⟨585139318885,718120805370,1000000000000⟩,[⟨⟨1978306069000,2125699647000,1000000000000⟩,⟨1493469107000,1581742446000,1000000000000⟩⟩]⟩ ⟨⟨580246913580,718120805370,1000000000000⟩,[⟨⟨2616299080000,2729563175000,1000000000000⟩,⟨2316783324000,2369406794000,1000000000000⟩⟩]⟩⟩

private theorem checked : witness.span.check := by decide +kernel

#enclose18 "research/pack-18-squares/formal/certificates/Leaf92_0.p18" [3, 8, 10, 11, 12, 15, 19]

private def domain : Input := ⟨0x1fbfcf,[⟨.x 12 2909035,false⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered8,trivial,⟨covered3,trivial⟩⟩,⟨covered15,⟨covered12,trivial⟩,⟨covered19,trivial⟩⟩,covered11,covered10⟩

theorem done : Leaf 92 0 :=
  leaf (i:=92) (cs:=(regions 92).getD 0 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf92_0

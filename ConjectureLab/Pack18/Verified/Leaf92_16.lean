module

public import ConjectureLab.Pack18.Access256
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 16 of rack class 92. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf92_16
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile3 : Ticket := ⟨3,256,[
  ⟨0,1,⟨499999998,500549262,4322032849,4322876002⟩⟩,
  ⟨255,256,⟨499999998,500538944,4322036663,4322876002⟩⟩]⟩

private def tile8 : Ticket := ⟨8,256,[
  ⟨0,1,⟨1499992352,1500535113,4322581386,4322876002⟩⟩]⟩

private def tile10 : Ticket := ⟨10,256,[
  ⟨66,67,⟨2702738141,2703926943,2501259302,2502068153⟩⟩]⟩

private def tile11 : Ticket := ⟨11,256,[
  ⟨65,67,⟨2006848627,2036951568,3257201435,3275840526⟩⟩]⟩

private def tile12 : Ticket := ⟨12,256,[
  ⟨254,256,⟨2499759165,2531408833,499999998,502201221⟩⟩]⟩

private def tile15 : Ticket := ⟨15,256,[
  ⟨254,255,⟨3322351578,3322872121,1495476982,1495768574⟩⟩]⟩

private def tile19 : Ticket := ⟨19,256,[
  ⟨255,256,⟨4322368941,4322876002,1499911857,1606601714⟩⟩]⟩

private def witness : Witness :=
  ⟨[.flipY],
    ⟨tile8,[],[tile3],⟨⟨1999977093443,2004441303397,1000000000000⟩,⟨996078549047,1000294614000,1000000000000⟩⟩,1000270807000,-1000000000000,273230952371,true⟩,
    ⟨tile15,[tile12],[tile19],⟨⟨1996066992216,1998563652705,1000000000000⟩,⟨1997418543204,1999686252693,1000000000000⟩⟩,999273131859,998839101500,86795410963,true⟩,
    false,tile11,tile10,1779588386194,1842277644231,
    .faces ⟨⟨585139318885,595015576324,1000000000000⟩,[⟨⟨2006848627000,2036951568000,1000000000000⟩,⟨1547035474000,1565674565000,1000000000000⟩⟩]⟩ ⟨⟨585139318885,590062111802,1000000000000⟩,[⟨⟨2702738141000,2703926943000,1000000000000⟩,⟨2320807847000,2321616698000,1000000000000⟩⟩]⟩⟩

private theorem checked : witness.span.check := by decide +kernel

#enclose18 "research/pack-18-squares/formal/certificates/Leaf92_16.p18" [3, 8, 10, 11, 12, 15, 19]

private def domain : Input := ⟨0x1fbfcf,[⟨.x 12 2909035,true⟩, ⟨.angle 16 68 128,true⟩, ⟨.x 13 2887251,true⟩, ⟨.x 13 2909035,true⟩, ⟨.angle 15 39 128,false⟩, ⟨.x 12 2887251,true⟩, ⟨.angle 9 67 128,true⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered8,trivial,⟨covered3,trivial⟩⟩,⟨covered15,⟨covered12,trivial⟩,⟨covered19,trivial⟩⟩,covered11,covered10⟩

theorem done : Leaf 92 16 :=
  leaf (i:=92) (cs:=(regions 92).getD 16 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf92_16

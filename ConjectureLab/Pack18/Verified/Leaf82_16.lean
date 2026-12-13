module

public import ConjectureLab.Pack18.Access512
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 16 of rack class 82. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf82_16
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile1 : Ticket := ⟨1,512,[
  ⟨0,2,⟨499999998,505436908,3311464241,3323497741⟩⟩,
  ⟨496,512,⟨499999998,515357392,3310251168,3325395485⟩⟩]⟩

private def tile3 : Ticket := ⟨3,512,[
  ⟨0,4,⟨499999998,1037337969,4310191492,4322876002⟩⟩,
  ⟨496,512,⟨499999998,1037791273,4307690279,4322876002⟩⟩]⟩

private def tile6 : Ticket := ⟨6,512,[
  ⟨306,354,⟨1331530261,1372063449,2384582666,2394744418⟩⟩]⟩

private def tile10 : Ticket := ⟨10,512,[
  ⟨304,356,⟨2451636608,2508028558,2428737090,2462063177⟩⟩]⟩

private def tile12 : Ticket := ⟨12,512,[
  ⟨0,9,⟨2909782998,3335345418,499999998,516281222⟩⟩,
  ⟨499,512,⟨2909782998,3324142761,499999998,514437057⟩⟩]⟩

private def tile15 : Ticket := ⟨15,512,[
  ⟨0,10,⟨3319352725,3336441960,1499547571,1516935055⟩⟩,
  ⟨500,512,⟨3312875718,3324145822,1498378233,1511261186⟩⟩]⟩

private def tile19 : Ticket := ⟨19,512,[
  ⟨0,10,⟨4304920939,4322876002,1499740607,2324179026⟩⟩,
  ⟨502,512,⟨4313660022,4322876002,1498377676,2324163767⟩⟩]⟩

private def witness : Witness :=
  ⟨[.flipY],
    ⟨tile1,[tile3],[],⟨⟨983879091198,1015357392000,1000000000000⟩,⟨1995456810047,2028493849633,1000000000000⟩⟩,-1000000000000,1006333118000,278430611366,true⟩,
    ⟨tile15,[tile12],[tile19],⟨⟨1986052715737,2023047077261,1000000000000⟩,⟨1979642444476,2023117226489,1000000000000⟩⟩,1002194550500,1006936823864,182834059613,true⟩,
    false,tile6,tile10,371444873595,545230263158,
    .faces ⟨⟨182448036951,251833740832,1000000000000⟩,[⟨⟨1331530261000,1372063449000,1000000000000⟩,⟨2428131582000,2438293334000,1000000000000⟩⟩]⟩ ⟨⟨179723502304,254901960785,1000000000000⟩,[⟨⟨2451636608000,2508028558000,1000000000000⟩,⟨2360812823000,2394138910000,1000000000000⟩⟩]⟩⟩

private theorem checked : witness.span.check := by decide +kernel

#enclose18 "research/pack-18-squares/formal/certificates/Leaf82_16.p18" [1, 3, 6, 10, 12, 15, 19]

private def domain : Input := ⟨0x1fb7ef,[⟨.x 12 2909783,false⟩, ⟨.angle 10 64 128,false⟩, ⟨.y 1 2909783,false⟩, ⟨.angle 10 42 128,false⟩, ⟨.x 12 2903610,false⟩, ⟨.x 13 2930239,false⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered1,⟨covered3,trivial⟩,trivial⟩,⟨covered15,⟨covered12,trivial⟩,⟨covered19,trivial⟩⟩,covered6,covered10⟩

theorem done : Leaf 82 16 :=
  leaf (i:=82) (cs:=(regions 82).getD 16 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf82_16

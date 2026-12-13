module

public import ConjectureLab.Pack18.Access512
public import ConjectureLab.Pack18.Verified.Seed53Mid

/-! Terminal domain 29 of rack class 53. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf53_29
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile2 : Ticket := ⟨2,512,[
  ⟨0,4,⟨499999998,507013679,499999998,514586299⟩⟩,
  ⟨508,512,⟨499999998,506146263,499999998,515178572⟩⟩]⟩

private def tile7 : Ticket := ⟨7,512,[
  ⟨0,5,⟨1499942032,1507103735,499999998,516299586⟩⟩,
  ⟨508,512,⟨1499935103,1505075251,499999998,511379288⟩⟩]⟩

private def tile9 : Ticket := ⟨9,512,[
  ⟨89,97,⟨2290401451,2320926629,1571476142,1625213188⟩⟩,
  ⟨97,105,⟨2272855414,2312718496,1569901633,1631872897⟩⟩,
  ⟨105,113,⟨2257825732,2301873579,1567072337,1632304755⟩⟩]⟩

private def tile15 : Ticket := ⟨15,512,[
  ⟨89,97,⟨3440634337,3457000222,1390978795,1412876002⟩⟩,
  ⟨97,105,⟨3445878703,3466376617,1387989710,1412876002⟩⟩,
  ⟨105,113,⟨3451612636,3475208876,1386452103,1412876002⟩⟩,
  ⟨113,119,⟨3458948441,3481448385,1386365697,1412876002⟩⟩]⟩

private def tile18 : Ticket := ⟨18,512,[
  ⟨0,4,⟨4315861406,4322876002,4308726336,4322876002⟩⟩,
  ⟨508,512,⟨4316419652,4322876002,4308142850,4322876002⟩⟩]⟩

private def tile19 : Ticket := ⟨19,512,[
  ⟨0,8,⟨4308671280,4322876002,2310985865,2326530075⟩⟩,
  ⟨509,512,⟨4318222277,4322876002,2313452267,2323834840⟩⟩]⟩

private def tile20 : Ticket := ⟨20,512,[
  ⟨0,8,⟨3835101918,4322876002,3308858905,3323795230⟩⟩,
  ⟨505,512,⟨3835240957,4322876002,3310734031,3323829366⟩⟩]⟩

private def witness : Witness :=
  ⟨[.flipX, .flipY],
    ⟨tile19,[tile18, tile20],[],⟨⟨984134730731,1014204720000,1000000000000⟩,⟨2996094256071,3027511321234,1000000000000⟩⟩,0,2005181510000,725113293467,false⟩,
    ⟨tile7,[tile2],[],⟨⟨996063111216,1026064279767,1000000000000⟩,⟨1990081979896,2008996759320,1000000000000⟩⟩,0,1002501065727,802103522785,false⟩,
    true,tile15,tile9,416139633420,461593817753,
    .chord⟩

private theorem checked : witness.span.check := by decide +kernel

#corners18 ConjectureLab.Pack18.Verified.Seed53Mid "research/pack-18-squares/formal/certificates/Leaf53_29.p18" [2, 7, 9, 15, 18, 19, 20]

private def domain : Input := ⟨0x1efbef,[⟨.y 5 3410000,false⟩, ⟨.x 15 3410000,false⟩, ⟨.x 5 1412876,true⟩, ⟨.y 15 1412876,true⟩, ⟨.y 5 3415000,true⟩, ⟨.angle 11 29 128,false⟩, ⟨.angle 5 26 128,false⟩, ⟨.angle 9 28 128,true⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered19,⟨covered18,⟨covered20,trivial⟩⟩,trivial⟩,⟨covered7,⟨covered2,trivial⟩,trivial⟩,covered15,covered9⟩

theorem done : Leaf 53 29 :=
  leaf (i:=53) (cs:=(regions 53).getD 29 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf53_29

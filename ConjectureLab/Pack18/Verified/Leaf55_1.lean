module

public import ConjectureLab.Pack18.Access512
public import ConjectureLab.Pack18.Verified.Seed55Start

/-! Terminal domain 1 of rack class 55. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf55_1
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile1 : Ticket := ⟨1,512,[
  ⟨0,3,⟨499999998,504439300,2496535388,2501532309⟩⟩]⟩

private def tile2 : Ticket := ⟨2,512,[
  ⟨0,1,⟨499999998,507040050,499999998,503835570⟩⟩,
  ⟨508,512,⟨499999998,506986553,499999998,504506868⟩⟩]⟩

private def tile4 : Ticket := ⟨4,512,[
  ⟨0,3,⟨1064047971,1092117664,1499645328,1504576760⟩⟩,
  ⟨510,512,⟨1065908492,1089205258,1499967362,1501877923⟩⟩]⟩

private def tile5 : Ticket := ⟨5,512,[
  ⟨104,126,⟨1333495089,1357782487,3391210069,3436294959⟩⟩,
  ⟨130,131,⟨1327956692,1358804747,3380982705,3435531218⟩⟩]⟩

private def tile11 : Ticket := ⟨11,512,[
  ⟨134,143,⟨2569365926,2594623627,3222009923,3260194689⟩⟩]⟩

private def tile13 : Ticket := ⟨13,512,[
  ⟨0,3,⟨3318403541,3322955381,4313607501,4322876002⟩⟩,
  ⟨510,512,⟨3319227360,3324032706,4314664624,4322876002⟩⟩]⟩

private def tile18 : Ticket := ⟨18,512,[
  ⟨0,3,⟨4318401617,4322876002,4310086907,4322876002⟩⟩,
  ⟨509,512,⟨4318402571,4322876002,4310087861,4322876002⟩⟩]⟩

private def witness : Witness :=
  ⟨[],
    ⟨tile1,[tile2, tile4],[],⟨⟨994106493062,1004439300000,1000000000000⟩,⟨2996501056903,3007391482842,1000000000000⟩⟩,0,2000556074000,789144838925,false⟩,
    ⟨tile13,[tile18],[],⟨⟨998039228704,1015127672842,1000000000000⟩,⟨1994027114062,2005605579669,1000000000000⟩⟩,0,1002197501000,794006385782,false⟩,
    true,tile5,tile11,423733129615,605854486026,
    .faces ⟨⟨203125000000,255859375000,1000000000000⟩,[⟨⟨1327956692000,1358804747000,1000000000000⟩,⟨3380982705000,3436294959000,1000000000000⟩⟩]⟩ ⟨⟨261718750000,279296875000,1000000000000⟩,[⟨⟨2569365926000,2594623627000,1000000000000⟩,⟨3222009923000,3260194689000,1000000000000⟩⟩]⟩⟩

private theorem checked : witness.span.check := by decide +kernel

#corners18 ConjectureLab.Pack18.Verified.Seed55Start "research/pack-18-squares/formal/certificates/Leaf55_1.p18" [1, 2, 4, 5, 11, 13, 18]

private def domain : Input := ⟨0x1efbfe,[⟨.x 9 2240000,false⟩, ⟨.x 9 2255000,true⟩, ⟨.angle 15 27 128,true⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered1,⟨covered2,⟨covered4,trivial⟩⟩,trivial⟩,⟨covered13,⟨covered18,trivial⟩,trivial⟩,covered5,covered11⟩

theorem done : Leaf 55 1 :=
  leaf (i:=55) (cs:=(regions 55).getD 1 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf55_1

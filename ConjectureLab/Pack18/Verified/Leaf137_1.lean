module

public import ConjectureLab.Pack18.Access512
public import ConjectureLab.Pack18.SparseRead

/-! Terminal domain 1 of rack class 137. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Leaf137_1
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

private def tile3 : Ticket := ⟨3,512,[
  ⟨0,5,⟨499999998,511345559,4031518006,4322876002⟩⟩,
  ⟨506,512,⟨499999998,510214113,4031498995,4322876002⟩⟩]⟩

private def tile8 : Ticket := ⟨8,512,[
  ⟨0,5,⟨1498867582,1510213143,4314544999,4322876002⟩⟩,
  ⟨509,512,⟨1499993045,1507744142,4319408558,4322876002⟩⟩]⟩

private def tile11 : Ticket := ⟨11,512,[
  ⟨92,128,⟨2011861616,2107333108,3264763269,3315571604⟩⟩]⟩

private def tile12 : Ticket := ⟨12,512,[
  ⟨0,2,⟨2499595590,2909031002,499999998,504413612⟩⟩,
  ⟨497,512,⟨2499437265,2909031002,499999998,513723094⟩⟩]⟩

private def tile14 : Ticket := ⟨14,512,[
  ⟨92,128,⟨2716529987,2810313948,2507572613,2557486983⟩⟩]⟩

private def tile15 : Ticket := ⟨15,512,[
  ⟨0,4,⟨3311919115,3323214741,1499367294,1506254330⟩⟩,
  ⟨497,512,⟨3309974469,3322885406,1490035255,1503193398⟩⟩]⟩

private def tile19 : Ticket := ⟨19,512,[
  ⟨0,4,⟨4311580463,4322876002,1499367645,1587544596⟩⟩,
  ⟨499,512,⟨4310488393,4322876002,1491193046,1587543642⟩⟩]⟩

private def witness : Witness :=
  ⟨[.flipY],
    ⟨tile8,[],[tile3],⟨⟨1997046141071,2019977836767,1000000000000⟩,⟨990139945896,1008331001000,1000000000000⟩⟩,1005106570500,-1000000000000,143406066269,true⟩,
    ⟨tile15,[tile12],[tile19],⟨⟨1984906719408,2018768908192,1000000000000⟩,⟨1989814299805,2018056317398,1000000000000⟩⟩,1005184696461,1001879174500,90123149300,true⟩,
    false,tile11,tile14,1875000000000,2692764945653,
    .faces ⟨⟨600000000000,695364238411,1000000000000⟩,[⟨⟨2011861616000,2107333108000,1000000000000⟩,⟨1507304396000,1558112731000,1000000000000⟩⟩]⟩ ⟨⟨600000000000,695364238411,1000000000000⟩,[⟨⟨2716529987000,2810313948000,1000000000000⟩,⟨2265389017000,2315303387000,1000000000000⟩⟩]⟩⟩

private theorem checked : witness.span.check := by decide +kernel

#enclose18 "research/pack-18-squares/formal/certificates/Leaf137_1.p18" [3, 8, 11, 12, 14, 15, 19]

private def domain : Input := ⟨0x1ffbcf,[⟨.x 12 2909031,true⟩, ⟨.angle 9 64 128,true⟩]⟩

private theorem ready : witness.valid domain := ⟨⟨covered8,trivial,⟨covered3,trivial⟩⟩,⟨covered15,⟨covered12,trivial⟩,⟨covered19,trivial⟩⟩,covered11,covered14⟩

theorem done : Leaf 137 1 :=
  leaf (i:=137) (cs:=(regions 137).getD 1 []) (guarded ready checked)
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.Leaf137_1

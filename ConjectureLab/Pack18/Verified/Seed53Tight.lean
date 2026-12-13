module

public import ConjectureLab.Pack18.Access512
public import ConjectureLab.Pack18.BranchRead

/-! Certified rows on a common domain before adding branch restrictions. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.Seed53Tight

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#seed18 "research/pack-18-squares/formal/certificates/Seed53Tight.p18"

end ConjectureLab.Pack18.Verified.Seed53Tight

import RemoteShell
import RemoteReconstruct
import RemoteVolumeSets

/-!
# The ordinary and relaxed problems as optimization over null boundaries

The objective is the volume reconstructed in any one fixed direction.
The moving set itself need have no volume. The optimizers correspond
at the full value, without taking limits or changing the motion.
-/

namespace OrourkeSofa.Remote.ShellVolume

open Set MeasureTheory Limit PoseClass Reconstruct ClassMax
noncomputable section

variable {M v : ℝ} {B C Z : Set P} {d : P}

def surface (Z : Set P) := IsCompact Z ∧ IsConnected Z ∧ volume Z = 0

def weight (d : P) (Z : Set P) := vol (fill d Z)

theorem same_trans (h : same B C) (i : same C Z) : same B Z :=
  ⟨compose h.1 i.1,compose i.2 h.2⟩

theorem generate (c : IsCompact B) (k : IsConnected B) (hd : d ≠ 0) :
    ∃ Z, surface Z ∧ same B Z ∧ B ⊆ fill d Z ∧ Z = frontier (fill d Z) ∧ vol B ≤ weight d Z := by
  obtain ⟨C,a,b,i,h,s⟩ := PoseClass.complete c k
  obtain ⟨u,t,z,r⟩ := Shell.representative s a b
  refine ⟨frontier C,⟨u,t,z⟩,same_trans h r,?_⟩
  rw [weight,known s a b hd]
  exact ⟨i,rfl,Grow.mono i a⟩

theorem ordinary (hm : 0 < M) (hv : 0 ≤ v) (hd : d ≠ 0) :
    v ∈ physicalVolumes M ↔ ∃ Z, surface Z ∧ travels M Z ∧ v ≤ weight d Z := by
  constructor
  · rintro ⟨T,c,k,p,rfl⟩
    obtain ⟨U,u,h,_,_,b⟩ := generate c k hd
    exact ⟨U,u,ClassMax.passage hm h.1 p,b⟩
  · rintro ⟨U,⟨a,b,_⟩,p,l⟩
    obtain ⟨i,j,h⟩ := valid a b d
    exact VolumeSets.smaller hm ⟨_,i,j,ClassMax.passage hm h.1 p,rfl⟩ hv l

theorem relaxed (hm : 0 < M) (hv : 0 ≤ v) (hd : d ≠ 0) :
    v ∈ relaxedVolumes M ↔ ∃ Z, surface Z ∧ physicalContinuum M Z ∧ v ≤ weight d Z := by
  constructor
  · rintro ⟨T,c,k,p,rfl⟩
    obtain ⟨U,u,h,_,_,b⟩ := generate c k hd
    exact ⟨U,u,trace hm h.1 p,b⟩
  · rintro ⟨U,⟨a,b,_⟩,p,l⟩
    obtain ⟨i,j,h⟩ := valid a b d
    exact VolumeSets.relaxed_smaller hm ⟨_,i,j,trace hm h.1 p,rfl⟩ hv l

theorem maximum (hm : 0 < M) (hd : d ≠ 0) :
    Margins.valueAt M ∈ physicalVolumes M ↔ ∃ Z, surface Z ∧ travels M Z ∧
      Z = frontier (fill d Z) ∧ weight d Z = Margins.valueAt M := by
  constructor
  · rintro ⟨T,c,k,p,e⟩
    have s := Saturation.ordinary hm p e
    obtain ⟨u,t,z,h⟩ := Shell.representative s c k
    refine ⟨_,⟨u,t,z⟩,ClassMax.passage hm h.1 p,?_⟩
    rw [weight,known s c k hd]
    exact ⟨rfl,e⟩
  · rintro ⟨U,⟨a,b,_⟩,p,_,e⟩
    obtain ⟨i,j,h⟩ := valid a b d
    exact ⟨_,i,j,ClassMax.passage hm h.1 p,e⟩

theorem relaxed_maximum (hm : 0 < M) (hd : d ≠ 0) :
    ∃ Z, surface Z ∧ physicalContinuum M Z ∧ Z = frontier (fill d Z) ∧
      weight d Z = LeftLimit.relaxedAt M := by
  obtain ⟨T,c,k,p,e⟩ := (LeftLimit.maximum hm).1.1
  obtain ⟨u,t,z,h⟩ := Shell.relaxed c k hm p e
  refine ⟨_,⟨u,t,z⟩,trace hm h.1 p,?_⟩
  rw [weight,known (Saturation.relaxed hm p e) c k hd]
  exact ⟨rfl,e⟩

theorem capacity (hm : 0 < M) (k : IsConnected B) (p : physicalContinuum M B) (hd : d ≠ 0) :
    ∃ Z, surface Z ∧ same B Z ∧ Z = frontier (fill d Z) ∧
      ClassMax.volumes B = Icc 0 (weight d Z) := by
  obtain ⟨T,c,b,h,e⟩ := ClassMax.interval k hm p
  obtain ⟨U,u,r,_,g,l⟩ := generate c b hd
  have a := same_trans h r
  obtain ⟨i,j,q⟩ := valid u.1 u.2.1 d
  have m : weight d U ∈ ClassMax.volumes B := ⟨_,i,j,same_trans a q,rfl⟩
  rw [e] at m
  exact ⟨U,u,a,g,by rw [le_antisymm m.2 l,e]⟩

theorem six (hd : d ≠ 0) :
    Distant.V ∈ physicalVolumes 6 ↔ ∃ Z, surface Z ∧ travels 6 Z ∧
      Z = frontier (fill d Z) ∧ weight d Z = Distant.V := by
  have e : Margins.valueAt 6 = Distant.V := (Discrete.integer_series le_rfl).2.1
  rw [← e]
  exact maximum (by norm_num) hd

#print axioms same_trans
#print axioms generate
#print axioms ordinary
#print axioms relaxed
#print axioms maximum
#print axioms relaxed_maximum
#print axioms capacity
#print axioms six

end
end OrourkeSofa.Remote.ShellVolume

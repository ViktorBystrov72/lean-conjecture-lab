module

public import ConjectureLab.Pack18.SparseProof

/-! # Reuse of a verified restriction on several smaller domains -/
@[expose] public section
namespace ConjectureLab.Pack18.Clip

def Refines (s parent : Input) :=
  s.mask = parent.mask ∧ strong s.region parent.region

theorem refines_of_check (s parent : Input)
    (ok : s.mask == parent.mask && strong s.region parent.region) : Refines s parent := by
  simpa only [Refines,Bool.and_eq_true,beq_iff_eq] using ok

theorem Refines.instance {s parent : Input} (u : Refines s parent)
    {L : ℝ} {a : Mark → Pose} (h : Instance s L a) : Instance parent L a := by
  have eq : parent.used = s.used := by unfold Input.used; rw [u.1]
  exact ⟨h.small,by rw [eq]; exact h.valid,by rw [eq]; exact h.apart,strong_sound u.2 h.cuts⟩

theorem Cells.inheritRow (s parent : Input) (u : Refines s parent)
    (K : Nat) (m : Mark) (r : Cells) (h : Cells.Certified parent K m r) : Cells.Certified s K m r :=
  ⟨h.grid,by unfold Input.used; rw [u.1]; exact h.used,
    fun L a d => h.holds L a (u.instance d)⟩

end ConjectureLab.Pack18.Clip

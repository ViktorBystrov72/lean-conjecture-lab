module

public import ConjectureLab.CollatzCoalescenceEstimate

/-!
# Lifting a synchronized interval without spending another odd step
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Fusion Finset

variable {L h p a t x : ℕ}

theorem even_extension (t x : ℕ) :
    ∃ z, oddSteps (t+1) (2^t*z+x) = oddSteps t x := by
  have a : 3^(oddSteps t x)%2 = 1 := by
    rw [Nat.pow_mod]
    simp
  by_cases b : orbit shortcut t x%2=0
  · refine ⟨0,?_⟩
    rw [mul_zero,zero_add,oddSteps_add]
    simp [oddSteps,b]
  have e : (3^(oddSteps t x)+orbit shortcut t x)%2=0 := by omega
  refine ⟨1,?_⟩
  rw [oddSteps_add,oddSteps_affine,orbit_shortcut_affine,mul_one]
  simp [oddSteps,e]

theorem lift (r : Run t x L) (l : t ≤ h) :
    ∃ z, Run h z L ∧ oddSteps h z = oddSteps t x ∧ z ≡ x [MOD 2^t] := by
  induction h, l using Nat.le_induction with
  | base => exact ⟨x,r,rfl,Nat.ModEq.refl _⟩
  | succ h l ih =>
    obtain ⟨v,b,c,g⟩ := ih
    obtain ⟨z,e⟩ := even_extension h v
    have f : 2^h*z+v ≡ v [MOD 2^h] := Nat.mul_add_mod _ _ _
    exact ⟨_,(b.shift z).next (Nat.le_succ h),e.trans c,
      (f.of_dvd (Nat.pow_dvd_pow 2 l)).trans g⟩

/-- Cut a long run or extend a short one by adjusting only high bits. -/
theorem seed_of_run (r : Run t x L) (l : oddSteps t x ≤ p) (h : ℕ) :
    ∃ a ∈ seeds L h p, oddSteps h a ≤ oddSteps t x := by
  rcases le_total t h with u|u
  · obtain ⟨z,b,c,_⟩ := lift r u
    refine ⟨z%2^h,seed_iff.mpr (fun i v => ?_),?_⟩
    · exact (b i v).2.symm.trans_le (c.trans_le l)
    exact ((shortcut_digit_split h z).1.trans c).le
  refine ⟨x%2^h,seed_iff.mpr (fun i v => ?_),?_⟩
  · exact (oddSteps_mono u _).trans ((r i v).2.symm.trans_le l)
  exact (shortcut_digit_split h x).1.trans_le (oddSteps_mono u _)

theorem Cut.le (c : Cut L h p) (r : Run t x L) : p ≤ oddSteps t x := by
  by_contra! l
  obtain ⟨a,v,b⟩ := seed_of_run r l.le h
  exact l.not_ge ((c.weight a v).symm.trans_le b)

theorem Cut.empty (c : Cut L h p) {d : ℕ} (l : d < p) (k y : ℕ) :
    windows L k d y = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x w
  obtain ⟨a,r⟩ := windows_path.mp w
  exact l.not_ge ((c.le r).trans_eq a.2)

end ConjectureLab.Collatz.Coalescence

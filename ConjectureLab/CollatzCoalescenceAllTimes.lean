module

public import ConjectureLab.CollatzCoalescenceEquation

/-!
# Classifying minimum-weight windows at every shortcut time
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Fusion Frontier

variable {L h p a k y x : ℕ}

theorem Cut.all_times (c : Cut L h p) :
    x ∈ windows L k p y ↔ ∃ a ∈ seeds L h p, Ready L k p a ∧
      2^k*y+3^p*a = 2^h*orbit shortcut h a+3^p*x := by
  refine ⟨fun v => ?_,?_⟩
  · obtain ⟨path,r⟩ := windows_path.mp v
    have extend (a : ℕ) (b : a ∈ seeds L h p) (s : ℕ) (l : s ≤ k)
        (u : Run s a L) (f : oddSteps s a = p) (g : x ≡ a [MOD 2^s]) :
        Ready L k p a ∧ 2^k*y+3^p*a = 2^h*orbit shortcut h a+3^p*x := by
      have e := offset_eq g f
      rw [← restore,← restore,(count_eq g).trans f,f,image_of_path path] at e
      exact ⟨⟨s,l,u,f⟩,by rw [← restore,c.weight a b]; exact e⟩
    rcases le_total h k with l|l
    · have b : x%2^h ∈ seeds L h p := seed_iff.mpr fun i w =>
        (oddSteps_mono l _).trans_eq (mem.mp (windows_mem.mp v i w)).2
      exact ⟨_,b,extend _ b h l (c.ready _ b) (c.weight _ b) (Nat.mod_mod x _).symm⟩
    obtain ⟨z,m,f,g⟩ := lift r l
    have w : x ≡ z%2^h [MOD 2^k] :=
      g.symm.trans ((Nat.mod_modEq z (2^h)).symm.of_dvd (Nat.pow_dvd_pow _ l))
    have b : z%2^h ∈ seeds L h p := seed_iff.mpr fun i u =>
      ((m i u).2.symm.trans (f.trans path.2)).le
    exact ⟨_,b,extend _ b k le_rfl (r.congr w.symm) ((count_eq w.symm).trans path.2) w⟩
  rintro ⟨a,b,w,e⟩
  exact from_equation (c.ready a b) (c.weight a b) w e

theorem ready_iff {s i : ℕ} (r : Run (s+1) a L) (u : oddSteps (s+1) a = p)
    (l : i ≤ L) (v : oddSteps s (a+i) < p) : Ready L k p a ↔ s+1 ≤ k := by
  refine ⟨fun ⟨t,b,f,g⟩ => ?_,fun w => ⟨_,w,r,u⟩⟩
  by_contra! e
  have m := oddSteps_mono (show t ≤ s by omega) (a+i)
  exact v.not_ge (((f i l).2.symm.trans g).symm.trans_le m)

/-- If only one prefix survives, its offset and last odd position
give a necessary and sufficient condition with no exceptions. -/
theorem singleton {s i : ℕ} (c : Cut L h p) (f : seeds L h p = {a})
    (r : Run (s+1) a L) (u : oddSteps (s+1) a = p)
    (l : i ≤ L) (v : oddSteps s (a+i) < p) :
    x ∈ windows L k p y ↔ s+1 ≤ k ∧ 2^k*y+3^p*a = 2^h*orbit shortcut h a+3^p*x := by
  rw [c.all_times,f]
  simp only [Finset.mem_singleton,exists_eq_left,ready_iff r u l v]

end ConjectureLab.Collatz.Coalescence

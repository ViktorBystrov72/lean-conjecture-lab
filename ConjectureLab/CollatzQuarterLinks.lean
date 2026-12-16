module

public import ConjectureLab.CollatzQuarterWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short exact links at a common center

Only a local path is tested at an edge. The real-valued listing predicate
has a version using natural numbers when the center is the initial level.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Quarter

open Partners Finset

variable {x y z i j k a r t u L s R : ℕ} {C H : ℝ}

/-- The centered inequality uses the proposed date, count and value only. -/
def Listed (H C : ℝ) (i a y : ℕ) : Prop :=
  |(4 * (y:ℝ)+1) * 2^i - C * 3^a| ≤ H * 2^i

theorem actual :
    Listed H C i (oddSteps i x) (orbit shortcut i x) ↔ Fits x i H C :=
  fits_iff.symm

/-- The one-sided version used on a grid after a restart at x. -/
def Cell (R x i a y : ℕ) : Prop :=
  (4*x+1)*3^a ≤ (4*y+1)*2^i ∧ (4*y+1)*2^i ≤ (4*x+1)*3^a + R*2^i

instance (R x i a y : ℕ) : Decidable (Cell R x i a y) := by
  unfold Cell
  infer_instance

theorem cell_iff (p : Path i a x y) :
    Cell R x i a y ↔ Fits x i R (level x 0) := by
  have eq : level x 0 = 4*(x:ℝ)+1 := by simp [level,weight,oddSteps,orbit]
  have l := (increasing x).monotone (Nat.zero_le i)
  rw [Fits,abs_of_nonneg (sub_nonneg.mpr l)]
  rw [eq,level,weight,p.1,p.2] at l ⊢
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (3:ℝ)^a)] at l
  rw [← mul_div_assoc,← mul_div_assoc,
    div_sub' (by positivity : (3:ℝ)^a ≠ 0),
    div_le_div_iff_of_pos_right (by positivity : 0 < (3:ℝ)^a),
    mul_comm ((3:ℝ)^a), sub_le_iff_le_add',Cell]
  have n : (4*x+1)*3^a ≤ (4*y+1)*2^i := by exact_mod_cast l
  rw [and_iff_right n]
  exact_mod_cast Iff.rfl

theorem cell_width (p : Cell R x i a y) (q : Cell R x i a z) :
    4*y ≤ 4*z+R := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos i)
  rw [Nat.add_mul]
  have h := p.2.trans (Nat.add_le_add_right q.1 _)
  rw [Nat.add_mul,Nat.add_mul (4*z),one_mul] at h
  omega

/-- Always use the first listed subsequent state or the first visit. -/
inductive Links (L : ℕ) (H C : ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | stop (s a : ℕ) : Links L H C s a 1 s a
  | advance {s a y t u k r z : ℕ}
    (pos : 0 < k) (short : k ≤ L) (part : Path k r y z)
    (before : ∀ j < k, 1 < orbit shortcut j y)
    (skip : ∀ j, 0 < j → j < k →
      ¬ Listed H C (s+j) (a+oddSteps j y) (orbit shortcut j y))
    (target : z = 1 ∨ Listed H C (s+k) (a+r) z)
    (tail : Links L H C (s+k) (a+r) z t u) :
    Links L H C s a y t u

theorem Links.trace (p : Links L H C s a y t u)
    (path : Path s a x y) (above : ∀ i < s, 1 < orbit shortcut i x) :
    (Path t u x 1 ∧ ∀ i < t, 1 < orbit shortcut i x) ∧
    ∀ i, s ≤ i → i+L < t → Window x (i+1) (i+L) H C := by
  induction p with
  | stop => exact ⟨⟨path,above⟩,fun _ _ _ => False.elim (by omega)⟩
  | @advance s a y t u k r z _ short part before _ target _ ih =>
    have v := path.join part
    have b : ∀ i < s+k, 1 < orbit shortcut i x := by
      intro i h
      rcases lt_or_ge i s with l|l
      · exact above i l
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [shortcut_orbit_add,path.1]
      exact before j (by omega)
    obtain ⟨c,f⟩ := ih v b
    refine ⟨c,fun i lo hi => ?_⟩
    rcases lt_or_ge i (s+k) with l|l
    · refine ⟨s+k,mem_Icc.mpr ⟨by omega,by omega⟩,actual.mp ?_⟩
      rw [v.1,v.2]
      apply target.resolve_left
      have h := c.2 (s+k) (by omega)
      rw [v.1] at h
      omega
    exact f i l hi

theorem Links.sound (p : Links L H C 0 0 x t u) :
    Fusion.First t u x 1 ∧ Covered x L t H C := by
  obtain ⟨⟨a,b⟩,f⟩ := p.trace ⟨rfl,rfl⟩ (by simp)
  refine ⟨⟨a,?_,?_⟩,fun i => f i (Nat.zero_le i)⟩
  · rw [← a.2,Periods.expand,a.1]
  rw [← a.2]
  exact Fusion.expand_above b

private theorem complete_aux (_p : 0 < L) (c : Covered x L t H C)
    (hit : orbit shortcut t x = 1) (above : ∀ i < t, 1 < orbit shortcut i x)
    (hs : s ≤ t) (N : ℕ) (room : t ≤ s+N) :
    Links L H C s (oddSteps s x) (orbit shortcut s x) t (oddSteps t x) := by
  classical
  induction N using Nat.strong_induction_on generalizing s with
  | ind N ih =>
    rcases hs.eq_or_lt with e|e
    · subst s
      rw [hit]
      exact .stop _ _
    let P (k : ℕ) := 0 < k ∧ k ≤ L ∧ s+k ≤ t ∧ (s+k=t ∨ Fits x (s+k) H C)
    have ex : ∃ k, P k := by
      by_cases g : t ≤ s+L
      · exact ⟨t-s,by omega,by omega,by omega,Or.inl (by omega)⟩
      obtain ⟨i,m,v⟩ := c s (by omega)
      obtain ⟨a,b⟩ := mem_Icc.mp m
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ i by omega)
      exact ⟨k,by omega,by omega,by omega,Or.inr v⟩
    let k := Nat.find ex
    obtain ⟨pos,short,le,good⟩ : P k := Nat.find_spec ex
    have next := ih (N-k) (by omega) le (by omega)
    have step : orbit shortcut (s+k) x = 1 ∨
        Listed H C (s+k) (oddSteps (s+k) x) (orbit shortcut (s+k) x) := by
      rcases good with f|f
      · exact Or.inl (by rw [f,hit])
      exact Or.inr (actual.mpr f)
    rw [oddSteps_add,shortcut_orbit_add] at step next
    refine .advance pos short ⟨rfl,rfl⟩ ?_ ?_ step next
    · intro j l
      rw [← shortcut_orbit_add]
      exact above (s+j) (by omega)
    intro j l r g
    rw [← oddSteps_add,← shortcut_orbit_add] at g
    exact Nat.find_min ex r ⟨l,by omega,by omega,Or.inr (actual.mp g)⟩

theorem links_iff (p : 0 < L) :
    Links L H C 0 0 x t u ↔ Fusion.First t u x 1 ∧ Covered x L t H C := by
  refine ⟨Links.sound,?_⟩
  rintro ⟨first,c⟩
  have above : ∀ i < t, 1 < orbit shortcut i x := by
    intro i v
    rw [← Periods.expand]
    apply first.2.2
    rw [← first.1.2]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le v.le
    rw [oddSteps_add]
    omega
  rw [← first.1.2]
  exact complete_aux p c first.1.1 above (Nat.zero_le t) t (by omega)

end ConjectureLab.Collatz.Quarter

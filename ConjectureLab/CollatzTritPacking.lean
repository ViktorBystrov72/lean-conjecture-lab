module

public import ConjectureLab.CollatzTritSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packing reciprocals in blocks of nineteen
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

open Real Periods Joint Savings InverseMass ResidueBounds

theorem packed (h : ∀ i < 19, 3145728 ≤ orbit shortcut i x)
    (S : Finset ℕ) (w : S ⊆ range 19) (B : ℝ) (g : ∀ i ∈ S, reciprocal x i ≤ B) :
    ∑ i ∈ S, reciprocal x i ≤ B*(1-(39/41)^S.card)*(41/2) := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with a|a
    · simp [a]
    obtain ⟨i,u,e⟩ := exists_max_image S (reciprocal x) a
    have p (j : ℕ) (hj : j ∈ S.erase i) : reciprocal x j ≤ (39/41)*B := by
      obtain ⟨ne,v⟩ := mem_erase.mp hj
      have l := mem_range.mp (w v)
      have m := mem_range.mp (w u)
      have y := e j v
      have r := g i u
      have q : 0 ≤ reciprocal x i := by unfold reciprocal; positivity
      rcases lt_or_gt_of_ne ne with t|t
      · rcases separated h t m with f|f <;> linarith only [f,y,r,q]
      rcases separated h t l with f|f <;> linarith only [f,y,r,q]
    have b := ih (S.erase i) (erase_ssubset u) ((erase_subset _ _).trans w) _ p
    have z : S.card = (S.erase i).card+1 := by
      rw [card_erase_of_mem u]; have := Finset.card_pos.mpr a; omega
    rw [← sum_erase_add _ _ u,z,pow_succ]
    linarith only [b,g i u]

theorem reciprocal_cap {i : ℕ} (h : 3145728 ≤ orbit shortcut i x) :
    reciprocal x i ≤ 1/3145728 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)

theorem nineteen (h : ∀ i < 19, 3145728 ≤ orbit shortcut i x) :
    3145728 * (∑ i ∈ range 19, reciprocal x i) ≤ 38/3 := by
  have v := packed h (range 19) (by simp) (1/3145728)
    (fun i a => reciprocal_cap (h i (mem_range.mp a)))
  rw [card_range] at v
  linarith only [v]

theorem reciprocal_sum (h : ∀ i < t, 3145728 ≤ orbit shortcut i x) :
    3145728 * (∑ i ∈ range t, reciprocal x i) ≤ 2*t/3+6 := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    by_cases l : t < 19
    · have e : (∑ i ∈ range t, reciprocal x i) ≤ ∑ _i ∈ range t, (1:ℝ)/3145728 :=
        sum_le_sum fun i u => reciprocal_cap (h i (mem_range.mp u))
      rw [sum_const,card_range,nsmul_eq_mul] at e
      linarith only [e,show (t:ℝ) ≤ 18 by exact_mod_cast (by omega : t ≤ 18)]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp l)
    have a := nineteen (x:=x) (fun i u => h i (by omega))
    have b := ih j (by omega) (x:=orbit shortcut 19 x) (fun i u => by
      rw [← shortcut_orbit_add]; exact h _ (by omega))
    have q (i) : reciprocal x (19+i) = reciprocal (orbit shortcut 19 x) i := by
      rw [reciprocal,shortcut_orbit_add,reciprocal]
    rw [sum_range_add]
    simp only [q,Nat.cast_add,Nat.cast_ofNat]
    linarith only [a,b]

end
end ConjectureLab.Collatz.LeadTrit

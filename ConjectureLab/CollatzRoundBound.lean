module

public import ConjectureLab.CollatzRoundSegments
public import ConjectureLab.CollatzJointProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An error bound on any simple prefix avoiding one
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

open Real Delays Periods InverseMass Savings

variable {x t d k s a b : ℕ}

theorem high (h : ∀ i < t, 16384 ≤ orbit shortcut i x)
    (s : Set.InjOn (fun i => orbit shortcut i x) ↑(range t)) :
    errorTerm t x ≤ ∑ z ∈ Periods.vertices x t, costAt z + 91/16382 + 2/8190 := by
  rcases t with _|t
  · norm_num [errorTerm,orbit,Periods.vertices]
  have r : 8192 ≤ orbit shortcut (t+1) x := by
    have g := h t (by omega)
    rw [shortcut_orbit_add]
    change 8192 ≤ shortcut (orbit shortcut t x)
    rw [shortcut]
    split <;> omega
  have bound (i : ℕ) (l : i ≤ t+1) : 2 < orbit shortcut i x := by
    rcases l.eq_or_lt with e|e
    · subst i
      omega
    exact lt_of_lt_of_le (by decide : 2 < 16384) (h i e)
  obtain ⟨p,u⟩ := transport bound
  have z : shifted (t+1) x ≤ x := sub_le_self _
    ((by norm_num : (0:ℝ) ≤ 2).trans (offset_floor _ _))
  unfold errorTerm
  linarith only [u,log_le_log p z,bill_total h s,terminal r]

theorem first (c : Clock x t d) :
    errorTerm t x ≤ (∑ y ∈ vertices x t, costAt y) + 91/16382 + 2/8190 + log (251/200) := by
  have e : ∃ i, orbit shortcut i x < 16384 := ⟨t,by rw [c.path.1]; decide⟩
  let k := Nat.find e
  have low : orbit shortcut k x < 16384 := Nat.find_spec e
  have l : k ≤ t := Nat.find_min' e (by rw [c.path.1]; decide : orbit shortcut t x < 16384)
  have s : Set.InjOn (fun i => orbit shortcut i x) ↑(range k) :=
    c.simple.mono (fun _ h => range_mono l h)
  have a := high (fun i u => not_lt.mp (Nat.find_min e u)) s
  have w : orbit shortcut (t-k) (orbit shortcut k x) = 1 := by
    rw [← shortcut_orbit_add,Nat.add_sub_of_le l,c.path.1]
  have b := small_error (shortcut_positive c.pos k) low w (by
    intro i u
    rw [← shortcut_orbit_add]
    exact c.before (by omega))
  have z := add_le_add a b
  rw [← error_step,Nat.add_sub_of_le l] at z
  have sub : vertices x k ⊆ vertices x t := image_mono _ (range_mono l)
  have g := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => costAt_nonneg i)
  linarith only [g,z]

theorem log_room :
    2*(31122/100000 + 91/16382 + 2/8190 + log (251/200)) < log 3 := by
  have u : (251/200 : ℝ)^2 * (201/200)^128 < 3 := by
    rw [div_pow,div_pow,div_mul_div_comm,div_lt_iff₀ (by positivity)]
    exact_mod_cast (by decide +kernel : (251:ℕ)^2 * 201^128 < 3*(200^2*200^128))
  have b := log_lt_log (by positivity) u
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at b
  have l := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<201/200)
  rw [inv_div] at l
  push_cast at b
  linarith only [l,b]

theorem first_bound (c : Clock x t d) : 2*errorTerm t x < log 3 := by
  linarith only [first c,costAt_sum (vertices x t),log_room]

theorem simple_bound (p : 0 < x) (e : ∀ i < t, 1 < orbit shortcut i x)
    (s : Set.InjOn (fun i => orbit shortcut i x) ↑(range t)) :
    2*errorTerm t x < log 3 := by
  by_cases h : ReachesOne step x
  · obtain ⟨k,d,c⟩ := exists_clock p h
    have r : t ≤ k := by
      by_contra! w
      exact (e k w).ne' c.path.1
    have u : errorTerm t x ≤ errorTerm k x := error_mono p r
    linarith only [u,first_bound c]
  have u := high (fun i _ => miss_large p h i) s
  linarith only [u,costAt_sum (vertices x t),log_room,
    log_nonneg (show (1:ℝ) ≤ 251/200 by norm_num)]

end
end ConjectureLab.Collatz.Rounding

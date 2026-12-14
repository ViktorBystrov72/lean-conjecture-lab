module

public import ConjectureLab.CollatzCoalescenceLimit
import Mathlib.Tactic.Positivity

/-!
# Proportion of the fibre that begins a synchronized window
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Filter
open scoped Topology

noncomputable section

variable {L p h k d q y : ℕ}

def fraction (L k d y : ℕ) : ℝ :=
  ((windows L k d y).card:ℝ) / size k d y

theorem fraction_eq (L p k d y : ℕ) :
    fraction L k (p+d) y * ((k.choose (p+d):ℝ) / k.choose d) =
    normalized L p k d y / relative k (p+d) y := by
  have e : (0:ℝ) < 2*3^(p+d-1) := by positivity
  rw [normalized,relative,fraction,div_div_div_comm,
    mul_div_mul_left _ _ e.ne',div_eq_mul_inv _ ((k.choose d:ℝ) / k.choose (p+d)),inv_div]

theorem fraction_limit (c : Cut L h p) (v : 0 < q) {D Y : ℕ → ℕ}
    (w : ∀ᶠ k : ℕ in atTop, 0 < D k ∧ (p+D k)^q ≤ k^(q-1) ∧ ¬3 ∣ Y k) :
    Tendsto (fun k => fraction L k (p+D k) (Y k) *
        ((k.choose (p+D k):ℝ)/k.choose (D k))) atTop (𝓝 ((seeds L h p).card:ℝ)) := by
  have a := window_limit (D:=D) (Y:=Y) c v (w.mono fun k e =>
    ⟨e.1,(Nat.pow_le_pow_left (Nat.le_add_left _ p) q).trans e.2.1,e.2.2⟩)
  have b := relative_limit (D:=fun k => p+D k) (Y:=Y) v (w.mono fun k e =>
    ⟨e.1.trans_le (Nat.le_add_left _ _),e.2⟩)
  simp only [fraction_eq]
  have g := a.div b one_ne_zero
  rw [div_one] at g
  exact g

theorem fraction_pair (k d y : ℕ) :
    fraction 1 k (1+d) y * ((k.choose (1+d):ℝ)/k.choose d) =
    fraction 1 k (1+d) y * ((↑(k-d):ℝ)/(d+1:ℝ)) := by
  rw [add_comm 1 d]
  by_cases t : k < d
  · simp [Nat.choose_eq_zero_of_lt t,Nat.sub_eq_zero_of_le t.le]
  have p : (0:ℝ) < k.choose d := by exact_mod_cast Nat.choose_pos (le_of_not_gt t)
  apply congrArg (fraction 1 k (d+1) y * ·)
  rw [div_eq_div_iff p.ne' (by positivity),mul_comm (↑(k-d):ℝ)]
  exact_mod_cast Nat.choose_succ_right_eq k d

end

end ConjectureLab.Collatz.Coalescence

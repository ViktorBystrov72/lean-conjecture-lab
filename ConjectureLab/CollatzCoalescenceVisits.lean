module

public import ConjectureLab.CollatzCoalescenceImbalance

/-!
# Close starts with different first-visit clocks
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Delays ResidueBounds

variable {x y t s d e m n : ℕ}

theorem same_if_meet (c : Clock x t d) (g : Clock y s e)
    (h : Meet (min t s) x y) : t=s ∧ d=e := by
  rcases lt_trichotomy t s with l|rfl|l
  · rw [min_eq_left l.le] at h
    have p := g.before l
    rw [← h.1,c.path.1] at p
    exact (lt_irrefl _ p).elim
  · rw [min_self] at h
    exact ⟨rfl,c.path.2.symm.trans (h.2.trans g.path.2)⟩
  rw [min_eq_right l.le] at h
  have p := c.before l
  rw [h.1,g.path.1] at p
  exact (lt_irrefl _ p).elim

theorem before_count (c : Clock x t d) (l : s ≤ t) : oddSteps s x ≤ d :=
  (oddSteps_mono l x).trans_eq c.path.2

theorem ordinary_window (c : Clock x t d) :
    x*6^d ≤ 2^(t+d) ∧ 2^(t+d) < 2*(x*6^d) := by
  obtain ⟨a,b⟩ := integer_window c
  rw [show (6:ℕ)=3*2 by decide,mul_pow,← mul_assoc,pow_add,← mul_assoc]
  exact ⟨Nat.mul_le_mul_right _ a,Nat.mul_lt_mul_of_pos_right b (Nat.two_pow_pos d)⟩

theorem time_order (c : Clock x t d) (g : Clock y s e) (l : x ≤ 3*y) (u : d < e) :
    t+d < s+e := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  have v := Nat.mul_le_mul_left y
    (Nat.pow_le_pow_right (show (0:ℕ) < 6 by decide) u)
  rw [pow_succ',mul_left_comm] at v
  have b := Nat.mul_le_mul_right (6^d) l
  rw [mul_assoc] at b
  exact (ordinary_window c).2.trans_le ((by omega : 2*(x*6^d) ≤ y*6^e).trans
    (ordinary_window g).1)

theorem time_equal (c : Clock x t d) (g : Clock y s e)
    (l : x ≤ 3*y) (r : y ≤ 3*x) (h : t+d=s+e) : t=s ∧ d=e := by
  rcases lt_trichotomy d e with v|v|v
  · exact ((time_order c g l v).ne h).elim
  · exact ⟨by omega,v⟩
  exact ((time_order g c r v).ne h.symm).elim

theorem adjacent_clock (c : Clock x t d) :
    Arrival (x+1) (t+d) ↔ Clock (x+1) t d := by
  refine ⟨fun h => ?_,fun g => g.first.2⟩
  obtain ⟨s,e,g,a⟩ := (first_iff (Nat.succ_pos x)).mp h
  have := c.pos
  obtain ⟨rfl,rfl⟩ := time_equal c g (by omega) (by omega) a
  exact g

/-- Unequal clocks require enough odd inputs, enough initial separation, or both. -/
theorem dissimilar (c : Clock x t d) (g : Clock y s e) (h : ¬(t=s ∧ d=e)) :
    2^(min t s) ≤ 4^(max d e) * 3^((max d e)*(min d e)) * Nat.dist x y := by
  have u := before_count c (min_le_left t s)
  have v := before_count g (min_le_right t s)
  exact imbalance (u.trans (le_max_left _ _)) (v.trans (le_max_right _ _))
    (min_le_min u v) (fun a => h (same_if_meet c g a))

theorem adjacent_bound (c : Clock x t d) (g : Clock (x+1) s e)
    (h : t+d ≠ s+e) : min t s ≤ 2*(max d e)*(min d e+1) := by
  have u := before_count c (min_le_left t s)
  have v := before_count g (min_le_right t s)
  apply width_bound (u.trans (le_max_left _ _)) (v.trans (le_max_right _ _)) (min_le_min u v)
  intro a
  obtain ⟨rfl,rfl⟩ := same_if_meet c g a
  exact h rfl

theorem height_bound (c : Clock x t d) (g : Clock (x+1) s e)
    (h : t+d ≠ s+e) : x ≤ 4^(max d e)*3^((max d e)*(min d e)) := by
  have a := dissimilar c g (by rintro ⟨rfl,rfl⟩; exact h rfl)
  rw [show Nat.dist x (x+1) = 1 by simp [Nat.dist],mul_one] at a
  apply le_trans _ a
  rcases le_total t s with l|l
  · rw [min_eq_left l]
    exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans (integer_window c).1
  rw [min_eq_right l]
  exact (Nat.le_succ x).trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans
    (integer_window g).1)

end ConjectureLab.Collatz.Coalescence

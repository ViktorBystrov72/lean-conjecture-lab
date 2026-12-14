module

public import ConjectureLab.CollatzQueryOneOdd
import Mathlib.Tactic.Positivity

/-!
# Prescribed first-visit times in a residue class

Every sufficiently large ordinary time occurs in each class modulo
2^s * 3^n. The start realizing it can vary with the requested time.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Partners Frontier Delays

variable {s n a b x y k d D : ℕ}

theorem cylinder_uniform (l : a < 2^s) (t : k%span (oddSteps s a+n) d < d) (b y : ℕ) :
    3^(oddSteps s a+n)*(cylinder s n a b k d y).card = size k d y := by
  rw [cylinder_card l]
  exact uniform_window t _ _

theorem cylinder_clock :
    x ∈ cylinder s n a b k d 4 ↔
      Clock x (s+k+2) (oddSteps s a+d) ∧ x ≡ 2^s*b+a [MOD 2^s*3^n] := by
  rw [cylinder,mem_filter,first_visit]
  rfl

theorem one_cylinder (l : a < 2^s) (u : ¬3 ∣ y) (n b k : ℕ) :
    let h := period (oddSteps s a+n)
    k/h ≤ (cylinder s n a b k 1 y).card ∧
      (cylinder s n a b k 1 y).card ≤ k/h+1 := by
  dsimp only
  rw [cylinder_card l]
  exact one_cell_bounds u _ _ _

theorem unique_at_period (l : a < 2^s) (u : ¬3 ∣ y) (n b : ℕ) :
    (cylinder s n a b (period (oddSteps s a+n)) 1 y).card = 1 := by
  rw [cylinder_card l,one_period_cell u]

theorem all_times (l : a < 2^s) (v : s+oddSteps s a+3+period (oddSteps s a+n) ≤ D)
    (b : ℕ) :
    ∃ x, 0 < x ∧ x ≡ 2^s*b+a [MOD 2^s*3^n] ∧
      Arrival x D ∧ Clock x (D-(oddSteps s a+1)) (oddSteps s a+1) := by
  let k := D-(s+oddSteps s a+3)
  have h : period (oddSteps s a+n) ≤ k := by unfold k; omega
  have w := (one_cylinder l (by decide : ¬3 ∣ 4) n b k).1
  obtain ⟨x,e⟩ := card_pos.mp ((Nat.div_pos h (period_pos _)).trans_le w)
  obtain ⟨c,r⟩ := cylinder_clock.mp e
  have g := c.first.2
  rw [show s+k+2+(oddSteps s a+1) = D by unfold k; omega] at g
  rw [show D-(oddSteps s a+1) = s+k+2 by unfold k; omega]
  exact ⟨x,c.pos,r,g,c⟩

theorem all_classes (v : 2*s+3+period (s+n) ≤ D) (r : ℕ) :
    ∃ x, 0 < x ∧ x ≡ r [MOD 2^s*3^n] ∧ Arrival x D := by
  have l := Nat.mod_lt r (Nat.two_pow_pos s)
  have b := oddSteps_le s (r%2^s)
  have w : period (oddSteps s (r%2^s)+n) ≤ period (s+n) :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨x,p,e,g,_⟩ := all_times l (n := n) (show _ ≤ D by omega) (r/2^s)
  rw [Nat.div_add_mod] at e
  exact ⟨x,p,e,g⟩

theorem same_fate (h : x ∈ fibre k d y) : ReachesOne step x ↔ ReachesOne step y := by
  have e : orbit shortcut k x = orbit shortcut 0 y := (mem.mp h).1
  exact ⟨reachesOne_of_shortcut_meeting e.symm,reachesOne_of_shortcut_meeting e⟩

/-- A conditional obstruction to excluding all counterexamples by a
fixed congruence. No nonterminating target is supplied. -/
theorem miss_class (u : ¬3 ∣ y) (w : ¬ReachesOne step y) (s n r k : ℕ)
    (l : period (s+n) ≤ k) :
    ∃ x, 0 < x ∧ x ≡ r [MOD 2^s*3^n] ∧ ¬ReachesOne step x ∧
      Path (s+k) (oddSteps s (r%2^s)+1) x y := by
  have a := Nat.mod_lt r (Nat.two_pow_pos s)
  have b := oddSteps_le s (r%2^s)
  have v : period (oddSteps s (r%2^s)+n) ≤ period (s+n) :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))
  have g := (one_cylinder a u n (r/2^s) k).1
  obtain ⟨x,h⟩ := card_pos.mp ((Nat.div_pos (v.trans l) (period_pos _)).trans_le g)
  obtain ⟨f,e⟩ := mem_filter.mp h
  rw [Nat.div_add_mod] at e
  exact ⟨x,Savings.path_positive (by omega) (mem.mp f),e,fun t => w ((same_fate f).mp t),
    mem.mp f⟩

end ConjectureLab.Collatz.Census

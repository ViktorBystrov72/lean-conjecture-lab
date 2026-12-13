module

public import ConjectureLab.CollatzMidpointRays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A diagonal that detects reaching one

When the shortest path uses at most 99u odd inputs, a time
spacing of 2u forces a quantitative contraction unless the central
start reaches one. The first equality alone forces the contraction.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

theorem after_power (e : orbit grow d n = 2^k) (u : ℕ) : Row n d (2*u) u := by
  have a (j : ℕ) : orbit grow (j+d) n = 2^(k+2*j) := by
    rw [add_comm,grow_add,e,grow_powers]
  refine ⟨⟨n,?_⟩,n,?_⟩
  · rw [a,e,← pow_add,add_comm (2*u)]
  rw [← add_assoc,a,a,← pow_add]
  congr 1
  omega

theorem power_bound (pn : 0 < n) (h : ¬ReachesOne step n)
    (l : orbit grow (u+d) n = 2^t*orbit grow d a) :
    768^(u+d)*(2^t*a) ≤ 769^(u+d)*(3^u*n) := by
  have b := missed_growth pn h (u+d)
  rw [l] at b
  calc
    _ = 3^u*(256^(u+d)*(2^t*(3^d*a))) := by
      rw [show (768:ℕ) = 256*3 by decide,mul_pow,pow_add 3]
      ring
    _ ≤ 3^u*(769^(u+d)*n) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (grow_lower a d))).trans b)
    _ = _ := by ring

private theorem margin (hu : 0 < u) :
    (769^(100*u)*3^u)^5 * 2^u < (768^(100*u)*2^(2*u))^5 := by
  have b : (769^100*3)^5 * 2 < (768^100*2^2)^5 := by decide +kernel
  have f := Nat.pow_lt_pow_left b hu.ne'
  rw [mul_pow,← pow_mul _ 5 u,← pow_mul _ 5 u] at f
  rw [pow_mul 769,pow_mul 768,pow_mul 2,← mul_pow,← mul_pow,
    ← pow_mul _ u 5,← pow_mul _ u 5,mul_comm u 5]
  exact f

theorem contracts (pn : 0 < n) (h : ¬ReachesOne step n) (hu : 0 < u)
    (l : orbit grow (u+99*u) n = 2^(2*u)*orbit grow (99*u) a) :
    2^u*a^5 < n^5 := by
  have b := power_bound pn h l
  rw [show u+99*u=100*u by omega,← mul_assoc,← mul_assoc (769^(100*u))] at b
  have q := Nat.pow_le_pow_left b 5
  rw [mul_pow,mul_pow (769^(100*u)*_)] at q
  apply Nat.lt_of_mul_lt_mul_left (a := (769^(100*u)*3^u)^5)
  rw [← mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right (margin hu) (Nat.pow_pos (left_pos pn l))).trans_le q

theorem diagonal_small (pn : 0 < n) (h : ¬ReachesOne step n) (hu : 0 < u)
    (m : Row n d (2*u) u) (l : d ≤ 99*u) : 2^u < n^5 := by
  obtain ⟨a,e⟩ := (m.later l).1
  have b := Nat.pow_pos (left_pos pn e) (n := 5)
  exact (Nat.le_mul_of_pos_right _ b).trans_lt (contracts pn h hu e)

theorem reaches_iff_diagonal (pn : 0 < n) :
    ReachesOne step n ↔ ∃ u, 0 < u ∧ n^5 ≤ 2^u ∧ Row n (99*u) (2*u) u := by
  constructor
  · intro r
    obtain ⟨d,k,e⟩ := (reaches_iff_grow pn).mp r
    let u := d+n^5+1
    refine ⟨u,by unfold u; omega,?_,(after_power e u).later (by unfold u; omega)⟩
    exact le_trans (show n^5 ≤ u by unfold u; omega) Nat.lt_two_pow_self.le
  rintro ⟨u,p,l,m⟩
  by_contra h
  exact (diagonal_small pn h p m le_rfl).not_ge l

theorem stabilizes (pn : 0 < n) :
    ∀ᶠ u in atTop, Row n (99*u) (2*u) u ↔ ReachesOne step n := by
  by_cases h : ReachesOne step n
  · obtain ⟨d,k,e⟩ := (reaches_iff_grow pn).mp h
    filter_upwards [eventually_ge_atTop d] with u l
    exact ⟨fun _ => h,fun _ => (after_power e u).later (by omega)⟩
  filter_upwards [eventually_gt_atTop (n^5)] with u l
  exact ⟨fun m => False.elim ((diagonal_small pn h (by omega) m le_rfl).not_ge
    (l.trans Nat.lt_two_pow_self).le),fun a => False.elim (h a)⟩

end
end Midpoints
end ConjectureLab.Collatz

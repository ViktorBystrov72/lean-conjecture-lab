module

public import ConjectureLab.CollatzMidpointPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform excess in symmetric inverse prices

Allow an additive error on the sum of inverse times, and vary
the central depth freely for each radius. Escape is equivalent to
the finiteness of the exceptional radii for every fixed error.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

def Close (n k u : ℕ) : Prop :=
  0 < u ∧ ∃ d i y, Read (u+d) n i y ∧ cost d y + cost (u+(u+d)) y ≤ 2*i+2*k

theorem close_iff (pn : 0 < n) :
    Close n k u ↔ 0 < u ∧ ∃ t, Match (2^k*n) t u := by
  constructor
  · rintro ⟨p,d,i,y,r,l⟩
    obtain ⟨t,h⟩ := (tolerance_iff pn r (by omega)).mpr l
    exact ⟨p,t,h.matching⟩
  rintro ⟨p,t,h⟩
  obtain ⟨d,f⟩ := match_iff.mp h
  obtain ⟨i,y,r⟩ := read_exists pn (u+d)
  exact ⟨p,d,i,y,r,(tolerance_iff pn r (by omega)).mp ⟨_,f⟩⟩

theorem close_later (pn : 0 < n) (h : Close n k u) :
    ∀ᶠ d in atTop, ∀ i y, Read (u+d) n i y →
      cost d y + cost (u+(u+d)) y ≤ 2*i+2*k := by
  obtain ⟨p,t,m⟩ := (close_iff pn).mp h
  exact m.eventually.mono fun _ f _ _ r => (tolerance_iff pn r (by omega)).mp ⟨_,f⟩

theorem scaled_escape (pn : 0 < n) (k : ℕ) :
    InjectiveOrbit (2^k*n) ↔ InjectiveOrbit n := by
  rw [← survival_positive_iff (Nat.mul_pos (Nat.two_pow_pos _) pn),← survival_positive_iff pn,
    ← scale_weight k n]
  exact (mul_pos_iff_of_pos_left (by positivity)).symm

theorem close_count (pn : 0 < n) (inj : InjectiveOrbit n)
    (h : 1 ≤ (B:ℝ)*survival n) {S : Finset ℕ} (m : ∀ u ∈ S, Close n k u) :
    S.card^20 ≤ 12^20*(2^k*B)^19 := by
  refine radii_count (Nat.mul_pos (Nat.two_pow_pos _) pn) ((scaled_escape pn k).mpr inj)
    ?_ (fun u hu => ((close_iff pn).mp (m u hu)).2)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm _ (B:ℝ),mul_assoc,scale_weight]
  exact h

theorem escape_iff_close (pn : 0 < n) (k : ℕ) :
    InjectiveOrbit n ↔ ∃ B, ∀ u, Close n k u → u ≤ B := by
  rw [← scaled_escape pn k,escape_iff_bounded (Nat.mul_pos (Nat.two_pow_pos _) pn)]
  constructor
  · rintro ⟨B,h⟩
    refine ⟨B,fun u f => ?_⟩
    obtain ⟨_,t,m⟩ := (close_iff pn).mp f
    exact h t u m
  rintro ⟨B,h⟩
  refine ⟨B,fun t u m => ?_⟩
  rcases Nat.eq_zero_or_pos u with e|p
  · omega
  exact h u ((close_iff pn).mpr ⟨p,t,m⟩)

/-- All central depths at least u use the same threshold on u. -/
theorem escape_iff_excess (pn : 0 < n) :
    InjectiveOrbit n ↔ ∀ K : ℕ, ∀ᶠ u in atTop, ∀ d i y, Read (u+d) n i y →
      2*i+K < cost d y + cost (u+(u+d)) y := by
  constructor
  · intro inj K
    obtain ⟨B,h⟩ := (escape_iff_close pn K).mp inj
    filter_upwards [eventually_gt_atTop B] with u l d i y r
    by_contra! b
    exact l.not_ge (h u ⟨by omega,d,i,y,r,by omega⟩)
  intro f
  obtain ⟨B,h⟩ := eventually_atTop.mp (f 0)
  apply (escape_iff_close pn 0).mpr
  refine ⟨B,?_⟩
  rintro u ⟨_,d,i,y,r,l⟩
  by_contra! b
  have := h u b.le d i y r
  omega

end
end Midpoints
end ConjectureLab.Collatz

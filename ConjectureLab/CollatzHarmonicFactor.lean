module

public import ConjectureLab.CollatzHarmonicUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A finite factorization at any common odd count

After removing the largest possible power of two from a restored
image, take the least start yielding the remaining image. Its
pointwise weight error dominates that of the original start.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OddMass

noncomputable section

open Partners Savings

variable {x z d k u i j v : ℕ}

/-- The second factor must be a leader at the same depth. -/
structure Factor (d x k u : ℕ) : Prop where
  leader : Leader d u
  eq : orbit grow d x = 2^k * orbit grow d u

theorem factor_exists (p : 0 < x) (d : ℕ) : ∃ k u, Factor d x k u := by
  classical
  obtain ⟨t,y,r⟩ := read_exists p d
  let P := fun k => Can d k x
  let k := Nat.findGreatest P t
  have a : Can d k x := Nat.findGreatest_spec (P := P) (Nat.zero_le t) (can_zero d x)
  let u := Nat.find a
  have e : orbit grow d x = 2^k * orbit grow d u := Nat.find_spec a
  refine ⟨k,u,⟨⟨source_pos p e,?_,?_⟩,e⟩⟩
  · rintro ⟨v,b⟩
    have l : orbit grow d x = 2^(k+1) * orbit grow d v := by
      rw [e,b,pow_add,mul_assoc]
    have h := r.div_iff.mp (show 2^(k+1) ∣ orbit grow d x from ⟨_,l⟩)
    have bad : k+1 ≤ k := Nat.le_findGreatest h (show P (k+1) from ⟨v,l⟩)
    omega
  · intro z b
    exact Nat.find_min' a (show orbit grow d x = 2^k * orbit grow d z by rw [e,b])

theorem Factor.same (a : Factor d x k u) : Same x (2^k*u) :=
  ⟨d,by rw [grow_scale,a.eq]⟩

theorem Factor.scale (a : Factor d x k u) (p : 0 < x) :
    (2:ℝ)^k * survival x = survival u := by
  rw [a.same.weight p,scale_weight]

theorem Factor.scaled_weight (a : Factor d x k u) :
    (2:ℝ)^k * OddMass.weight d x = OddMass.weight d u := by
  rw [weight_eq,weight_eq,a.eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem Factor.le (a : Factor d x k u) : weight d x ≤ weight d u :=
  (le_mul_of_one_le_left (weight_nonneg d x) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans_eq
    a.scaled_weight

theorem Factor.error_le (a : Factor d x k u) (p : 0 < x) :
    weight d x - survival x ≤ weight d u - survival u := by
  have l : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have h := le_mul_of_one_le_left (sub_nonneg.mpr (survival_lt p d).le) l
  rwa [mul_sub,a.scaled_weight,a.scale p] at h

theorem Factor.final_rank (a : Factor d x k u) (h : Head u) : Rank x k :=
  h.prim.rank a.same

theorem Factor.same_of_final (a : Factor d x i u) (b : Factor d z j v)
    (ha : Head u) (hb : Head v) (e : Same x z) :
    orbit grow d x = orbit grow d z := by
  have l : Same (2^i*u) (2^j*v) := a.same.symm.trans (e.trans b.same)
  have eq : j = i := rank_unique (hb.prim.rank l) (ha.prim.rank (Same.refl _))
  subst j
  have w := ha.unique hb ((same_scale _ _ _).mp l)
  rw [a.eq,b.eq,w]

end

end ConjectureLab.Collatz.OddMass

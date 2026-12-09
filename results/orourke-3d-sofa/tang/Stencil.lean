import Mathlib.Algebra.Order.Round
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A quantitative interior guarantee for the 64-point voxel stencil in a
corridor with orthogonal reentrant walls. All lengths are in grid units. -/
namespace SofaStencil

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev V (K : Type*) := Fin 3 → K

def dot (u v : V K) : K := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private theorem dot_sq (u v : V K) : dot u v ^ 2 ≤ dot u u * dot v v := by
  unfold dot
  nlinarith only [sq_nonneg (u 0 * v 1 - u 1 * v 0),
    sq_nonneg (u 0 * v 2 - u 2 * v 0), sq_nonneg (u 1 * v 2 - u 2 * v 1)]

private theorem coord_sq (v : V K) (i : Fin 3) : v i ^ 2 ≤ dot v v := by
  unfold dot
  fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem dot_add (u v w : V K) :
    dot u (fun i => v i + w i) = dot u v + dot u w := by unfold dot; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem dot_comm (u v : V K) : dot u v = dot v u := by unfold dot; ring

private theorem coordinate_round [FloorRing K] (x d : K) (lo : 0 ≤ x)
    (hi : x ≤ 1) (hd : d ^ 2 ≤ 2) :
    -1 ≤ round (x + 21 / 20 * d) ∧ round (x + 21 / 20 * d) ≤ 2 := by
  have hd' : |d| < (10 : K)/7 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ (10 : K)/7)).1
    rw [sq_abs]
    linarith
  obtain ⟨hl, hr⟩ := abs_lt.mp hd'
  obtain ⟨el, er⟩ := abs_le.mp (abs_sub_round (x + 21 / 20 * d))
  have low : -(2 : K) < (round (x + 21 / 20 * d) : K) := by linarith
  have high : (round (x + 21 / 20 * d) : K) < 3 := by linarith
  have low' : -(2 : ℤ) < round (x + 21 / 20 * d) := by exact_mod_cast low
  have high' : round (x + 21 / 20 * d) < (3 : ℤ) := by exact_mod_cast high
  omega

private theorem round_sq [FloorRing K] (t : K) :
    ((round t : K) - t)^2 ≤ 1 / 4 := by
  have h := abs_sub_round t
  rw [abs_sub_comm] at h
  have hs := (sq_le_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ (1 : K)/2)).2 h
  rw [sq_abs] at hs
  linarith

/-- A simultaneous support witness on the actual four-by-four-by-four grid. -/
theorem stencil_witness [FloorRing K] (a b p : V K)
    (ha : dot a a = 1) (hb : dot b b = 1) (hab : dot a b = 0)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ k : Fin 3 → ℤ, (∀ i, -1 ≤ k i ∧ k i ≤ 2) ∧
      dot a p + 9/50 ≤ dot a (fun i => (k i : K)) ∧
      dot b p + 9/50 ≤ dot b (fun i => (k i : K)) := by
  let d : V K := fun i => a i + b i
  let t : V K := fun i => p i + 21/20 * d i
  let k := fun i => round (t i)
  let e : V K := fun i => (k i : K) - t i
  have hba : dot b a = 0 := (dot_comm _ _).trans hab
  have hd : dot d d = 2 := by
    change dot (fun i => a i + b i) (fun i => a i + b i) = 2
    rw [dot_add, dot_comm _ a, dot_comm _ b, dot_add, dot_add, ha, hb, hab, hba]
    norm_num
  have he : dot e e ≤ 3/4 := by
    change e 0 * e 0 + e 1 * e 1 + e 2 * e 2 ≤ 3/4
    nlinarith only [show e 0 ^ 2 ≤ 1/4 from round_sq _, show e 1 ^ 2 ≤ 1/4 from round_sq _,
      show e 2 ^ 2 ≤ 1/4 from round_sq _]
  have support (u : V K) (hu : dot u u = 1) (hud : dot u d = 1) :
      dot u p + 9/50 ≤ dot u (fun i => (k i : K)) := by
    have h := dot_sq u e
    rw [hu, one_mul] at h
    have bound : |dot u e| ≤ (87 : K)/100 := by
      apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ (87 : K)/100)).1
      rw [sq_abs]
      linarith
    have decomp : dot u (fun i => (k i : K)) = dot u p + 21/20 * dot u d + dot u e := by
      simp only [dot, e, t]
      ring
    have := (abs_le.mp bound).1
    linarith
  refine ⟨k, fun i => coordinate_round _ _ (hp i).1 (hp i).2 ?_, support a ha ?_, support b hb ?_⟩
  · rw [← hd]
    exact coord_sq _ _
  · change dot a (fun i => a i + b i) = 1
    rw [dot_add, ha, hab, add_zero]
  · change dot b (fun i => a i + b i) = 1
    rw [dot_add, hba, hb, zero_add]

/-- Every point within Euclidean distance 9/50 of the central cube avoids
an open right-angled wedge whenever its 64 stencil nodes all avoid it. -/
theorem collar_avoids_wedge [FloorRing K] (a b p w : V K) (A B : K)
    (ha : dot a a = 1) (hb : dot b b = 1) (hab : dot a b = 0)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hw : dot w w ≤ (9/50 : K)^2)
    (safe : ∀ k : Fin 3 → ℤ, (∀ i, -1 ≤ k i ∧ k i ≤ 2) →
      dot a (fun i => (k i : K)) ≤ A ∨ dot b (fun i => (k i : K)) ≤ B) :
    dot a (fun i => p i + w i) ≤ A ∨ dot b (fun i => p i + w i) ≤ B := by
  obtain ⟨k, hk, hka, hkb⟩ := stencil_witness a b p ha hb hab hp
  have proj (u : V K) (hu : dot u u = 1) : dot u w ≤ 9/50 := by
    have hh := dot_sq u w
    rw [hu, one_mul] at hh
    apply (le_abs_self _).trans
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ (9 : K)/50)).1
    rw [sq_abs]
    exact hh.trans hw
  rw [dot_add, dot_add]
  rcases safe k hk with h | h
  · left; linarith only [h, hka, proj a ha]
  · right; linarith only [h, hkb, proj b hb]

#print axioms collar_avoids_wedge
end SofaStencil

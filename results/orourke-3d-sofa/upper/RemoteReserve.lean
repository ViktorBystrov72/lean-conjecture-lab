import RemoteFrontier

/-!
# Largest admissible cubical translation error at a prescribed volume

The boundary radius is a supremum. Passage at that radius is exactly
an ordinary attainment question at the critical length and target.
-/

namespace OrourkeSofa.Remote.Reserve

open Set Clearance Limit Margins Frontier
noncomputable section

variable {M r e : ℝ}

def radius (M r : ℝ) := (Frontier.critical r-M)/(2*(Frontier.critical r+1))
def allowed (M r : ℝ) := {e : ℝ | 0 ≤ e ∧ e < 1/2 ∧ (M+1)^3*r ∈ volumesAt M e}

theorem center_identity (M r : ℝ) (small : e < 1/2) :
    (1-2*e)^3*((lengthAt M e+1)^3*r) = (M+1)^3*r := by
  have eq : (1-2*e)*(lengthAt M e+1) = M+1 := by
    rw [mul_add,lengthAt,mul_div_cancel₀ _ (by linarith)]
    ring
  rw [← mul_assoc,← mul_pow,eq]

theorem test (hm : 0 < M) (lo : 0 ≤ e) (small : e < 1/2) :
    e ∈ allowed M r ↔ (lengthAt M e+1)^3*r ∈ physicalVolumes (lengthAt M e) := by
  have p : 0 < 1-2*e := by linarith
  rw [allowed,mem_ofPred_eq,and_iff_right lo,and_iff_right small,Margins.image hm lo small,
    ← center_identity M r small]
  constructor
  · rintro ⟨x,hx,eq⟩
    exact (mul_left_cancel₀ (pow_pos p 3).ne' eq : x = _ ) ▸ hx
  · exact fun h => mem_image_of_mem _ h

theorem comparison (hr : 0 < r) (small : e < 1/2) :
    (e < radius M r ↔ lengthAt M e < Frontier.critical r) ∧
    (e ≤ radius M r ↔ lengthAt M e ≤ Frontier.critical r) := by
  have a : 0 < 2*(Frontier.critical r+1) := by linarith [nonneg hr]
  have b : 0 < 1-2*e := by linarith
  rw [radius,lengthAt,lt_div_iff₀ a,div_lt_iff₀ b,le_div_iff₀ a,div_le_iff₀ b]
  constructor <;> constructor <;> intro h <;> linarith

theorem necessary (hm : 0 < M) (hr : 0 < r) (h : e ∈ allowed M r) :
    e ≤ radius M r := by
  have lo := h.1
  have s := h.2.1
  have hi := (test hm lo s).mp h
  exact (comparison hr s).2.mpr
    ((at_least hr (hm.trans_le (length_increases hm lo s))).mp
      ⟨_,ordinary_sub _ hi,le_rfl⟩)

theorem small_radius (hm : 0 < M) (hr : 0 < r) : radius M r < 1/2 := by
  rw [radius,div_lt_iff₀ (by linarith [nonneg hr] : 0 < 2*(Frontier.critical r+1))]
  linarith

theorem sufficient (hm : 0 < M) (hr : 0 < r) (h : e ∈ Ico 0 (radius M r)) :
    e ∈ allowed M r := by
  have s := h.2.trans (small_radius hm hr)
  apply (test hm h.1 s).mpr
  exact open_sub _ ((exact_volume hr (hm.trans_le (length_increases hm h.1 s))).mpr
    ((comparison hr s).1.mp h.2))

theorem supremum (hm : 0 < M) (hr : 0 < r) (h : M < Frontier.critical r) :
    IsLUB (allowed M r) (radius M r) := by
  have p : 0 < radius M r :=
    div_pos (sub_pos.mpr h) (by linarith [nonneg hr])
  exact ⟨fun _ he => necessary hm hr he,fun _ hu =>
    (isLUB_Ico p).2 (fun _ he => hu (sufficient hm hr he))⟩

theorem endpoint (hm : 0 < M) (hr : 0 < r) (h : M ≤ Frontier.critical r) :
    radius M r ∈ allowed M r ↔ (Frontier.critical r+1)^3*r ∈ physicalVolumes (Frontier.critical r) := by
  have p : 0 ≤ radius M r :=
    div_nonneg (sub_nonneg.mpr h) (by linarith [nonneg hr])
  have s := small_radius hm hr
  obtain ⟨lt,le⟩ := comparison (M:=M) hr s
  have eq := le_antisymm (le.mp le_rfl) (not_lt.mp (mt lt.mpr (lt_irrefl _)))
  rw [test hm p s,eq]

#print axioms center_identity
#print axioms test
#print axioms comparison
#print axioms necessary
#print axioms small_radius
#print axioms sufficient
#print axioms supremum
#print axioms endpoint

end
end OrourkeSofa.Remote.Reserve

module

public import ConjectureLab.Orourke.RemoteCorridor

/-!
# A transported chord with both ends at entrance support planes

Every point is close to a point of the chord. This statement only uses
the two transverse widths and the choice of longitudinal endpoints.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set

noncomputable section

def along (p r : P) (t : ℝ) := p + t • (r-p)

lemma along_apply (p r : P) (t : ℝ) (k : Fin 3) :
    along p r t k = p k + t * (r k-p k) := rfl

lemma world_along {g : Pose} (hg : g.1 ∈ face) (p r : P) (t : ℝ) :
    world g (along p r t) = along (world g p) (world g r) t := by
  have h := rot_diff hg (along p r t) p
  rw [along, add_sub_cancel_left,rot_smul,← rot_diff hg] at h
  rw [sub_eq_iff_eq_add] at h
  ext k
  simp only [world,along,h,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

def brackets (B : Set P) (p r : P) := ∀ x ∈ B, p 0 ≤ x 0 ∧ x 0 ≤ r 0

lemma convex_width {x p r t : ℝ} (h₁ : |x-p| ≤ 1) (h₂ : |x-r| ≤ 1)
    (ht : 0 ≤ t) (hu : t ≤ 1) : |x-(p+t*(r-p))| ≤ 1 := by
  have hi := sub_nonneg.mpr hu
  obtain ⟨h₃,h₄⟩ := abs_le.mp h₁
  obtain ⟨h₅,h₆⟩ := abs_le.mp h₂
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₃ hi,mul_le_mul_of_nonneg_left h₅ ht]
  · linarith [mul_le_mul_of_nonneg_left h₄ hi,mul_le_mul_of_nonneg_left h₆ ht]

lemma near_chord {B : Set P} (hb : narrow B) {p r x : P} (hp : p ∈ B) (hr : r ∈ B)
    (hx : x ∈ B) (h : brackets B p r) (hl : p 0 < r 0) :
    ∃ t, sqDist (along p r t) x ≤ 2 := by
  let t := (x 0 - p 0)/(r 0-p 0)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (h x hx).1) (sub_nonneg.mpr hl.le)
  have hu : t ≤ 1 := (div_le_one (sub_pos.mpr hl)).mpr (sub_le_sub_right (h x hx).2 _)
  have eq : along p r t 0 = x 0 := by
    rw [along_apply,show t * (r 0-p 0) = x 0-p 0 from div_mul_cancel₀ _ (sub_ne_zero.mpr hl.ne')]
    ring
  obtain ⟨h₁,h₂⟩ := hb x hx p hp
  obtain ⟨h₃,h₄⟩ := hb x hx r hr
  refine ⟨t,?_⟩
  rw [sqDist,eq,along_apply,along_apply]
  linarith [sq_coord (convex_width h₁ h₃ ht hu),sq_coord (convex_width h₂ h₄ ht hu)]

def minusForm (x : P) := x 1 - x 0
def plusForm (x : P) := x 1 + x 0

lemma forms_close {p x : P} (h : sqDist p x ≤ 2) :
    |minusForm x - minusForm p| ≤ 2 ∧ |plusForm x - plusForm p| ≤ 2 := by
  have he : (x 0-p 0)^2 + (x 1-p 1)^2 ≤ 2 := by
    unfold sqDist at h
    linarith [sq_nonneg (x 2-p 2)]
  unfold minusForm plusForm
  constructor <;> apply abs_le_of_sq_le_sq _ (by norm_num) <;>
    linarith [sq_nonneg ((x 0-p 0)+(x 1-p 1)),sq_nonneg ((x 0-p 0)-(x 1-p 1))]

def nearLine (T : Set P) (u v : P) : Prop := ∀ x ∈ T, ∃ t : ℝ,
    |minusForm x - minusForm (along u v t)| ≤ 2 ∧
    |plusForm x - plusForm (along u v t)| ≤ 2

theorem world_near {B : Set P} (hb : narrow B) {p r : P} (hp : p ∈ B) (hr : r ∈ B)
    (h : brackets B p r) (hl : p 0 < r 0) {g : Pose} (hg : g.1 ∈ face) :
    nearLine (world g '' B) (world g p) (world g r) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨t,ht⟩ := near_chord hb hp hr hx h hl
  refine ⟨t,forms_close ?_⟩
  rw [← world_along hg,rigid hg]
  exact ht

lemma chord_step {u v : P} (h : |v 1-u 1| ≤ v 0-u 0) (s t : ℝ) :
    minusForm (along u v s) ≤ minusForm (along u v t) ∨
    plusForm (along u v s) ≤ plusForm (along u v t) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  unfold plusForm minusForm
  simp only [along_apply]
  rcases le_total t s with h'|h'
  · left
    linarith [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h')]
  · right
    linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h')]

theorem line_barrier {T : Set P} {u v : P} (hn : nearLine T u v)
    (h : |v 1-u 1| ≤ v 0-u 0) {a b : P} (ha : a ∈ T) (hb : b ∈ T)
    (ha' : 0 ≤ a 0 ∧ a 0 ≤ 1) (hb' : 0 ≤ b 0 ∧ b 0 ≤ 1) : a 1 - b 1 ≤ 5 := by
  obtain ⟨s,hm,hp⟩ := hn a ha
  obtain ⟨t,hm',hp'⟩ := hn b hb
  rcases chord_step h s t with hst|hst
  · have e : minusForm a - minusForm b ≤ 4 := by
      linarith [(abs_le.mp hm).2,(abs_le.mp hm').1]
    unfold minusForm at e
    linarith [ha'.2,hb'.1]
  · have e : plusForm a - plusForm b ≤ 4 := by
      linarith [(abs_le.mp hp).2,(abs_le.mp hp').1]
    unfold plusForm at e
    linarith [ha'.1,hb'.2]

theorem diagonal_barrier {T : Set P} {u v : P} (hn : nearLine T u v)
    (h : v 1-u 1 = v 0-u 0) {b : P} (hb : b ∈ T)
    (hb' : 0 ≤ b 0 ∧ b 1 ≤ 1) (hu : 0 ≤ u 1) (hv : v 0 ≤ 1) : v 0-u 0 ≤ 4 := by
  obtain ⟨t,hm,_⟩ := hn b hb
  have he : minusForm (along u v t) = minusForm u := by
    unfold minusForm
    rw [along_apply,along_apply,h]
    ring
  rw [he] at hm
  unfold minusForm at hm
  linarith [(abs_le.mp hm).1,hb'.1,hb'.2]

end
end OrourkeSofa.Remote

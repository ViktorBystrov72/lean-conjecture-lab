module

public import ConjectureLab.Orourke.RemoteSpace

/-!
# Transfer from one family of points to another

The material and orientation meshes have independent errors. Use full
steps for rounding either a compact body to sites or sites to cubes,
and half steps when projecting a fine witness to its parents.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set RemoteGrid
open scoped Quaternion

noncomputable section

def Near (x y : P) (d : ℝ) : Prop := ∀ i, |x i - y i| ≤ d

lemma Near.symm {x y : P} {d : ℝ} (h : Near x y d) : Near y x d :=
  fun i => by rw [abs_sub_comm]; exact h i

lemma sq_coord {x r : ℝ} (h : |x| ≤ r) : x^2 ≤ r^2 :=
  (sq_le_sq₀ (abs_nonneg x) ((abs_nonneg x).trans h)).mpr h |>.trans' (by rw [sq_abs])

lemma near_pair {a b x y : P} {d : ℝ} (hd : 0 ≤ d)
    (ha : Near a x (d/2)) (hb : Near b y (d/2)) :
    ‖(pureVec a - pureVec b) - (pureVec x - pureVec y)‖ ≤ d * Real.sqrt 3 := by
  have bound (i : Fin 3) : ((a i-b i)-(x i-y i))^2 ≤ d^2 := by
    apply sq_coord
    obtain ⟨_,_⟩ := abs_le.mp (ha i)
    obtain ⟨_,_⟩ := abs_le.mp (hb i)
    rw [abs_le]
    constructor <;> linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [qnorm,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  change ((0-0)-(0-0):ℝ)^2 + ((a 0-b 0)-(x 0-y 0))^2 +
      ((a 1-b 1)-(x 1-y 1))^2 + ((a 2-b 2)-(x 2-y 2))^2 ≤ d^2*3
  linarith [bound 0, bound 1, bound 2]

lemma vec_sub (a b : ℍ) (i : Fin 3) : vec (a-b) i = vec a i - vec b i := by
  fin_cases i <;> rfl

theorem difference_error {q r : Q} {x y a b : P} {d : ℝ} (hd : 0 ≤ d)
    (hq : q ∈ face) (hr : r ∈ face) (hqr : ‖quat q - quat r‖ ≤ d * Real.sqrt 3 / 80)
    (hx : x ∈ box) (hy : y ∈ box) (ha : Near a x (d/2)) (hb : Near b y (d/2))
    (i : Fin 3) :
    rot q a i - rot q b i ≤ rot r x i - rot r y i + 2*d := by
  have est := pair_difference zero_lt_one (face_norm hq) (face_norm hr)
    (pureVec a - pureVec b) (pureVec x - pureVec y)
  rw [div_one] at est
  have hs := add_le_add (near_pair hd ha hb)
    (mul_le_mul (mul_le_mul_of_nonneg_left hqr (by norm_num : (0:ℝ) ≤ 2))
      (pair_diameter hx hy) (norm_nonneg _) (by positivity))
  have hlast : d * Real.sqrt 3 + 2 * (d * Real.sqrt 3 / 80) * Real.sqrt 38 ≤ 2*d := by
    linarith [mul_le_mul_of_nonneg_right grid_constant.le hd]
  have hw := (vec_bound _ i).trans (est.trans (hs.trans hlast))
  rw [vec_sub] at hw
  rw [← Pi.sub_apply, ← Pi.sub_apply (rot r x) (rot r y), rot_sub hq, rot_sub hr]
  exact sub_le_iff_le_add'.mp hw

variable {I J : Type*} {a : I → P} {b : J → P} {w d : ℝ} {q r : Q}

theorem transfer (f : J → I) (hd : 0 ≤ d) (hq : q ∈ face) (hr : r ∈ face)
    (hqr : ‖quat q - quat r‖ ≤ d * Real.sqrt 3 / 80)
    (hbox : ∀ i, a i ∈ box) (hm : ∀ j, Near (b j) (a (f j)) (d/2)) :
    (∀ l, accepts l w r a → accepts l (w+2*d) q b) ∧
      (tall w r a → tall (w+2*d) q b) := by
  have ctl (i : Fin 3) : Controls f (2*d) (fun j => rot r (a j) i)
      (fun j => rot q (b j) i) :=
    fun u v => difference_error hd hq hr hqr (hbox _) (hbox _) (hm u) (hm v) i
  refine ⟨?_,fun h => slab_transfer h (ctl 1)⟩
  rintro (_|_) h
  · exact lower_transfer h (ctl 0) (ctl 1) (ctl 2)
  · exact upper_transfer h (ctl 0) (ctl 1) (ctl 2)

theorem factor (f : J → I) {s : ℝ} (hs : 0 ≤ s) (hw : s*w ≤ 1)
    (hm : ∀ j, b j = s • a (f j)) :
    (∀ l, accepts l w q a → accepts l 1 q b) ∧ (tall w q a → tall 1 q b) := by
  have ctl (i : Fin 3) (u v : J) (h : rot q (a (f u)) i - rot q (a (f v)) i ≤ w) :
      rot q (b u) i - rot q (b v) i ≤ 1 := by
    rw [hm u,hm v,rot_smul,rot_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      ← mul_sub]
    exact (mul_le_mul_of_nonneg_left h hs).trans hw
  refine ⟨?_,fun h u v => ctl 1 u v (h _ _)⟩
  rintro (_|_) h
  · change Lower _ _ _ _ at h
    change Lower _ _ _ _
    exact ⟨fun u v => ctl 2 u v (h.1 _ _),
      fun x y z => (h.2 (f x) (f y) (f z)).imp (ctl 0 y x) (ctl 1 x z)⟩
  · change Upper _ _ _ _ at h
    change Upper _ _ _ _
    exact ⟨fun u v => ctl 0 u v (h.1 _ _),
      fun x y z => (h.2 (f x) (f y) (f z)).imp (ctl 2 x y) (ctl 1 z x)⟩

end
end OrourkeSofa.Remote

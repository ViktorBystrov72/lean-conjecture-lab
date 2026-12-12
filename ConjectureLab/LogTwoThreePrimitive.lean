module

public import ConjectureLab.LogTwoThreeDenominators
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Laurent polynomials and a simultaneous logarithmic primitive

At 8, 9 and 12 both generators -x and -72/x are integral. For a sum
of products of these generators, integrating against dx/x introduces
only one logarithm and a controlled common denominator.
-/

@[expose] public section
namespace ConjectureLab
namespace LogTwoThree

noncomputable def term (i j c : ℕ) (x : ℝ) : ℝ := c * (-x)^i * (-72/x)^j

/-- A nonnegative integer combination of products of at most m generators.
The evaluation at -8 bounds every contribution to the constant term. -/
inductive Series : ℕ → (ℝ → ℝ) → Prop
  | mono {m} (i j c : ℕ) (bound : i+j ≤ m) : Series m (term i j c)
  | add {m f g} : Series m f → Series m g → Series m (fun x => f x + g x)

theorem Series.weaken {m n : ℕ} {f : ℝ → ℝ} (s : Series m f) (le : m ≤ n) :
    Series n f := by
  induction s with
  | mono i j c b => exact .mono i j c (b.trans le)
  | add _ _ ih jh => exact .add ih jh

private theorem Series.mul_term {m : ℕ} {f : ℝ → ℝ}
    (s : Series m f) (a b d : ℕ) (n : ℕ) (le : a+b ≤ n) :
    Series (m+n) (fun x => f x * term a b d x) := by
  induction s with
  | mono i j c bound =>
    have e : (fun x => term i j c x * term a b d x) = term (i+a) (j+b) (c*d) := by
      funext x
      simp only [term, Nat.cast_mul, pow_add]
      ring
    rw [e]
    exact .mono _ _ _ (by omega)
  | add _ _ ih jh =>
    simp only [add_mul]
    exact .add ih jh

theorem Series.mul {m n : ℕ} {f g : ℝ → ℝ} (s : Series m f) (t : Series n g) :
    Series (m+n) (fun x => f x * g x) := by
  induction t with
  | mono i j c le => exact s.mul_term i j c _ le
  | add _ _ ih jh =>
    simp only [mul_add]
    exact .add ih jh

theorem Series.pow {m : ℕ} {f : ℝ → ℝ} (s : Series m f) (r : ℕ) :
    Series (m*r) (fun x => f x ^ r) := by
  induction r with
  | zero =>
    rw [Nat.mul_zero, show (fun x => f x ^ 0) = term 0 0 1 by funext; simp [term]]
    exact .mono _ _ _ (by decide)
  | succ r ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact ih.mul s

private theorem power_deriv {x a : ℝ} {f : ℝ → ℝ}
    (h : HasDerivAt f (a * f x / x) x) (i : ℕ) :
    HasDerivAt (fun y => f y ^ i) ((i:ℝ) * a * f x ^ i / x) x := by
  convert h.pow i using 1
  cases i with
  | zero => simp
  | succ i => simp only [Nat.succ_sub_one, pow_succ]; ring

private theorem term_deriv (i j c : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (term i j c) (((i:ℝ)-j)*term i j c x/x) x := by
  have l : HasDerivAt (fun y : ℝ => -y) (1 * -x / x) x := by
    convert (hasDerivAt_id' x).neg using 1
    field_simp
  have r : HasDerivAt (fun y : ℝ => -72/y) (-1 * (-72/x) / x) x := by
    convert (hasDerivAt_const x (-72:ℝ)).div (hasDerivAt_id' x) hx using 1
    field_simp
    ring
  convert ((power_deriv l i).const_mul (c:ℝ)).mul (power_deriv r j) using 1
  · rfl
  unfold term
  ring


def Node (x : ℝ) : Prop := x = 8 ∨ x = 9 ∨ x = 12

private theorem term_integer (i j c : ℕ) {x : ℝ} (hx : Node x) :
    ∃ z : ℤ, term i j c x = z := by
  have gen : ∃ a b : ℤ, -x = a ∧ -72/x = b := by
    rcases hx with rfl | rfl | rfl
    · exact ⟨-8, -9, by norm_num, by norm_num⟩
    · exact ⟨-9, -8, by norm_num, by norm_num⟩
    · exact ⟨-12, -6, by norm_num, by norm_num⟩
  obtain ⟨a, b, ha, hb⟩ := gen
  refine ⟨c * a^i * b^j, ?_⟩
  simp [term, ha, hb]

private theorem Clears.integral {D m : ℕ} (clr : Clears D m)
    {i j : ℕ} (bound : i+j ≤ m) (ne : i ≠ j) :
    ∃ q : ℤ, (D:ℝ) / ((i:ℝ)-j) = q := by
  have h : (i:ℝ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  rcases lt_or_gt_of_ne ne with lt | gt
  · obtain ⟨d, hd⟩ := clr (j-i) (by omega) (by omega)
    refine ⟨-(d:ℤ), (div_eq_iff h).mpr ?_⟩
    rw [hd, Nat.cast_mul, Nat.cast_sub lt.le, Int.cast_neg, Int.cast_natCast]
    ring
  obtain ⟨d, hd⟩ := clr (i-j) (by omega) (by omega)
  refine ⟨d, (div_eq_iff h).mpr ?_⟩
  rw [hd, Nat.cast_mul, Nat.cast_sub gt.le, Int.cast_natCast, mul_comm]

/-- The same coefficient A works at all three nodes. -/
structure Primitive (D : ℕ) (f F : ℝ → ℝ) (A : ℝ) : Prop where
  lower : 0 ≤ A
  upper : A ≤ f (-8)
  deriv : ∀ x : ℝ, 0 < x → HasDerivAt F (f x/x) x
  integer : ∀ x : ℝ, Node x → ∃ z : ℤ, (D:ℝ) * (F x - A*Real.log x) = z

private theorem constant_term (i c : ℕ) {x : ℝ} (hx : x ≠ 0) :
    term i i c x = (c:ℝ)*72^i := by
  unfold term
  rw [mul_assoc, ← mul_pow, show -x * (-72/x) = 72 by field_simp]


private theorem term_primitive {D m : ℕ} (clr : Clears D m)
    (i j c : ℕ) (b : i+j ≤ m) : ∃ F A, Primitive D (term i j c) F A := by
  by_cases eq : i = j
  · subst j
    let A := (c:ℝ)*72^i
    refine ⟨fun x => A*Real.log x, A, by unfold A; positivity, ?_, ?_, ?_⟩
    · rw [constant_term i c (by norm_num)]
    · intro x hx
      rw [constant_term i c hx.ne', div_eq_mul_inv]
      exact (Real.hasDerivAt_log hx.ne').const_mul A
    · intro x _
      exact ⟨0, by simp⟩
  have ne : (i:ℝ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast eq)
  refine ⟨fun x => term i j c x / ((i:ℝ)-j), 0, le_rfl, ?_, ?_, ?_⟩
  · unfold term
    norm_num
  · intro x hx
    convert (term_deriv i j c hx.ne').div_const ((i:ℝ)-j) using 1
    field_simp
  · intro x hx
    obtain ⟨q, hq⟩ := clr.integral b eq
    obtain ⟨z, hz⟩ := term_integer i j c hx
    refine ⟨q*z, ?_⟩
    rw [Int.cast_mul, ← hq, ← hz]
    ring

theorem Primitive.add {D : ℕ} {f F g G : ℝ → ℝ} {A B : ℝ}
    (h : Primitive D f F A) (k : Primitive D g G B) :
    Primitive D (fun x => f x + g x) (fun x => F x + G x) (A+B) := by
  refine ⟨add_nonneg h.lower k.lower, add_le_add h.upper k.upper, ?_, ?_⟩
  · intro x hx
    rw [add_div]
    exact (h.deriv x hx).add (k.deriv x hx)
  · intro x hx
    obtain ⟨a, eq⟩ := h.integer x hx
    obtain ⟨b, eq'⟩ := k.integer x hx
    refine ⟨a+b, ?_⟩
    rw [Int.cast_add, ← eq, ← eq']
    ring

theorem Series.primitive {m D : ℕ} {f : ℝ → ℝ}
    (s : Series m f) (clr : Clears D m) : ∃ F A, Primitive D f F A := by
  induction s with
  | mono i j c le => exact term_primitive clr i j c le
  | add _ _ ih jh =>
    obtain ⟨F, A, h⟩ := ih
    obtain ⟨G, B, k⟩ := jh
    exact ⟨_, _, h.add k⟩

end LogTwoThree
end ConjectureLab

module

public import ConjectureLab.CollatzClockPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The lattice of periods and odd counts

Work in coordinates (a p + b u, p log 2 - u log 3). A nonzero
determinant has size at least a log 3 + b log 2. The bounds here
only require nonnegative integer data, with no dynamical assumptions.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

variable {ι : Type*} {s : Finset ι} {p u : ι → ℕ} {a b : ℕ}

noncomputable def clock (a b : ℕ) (p u : ι → ℕ) (i : ι) : ℝ :=
  ((a*p i + b*u i : ℕ) : ℝ)

def DifferentSlopes (s : Finset ι) (p u : ι → ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * u j ≠ u i * p j

/-- Every two differences of count pairs are parallel. -/
def Collinear (s : Finset ι) (p u : ι → ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ r ∈ s, ∀ t ∈ s,
    ((p i:ℤ)-p j) * ((u r:ℤ)-u t) = ((u i:ℤ)-u j) * ((p r:ℤ)-p t)

private theorem unit_area (pos : 0 < a+b) :
    1/2 ≤ (a:ℝ)*Real.log 3 + b*Real.log 2 := by
  have aux := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at aux
  have l : (1:ℝ)/2 ≤ Real.log 2 := by linarith
  have h := l.trans (Real.log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 3))
  have hp : (1:ℝ) ≤ (a:ℝ)+b := by exact_mod_cast pos
  linarith only [hp, mul_le_mul_of_nonneg_left l (Nat.cast_nonneg b : (0:ℝ) ≤ b),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg a : (0:ℝ) ≤ a)]

private theorem area_lower (pos : 0 < a+b) {z : ℤ} {v : ℝ}
    (eq : v = ((a:ℝ)*Real.log 3 + b*Real.log 2)*z) (ne : z ≠ 0) :
    1/2 ≤ |v| := by
  have u := unit_area pos
  have bound : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs ne
  have pp : 0 ≤ (a:ℝ)*Real.log 3 + b*Real.log 2 := by linarith
  rw [eq,abs_mul,abs_of_nonneg pp]
  exact u.trans (le_mul_of_one_le_right pp bound)

theorem slope_area (pos : 0 < a+b) (different : DifferentSlopes s p u)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    1/2 ≤ |clock a b p u i * gap (p j) (u j) - gap (p i) (u i) * clock a b p u j| := by
  apply area_lower pos (z := (u i:ℤ)*p j - (p i:ℤ)*u j)
  · unfold clock gap
    push_cast
    ring
  · apply sub_ne_zero.mpr
    exact_mod_cast (different i hi j hj ne).symm

private theorem flat_area (pos : 0 < a+b) (p u : ι → ℕ) (i j r t : ι)
    (ne : ((p i:ℤ)-p j)*((u r:ℤ)-u t) ≠ ((u i:ℤ)-u j)*((p r:ℤ)-p t)) :
    1/2 ≤ |(clock a b p u i-clock a b p u j)*(gap (p r) (u r)-gap (p t) (u t)) -
      (gap (p i) (u i)-gap (p j) (u j))*(clock a b p u r-clock a b p u t)| := by
  apply area_lower pos (z := ((u i:ℤ)-u j)*((p r:ℤ)-p t) -
    ((p i:ℤ)-p j)*((u r:ℤ)-u t)) _ (sub_ne_zero.mpr ne.symm)
  unfold clock gap
  push_cast
  ring

theorem clock_grid (pos : 0 < a+b) (s : Finset ι) (p u : ι → ℕ) :
    Packing.DiscreteArea s (clock a b p u) (fun i => gap (p i) (u i)) := by
  intro i _ j _ r _ t _ ne
  apply flat_area pos
  intro eq
  apply ne
  have h : ((p i:ℝ)-p j)*((u r:ℝ)-u t) = ((u i:ℝ)-u j)*((p r:ℝ)-p t) :=
    by exact_mod_cast eq
  unfold clock gap
  push_cast
  linarith only [congrArg (fun z : ℝ => z*((a:ℝ)*Real.log 3+b*Real.log 2)) h]

theorem on_clock_line (pos : 0 < a+b)
    (line : Packing.OneLine s (clock a b p u) (fun i => gap (p i) (u i))) :
    Collinear s p u := by
  obtain ⟨d,e,dn,same⟩ := line
  intro i hi j hj r hr t ht
  by_contra ne
  have area := flat_area pos p u i j r t ne
  have eq : (clock a b p u i-clock a b p u j)*(gap (p r) (u r)-gap (p t) (u t)) =
      (gap (p i) (u i)-gap (p j) (u j))*(clock a b p u r-clock a b p u t) := by
    apply mul_left_cancel₀ dn
    rw [mul_left_comm, same r hr t ht, ← mul_assoc d, same i hi j hj]
    ring
  rw [eq, sub_self, abs_zero] at area
  norm_num at area


variable {A H G : ℝ}

theorem lattice_strip (pos : 0 < a+b) (hp : 0 ≤ H) (gp : 0 ≤ G)
    (inside : ∀ i ∈ s, A ≤ clock a b p u i ∧ clock a b p u i ≤ A+H ∧
      0 ≤ gap (p i) (u i) ∧ gap (p i) (u i) ≤ G)
    (inj : Set.InjOn (clock a b p u) ↑s) :
    (s.card:ℝ) ≤ 16*H*G ∨ Collinear s p u := by
  have horiz : Packing.Span s (clock a b p u) H := by
    intro i hi j hj
    obtain ⟨l,r,_⟩ := inside i hi
    obtain ⟨l',r',_⟩ := inside j hj
    rw [abs_le]
    constructor <;> linarith
  have vert : Packing.Span s (fun i => gap (p i) (u i)) G := by
    intro i hi j hj
    obtain ⟨_,_,l,r⟩ := inside i hi
    obtain ⟨_,_,l',r'⟩ := inside j hj
    rw [abs_le]
    constructor <;> linarith
  exact (Packing.area_or_line horiz vert hp gp inj (clock_grid pos s p u)).imp_right
    (on_clock_line pos)

theorem lattice_directions (pos : 0 < a+b) (hp : 0 < H) (gp : 0 < G)
    (inside : ∀ i ∈ s, clock a b p u i ≤ H ∧
      0 < gap (p i) (u i) ∧ gap (p i) (u i) ≤ G)
    (different : DifferentSlopes s p u) :
    (s.card:ℝ) ≤ 8*H*G+1 := by
  apply Packing.direction_bound (x := clock a b p u) (y := fun i => gap (p i) (u i)) hp gp
  · exact fun i hi => ⟨Nat.cast_nonneg _, inside i hi⟩
  · exact fun _ hi _ hj ne => slope_area pos different hi hj ne

/-- For a window starting at zero we can include the origin as a
lattice point. In the exceptional case all the ratios must agree. -/
theorem lattice_cone (pos : 0 < a+b) (hp : 0 ≤ H) (gp : 0 ≤ G)
    (inside : ∀ i ∈ s, 0 < clock a b p u i ∧ clock a b p u i ≤ H ∧
      0 ≤ gap (p i) (u i) ∧ gap (p i) (u i) ≤ G)
    (inj : Set.InjOn (clock a b p u) ↑s) :
    (s.card:ℝ)+1 ≤ 16*H*G ∨ ∀ i ∈ s, ∀ j ∈ s, p i * u j = u i * p j := by
  classical
  let t := s.insertNone
  let P : Option ι → ℕ := fun z => Option.elim z 0 p
  let U : Option ι → ℕ := fun z => Option.elim z 0 u
  have box : ∀ z ∈ t, (0:ℝ) ≤ clock a b P U z ∧ clock a b P U z ≤ 0+H ∧
      0 ≤ gap (P z) (U z) ∧ gap (P z) (U z) ≤ G := by
    rintro (_ | i) hi
    · simp [clock,P,U,gap,hp,gp]
    · obtain ⟨q,r,b,c⟩ := inside i (by simpa [t] using hi)
      rw [zero_add]
      exact ⟨q.le,r,b,c⟩
  have no : clock a b P U none = 0 := by simp [clock,P,U]
  have injective : Set.InjOn (clock a b P U) ↑t := by
    rintro (_ | i) hi (_ | j) hj same
    · rfl
    · rw [no] at same
      exact ((inside j (by simpa [t] using hj)).1.ne same).elim
    · rw [no] at same
      exact ((inside i (by simpa [t] using hi)).1.ne' same).elim
    · exact congrArg some (inj (by simpa [t] using hi : i ∈ s)
        (by simpa [t] using hj : j ∈ s) same)
  rcases lattice_strip pos hp gp box injective with b | line
  · exact .inl (by simpa [t] using b)
  right
  intro i hi j hj
  have eq := line (some i) (by simpa [t] using hi) none (by simp [t]) (some j)
    (by simpa [t] using hj) none (by simp [t])
  simp [P,U] at eq
  exact_mod_cast eq

end Periods
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzCurveRatio
public import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fine progressions of logarithmic scale factors

The two independent clock residues can be retained while making the
logarithmic mesh arbitrarily fine. Only irrationality is used here.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Digit
open Real CurveBounds
noncomputable section

variable {ε A U v w δ : ℝ} {m N : ℕ}

private def whole (i : ℕ) := ⌊(i:ℝ) * alpha⌋₊
private def fract (i : ℕ) := (i:ℝ) * alpha - whole i

private theorem fract_range (i : ℕ) : 0 ≤ fract i ∧ fract i < 1 := by
  have a := Nat.floor_le (mul_nonneg (Nat.cast_nonneg i) alpha_pos.le)
  have b := Nat.lt_floor_add_one ((i:ℝ) * alpha)
  unfold fract whole
  constructor <;> linarith

private theorem fract_inj : Function.Injective fract := by
  intro i j e
  by_contra h
  have d : ((i:ℤ):ℝ) - ((j:ℤ):ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  apply alpha_irrational.ne_rational ((whole i:ℤ) - whole j) ((i:ℤ) - j)
  rw [Int.cast_sub,Int.cast_sub,eq_div_iff d]
  unfold fract at e
  push_cast
  linarith only [e]

private theorem close_fract (n : 0 < N) :
    ∃ i j : ℕ, 0 < fract i - fract j ∧ N * (fract i - fract j) < 1 := by
  have r : 0 < (N:ℝ) := by exact_mod_cast n
  let g (i : Fin (N+1)) : Fin N :=
    ⟨⌊(N:ℝ)*fract i⌋₊,(Nat.floor_lt (mul_nonneg r.le (fract_range i).1)).mpr
      (by simpa using mul_lt_mul_of_pos_left (fract_range i).2 r)⟩
  obtain ⟨i,j,a,b⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have e : fract i ≠ fract j := fun h => a (Fin.ext (fract_inj h))
  have c (x y : Fin (N+1)) (d : g x = g y) : N * (fract x - fract y) < 1 := by
    have t : ⌊(N:ℝ)*fract x⌋₊ = ⌊(N:ℝ)*fract y⌋₊ := congrArg Fin.val d
    have l := Nat.lt_floor_add_one ((N:ℝ)*fract x)
    rw [t] at l
    linarith only [l,Nat.floor_le (mul_nonneg r.le (fract_range y).1)]
  rcases lt_or_gt_of_ne e with h | h
  · exact ⟨j,i,sub_pos.mpr h,c j i b.symm⟩
  exact ⟨i,j,sub_pos.mpr h,c i j b⟩

/-- Difference of two logarithmic scale factors, with both coordinates
divisible by the common clock modulus. -/
theorem fine_mesh (hm : 0 < m) (h : 0 < ε) :
    ∃ a b c d : ℕ,
      0 < m * (((a:ℝ)-b)*log 2 - ((c:ℝ)-d)*log 3) ∧
          m * (((a:ℝ)-b)*log 2 - ((c:ℝ)-d)*log 3) < ε := by
  have t : 0 < log 3 := log_pos (by norm_num)
  have p : 0 < (m:ℝ)*log 3 := by positivity
  obtain ⟨N,f⟩ := exists_nat_gt ((m:ℝ)*log 3/ε)
  have l : 0 < (N:ℝ) := (div_pos p h).trans f
  obtain ⟨i,j,g,r⟩ := close_fract (show 0 < N by exact_mod_cast l)
  refine ⟨i,j,whole i,whole j,?_⟩
  have eq : m * (((i:ℝ)-j)*log 2 - ((whole i:ℝ)-whole j)*log 3) =
      (m:ℝ)*log 3*(fract i-fract j) := by
    have w : alpha*log 3 = log 2 := div_mul_cancel₀ _ t.ne'
    unfold fract
    rw [← w]
    ring
  rw [eq]
  refine ⟨mul_pos p g,?_⟩
  have d := mul_lt_mul_of_pos_right ((div_lt_iff₀ h).mp f) g
  linarith only [d,mul_lt_mul_of_pos_left r h]

/-- Cover all residues of a real translation modulo a positive period by
a single finite progression, assuming only a lower bound on its start. -/
theorem grid (p : 0 < w) (u : 0 < δ) (g : δ < U - A) (b : w < N*δ)
    (l : A ≤ v) :
    ∃ i k : ℕ, i ≤ N ∧ A + k*w < v + i*δ ∧ v + i*δ < U + k*w := by
  let k := ⌊(v-A)/w⌋₊ + 1
  have f : 0 < A + k*w - v ∧ A + k*w - v ≤ w := by
    have x := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one ((v-A)/w))
    have y := (le_div_iff₀ p).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr l) p.le))
    unfold k
    push_cast
    constructor <;> linarith only [x,y]
  let t := (A+k*w-v)/δ
  have hn : 0 ≤ t := (div_pos f.1 u).le
  have lt : t < N := (div_lt_iff₀ u).mpr (f.2.trans_lt b)
  refine ⟨⌊t⌋₊+1,k,(Nat.floor_lt hn).mpr lt,?_⟩
  have x := (div_lt_iff₀ u).mp (Nat.lt_floor_add_one t)
  have y := (le_div_iff₀ u).mp (Nat.floor_le hn)
  push_cast
  constructor <;> linarith only [x,y,g]

end
end ConjectureLab.Collatz.Digit

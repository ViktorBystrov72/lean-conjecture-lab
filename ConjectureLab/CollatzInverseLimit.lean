module

public import ConjectureLab.CollatzInverseExcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The limiting inverse mass of an escaping component

Multiplication by the balance function makes the total monotone
along each shortcut orbit prime to three. On an escaping orbit the
normalization by the target plus one has the very same limit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

/-- Dimensionless quantity computed from the inverse times alone. -/
def ratio (y : ℕ) : ℝ := total y / (y+1 : ℝ)

/-- Normalization by the balance function. -/
def mass (y : ℕ) : ℝ := total y * survival y

def limit (n : ℕ) : ℝ := ⨆ t, mass (orbit shortcut t n)

theorem mass_nonneg (unit : ¬3 ∣ y) : 0 ≤ mass y :=
  mul_nonneg (total_pos unit).le (survival_bounds _).1

theorem mass_le_ratio (unit : ¬3 ∣ y) : mass y ≤ ratio y := by
  rw [mass,ratio,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (survival_bounds y).2 (total_pos unit).le

theorem mass_mono (unit : ¬3 ∣ x) (h : Path t d x y) : mass x ≤ mass y := by
  have b := total_path unit h
  have le : total x * gain t d ≤ total y :=
    (le_add_of_nonneg_left (sum_nonneg (s := range d) fun _ _ => (best_pos y _).le)).trans b
  rw [mass,mass,← gain_balance h,← mul_assoc]
  exact mul_le_mul_of_nonneg_right le (survival_bounds _).1

theorem chain_mono (unit : ¬3 ∣ n) : Monotone fun t => mass (orbit shortcut t n) := by
  intro i j l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  apply mass_mono (unit_orbit unit i) (t := k) (d := oddSteps k (orbit shortcut i n))
  exact ⟨(shortcut_orbit_add i k n).symm,rfl⟩

theorem off_cycle (inj : InjectiveOrbit y) : y ∉ Periods.periodicPoints := by
  rintro ⟨p,lt,h⟩
  have e : p = 0 := inj h
  omega

theorem ratio_bound (unit : ¬3 ∣ y) (tr : y ∉ Periods.periodicPoints)
    (low : Floor (32^k) y) : ratio y ≤ 2600*(243/256:ℝ)^k := by
  rw [ratio,div_le_iff₀ (by positivity)]
  linarith only [transient_total unit tr low,show 0 ≤ (243/256:ℝ)^k by positivity]

theorem bounded (unit : ¬3 ∣ n) (inj : InjectiveOrbit n) :
    BddAbove (Set.range fun t => mass (orbit shortcut t n)) := by
  refine ⟨2600,?_⟩
  rintro _ ⟨t,rfl⟩
  have a := unit_orbit unit t
  apply (mass_le_ratio a).trans
  simpa using ratio_bound (k := 0) a (off_cycle (inj.tail t)) (floor_one a)

theorem mass_tends (unit : ¬3 ∣ n) (inj : InjectiveOrbit n) :
    Tendsto (fun t => mass (orbit shortcut t n)) atTop (nhds (limit n)) :=
  tendsto_atTop_ciSup (chain_mono unit) (bounded unit inj)

theorem mass_le (unit : ¬3 ∣ n) (inj : InjectiveOrbit n) (t : ℕ) :
    mass (orbit shortcut t n) ≤ limit n :=
  le_ciSup (bounded unit inj) t

theorem limit_pos (unit : ¬3 ∣ n) (inj : InjectiveOrbit n) : 0 < limit n := by
  have hn : 0 < survival n := (survival_positive_iff (by omega : 0 < n)).mpr inj
  exact (mul_pos (total_pos unit) hn).trans_le (mass_le unit inj 0)

theorem ratio_tends (unit : ¬3 ∣ n) (inj : InjectiveOrbit n) :
    Tendsto (fun t => ratio (orbit shortcut t n)) atTop (nhds (limit n)) := by
  have pos := (survival_positive_iff (by omega : 0 < n)).mpr inj
  have h := ((survival_limit n).mul (mass_tends unit inj)).div_const (survival n)
  rw [mul_div_cancel_left₀ _ pos.ne'] at h
  apply h.congr'
  refine Eventually.of_forall fun t => ?_
  have p : Path t (oddSteps t n) n (orbit shortcut t n) := ⟨rfl,rfl⟩
  have eq := gain_balance p
  have adj : (adjusted t n)⁻¹ = gain t (oddSteps t n) / (orbit shortcut t n + (1:ℝ)) := by
    rw [adjusted,gain,inv_div,div_mul_eq_div_div]
  dsimp only
  rw [mass,ratio,adj,div_eq_iff pos.ne',← eq]
  ring

theorem limit_tail (unit : ¬3 ∣ n) (inj : InjectiveOrbit n) (t : ℕ) :
    limit (orbit shortcut t n) = limit n := by
  apply tendsto_nhds_unique (mass_tends (unit_orbit unit t) (inj.tail t))
  have h := (tendsto_add_atTop_iff_nat t).mpr (mass_tends unit inj)
  exact h.congr' (Eventually.of_forall fun i => by rw [Nat.add_comm,shortcut_orbit_add])

end
end InverseMass
end ConjectureLab.Collatz

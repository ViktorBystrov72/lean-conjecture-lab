module

public import ConjectureLab.CollatzExcursionGrid
public import ConjectureLab.CollatzExcursionCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From physical heights to excess profiles

A common lower bound and a boundary strip of width 2^(k+1) b
give a phase compatible with the true division prefix. Inputs above
the band can be arbitrarily large, even inside the window.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Excursion

noncomputable section
open Finset Real Octave

variable {Y T : ℕ → ℕ} {k b m n y t : ℕ}

def hot (m k b y : ℕ) := if 2^(k+1)*m ≤ y+2^(k+1)*b then 1 else 0

def origin (m b y : ℕ) := log y - log m + (b:ℝ)/(3*m)

theorem origin_pos (p : 0 < m) (h : m ≤ y) (b : ℕ) : 0 ≤ origin m b y := by
  unfold origin
  exact add_nonneg (sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr p) (Nat.cast_le.mpr h)))
    (by positivity)

theorem cold (p : 0 < m) (h : m ≤ y) (u : hot m k b y = 0) :
    phase k (origin m b y) := by
  have y₀ : 0 < y := by omega
  have d : (y:ℝ)+2^(k+1)*(b:ℝ) < 2^(k+1)*(m:ℝ) := by
    exact_mod_cast (show y+2^(k+1)*b < 2^(k+1)*m by unfold hot at u; split at u <;> omega)
  have z : (y:ℝ)/(2^(k+1)*m) - 1 < -((b:ℝ)/(3*m)) := by
    rw [sub_lt_iff_lt_add,div_lt_iff₀ (by positivity)]
    have e : (b:ℝ)/(3*m)*(2^(k+1)*m) = (b:ℝ)*2^(k+1)/3 := by
      have f := div_mul_cancel₀ (b:ℝ) (by positivity : 3*(m:ℝ) ≠ 0)
      linarith only [congrArg (fun x => x*(2:ℝ)^(k+1)) f]
    rw [add_mul,neg_mul,e]
    linarith only [d,show (0:ℝ) ≤ b*2^(k+1) by positivity]
  have g := (log_le_sub_one_of_pos (by positivity)).trans_lt z
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow] at g
  push_cast at g
  refine ⟨origin_pos p h b,?_⟩
  unfold origin
  linarith only [g]

theorem displacement (r : Run Y T) (p : 10000 ≤ m) (h : ∀ i ≤ b, m ≤ Y i)
    (i : ℕ) (hi : i ≤ b) :
    let d := log (Y i)+(T i:ℝ)*log 2 - log (Y 0) - i*log 3
    0 ≤ d ∧ d ≤ (i:ℝ)/(3*m) := by
  dsimp only
  induction i with
  | zero => simp [r.zero]
  | succ i ih =>
    obtain ⟨l,u⟩ := ih (by omega)
    have y := h i (by omega)
    have f := charge_bounds (p.trans y)
    have a := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr y) f.1
    have m₀ : 0 < m := by omega
    have c : charge (Y i) ≤ 1/(3*m) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [f.2.2,a]
    have z : 0 < Y (i+1) := by have := h (i+1) hi; omega
    have e : 3*(Y i:ℝ)+1 = 2^(T (i+1)-T i)*(Y (i+1):ℝ) := by exact_mod_cast r.edge i
    have d := congrArg Real.log e
    rw [log_mul (by positivity) (by positivity),log_pow,
      Nat.cast_sub (r.inc.monotone (by omega))] at d
    rw [Nat.cast_succ,add_div]
    have g := f.1
    unfold charge at c g
    constructor <;> linarith only [l,u,c,g,d]

theorem physical (r : Run Y T) (p : 10000 ≤ m) (h : ∀ i ≤ b, m ≤ Y i)
    (i : ℕ) (hi : i ≤ b) :
    T i ≤ line (origin m b (Y 0)) i ∧
    (hot m k b (Y i) = 0 → line (origin m b (Y 0)) i ≤ T i+k) := by
  have m₀ : 0 < m := by omega
  have v := h i hi
  have l := log_le_log (Nat.cast_pos.mpr m₀) (Nat.cast_le.mpr v)
  obtain ⟨d,e⟩ := displacement r p h i hi
  obtain ⟨a,c⟩ := line_box (origin_pos m₀ (h 0 (by omega)) b) i
  have z := div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity : (0:ℝ) ≤ 3*m)
  constructor
  · by_contra! t
    have t₀ : (line (origin m b (Y 0)) i:ℝ)+1 ≤ T i := by exact_mod_cast t
    have t₁ := mul_le_mul_of_nonneg_right t₀ log_two_pos.le
    unfold origin at c t₁
    linarith only [c,t₁,l,e,z]
  intro y
  have g := (cold m₀ v y).2
  by_contra! t
  have t₀ : (T i:ℝ)+k+1 ≤ line (origin m b (Y 0)) i := by exact_mod_cast t
  have t₁ := mul_le_mul_of_nonneg_right t₀ log_two_pos.le
  unfold origin at g a t₁
  linarith only [t₁,a,d,g]

theorem counted (r : Run Y T) (p : 10000 ≤ m) (h : ∀ i ≤ b, m ≤ Y i)
    (u : hot m k b (Y 0) = 0) (v : mass (fun i => hot m k b (Y i)) 0 (b+1) ≤ t) :
    phase k (origin m b (Y 0)) ∧
    Y 0 ∈ accepted (line (origin m b (Y 0))) k b t (2^(k+1)*m) 0 := by
  classical
  let M := line (origin m b (Y 0))
  have d (s l : ℕ) (q : s+l ≤ b+1) :
      highs (slice (excess M T k) s l) ≤ ∑ i ∈ range l, hot m k b (Y (s+i)) := by
    induction l generalizing s with
    | zero => simp [slice,highs]
    | succ l ih =>
      have a := ih (s+1) (by omega)
      have e : (if excess M T k s = 0 then 0 else 1) ≤ hot m k b (Y s) := by
        have f : hot m k b (Y s) = 0 → M s ≤ T s+k := (physical r p h s (by omega)).2
        unfold excess
        split <;> omega
      rw [slice,highs,sum_range_succ',add_zero,add_comm]
      simpa only [Nat.add_assoc,Nat.add_comm 1] using Nat.add_le_add a e
  refine ⟨cold (by omega) (h 0 (by omega)) u,?_⟩
  have y : Y 0 < 2^(k+1)*m := by unfold hot at u; split at u <;> omega
  refine mem_filter.mpr ⟨mem_range.mpr y,T,
    ⟨⟨r.zero,fun _ _ => r.inc (Nat.lt_succ_self _)⟩,fun i hi => (physical (k:=k) r p h i hi).1⟩,
    ?_,by rw [add_zero]; exact run_cylinder r b⟩
  unfold mass at v
  rw [sum_range_succ'] at v
  simp only [zero_add,u,add_zero] at v
  exact (d 1 b (by omega)).trans (by simpa only [Nat.add_comm 1] using v)

end
end ConjectureLab.Collatz.Returns.Excursion

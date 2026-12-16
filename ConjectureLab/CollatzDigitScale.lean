module

public import ConjectureLab.CollatzDigitLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniformly bounded clocks in a prescribed moving logarithmic interval
-/

@[expose] public section
namespace ConjectureLab.Collatz.Digit
open Real
noncomputable section

variable {m N a b i R r : ℕ} {A U w : ℝ}

/-- The offset R controls a lower bound and r is the requested residue. -/
def clock (m N a b R r i : ℕ) := m*(a*i+b*(N-i))+(m*R+r)

def ceiling (m N a b R : ℕ) := m*((a+b)*N)+(m*R+m)

theorem clock_bounds (hr : r < m) (hi : i ≤ N) :
    R ≤ clock m N a b R r i ∧
    clock m N a b R r i ≤ ceiling m N a b R ∧
    clock m N a b R r i % m = r := by
  have h := Nat.le_mul_of_pos_left R (show 0 < m by omega)
  have k := Nat.mul_le_mul_left m (Nat.add_le_add (Nat.mul_le_mul_left a hi)
    (Nat.mul_le_mul_left b (Nat.sub_le N i)))
  unfold clock ceiling
  rw [add_mul,Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
  exact ⟨by omega,by omega,rfl⟩

private theorem affine (m N a b R r : ℕ) (hi : i ≤ N) :
    (clock m N a b R r i : ℝ) = (clock m N a b R r 0 : ℝ) +
      i*m*((a:ℝ)-b) := by
  unfold clock
  rw [Nat.sub_zero]
  push_cast [Nat.cast_sub hi]
  ring

theorem clocks (hm : 0 < m) (hw : 0 < w) (hu : A < U) (D L : ℕ) :
    ∃ K : ℕ, ∀ v : ℝ, 0 ≤ v → ∀ r < m, ∀ s < m, ∃ t d k : ℕ,
      D ≤ d ∧ 2*d+L ≤ t ∧ t+d ≤ K ∧ t%m = r ∧ d%m = s ∧
      A + k*w < v + t*log 2 - d*log 3 ∧ v + t*log 2 - d*log 3 < U + k*w := by
  obtain ⟨a,b,c,e,h,g⟩ := fine_mesh hm (sub_pos.mpr hu)
  let δ := m * (((a:ℝ)-b)*log 2 - ((c:ℝ)-e)*log 3)
  obtain ⟨N,f⟩ := exists_nat_gt (w/δ)
  let E := ceiling m N c e D
  have p : 0 < log 2 := log_pos (by norm_num)
  have q : 0 < log 3 := log_pos (by norm_num)
  obtain ⟨B,y⟩ := exists_nat_gt ((A+E*log 3)/log 2)
  let M := B+2*E+L
  refine ⟨ceiling m N a b M+E,?_⟩
  intro v hv r hr s hs
  let T := clock m N a b M r
  let F := clock m N c e D s
  have x (i : ℕ) (hi : i ≤ N) : M ≤ T i ∧ T i ≤ ceiling m N a b M ∧ T i%m = r :=
    clock_bounds hr hi
  have z (i : ℕ) (hi : i ≤ N) : D ≤ F i ∧ F i ≤ E ∧ F i%m = s :=
    clock_bounds hs hi
  have h₀ : A ≤ v + T 0*log 2 - F 0*log 3 := by
    have l : (B:ℝ) ≤ T 0 := by
      exact_mod_cast (show B ≤ T 0 by have := (x 0 (Nat.zero_le _)).1; unfold M at this; omega)
    have t : (F 0:ℝ) ≤ E := by exact_mod_cast (z 0 (Nat.zero_le _)).2.1
    linarith only [hv,(div_lt_iff₀ p).mp y,mul_le_mul_of_nonneg_right l p.le,
      mul_le_mul_of_nonneg_right t q.le]
  obtain ⟨i,k,hi,l,u⟩ := grid hw h g ((div_lt_iff₀ h).mp f) h₀
  have b₁ := x i hi
  have b₂ := z i hi
  refine ⟨T i,F i,k,b₂.1,?_,Nat.add_le_add b₁.2.1 b₂.2.1,b₁.2.2,b₂.2.2,?_⟩
  · unfold M at b₁
    omega
  have eq : v + T i*log 2 - F i*log 3 = v + T 0*log 2 - F 0*log 3 + i*δ := by
    unfold T F δ
    rw [affine _ _ _ _ _ _ hi,affine _ _ _ _ _ _ hi]
    ring
  rw [eq]
  exact ⟨l,u⟩

end
end ConjectureLab.Collatz.Digit

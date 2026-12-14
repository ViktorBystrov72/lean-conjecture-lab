module

public import ConjectureLab.CollatzPredictionHorizon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform transfer from a fresh digit block to every integer root

If a nonnegative local function has average at least one over each
block of m digits above the first three, then the long finite averages
of the inverse rule are bounded below at every root. The lower bound
is independent of m. Only the onset depends on the function's range
and the digit precision.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

variable {K k m N n : ℕ} {p f : ℕ → ℝ} {ε B r : ℝ}

private theorem collect (hn : 0 < n) (he : 0 < ε) (hN : 2*(K+6*n) ≤ N)
    (floor : ∀ x, r^2*(ε*n) ≤ signals K m n r p x) (x : ℕ) :
    ∃ i < 5*n, r^2*ε/10*N ≤
      total (N-(K+i+n)) (signal (K+i) m n r (walk i p)) x := by
  let T := N-(K+6*n)
  let g (i : ℕ) := signal (K+i) m n r (walk i p)
  have le := total_mono floor T x
  rw [total_const] at le
  change (T:ℝ)*(r^2*(ε*n)) ≤ total T (fun y => ∑ i ∈ range (5*n), g i y) x at le
  rw [total_sum] at le
  by_contra! h
  have high : ∑ i ∈ range (5*n), total T (g i) x <
      ∑ _ ∈ range (5*n), r^2*ε/10*N := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
    intro i hi
    have hi' := mem_range.mp hi
    exact lt_of_le_of_lt (total_grow (signal_nonneg _ _ _ _ _) x
      (show T ≤ N-(K+i+n) from by unfold T; omega)) (h i hi')
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at high
  have t : (N:ℝ) ≤ 2*T := by exact_mod_cast (show N ≤ 2*T by unfold T; omega)
  linarith only [le,high,mul_le_mul_of_nonneg_right t
    (show 0 ≤ r^2*ε*n by positivity)]

def Enough (ε : ℝ) (K n : ℕ) : Prop :=
  0 < n ∧ ∀ (m : ℕ) (r : ℝ) (p : ℕ → ℝ), 0 < r → Local (K+m) p → ∀ x : ℕ,
    r^2*(ε*n) ≤ signals K m n r p x

private theorem raise_credit (hk : 3 ≤ K) (he : 0 < ε) (hs : Enough ε K n)
    (hN : 2*(K+6*n) ≤ N) (hp : Local (K+m) p) (fit : Fits m B r)
    (h : Rich 3 m B f) (x : ℕ) (low : total N f x ≤ ε/40*N) :
    ∃ q, Local (K+6*n+m) q ∧ credit N K m p x + r^2*ε/20*N ≤
      credit N (K+6*n) m q x := by
  obtain ⟨i,hi,high⟩ := collect hs.1 he hN (hs.2 m r p fit.1 hp) x
  have first := credit_pull hp hk (show K+i ≤ N by omega) x
  obtain ⟨q,hq,mid⟩ := credit_gain (walk_local hp i hk) (by omega : 3 ≤ K+i)
    (by omega : K+i+n ≤ N) h fit x
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (by omega : K+i+n ≤ K+6*n)
  have last := credit_pull hq (by omega : 3 ≤ K+i+n)
    (by omega : K+i+n+a ≤ N) x
  have loc := walk_local hq a (by omega : 3 ≤ K+i+n)
  rw [← ha] at last loc
  refine ⟨_,loc,?_⟩
  linarith only [first,mid,last,high,mul_le_mul_of_nonneg_left low (sq_nonneg r)]


private theorem amplify (he : 0 < ε) (all : ∀ K ≥ 3, ∃ n, Enough ε K n)
    (fit : Fits m B r) (j : ℕ) :
    ∃ K ≥ 3, ∀ N ≥ 2*K, ∀ f, Rich 3 m B f → ∀ x, total N f x ≤ ε/40*N →
      ∃ p, Local (K+m) p ∧ (j:ℝ)*(r^2*ε/20*N) ≤ credit N K m p x := by
  induction j with
  | zero =>
    refine ⟨3,le_rfl,fun N _ f _ x _ => ⟨fun _ => 0,fun _ _ => rfl,?_⟩⟩
    have h : 0 ≤ total (N-3) (score 3 m (fun _ => 0)) x :=
      total_nonneg (fun _ => by simp [score,cell]) _ _
    simp only [Nat.cast_zero,zero_mul,credit]
    exact add_nonneg (by positivity) h
  | succ j ih =>
    obtain ⟨K,hk,prev⟩ := ih
    obtain ⟨n,hs⟩ := all K hk
    refine ⟨K+6*n,by omega,fun N hN f h x low => ?_⟩
    obtain ⟨p,hp,good⟩ := prev N (by omega) f h x low
    obtain ⟨q,hq,a⟩ := raise_credit hk he hs hN hp fit h x low
    refine ⟨q,hq,?_⟩
    rw [Nat.cast_succ]
    linarith only [a,good]

/-- The constant works simultaneously at every precision. The time
is uniform over roots and all functions with these two bounds. -/
theorem transfer :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (B : ℝ), ∃ T : ℕ, 0 < T ∧
      ∀ N ≥ T, ∀ f, Rich 3 m B f → ∀ x, c*N ≤ total N f x := by
  obtain ⟨ε,he,all⟩ := signal_floor
  refine ⟨ε/40,by positivity,fun m B => ?_⟩
  obtain ⟨r,fit⟩ := fits_exists m B
  have hr := fit.1
  have h : 0 < r^2*ε/20 := by positivity
  obtain ⟨j,hj⟩ := exists_nat_gt (1/(r^2*ε/20))
  obtain ⟨K,hk,amp⟩ := amplify he all fit j
  refine ⟨2*K,by omega,fun N hN f rich x => ?_⟩
  by_contra! low
  obtain ⟨p,_,value⟩ := amp N hN f rich x low.le
  have cap := credit_bound (by omega : K ≤ N) m p x
  have strict := mul_lt_mul_of_pos_right ((div_lt_iff₀ h).mp hj)
    (show (0:ℝ) < N by exact_mod_cast (show 0 < N by omega))
  linarith only [strict,cap,value]

end
end Routing
end ConjectureLab.Collatz

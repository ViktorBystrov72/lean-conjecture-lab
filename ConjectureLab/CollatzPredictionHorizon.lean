module

public import ConjectureLab.CollatzPredictionGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite observation horizon

The credit for a predictor at depth k counts its scores through time
N-k-1 and allows one point for each omitted time. Pulling the predictor
back n steps discards at most n points and earns the variance term.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

variable {k m N n T : ℕ} {p f g : ℕ → ℝ} {B r : ℝ}

def total (N : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ t ∈ range N, walk t f x

theorem total_mono (h : ∀ x, f x ≤ g x) (N x : ℕ) :
    total N f x ≤ total N g x := sum_le_sum fun t _ => walk_mono h t x

theorem total_nonneg (h : ∀ x, 0 ≤ f x) (N x : ℕ) :
    0 ≤ total N f x := sum_nonneg fun t _ => walk_nonneg h t x

theorem total_grow (h : ∀ x, 0 ≤ f x) (x : ℕ) (le : T ≤ N) :
    total T f x ≤ total N f x :=
  sum_le_sum_of_subset_of_nonneg (range_mono le) fun t _ _ => walk_nonneg h t x

theorem total_const (N : ℕ) (c : ℝ) (x : ℕ) : total N (fun _ => c) x = N*c := by
  simp [total,walk_const]

theorem total_add (N x : ℕ) (f g : ℕ → ℝ) :
    total N (fun y => f y + g y) x = total N f x + total N g x := by
  simp only [total,walk,avg_add,sum_add_distrib]

theorem total_sub (N x : ℕ) (f g : ℕ → ℝ) :
    total N (fun y => f y - g y) x = total N f x - total N g x := by
  simp only [total,walk,avg_sub,sum_sub_distrib]

theorem total_mul (N x : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    total N (fun y => c * f y) x = c * total N f x := by
  simp only [total,walk,avg_mul,mul_sum]

theorem total_sum (N x : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    total N (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, total N (f i) x := by
  unfold total walk
  simp_rw [avg_sum]
  rw [sum_comm]

theorem total_split (N n x : ℕ) (f : ℕ → ℝ) :
    total (n+N) f x = total n f x + total N (walk n f) x := by
  unfold total
  rw [sum_range_add]
  simp_rw [Nat.add_comm n _,walk_add]

theorem total_shift_le (h : ∀ x, 0 ≤ f x) (x : ℕ) (le : n+T ≤ N) :
    total T (walk n f) x ≤ total N f x := by
  apply le_trans _ (total_grow h x le)
  rw [total_split]
  exact le_add_of_nonneg_left (total_nonneg h _ _)

def credit (N k m : ℕ) (p : ℕ → ℝ) (x : ℕ) : ℝ :=
  k + total (N-k) (score k m p) x

theorem credit_bound (le : k ≤ N) (m : ℕ) (p : ℕ → ℝ) (x : ℕ) :
    credit N k m p x ≤ N := by
  have hi := total_mono (g := fun _ => 1) (score_bound k m p) (N-k) x
  rw [total_const,Nat.cast_sub le] at hi
  unfold credit
  linarith only [hi]

private theorem discard (le : k+n ≤ N) (p : ℕ → ℝ) (m x : ℕ) :
    credit N k m p x ≤ ((k+n:ℕ):ℝ) +
      total (N-(k+n)) (walk n (score k m p)) x := by
  have hi := total_mono (g := fun _ => 1) (score_bound k m p) n x
  rw [total_const] at hi
  rw [credit,show N-k=n+(N-(k+n)) by omega,total_split,Nat.cast_add]
  linarith only [hi]

theorem credit_pull (hp : Local (k+m) p) (hk : 3 ≤ k) (le : k+n ≤ N) (x : ℕ) :
    credit N k m p x ≤ credit N (k+n) m (walk n p) x := by
  apply (discard le p m x).trans
  unfold credit
  apply add_le_add_right
  apply total_mono
  intro y
  rw [score_pull hp hk]
  exact le_add_of_nonneg_right (var_nonneg _ _ _ _ _)

theorem credit_gain (hp : Local (k+m) p) (hk : 3 ≤ k) (le : k+n ≤ N)
    (h : Rich 3 m B f) (fit : Fits m B r) (x : ℕ) :
    ∃ q, Local (k+n+m) q ∧
      credit N k m p x + total (N-(k+n)) (signal k m n r p) x -
        2*r^2 * total N f x ≤ credit N (k+n) m q x := by
  let g := walk (k+n-3) f
  have rich : Rich (k+n) m B g := by
    have a := h.pull (le_refl 3) (k+n-3)
    rwa [Nat.add_sub_of_le (by omega : 3 ≤ k+n)] at a
  refine ⟨_,improve_local (walk_local hp n hk) rich.loc r,?_⟩
  have lower := total_mono (pull_gain hp hk rich fit) (N-(k+n)) x
  rw [total_sub,total_add,total_mul] at lower
  have expense : total (N-(k+n)) g x ≤ total N f x :=
    total_shift_le h.lower x (by omega)
  have lost := discard le p m x
  conv_rhs => rw [credit]
  linarith only [lost,lower,mul_le_mul_of_nonneg_left expense (by positivity : 0 ≤ 2*r^2)]

end
end Routing
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzSparseScaleCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The first crossing of a height threshold

Every prefix crossing starting above the free multiplier produces
an exceptional time scale. The comparison is made with any upper
bound on the starting potential, which need not be attained.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale

open Finset HeightIncrements

noncomputable section

variable {E : Finset ℕ} {s x y z t d k m g i j : ℕ} {R Z A B : ℝ}

theorem crossing (e : Path k d x t) (px : 0 < x) (low : V 0 s x ≤ Z)
    (high : Z < V 0 (s+t) (orbit shortcut t x)) :
    ∃ i ≤ k, ∃ u a, Path i a x u ∧ Z < V 0 (s+u) (orbit shortcut u x) ∧
      V 0 (s+u) (orbit shortcut u x) ≤ (7/4)*Z := by
  induction e with
  | nil =>
    simp only [Nat.add_zero,orbit] at high
    exact (high.not_ge low).elim
  | @step k d x t b a front link piece ih =>
    rcases lt_or_ge Z (V 0 (s+t) (orbit shortcut t x)) with crossed|before
    · obtain ⟨i,le,u,c,w,l,r⟩ := ih px low crossed
      exact ⟨i,le.trans (Nat.le_succ _),u,c,w,l,r⟩
    refine ⟨_,le_rfl,_,_,.step front link piece,high,?_⟩
    rw [← add_assoc,shortcut_orbit_add]
    exact (piece.gain (shortcut_positive px _) (s+t)).trans
      (mul_le_mul_of_nonneg_left before (by norm_num))

theorem mark (bad : Trigger m E) (e : Path k d x t) (size : k ≤ m)
    (px : 0 < x) (upper : V 0 s x ≤ R) (start : (17/10)*R ≤ Z)
    (finish : Z < V 0 (s+t) (orbit shortcut t x))
    (lo : (2:ℝ)^j ≤ Z) (hi : Z < 2^(j+1)) : j ∈ bands E := by
  have vr := V_nonneg 0 s x
  obtain ⟨i,le,u,a,f,first,last⟩ := crossing e px (by linarith only [upper,start,vr]) finish
  have hit : Nat.log 2 u ∈ E := by
    apply bad (le.trans size) px f
    unfold V at upper first
    rw [Nat.cast_add,Nat.cast_zero] at first
    rw [Nat.cast_zero] at upper
    linarith only [first,start,upper,Nat.cast_nonneg (α:=ℝ) s]
  apply bands_hit hit lo hi
  · linarith only [first,start,upper,vr,V_segment 0 s x u]
  unfold V at last
  rw [Nat.cast_add,Nat.cast_zero] at last
  linarith only [last,h_nonneg (orbit shortcut u x),Nat.cast_nonneg (α:=ℝ) s,
    (by positivity : (0:ℝ) ≤ 2^j).trans lo]

/-- A comparison after advancing the majorant and retiring any
dyadic levels used by this portion of the trajectory. -/
def Advance (E : Finset ℕ) (A X Y : ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → X ≤ R → ∃ S : ℝ, 1 ≤ S ∧ Y ≤ S ∧ energy E S ≤ A*energy E R

theorem advance_of_le {X Y : ℝ} (a : 1 ≤ A) (le : Y ≤ A*X) :
    Advance E A X Y := by
  intro R one upper
  refine ⟨A*R,one_le_mul_of_one_le_of_one_le a one,
    le.trans (mul_le_mul_of_nonneg_left upper (zero_le_one.trans a)),?_⟩
  simpa only [pow_zero,mul_one] using
    (spend (D:=0) (E:=E) one a (fun i h => (Nat.not_lt_zero i h).elim))

theorem Advance.trans {X Y Z : ℝ} (f : Advance E A X Y) (g : Advance E B Y Z) (b : 0 ≤ B) :
    Advance E (A*B) X Z := by
  intro R one upper
  obtain ⟨S,p,q,h⟩ := f _ one upper
  obtain ⟨T,r,s,j⟩ := g _ p q
  refine ⟨T,r,s, j.trans ((mul_le_mul_of_nonneg_left h b).trans_eq ?_)⟩
  ring

theorem Advance.bound {X Y : ℝ} {N : ℕ} (f : Advance E A X Y)
    (a : 0 ≤ A) (one : 1 ≤ X) (card : E.card ≤ N) :
    Y ≤ A*(X*2^(14*N)) := by
  obtain ⟨S,p,q,h⟩ := f _ one le_rfl
  exact ((q.trans (energy_low _ (zero_le_one.trans p))).trans h).trans
    (mul_le_mul_of_nonneg_left (energy_high _ card (zero_le_one.trans one)) a)

theorem portion (bad : Trigger m E) (e : Path k d x t) (size : k ≤ m)
    (px : 0 < x) (s : ℕ) :
    Advance E (17/10) (V 0 s x) (V 0 (s+t) (orbit shortcut t x)) := by
  classical
  intro R one upper
  have pos : 0 < R := zero_lt_one.trans_le one
  have ex : ∃ D : ℕ, V 0 (s+t) (orbit shortcut t x) ≤ (17/10)*R*2^D := by
    obtain ⟨D,h⟩ := pow_unbounded_of_one_lt
      (V 0 (s+t) (orbit shortcut t x) / ((17/10)*R)) (show (1:ℝ)<2 by norm_num)
    refine ⟨D,?_⟩
    rw [mul_comm ((17/10)*R)]
    exact (div_lt_iff₀ (by positivity)).mp h |>.le
  let D := Nat.find ex
  have a : (1:ℝ) ≤ 17/10 := by norm_num
  refine ⟨(17/10)*R*2^D,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a one)
      (one_le_pow₀ (by norm_num)),Nat.find_spec ex,spend one a ?_⟩
  intro i lt j lo hi
  have endLt := lt_of_not_ge (Nat.find_min ex lt)
  exact mark bad e size px upper (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by norm_num))) endLt lo hi

theorem portions (bad : Trigger m E) (g : ℕ) (size : k ≤ m*g)
    (px : 0 < x) (e : Path k d x t) (s : ℕ) :
    Advance E ((17/10)^g) (V 0 s x) (V 0 (s+t) (orbit shortcut t x)) := by
  induction g generalizing k d x t s with
  | zero =>
    rw [Nat.mul_zero] at size
    obtain rfl := Nat.eq_zero_of_le_zero size
    cases e
    exact advance_of_le (by simp) (by simp [orbit])
  | succ g ih =>
    rw [Nat.mul_succ] at size
    obtain ⟨i,hi,j,hj,rfl⟩ : ∃ i ≤ m, ∃ j ≤ m*g, k=i+j :=
      ⟨min k m,by omega,k-min k m,by omega,by omega⟩
    obtain ⟨a,b,c,rfl,front,tail⟩ := e.split
    rw [shortcut_orbit_add,← add_assoc s a b,pow_succ']
    exact (portion bad front hi px s).trans (ih hj (shortcut_positive px a) tail (s+a))
      (by positivity)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale

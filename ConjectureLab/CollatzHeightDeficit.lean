module

public import ConjectureLab.CollatzHeightLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cost of low odd values

Folding a height y to 2^a y preserves its grid residue. In the
unfolded logarithmic correction the weight of that residue is
multiplied by 2^a. This gives a lower bound for the correction sum
in terms of the total number of levels below a chosen ceiling.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

noncomputable section
open Finset Real

variable {M y d b : ℕ} {Y T : ℕ → ℕ} {A B C : ℝ}

def TierWeight (A B C : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ ∃ F : ℕ → ℝ,
    665*A ≤ ∑ i ∈ range 665, F i ∧
    ∀ i < 665, F i ≤ B ∧ ∀ a : ℕ,
      F i + C*a ≤ (9999/10000)^2*exp pitch^i*2^a

theorem basic_tier_weight : TierWeight (144/100) 2 (999/1000) := by
  obtain ⟨l,u,F,v,f⟩ := full_weight
  refine ⟨l,u,by norm_num,F,v,fun i s => ⟨(f i s).1,fun a => ?_⟩⟩
  have p : 1 ≤ exp pitch^i := one_le_pow₀
    (one_le_exp_iff.mpr (by linarith only [pitch_bounds.1]))
  have t : (a:ℝ)+1 ≤ 2^a := by exact_mod_cast Nat.lt_two_pow_self (n:=a)
  have m := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ exp pitch^i)
  linarith only [m,mul_le_mul_of_nonneg_right p (Nat.cast_nonneg a),
    (f i s).2,Nat.cast_nonneg (α:=ℝ) a]

private theorem tier_charge (p : 0 < M) (u : 10000 ≤ y)
    (l : (b:ℝ)*pitch ≤ -log (folded M y) + log M + 1/10000) :
    (9999/10000)^2*exp pitch^b*2^(tier M y) ≤ 3*M*charge y := by
  rw [log_folded M (by omega : 0 < y)] at l
  have h := above (d:=b+665*tier M y) u p (by
    push_cast
    unfold pitch at *
    linarith only [l])
  have e : exp pitch^665 = 2 := by
    rw [← exp_nat_mul,show ((665:ℕ):ℝ)*pitch = log 2 by unfold pitch; push_cast; ring,
      exp_log (by norm_num)]
  rwa [pow_add,pow_mul,e,← mul_assoc] at h

/-- The same rank order applies to all choices of weights. -/
private theorem tier_ranks (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0)) (p : 0 < M) :
    ∃ f : ℕ → ℕ, (∀ i < 665, f i < 665) ∧
      (∀ i < 665, Y i ≤ M →
        (9999/10000)^2*exp pitch^(f i)*2^(tier M (Y i)) ≤ 3*M*charge (Y i)) ∧
      ∀ G : ℕ → ℝ, ∑ i ∈ range 665, G (f i) = ∑ i ∈ range 665, G i := by
  let S := (range 665).filter fun i => Y i ≤ M
  by_cases b : S.Nonempty
  · obtain ⟨j,s,f,a,g,v⟩ := (r.folded_gridded h M).neg.rankOn (filter_subset _ _) b
    refine ⟨f,fun i _ => a i,?_,v⟩
    intro i u d
    have z : 0 < Y j := by have := r.odd j; omega
    have t := (folded_bounds z (mem_filter.mp s).2).1
    have l := log_le_log (by unfold folded; positivity : (0:ℝ) < folded M (Y j))
      (Nat.cast_le.mpr t)
    apply tier_charge p (r.high_value h i)
    linarith only [g i (mem_filter.mpr ⟨mem_range.mpr u,d⟩),l]
  exact ⟨id,fun _ a => a,fun i u d => (b ⟨i,mem_filter.mpr ⟨mem_range.mpr u,d⟩⟩).elim,
    fun _ => rfl⟩

def balance (B C : ℝ) (M y : ℕ) :=
  3*M*charge y + B*(if M < y then 1 else 0) - C*tier M y

private theorem block_balance (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0))
    (p : 0 < M) (w : TierWeight A B C) :
    665*A ≤ ∑ i ∈ range 665, balance B C M (Y i) := by
  obtain ⟨f,a,b,z⟩ := tier_ranks r h p
  obtain ⟨_,_,_,F,u,d⟩ := w
  rw [← z F] at u
  refine u.trans (sum_le_sum ?_)
  intro i s
  have t := mem_range.mp s
  obtain ⟨m,n⟩ := d _ (a i t)
  unfold balance
  split
  · rename_i e
    rw [tier_zero e,Nat.cast_zero,mul_zero,sub_zero,mul_one]
    exact m.trans (le_add_of_nonneg_left (mul_nonneg (by positivity)
      (charge_bounds (r.high_value h i)).1))
  rename_i e
  rw [mul_zero,add_zero,le_sub_iff_add_le]
  exact (n _).trans (b _ t (le_of_not_gt e))

/-- A final incomplete block still pays for its levels. -/
private theorem tail_balance (p : 0 < M) (u : 10000 ≤ y)
    (v : 0 ≤ B) (q : C ≤ 199/100) : 0 ≤ balance B C M y := by
  have a := (charge_bounds u).1
  unfold balance
  split
  · rename_i e
    rw [tier_zero e,Nat.cast_zero,mul_zero,sub_zero,mul_one]
    exact add_nonneg (mul_nonneg (by positivity) a) v
  rename_i e
  have z : 0 < y := by omega
  have s := (folded_bounds z (le_of_not_gt e)).1
  have b := log_le_log (by unfold folded; positivity : (0:ℝ) < folded M y) (Nat.cast_le.mpr s)
  have c := tier_charge (b:=0) p u (by rw [Nat.cast_zero,zero_mul]; linarith only [b])
  have twice (k : ℕ) : 2*(k:ℝ) ≤ 2^k := by
    cases k with
    | zero => norm_num
    | succ k =>
      rw [pow_succ',Nat.cast_succ]
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.lt_two_pow_self (n:=k) : (k:ℝ)+1 ≤ 2^k) (by norm_num)
  have t := twice (tier M y)
  rw [pow_zero] at c
  rw [mul_zero]
  linarith only [c,t,mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (tier M y)),
    Nat.cast_nonneg (α:=ℝ) (tier M y)]

def tierSum (M : ℕ) (Y : ℕ → ℕ) (d : ℕ) := ∑ i ∈ range d, tier M (Y i)

def exceed (M : ℕ) (Y : ℕ → ℕ) (d : ℕ) := (range d).filter fun i => M < Y i

theorem Run.tier_estimate (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0))
    (p : 0 < M) (w : TierWeight A B C) (q : C ≤ 199/100) (d : ℕ) :
    ((d:ℝ)-665)*A + C*tierSum M Y d ≤
      3*M*(∑ i ∈ range d, charge (Y i)) + B*(exceed M Y d).card := by
  suffices s : ((d:ℝ)-665)*A ≤ ∑ i ∈ range d, balance B C M (Y i) by
    unfold balance at s
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_boole,← mul_sum,
      ← Nat.cast_sum,le_sub_iff_add_le] at s
    exact s
  induction d using Nat.strong_induction_on generalizing Y T with
  | ind d ih =>
    by_cases a : d < 665
    · have l : (d:ℝ) ≤ 665 := by exact_mod_cast a.le
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) w.1).trans
        (sum_nonneg fun i _ => tail_balance p (r.high_value h i) w.2.1 q)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt a)
    have u := ih j (by omega) (r.shift 665) (r.high_shift h 665)
    rw [sum_range_add]
    push_cast
    linarith only [u,block_balance r h p w]

end
end ConjectureLab.Collatz.Returns

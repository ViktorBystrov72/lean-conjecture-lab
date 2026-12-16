module

public import ConjectureLab.CollatzSparsePositiveGrowth
public import ConjectureLab.CollatzPrefixWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An integer budget for the prefix decoder

The exponent of the odd-step budget is sublinear in the promised
run count. It uses integer logarithms and division. No interval
endpoints, real logarithms or cost(m) enter this definition.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open HeightIncrements

noncomputable section

variable {x y t d u k n m : ℕ} {xs : List ℕ}

theorem transitions (x t : ℕ) :
    ABC.valleys t x + x%2 = PrefixRuns.count t x + orbit shortcut t x % 2 := by
  induction t generalizing x with
  | zero => simp [ABC.valleys,PrefixRuns.count,orbit]
  | succ t ih =>
    have h := ih (shortcut x)
    rw [ABC.valleys,PrefixRuns.count,orbit]
    split_ifs <;> omega

theorem clock_count (c : Delays.Clock x t d) : count x t = ABC.valleys t x := by
  cases t with
  | zero => rfl
  | succ t =>
    have last := c.path.1
    rw [shortcut_orbit_add] at last
    change shortcut (orbit shortcut t x) = 1 at last
    have even : orbit shortcut t x % 2 = 0 := by
      by_contra h
      rw [shortcut,ite_eq_right h] at last
      omega
    rw [count,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,
      ABC.valleys_add,ABC.valleys,ABC.valleys,last]
    simp [even]

theorem clock_runs (c : Delays.Clock x t d) : runs x t = PrefixRuns.count t x := by
  have u := transitions x t
  rw [← clock_count c,c.path.1] at u
  unfold count at u
  unfold runs
  split_ifs at * <;> omega

theorem chain_count (c : PrefixRuns.Chain x xs t d) : count x t = xs.length := by
  rw [count_odd (by have := c.odd; omega),clock_runs c.clock,c.count_eq]

theorem leading_decimal : 10*leading ≤ 71 := by
  have a := bits_mono (by positivity) (show (440:ℝ)^14 ≤ 2^123 by norm_num)
  have b := bits_mono (by positivity) (show (7/4:ℝ)^26 ≤ 2^21 by norm_num)
  rw [bits_two,bits_pow] at a b
  norm_num only [Nat.cast_ofNat] at a b
  change 14*beta ≤ 123 at a
  change 26*slope ≤ 21 at b
  unfold leading
  linarith only [mul_le_mul_of_nonneg_right a slope_pos.le,b]

def saving (k : ℕ) : ℕ :=
  let N := Nat.log 2 k
  N - (57 + 20*Nat.clog 2 N)

def exponent (k : ℕ) : ℕ :=
  if saving k = 0 then k else min k (groupCount (71*k) (10*saving k))

def budget (n k : ℕ) : ℕ := 2^exponent k*n

theorem budget_le (n k : ℕ) : budget n k ≤ 2^k*n := by
  unfold budget exponent
  split
  · exact le_rfl
  exact Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) (min_le_left _ _))

theorem Bound.saved {U : ℝ} (e : Bound k U) (un : 0 ≤ U) (pos : 0 < saving k) :
    U ≤ groupCount (71*k) (10*saving k) := by
  have pk : 0 < k := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad] at pos
    simp [saving] at pos
  have scale : (2:ℝ)^Nat.log 2 k ≤ k := by exact_mod_cast Nat.pow_log_le_self _ pk.ne'
  have h : (saving k:ℝ)*U ≤ leading*k := e.direct un scale
  have cap : (71:ℝ)*k ≤ 10*(saving k:ℝ)*groupCount (71*k) (10*saving k) := by
    exact_mod_cast cover_count (show 0<10*saving k by positivity) (71*k)
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<10*(saving k:ℝ))).mp
  linarith only [h,cap,mul_le_mul_of_nonneg_right leading_decimal (Nat.cast_nonneg (α:=ℝ) k)]

theorem chain_bound (input : IntervalInput) (c : PrefixRuns.Chain x xs t d)
    (few : xs.length ≤ k) : Bound k (forward x t) := by
  intro m pm
  have h := time input pm c.pos ((chain_count c).le.trans few)
  linarith only [h,slope_pos]

theorem clock_budget {b : ℕ} (px : 0 < x) (size : x < 2^n)
    (val : forward x t ≤ b) (dt : d ≤ t) : d+n ≤ 2^b*n := by
  have hp := zero_lt_one.trans_le (one_le_h px)
  have a : h x ≤ n := by
    have z : (x:ℝ)+1 ≤ 2^n := by exact_mod_cast (show x+1 ≤ 2^n from size)
    exact (bits_mono (by positivity) z).trans_eq (bits_two n)
  have r : 1 + (t:ℝ)/h x ≤ 2^b := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    apply (div_le_div_iff_of_pos_right HeightGrid.log_two_pos).mp
    change forward x t ≤ bits _
    rwa [bits_two]
  have dh : (d:ℝ) ≤ t := by exact_mod_cast dt
  have spend := (div_le_iff₀ hp).mp (show (t:ℝ)/h x ≤ 2^b-1 by linarith only [r])
  have cap := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr
    (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 2^b))
  exact_mod_cast (show (d:ℝ)+n ≤ 2^b*n by linarith only [dh,spend,cap])

theorem chain_budget (input : IntervalInput) (c : PrefixRuns.Chain x xs t d)
    (size : 2^u*x < 2^n) (few : xs.length ≤ k) : d+n ≤ budget n k := by
  have old := c.bound size few
  unfold budget exponent
  split
  · exact old
  next nz =>
    have pk := Nat.pos_of_ne_zero nz
    have sx : x < 2^n := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos u)).trans_lt size
    have dt : d ≤ t := by rw [← c.clock.path.2]; exact oddSteps_le _ _
    have v := (chain_bound input c few).saved (forward_nonneg _ _) pk
    have new := clock_budget c.pos sx v dt
    rcases le_total k (groupCount (71*k) (10*saving k)) with le|le
    · rwa [min_eq_left le]
    rwa [min_eq_right le]

theorem promised_budget (input : IntervalInput) (c : Delays.Clock x t d)
    (size : x < 2^n) (few : PrefixRuns.count t x ≤ k) :
    d+n ≤ budget n k := by
  obtain ⟨u,y,ys,v,rfl,rfl,h,le⟩ := PrefixRuns.count_iff.mp ⟨c,few⟩
  exact chain_budget input h size le

def cap (n k : ℕ) := budget n k - n

theorem promised_cap (input : IntervalInput) (c : Delays.Clock x t d)
    (size : x < 2^n) (few : PrefixRuns.count t x ≤ k) :
    d ≤ cap n k :=
  Nat.le_sub_of_add_le (promised_budget input c size few)

/-- The advertised sublinear exponent, with an explicit threshold. -/
theorem exponent_rate {ε : ℝ} (ep : 0 < ε) (el : ε < 1)
    (low : 2^minExponent ε ≤ k) :
    (1-ε)*bits k*((exponent k:ℝ)-1) ≤ (71/10:ℝ)*k := by
  let N := Nat.log 2 k
  have pk := (Nat.two_pow_pos _).trans_le low
  have large : minExponent ε ≤ N := Nat.le_log_of_pow_le (by decide) low
  have lo : (2:ℝ)^N ≤ k := by exact_mod_cast Nat.pow_log_le_self 2 pk.ne'
  have hi : (k:ℝ) < 2^(N+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) k
  obtain ⟨s,b⟩ := dyadic_bits lo hi
  have a := (minExponent_spec ep).trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast large : (minExponent ε:ℝ) ≤ N) (sq_nonneg ε))
  have disc := discount_small ep a
  have sub : (N:ℝ) ≤ (saving k:ℝ) + (57+20*(Nat.clog 2 N:ℝ)) := by
    change (N:ℝ) ≤ (↑(N-(57+20*Nat.clog 2 N):ℕ):ℝ) + _
    exact_mod_cast (show N ≤ (N-(57+20*Nat.clog 2 N)) + (57+20*Nat.clog 2 N) by omega)
  have gap : (1-ε)*bits k < saving k := by
    linarith only [sub,disc,b,mul_le_mul_of_nonneg_left s ep.le,
      Nat.cast_nonneg (α:=ℝ) (Nat.clog 2 N)]
  have sn : 0 ≤ (1-ε)*bits k :=
    mul_nonneg (sub_nonneg.mpr el.le) ((Nat.cast_nonneg N).trans s)
  have ps : 0 < saving k := by exact_mod_cast sn.trans_lt gap
  have bound : 10*saving k*exponent k ≤ 71*k+10*saving k := by
    rw [exponent,ite_eq_right ps.ne']
    exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (groupCount_cost _ _)
  have cast : 10*(saving k:ℝ)*exponent k ≤ 71*k+10*saving k := by exact_mod_cast bound
  rcases le_or_gt (1:ℝ) (exponent k:ℝ) with le|le
  · linarith only [cast,mul_le_mul_of_nonneg_right gap.le (sub_nonneg.mpr le)]
  exact (mul_nonpos_of_nonneg_of_nonpos sn (sub_nonpos.mpr le.le)).trans (by positivity)

theorem exponent_eventual {c : ℝ} (hc : 71/10 < c) :
    ∀ᶠ k : ℕ in Filter.atTop, bits k*((exponent k:ℝ)-1) ≤ c*k := by
  let ε := 1-(71/10)/c
  have pc : 0 < c := by linarith only [hc]
  have ep : 0 < ε := sub_pos.mpr ((div_lt_one pc).mpr hc)
  have el : ε < 1 := sub_lt_self _ (by positivity)
  filter_upwards [Filter.eventually_ge_atTop (2^minExponent ε)] with k hk
  have a := exponent_rate ep el hk
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(71/10)/c by positivity)
  unfold ε at a
  rw [sub_sub_cancel] at a
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ pc.ne']
  exact a

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive

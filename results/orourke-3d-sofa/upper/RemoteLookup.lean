import RemoteRateTable
import RemoteReserve

/-!
# One uniform lookup for the inverse and the translation allowance

The result is an additive interval in the compact coordinate M/(M+1).
There is no prior length cutoff. A trial volume enters the lookup only
through comparisons with the finite rational table.
-/

namespace OrourkeSofa.Remote.Lookup

open Set Frontier RateTable

def test (r : ℚ) (n j : ℕ) := j = 0 ∨ r ≤ RateTable.entry n j

instance (r : ℚ) (n j : ℕ) : Decidable (test r n j) := by unfold test; infer_instance

def index (r : ℚ) (n : ℕ) := Nat.findGreatest (test r n) n
def approx (r : ℚ) (n : ℕ) := (index r n : ℚ) / n
def budget (M r : ℚ) (n : ℕ) := ((M+1)*approx r n-M)/2

noncomputable section

def cutoff (r : ℝ) := coord (Frontier.critical r)

variable {n j : ℕ} {r : ℚ}

theorem cutoff_range {s : ℝ} (h : 0 < s) : 0 ≤ cutoff s ∧ cutoff s < 1 := by
  have a := nonneg h
  exact ⟨div_nonneg a (by linarith),(div_lt_one
    (by linarith : 0 < Frontier.critical s+1)).mpr (by linarith)⟩

theorem passed (hr : 0 < (r:ℝ)) (lt : j < n) (h : (j:ℝ)/n ≤ cutoff r) :
    test r n j := by
  rcases Nat.eq_zero_or_pos j with z|z
  · exact Or.inl z
  right
  have p := node_pos z lt
  have l := (RateTable.order p.le (nonneg hr)).mp ((node_eq lt).trans_le h)
  have e := (closed_type hr p).mp l
  have a := e.trans (RateTable.top p lt (node_eq lt).ge)
  exact_mod_cast a

theorem not_far (hr : 0 < (r:ℝ)) (hn : 0 < n) (h : test r n j) :
    ((j:ℝ)-16)/n ≤ cutoff r := by
  rcases h with zero|ok
  · subst j
    refine le_trans ?_ (cutoff_range hr).1
    rw [Nat.cast_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have t : (r:ℝ) ≤ RateTable.entry n j := by exact_mod_cast ok
  by_contra! e
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have z : 0 < j := by
    by_contra! f
    rw [Nat.eq_zero_of_le_zero f,Nat.cast_zero] at e
    linarith only [(cutoff_range hr).1,e,div_nonpos_of_nonpos_of_nonneg
      (show (0:ℝ)-16 ≤ 0 by norm_num) p.le]
  rw [RateTable.entry,ite_eq_right z.ne'] at t
  split at t
  next lt =>
    obtain ⟨x,a,b⟩ := exists_between e
    have u : 0 < x := (cutoff_range hr).1.trans_lt a
    have v : x < 1 := b.trans ((div_lt_one p).mpr (by linarith [show (j:ℝ) < n by exact_mod_cast lt]))
    let M := x/(1-x)
    have hm : 0 < M := div_pos u (by linarith)
    have eq : coord M = x := by
      unfold coord M
      rw [div_add_one (by linarith : 1-x ≠ 0),add_sub_cancel,
        div_div_div_cancel_right₀ (by linarith : 1-x ≠ 0),div_one]
    have d := RateTable.shifted hn lt hm (eq.trans_le b.le)
    rw [Rat.cast_min] at t
    have low := (t.trans (min_le_right _ _)).trans
      (OneSided.low hn (node_pos z lt) (hm.trans d))
    have finish := (open_type hr hm).mpr (low.trans_lt (RightLimit.rate_below hm d))
    exact a.not_ge (eq.ge.trans ((RateTable.order hm.le (nonneg hr)).mpr finish.le))
  next =>
    rw [Rat.cast_zero] at t
    exact hr.not_ge t

theorem bounds (hr : 0 < (r:ℝ)) (hn : 0 < n) :
    (approx r n:ℝ)-16/n ≤ cutoff r ∧ cutoff r ≤ (approx r n:ℝ)+1/n := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have k : test r n (index r n) :=
    Nat.findGreatest_spec (P:=test r n) (Nat.zero_le _) (Or.inl rfl)
  rw [approx,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,← sub_div,← add_div]
  refine ⟨not_far hr hn k,?_⟩
  let x := cutoff r*n
  let i := ⌊x⌋₊
  have a : (i:ℝ) ≤ x := Nat.floor_le (mul_nonneg (cutoff_range hr).1 p.le)
  have b : x < (i:ℝ)+1 := Nat.lt_floor_add_one x
  have lt : i < n := by
    have e : (i:ℝ) < n := a.trans_lt (mul_lt_of_lt_one_left p (cutoff_range hr).2)
    exact_mod_cast e
  have good := passed hr lt ((div_le_iff₀ p).mpr a)
  have l : (i:ℝ) ≤ index r n := by
    exact_mod_cast (Nat.le_findGreatest lt.le good : i ≤ index r n)
  exact (le_div_iff₀ p).mpr (b.le.trans (add_le_add l le_rfl))

theorem radius_eq (M : ℝ) (hr : 0 < (r:ℝ)) :
    Reserve.radius M r = ((M+1)*cutoff r-M)/2 := by
  unfold Reserve.radius cutoff coord
  have e : Frontier.critical r+1 ≠ 0 := by linarith [nonneg hr]
  field_simp
  ring

theorem error (M : ℚ) (hm : 0 ≤ (M:ℝ)) (hr : 0 < (r:ℝ)) (hn : 0 < n) :
    |(budget M r n:ℝ)-Reserve.radius M r| ≤ 8*((M:ℝ)+1)/n := by
  obtain ⟨a,b⟩ := bounds hr hn
  have p : 0 ≤ (M:ℝ)+1 := by linarith
  have q : 1/(n:ℝ) ≤ 16/n := by gcongr; norm_num
  rw [radius_eq _ hr,budget,abs_le]
  push_cast
  have e : (16:ℝ)/n*((M:ℝ)+1) = 2*(8*((M:ℝ)+1)/n) := by ring
  constructor <;> linarith only [e,mul_le_mul_of_nonneg_right a p,
    mul_le_mul_of_nonneg_right b p,mul_le_mul_of_nonneg_right q p]

#print axioms cutoff_range
#print axioms passed
#print axioms not_far
#print axioms bounds
#print axioms radius_eq
#print axioms error

end
end OrourkeSofa.Remote.Lookup

module

public import ConjectureLab.CollatzBalancedGuard
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A single candidate per permitted time and odd count

The potential is used to prove the existence of a listed point in a
short interval. The list reads the start and the two indices only.
At an upward crossing an interval of width less than one half contains
the true integer. Both terms of the formula may be truncated downwards.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Balanced.Sparse

open Partners Real

noncomputable section

variable {x y z i a s L D B w t u : ℕ} {m n : ℤ}

def mainTerm (x i a : ℕ) : ℝ := 3^a * (x : ℝ) / 2^i

def off (x i : ℕ) : ℝ :=
  (orbit shortcut i x : ℝ) - mainTerm x i (oddSteps i x)

def slope (i a : ℕ) : ℝ := 7*i - 12*(a : ℝ)

def level (D : ℕ) (m : ℤ) : ℝ := (m : ℝ) * D

def potential (x i : ℕ) : ℝ :=
  slope i (oddSteps i x) * log 2 + 8 * log (1 + off x i)

def adjust (D i a : ℕ) (m : ℤ) : ℝ :=
  exp ((level D m - slope i a) * log 2 / 8)

def down (z : ℝ) : ℝ := (⌊16*z⌋ : ℝ) / 16

def guess (D x i a : ℕ) (m : ℤ) : ℤ :=
  ⌈down (mainTerm x i a) + down (adjust D i a m) - 1⌉

def Strip (D i a : ℕ) (m : ℤ) : Prop :=
  level D m - 32 ≤ slope i a ∧ slope i a ≤ level D m + 7

def Band (w i a : ℕ) : Prop := 2*a ≤ i+w ∧ i ≤ 2*a+w

def Listed (D w x i a y : ℕ) : Prop :=
  Band w i a ∧ ∃ m : ℤ, Strip D i a m ∧ guess D x i a m = (y : ℤ)

theorem strip_unique (hd : 40 ≤ D) (l : Strip D i a m) (r : Strip D i a n) :
    m = n := by
  have step {m n : ℤ} (lt : m < n) : level D m + 40 ≤ level D n := by
    have v : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show m+1 ≤ n by omega)
    have h : (40 : ℝ) ≤ D := by exact_mod_cast hd
    unfold level
    linarith only [h, mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α := ℝ) D)]
  rcases lt_trichotomy m n with h|h|h
  · linarith only [step h,l.2,r.1]
  · exact h
  · linarith only [step h,r.2,l.1]

theorem listed_unique (hd : 40 ≤ D)
    (l : Listed D w x i a y) (r : Listed D w x i a z) : y = z := by
  obtain ⟨_,m,hm,em⟩ := l
  obtain ⟨_,n,hn,en⟩ := r
  obtain rfl := strip_unique hd hm hn
  exact_mod_cast em.symm.trans en

theorem down_bounds (v : ℝ) : down v ≤ v ∧ v < down v + 1/16 := by
  unfold down
  constructor
  · linarith only [Int.floor_le (16*v)]
  · linarith only [Int.lt_floor_add_one (16*v)]

theorem rounded (p q : ℝ) (l : p + q - 1 ≤ (y : ℝ))
    (h : (y : ℝ) < p + q - 1/2) :
    ⌈down p + down q - 1⌉ = (y : ℤ) := by
  rw [Int.ceil_eq_iff]
  push_cast
  constructor
  · linarith only [h,(down_bounds p).2,(down_bounds q).2]
  · linarith only [l,(down_bounds p).1,(down_bounds q).1]

theorem off_nonneg (x i : ℕ) : 0 ≤ off x i := by
  unfold off mainTerm
  rw [sub_nonneg,div_le_iff₀ (by positivity : (0:ℝ) < 2^i), mul_comm _ (2^i : ℝ)]
  exact_mod_cast (shortcut_envelope i x).1

theorem next_even (h : orbit shortcut i x % 2 = 0) :
    oddSteps (i+1) x = oddSteps i x ∧ off x i = 2 * off x (i+1) := by
  have g : oddSteps (i+1) x = oddSteps i x := by
    rw [increase_eq,increase,ite_eq_left h,add_zero]
  have v : 2 * orbit shortcut (i+1) x = orbit shortcut i x := by
    rw [shortcut_orbit_add]
    change 2 * shortcut (orbit shortcut i x) = _
    rw [shortcut,ite_eq_left h]
    omega
  have c : 2 * (orbit shortcut (i+1) x : ℝ) = orbit shortcut i x := by exact_mod_cast v
  refine ⟨g,?_⟩
  unfold off mainTerm
  rw [g,pow_succ,← c]
  ring

theorem next_odd (h : orbit shortcut i x % 2 ≠ 0) :
    oddSteps (i+1) x = oddSteps i x + 1 ∧
    1 + off x (i+1) = (3/2) * (1 + off x i) := by
  have g : oddSteps (i+1) x = oddSteps i x + 1 := by
    rw [increase_eq,increase,ite_eq_right h]
  have v : 2 * orbit shortcut (i+1) x = 3 * orbit shortcut i x + 1 := by
    rw [shortcut_orbit_add]
    change 2 * shortcut (orbit shortcut i x) = _
    rw [shortcut,ite_eq_right h]
    omega
  have c : 2 * (orbit shortcut (i+1) x : ℝ) =
      3 * (orbit shortcut i x : ℝ) + 1 := by exact_mod_cast v
  refine ⟨g,?_⟩
  unfold off mainTerm
  rw [g,pow_succ,pow_succ]
  rw [show (orbit shortcut (i+1) x : ℝ) =
      (3 * (orbit shortcut i x : ℝ) + 1) / 2 by linarith only [c]]
  ring

theorem odd_drop (h : orbit shortcut i x % 2 ≠ 0) :
    potential x (i+1) < potential x i := by
  have g := next_odd h
  have p : 0 < 1 + off x i := by linarith only [off_nonneg x i]
  have b := Real.log_lt_log (by positivity : (0 : ℝ) < (3/2)^8)
    (show (3/2:ℝ)^8 < 2^5 by norm_num)
  rw [Real.log_pow,Real.log_pow] at b
  unfold potential slope
  rw [g.1,g.2,Real.log_mul (by norm_num : (3/2:ℝ) ≠ 0) p.ne']
  push_cast at b ⊢
  linarith only [b]


private theorem cross_bounds {g l z : ℝ} (p : 0 ≤ z)
    (lo : (g-7)*log 2 + 8*log (1+2*z) < l*log 2)
    (hi : l*log 2 ≤ g*log 2 + 8*log (1+z)) :
    (l-32 ≤ g ∧ g ≤ l+7) ∧
    exp ((l-g)*log 2/8) - 1 ≤ z ∧ z < exp ((l-g)*log 2/8) - 1/2 := by
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  have p1 : 0 < 1+z := by linarith only [p]
  have p2 : 0 < 1+2*z := by linarith only [p]
  have zlt : z < 7 := by
    by_contra! h
    have a := Real.log_le_log (by positivity : (0:ℝ) < (15/8)*(1+z))
      (show (15/8)*(1+z) ≤ 1+2*z by linarith only [h])
    rw [Real.log_mul (by norm_num) p1.ne'] at a
    have b := Real.log_lt_log (by positivity : (0:ℝ) < 2^7)
      (show (2:ℝ)^7 < (15/8)^8 by norm_num)
    rw [Real.log_pow,Real.log_pow] at b
    push_cast at b
    linarith only [a,b,lo,hi]
  have b := Real.log_le_log p1 (show 1+z ≤ (2:ℝ)^4 by linarith only [zlt])
  rw [Real.log_pow] at b
  push_cast at b
  have c := Real.log_nonneg (show 1 ≤ 1+2*z by linarith only [p])
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ lp).mp
    linarith only [b,hi]
  · apply (mul_le_mul_iff_left₀ lp).mp
    linarith only [lo,c]
  · have a : exp ((l-g)*log 2/8) ≤ 1+z := by
      apply (Real.log_le_log_iff (Real.exp_pos _) p1).mp
      rw [Real.log_exp]
      linarith only [hi]
    linarith only [a]
  · have a : 1+2*z < 2*exp ((l-g)*log 2/8) := by
      apply (Real.log_lt_log_iff p2 (by positivity)).mp
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
      linarith only [lp,lo]
    linarith only [a]

theorem crossing (band : Band w (i+1) (oddSteps (i+1) x))
    (lo : potential x i < level D m * log 2)
    (hi : level D m * log 2 ≤ potential x (i+1)) :
    Listed D w x (i+1) (oddSteps (i+1) x) (orbit shortcut (i+1) x) := by
  have e : orbit shortcut i x % 2 = 0 := by
    by_contra h
    exact (odd_drop h).not_ge (lo.le.trans hi)
  have g := next_even e
  have shift : slope i (oddSteps i x) = slope (i+1) (oddSteps (i+1) x) - 7 := by
    rw [g.1]
    unfold slope
    push_cast
    ring
  unfold potential at lo hi
  rw [shift,g.2] at lo
  obtain ⟨b,h,k⟩ := cross_bounds (off_nonneg x (i+1)) lo hi
  refine ⟨band,m,b,rounded _ _ ?_ ?_⟩
  · unfold adjust
    unfold off at h
    linarith only [h]
  · unfold adjust
    unfold off at k
    linarith only [k]

theorem off_of_listed
    (h : Listed D w x i (oddSteps i x) (orbit shortcut i x)) :
    off x i ≤ 16 := by
  obtain ⟨_,m,b,e⟩ := h
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  have u : adjust D i (oddSteps i x) m ≤ 2^4 := by
    unfold adjust
    apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
    rw [Real.log_exp,Real.log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right b.1 lp.le]
  rw [guess,Int.ceil_eq_iff] at e
  push_cast at e
  unfold off
  linarith only [e.1,u,(down_bounds (mainTerm x i (oddSteps i x))).1,
    (down_bounds (adjust D i (oddSteps i x) m)).1]

theorem gain (hd : 40 ≤ D) (hl : 4*D ≤ L) (small : off x s ≤ 16)
    (quiet : 24 * oddSteps L (orbit shortcut s x) ≤ 13 * L) :
    potential x s + D * log 2 ≤ potential x (s+L) := by
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  have a := Real.log_le_log (by linarith only [off_nonneg x s] : 0 < 1 + off x s)
    (show 1 + off x s ≤ (2:ℝ)^5 by linarith only [small])
  rw [Real.log_pow] at a
  push_cast at a
  have b := Real.log_nonneg (show 1 ≤ 1 + off x (s+L) by linarith only [off_nonneg x (s+L)])
  have c : D+40+12*oddSteps L (orbit shortcut s x) ≤ 7*L := by omega
  have r : (D:ℝ)+40+12*oddSteps L (orbit shortcut s x) ≤ 7*L := by exact_mod_cast c
  unfold potential slope
  rw [oddSteps_add]
  push_cast
  linarith only [a,b,mul_le_mul_of_nonneg_right r lp.le]

private theorem level_between {v : ℝ} (hd : 40 ≤ D) :
    ∃ m : ℤ, v < level D m * log 2 ∧ level D m * log 2 ≤ v + D * log 2 := by
  have p : 0 < (D:ℝ)*log 2 :=
    mul_pos (by exact_mod_cast (show 0 < D by omega)) (Real.log_pos (by norm_num))
  refine ⟨⌊v / ((D:ℝ)*log 2)⌋ + 1,?_⟩
  have a := (div_lt_iff₀ p).mp (Int.lt_floor_add_one (v/((D:ℝ)*log 2)))
  have b := (le_div_iff₀ p).mp (Int.floor_le (v/((D:ℝ)*log 2)))
  unfold level
  push_cast
  constructor <;> linarith only [a,b]

private theorem first_crossing {f : ℕ → ℝ} {v : ℝ} (a : f s < v) (b : v ≤ f (s+L)) :
    ∃ i, s ≤ i ∧ i < s+L ∧ f i < v ∧ v ≤ f (i+1) := by
  induction L with
  | zero => exact (a.not_ge b).elim
  | succ L ih =>
    by_cases e : f (s+L) < v
    · exact ⟨s+L,by omega,by omega,e,b⟩
    obtain ⟨i,r,k,g,h⟩ := ih (le_of_not_gt e)
    exact ⟨i,r,by omega,g,h⟩

theorem next_listed (hd : 40 ≤ D) (hl : 4*D ≤ L) (small : off x s ≤ 16)
    (quiet : 24 * oddSteps L (orbit shortcut s x) ≤ 13 * L)
    (width : ∀ i, s < i → i ≤ s+L → Band w i (oddSteps i x)) :
    ∃ j, s < j ∧ j ≤ s+L ∧ Listed D w x j (oddSteps j x) (orbit shortcut j x) := by
  obtain ⟨m,a,b⟩ := level_between (v := potential x s) hd
  obtain ⟨i,l,r,g,h⟩ := first_crossing a (b.trans (gain hd hl small quiet))
  exact ⟨i+1,by omega,by omega,crossing (width _ (by omega) (by omega)) g h⟩


/-- The deterministic interval condition and count band up to the first visit. -/
structure Control (L w x t : ℕ) : Prop where
  quiet : ∀ s, s+L ≤ t → 24 * oddSteps L (orbit shortcut s x) ≤ 13 * L
  width : ∀ i, i ≤ t → Band w i (oddSteps i x)

/-- A successful chain from a state (time, count, value) to two final clocks.
Each link takes the first available positive displacement. A hit stops the chain. -/
inductive Links (D L w x : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | stop (s a : ℕ) : Links D L w x s a 1 s a
  | advance {s a y t u k r z : ℕ}
    (pos : 0 < k) (short : k ≤ L) (part : Path k r y z)
    (before : ∀ j < k, 1 < orbit shortcut j y)
    (skip : ∀ j, 0 < j → j < k →
      ¬ Listed D w x (s+j) (a+oddSteps j y) (orbit shortcut j y))
    (target : z = 1 ∨ Listed D w x (s+k) (a+r) z)
    (tail : Links D L w x (s+k) (a+r) z t u) :
    Links D L w x s a y t u

theorem Links.sound_aux (p : Links D L w x s a y t u)
    (path : Path s a x y) (above : ∀ i < s, 1 < orbit shortcut i x) :
    Path t u x 1 ∧ ∀ i < t, 1 < orbit shortcut i x := by
  induction p with
  | stop => exact ⟨path,above⟩
  | @advance s a y t u k r z _ _ part before _ _ _ ih =>
    apply ih (path.join part)
    intro i h
    rcases lt_or_ge i s with l|l
    · exact above i l
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [shortcut_orbit_add,path.1]
    exact before j (by omega)

theorem Links.sound (p : Links D L w x 0 0 x t u) : Fusion.First t u x 1 := by
  obtain ⟨a,b⟩ := p.sound_aux ⟨rfl,rfl⟩ (by simp)
  refine ⟨a,?_,?_⟩
  · rw [← a.2,Periods.expand,a.1]
  rw [← a.2]
  exact Fusion.expand_above b

private theorem choose_next (hd : 40 ≤ D) (hl : 4*D ≤ L)
    (reg : Control L w x t) (h : s < t) (small : off x s ≤ 16) :
    ∃ k, 0 < k ∧ k ≤ L ∧ s+k ≤ t ∧
      (s+k=t ∨ Listed D w x (s+k) (oddSteps (s+k) x) (orbit shortcut (s+k) x)) ∧
      ∀ j, 0 < j → j < k →
        ¬ Listed D w x (s+j) (oddSteps (s+j) x) (orbit shortcut (s+j) x) := by
  classical
  let P (k : ℕ) := 0 < k ∧ k ≤ L ∧ s+k ≤ t ∧
    (s+k=t ∨ Listed D w x (s+k) (oddSteps (s+k) x) (orbit shortcut (s+k) x))
  have ex : ∃ k, P k := by
    by_cases g : t ≤ s+L
    · exact ⟨t-s,by omega,by omega,by omega,Or.inl (by omega)⟩
    obtain ⟨i,l,r,e⟩ := next_listed hd hl small (reg.quiet _ (by omega))
      (fun i _ a => reg.width i (by omega))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l.le
    exact ⟨k,by omega,by omega,by omega,Or.inr e⟩
  obtain ⟨a,b,c,e⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,a,b,c,e,?_⟩
  intro j l r g
  exact Nat.find_min ex r ⟨l,by omega,by omega,Or.inr g⟩

private theorem complete_aux (hd : 40 ≤ D) (hl : 4*D ≤ L)
    (reg : Control L w x t) (hit : orbit shortcut t x = 1)
    (above : ∀ i < t, 1 < orbit shortcut i x) (hs : s ≤ t)
    (small : off x s ≤ 16) (N : ℕ) (room : t ≤ s+N) :
    Links D L w x s (oddSteps s x) (orbit shortcut s x) t (oddSteps t x) := by
  induction N using Nat.strong_induction_on generalizing s with
  | ind N ih =>
    rcases hs.eq_or_lt with e|e
    · subst s
      rw [hit]
      exact .stop _ _
    obtain ⟨k,pos,short,b,target,skip⟩ := choose_next hd hl reg e small
    have step : orbit shortcut (s+k) x = 1 ∨
        Listed D w x (s+k) (oddSteps (s+k) x) (orbit shortcut (s+k) x) := by
      rcases target with r|r
      · exact Or.inl (by rw [r,hit])
      exact Or.inr r
    have next : Links D L w x (s+k) (oddSteps (s+k) x) (orbit shortcut (s+k) x)
        t (oddSteps t x) := by
      rcases target with q|v
      · rw [q,hit]
        exact .stop _ _
      exact ih (t-(s+k)) (by omega) b (off_of_listed v) (by omega)
    rw [oddSteps_add s k,shortcut_orbit_add s k] at step next
    refine Links.advance pos short ⟨rfl,rfl⟩ ?_ ?_ step next
    · intro j u
      rw [← shortcut_orbit_add]
      exact above _ (by omega)
    intro j l r
    rw [← oddSteps_add,← shortcut_orbit_add]
    exact skip j l r

theorem complete (hd : 40 ≤ D) (hl : 4*D ≤ L)
    (reg : Control L w x t) (first : Fusion.First t u x 1) :
    Links D L w x 0 0 x t u := by
  have above (i : ℕ) (hi : i < t) : 1 < orbit shortcut i x := by
    have r := (oddSteps_mono hi.le x).trans_eq first.1.2
    rw [← Periods.expand]
    exact first.2.2 _ (by omega)
  have small : off x 0 ≤ 16 := by simp [off,mainTerm,oddSteps,orbit]
  rw [← first.1.2]
  exact complete_aux hd hl reg first.1.1 above (Nat.zero_le _) small t (by omega)

theorem links_iff (hd : 40 ≤ D) (hl : 4*D ≤ L) (reg : Control L w x t) :
    Links D L w x 0 0 x t u ↔ Fusion.First t u x 1 :=
  ⟨Links.sound, complete hd hl reg⟩

open Delays

/-- Sound on every input, including inputs on which interval control is unknown. -/
theorem arrival (p : Links D L w x 0 0 x t u) : Arrival x (t+u) := p.sound.2

/-- Under the deterministic band and interval hypotheses the list decides
the base-4/3 prediction. -/
theorem forecast_iff_links (hd : 40 ≤ D) (hl : 4*D ≤ L) (hx : 0 < x)
    (reg : Control L w x (2*forecast x)) :
    Arrival x (3*forecast x) ↔ Links D L w x 0 0 x (2*forecast x) (forecast x) := by
  rw [links_iff hd hl reg,first_iff_path hx]
  exact ⟨fun p => (clock hx rfl p).first, fun p => p.1⟩


/-! ## The equivalent test using only integer operations -/

def scaled (x i a : ℕ) := 16*3^a*x / 2^i

def index (D i a : ℕ) (m : ℤ) : ℤ := 32 + m*D - (7*i - 12*(a : ℤ))

def Root (e q : ℕ) : Prop := q^8 ≤ 2^e ∧ 2^e < (q+1)^8

/-- The two bounded indices require a fixed finite table, independent of the start. -/
def IntegerListed (D w x i a y : ℕ) : Prop :=
  Band w i a ∧ ∃ e : ℕ, 25 ≤ e ∧ e ≤ 64 ∧
    (D : ℤ) ∣ (e : ℤ) + 7*i - 32 - 12*a ∧
    ∃ q : ℕ, q ≤ 256 ∧ Root e q ∧
      16*y < scaled x i a + q ∧ scaled x i a + q ≤ 16*(y+1)

variable {e q : ℕ}

private theorem index_cast (D i a : ℕ) (m : ℤ) :
    (index D i a m : ℝ) = 32 + level D m - slope i a := by
  unfold index level slope
  push_cast
  ring

private theorem strip_index :
    Strip D i a m ↔ ∃ e : ℕ, 25 ≤ e ∧ e ≤ 64 ∧ index D i a m = (e:ℤ) := by
  have e := index_cast D i a m
  constructor
  · rintro ⟨l,h⟩
    have lo : 25 ≤ index D i a m := by
      exact_mod_cast (show (25:ℝ) ≤ index D i a m by linarith only [e,h])
    have hi : index D i a m ≤ 64 := by
      exact_mod_cast (show (index D i a m:ℝ) ≤ 64 by linarith only [e,l])
    exact ⟨(index D i a m).toNat,by omega,by omega,by omega⟩
  rintro ⟨j,l,h,r⟩
  rw [r] at e
  push_cast at e
  have lo : (25:ℝ) ≤ j := by exact_mod_cast l
  have hi : (j:ℝ) ≤ 64 := by exact_mod_cast h
  constructor <;> linarith only [lo,hi,e]

theorem adjust_power (idx : index D i a m = (e:ℤ)) :
    (16 * adjust D i a m)^8 = (2:ℝ)^e := by
  have r := index_cast D i a m
  rw [idx] at r
  push_cast at r
  unfold adjust
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [Real.log_pow,Real.log_pow,Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
  have h : log 16 = 4 * log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    norm_num
  push_cast
  rw [h,r]
  ring

private theorem root_iff (idx : index D i a m = (e:ℤ)) :
    Root e q ↔ (q:ℝ) ≤ 16 * adjust D i a m ∧ 16 * adjust D i a m < (q:ℝ)+1 := by
  have p : 0 ≤ 16 * adjust D i a m := by unfold adjust; positivity
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg q) p (by norm_num : (8:ℕ) ≠ 0),
      ← pow_lt_pow_iff_left₀ p (by positivity : (0:ℝ) ≤ q+1)
        (by norm_num : (8:ℕ) ≠ 0),adjust_power idx]
  unfold Root
  norm_cast

private theorem root_exists (idx : index D i a m = (e:ℤ)) (h : e ≤ 64) :
    ∃ q : ℕ, q ≤ 256 ∧ Root e q := by
  let q := ⌊16 * adjust D i a m⌋₊
  have p : 0 ≤ 16 * adjust D i a m := by unfold adjust; positivity
  have r : Root e q := (root_iff idx).mpr ⟨Nat.floor_le p,Nat.lt_floor_add_one _⟩
  refine ⟨q,?_,r⟩
  apply (pow_le_pow_iff_left₀ (Nat.zero_le q) (Nat.zero_le 256)
    (by norm_num : (8:ℕ) ≠ 0)).mp
  have v : (2:ℕ)^64 = 256^8 := by
    rw [show (64:ℕ) = 8*8 by norm_num,pow_mul,show (2:ℕ)^8=256 by norm_num]
  rw [← v]
  exact r.1.trans (Nat.pow_le_pow_right (by norm_num) h)

private theorem down_eq {v : ℝ} (h : (q:ℝ) ≤ 16*v ∧ 16*v < (q:ℝ)+1) :
    down v = (q:ℝ)/16 := by
  have e : ⌊16*v⌋ = (q:ℤ) := Int.floor_eq_iff.mpr (by push_cast; exact h)
  rw [down,e]
  push_cast
  rfl

theorem down_main (x i a : ℕ) : down (mainTerm x i a) = (scaled x i a : ℝ)/16 := by
  apply down_eq
  unfold mainTerm
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < 2^i),
    div_lt_iff₀ (by positivity : (0:ℝ) < 2^i)]
  have l : scaled x i a * 2^i ≤ 16*3^a*x := Nat.div_mul_le_self _ _
  have r : 16*3^a*x < (scaled x i a+1) * 2^i := by
    rw [add_mul,one_mul]
    exact Nat.lt_div_mul_add (Nat.two_pow_pos _)
  rw [← mul_assoc]
  exact_mod_cast And.intro l r

theorem guess_iff (idx : index D i a m = (e:ℤ)) (r : Root e q) :
    guess D x i a m = (y:ℤ) ↔
      16*y < scaled x i a + q ∧ scaled x i a + q ≤ 16*(y+1) := by
  rw [guess,down_main,down_eq ((root_iff idx).mp r),Int.ceil_eq_iff]
  push_cast
  have b : (16*y < scaled x i a + q ∧ scaled x i a + q ≤ 16*(y+1)) ↔
      (16*(y:ℝ) < scaled x i a + (q:ℝ) ∧ (scaled x i a:ℝ) + q ≤ 16*((y:ℝ)+1)) := by
    norm_cast
  rw [b]
  constructor <;> rintro ⟨h,l⟩ <;> constructor <;> linarith only [h,l]

theorem integer_iff : IntegerListed D w x i a y ↔ Listed D w x i a y := by
  constructor
  · rintro ⟨b,e,l,h,⟨m,r⟩,q,_,t,k⟩
    have idx : index D i a m = (e:ℤ) := by
      unfold index
      rw [mul_comm (D:ℤ) m] at r
      linarith only [r]
    exact ⟨b,m,strip_index.mpr ⟨e,l,h,idx⟩,(guess_iff idx t).mpr k⟩
  rintro ⟨b,m,g,k⟩
  obtain ⟨e,l,h,idx⟩ := strip_index.mp g
  obtain ⟨q,p,t⟩ := root_exists idx h
  refine ⟨b,e,l,h,⟨m,?_⟩,q,p,t,(guess_iff idx t).mp k⟩
  unfold index at idx
  rw [mul_comm (D:ℤ) m]
  linarith only [idx]

end

end ConjectureLab.Collatz.Balanced.Sparse

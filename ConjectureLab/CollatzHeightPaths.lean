module

public import Mathlib.Data.Fintype.BigOperators

/-!
# Counting division times on the two sides of an odd minimum

Here a successful path moves by one or two at each step. At each
distance r from the anchor we allow at most two consecutive times.
A pair of counters stores how many paths reach the two possible times.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Paths

open Finset

/-- Left of the anchor, count divisions backwards. On the right,
count forwards. R is ten times the permitted ratio. -/
def base (left : Bool) (r : ℕ) : ℕ :=
  if r = 0 then 0 else
  if left then (3^r : ℕ).log2+1 else (3^r : ℕ).log2-1

def allowed (left : Bool) (R r t : ℕ) : Bool :=
  if left then
    decide (3^r ≤ 2^t ∧ 10^12*10*2^t ≤ (10^12+1)*R*3^r)
  else
    decide (10*3^r ≤ R*2^t ∧ 10^12*2^t ≤ (10^12+1)*3^r)

def link (s t : ℕ) : Bool := decide (t = s+1 ∨ t = s+2)

def enter (left : Bool) (r t : ℕ) (v : ℕ × ℕ) : ℕ :=
  if link (base left r) t then v.1 else 0

def update (left : Bool) (R r t : ℕ) (v : ℕ × ℕ) : ℕ :=
  if allowed left R (r+1) t then
    enter left r t v + (if link (base left r+1) t then v.2 else 0)
  else 0

def ways (left : Bool) (R : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | r+1 =>
    let u := ways left R r
    let s := base left (r+1)
    (update left R r s u,update left R r (s+1) u)

def number (left : Bool) (R n : ℕ) : ℕ :=
  (ways left R n).1 + (ways left R n).2

/-- What must be true of the two traces next to the anchor. -/
structure Legal (left : Bool) (R : ℕ) (D : ℕ → ℕ) (n : ℕ) : Prop where
  start : D 0 = 0
  exactTime : ∀ i ≤ n, D i = base left i ∨ D i = base left i+1
  step : ∀ i < n, link (D i) (D (i+1)) = true
  accepts : ∀ i < n, allowed left R (i+1) (D (i+1)) = true

variable {L : Bool} {R n : ℕ} {D E : ℕ → ℕ}

theorem Legal.init (h : Legal L R D (n+1)) : Legal L R D n :=
  ⟨h.start,fun i l => h.exactTime i (by omega),fun i l => h.step i (by omega),
    fun i l => h.accepts i (by omega)⟩

/-- In a fixed terminal state, order paths by which previous state they use. -/
def rank (left : Bool) (R : ℕ) (D : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => rank left R D i +
      if D i = base left i then 0 else enter left i (D (i+1)) (ways left R i)

def sizeAt (left : Bool) (R n t : ℕ) : ℕ :=
  if t = base left n then (ways left R n).1 else (ways left R n).2

theorem Legal.rank_lt (h : Legal L R D n) :
    rank L R D n < sizeAt L R n (D n) := by
  induction n with
  | zero => simp [rank,sizeAt,h.start,base,ways]
  | succ n ih =>
    have b := ih h.init
    have f := h.step n (by omega)
    have g := h.accepts n (by omega)
    have a : sizeAt L R (n+1) (D (n+1)) = update L R n (D (n+1)) (ways L R n) := by
      rcases h.exactTime (n+1) le_rfl with e|e <;> simp [sizeAt,ways,e]
    rw [a,update,ite_eq_left g,rank]
    rcases h.exactTime n (by omega) with e|e
    · rw [e] at f
      simp only [e,sizeAt,enter,f,ite_true] at b ⊢
      omega
    rw [e] at f
    simp only [e,sizeAt,Nat.add_one_ne_self,ite_false,f,ite_true] at b ⊢
    omega

private theorem first (h : Legal L R D (n+1)) (e : D n = base L n) :
    rank L R D (n+1) < enter L n (D (n+1)) (ways L R n) := by
  have f := h.step n (by omega)
  rw [e] at f
  simpa [rank,e,enter,f,sizeAt] using h.init.rank_lt

private theorem second (e : D n ≠ base L n) :
    enter L n (D (n+1)) (ways L R n) ≤ rank L R D (n+1) := by
  rw [rank,ite_eq_right e]
  exact Nat.le_add_left _ _

private theorem unpack_rank (h : Legal L R D n) (k : Legal L R E n)
    (z : D n = E n) (u : rank L R D n = rank L R E n) :
    ∀ i ≤ n, D i = E i := by
  induction n with
  | zero =>
    intro i l
    rwa [Nat.eq_zero_of_le_zero l]
  | succ n ih =>
    have a : D n = E n := by
      rcases h.exactTime n (by omega) with d|d <;> rcases k.exactTime n (by omega) with e|e
      · exact d.trans e.symm
      · have b := first h d
        rw [z,u] at b
        exact (b.not_ge (second (by omega))).elim
      · have b := first k e
        rw [← z,← u] at b
        exact (b.not_ge (second (by omega))).elim
      exact d.trans e.symm
    rw [rank,rank,z,a] at u
    intro i l
    rcases l.eq_or_lt with rfl|b
    · exact z
    exact ih h.init k.init a (Nat.add_right_cancel u) i (Nat.le_of_lt_succ b)

def label (left : Bool) (R : ℕ) (D : ℕ → ℕ) (n : ℕ) : ℕ :=
  rank left R D n + if D n = base left n then 0 else (ways left R n).1

theorem Legal.bound (h : Legal L R D n) : label L R D n < number L R n := by
  have a := h.rank_lt
  unfold label number
  unfold sizeAt at a
  split <;> split at a <;> omega

theorem unpack (h : Legal L R D n) (k : Legal L R E n)
    (e : label L R D n = label L R E n) : ∀ i ≤ n, D i = E i := by
  have a := h.rank_lt
  have b := k.rank_lt
  have c := h.exactTime n le_rfl
  have d := k.exactTime n le_rfl
  unfold label at e
  unfold sizeAt at a b
  have z : D n = E n := by
    split at a <;> split at b <;> split_ifs at e <;> omega
  rw [z] at e
  exact unpack_rank h k z (Nat.add_right_cancel e)

abbrev Code (R : ℕ) :=
  Σ a : Fin 48, Fin (number true R a) × Fin (number false R (47-a.val))

private def total (R : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total R n + number true R n * number false R (47-n)

private theorem code_count (R : ℕ) : Fintype.card (Code R) = total R 48 := by
  have e (n : ℕ) : total R n =
      ∑ i ∈ range n, number true R i * number false R (47-i) := by
    induction n with
    | zero => simp [total]
    | succ n h => rw [total,h,sum_range_succ]
  simp only [Code,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  rw [e]
  exact Fin.sum_univ_eq_sum_range (fun i => number true R i * number false R (47-i)) _

set_option maxRecDepth 4096 in
theorem wide_count : Fintype.card (Code 40) = 49000828877 := by
  rw [code_count]
  decide +kernel

set_option maxRecDepth 4096 in
theorem narrow_count : Fintype.card (Code 26) = 10223616 := by
  rw [code_count]
  decide +kernel

end ConjectureLab.Collatz.Returns.Paths

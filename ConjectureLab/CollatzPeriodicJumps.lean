module

public import ConjectureLab.CollatzCylinders
public import ConjectureLab.CollatzSparseCuts
public import ConjectureLab.CollatzDelayExamples
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact periodic prefixes of shortcut itineraries

The order of a single signed integer gives the whole length of the
periodic prefix, including its final incomplete copy. The equivalence
below uses divisibility so that the zero case has infinite precision.
-/

@[expose] public section
namespace ConjectureLab.Collatz.PeriodicJumps

open Bernstein Sparse

variable {x y p t n r l k a b : ℕ} {w : Word}

/-- The numerator of the distance from the fixed point of a word.
The odd denominator for p > 0 does not affect divisibility by two. -/
def residual (w : Word) (p x : ℕ) : ℤ :=
  ((3 : ℤ) ^ ones w p - 2 ^ p) * x + offset w p

theorem common_prefix (x y t : ℕ) :
    (∀ i < t, itinerary x i = itinerary y i) ↔ x ≡ y [MOD 2 ^ t] := by
  rw [← residue_iff_prefix]
  have a : Residue (itinerary x) t x t := (represents_iff _ _).mpr rfl t
  constructor
  · exact fun b => same_residue a b
  · intro eq
    exact (((eq.mul_left (3 ^ ones (itinerary x) t)).add_right
      (offset (itinerary x) t)).dvd_iff dvd_rfl).mp a

theorem period_congruence (x p t : ℕ) :
    Repeats p x t ↔ x ≡ orbit shortcut p x [MOD 2 ^ (t-p)] := by
  rw [← common_prefix]
  constructor
  · intro h i hi
    rw [shift_bit, Nat.add_comm]
    exact h i (by omega)
  · intro h i hi
    rw [Nat.add_comm i p, ← shift_bit]
    exact h i (by omega)

theorem residual_difference (h : ∀ i < p, w i = itinerary x i) :
    residual w p x = 2 ^ p * ((orbit shortcut p x : ℤ) - x) := by
  obtain ⟨o,c⟩ := prefix_eq h
  have a := num_itinerary x p
  rw [num, ← o, ← c] at a
  have e := (Int.ofNat_inj).mpr a
  push_cast at e
  unfold residual
  linear_combination e

theorem initial_match (h : t ≤ p) :
    (2 : ℤ) ^ t ∣ residual w p x ↔ ∀ i < t, w i = itinerary x i := by
  rw [← residue_iff_prefix, ← residue_iff h]
  have eq : residual w p x = (num w x p : ℤ) - 2 ^ p * x := by
    unfold residual num
    push_cast
    ring
  have d : (2 : ℤ) ^ t ∣ 2 ^ p * x := dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _
  rw [eq, dvd_sub_left d, Residue]
  exact_mod_cast Iff.rfl

theorem periodic_match (h : p ≤ t) :
    (2 : ℤ) ^ t ∣ residual w p x ↔
      (∀ i < p, w i = itinerary x i) ∧ Repeats p x t := by
  have aux (a : ∀ i < p, w i = itinerary x i) :
      (2 : ℤ) ^ t ∣ residual w p x ↔ Repeats p x t := by
    rw [residual_difference a, period_congruence, Nat.modEq_iff_dvd]
    have pow : (2 : ℤ) ^ t = 2 ^ p * 2 ^ (t-p) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    rw [pow, mul_dvd_mul_iff_left (by positivity : (2 : ℤ)^p ≠ 0)]
    push_cast
    rfl
  constructor
  · intro d
    have a : ∀ i < p, w i = itinerary x i :=
      (initial_match (le_refl p)).mp (dvd_trans (pow_dvd_pow 2 h) d)
    exact ⟨a,(aux a).mp d⟩
  · rintro ⟨a,b⟩
    exact (aux a).mpr b

/-- Matching a prescribed periodic word at arbitrary precision. -/
theorem residual_iff (w : Word) (p x t : ℕ) :
    (2 : ℤ) ^ t ∣ residual w p x ↔
      (∀ i < min p t, w i = itinerary x i) ∧ Repeats p x t := by
  rcases le_total p t with h|h
  · rw [min_eq_left h]
    exact periodic_match h
  · have vacuous : Repeats p x t := fun _ hi => False.elim (by omega)
    rw [min_eq_right h, initial_match h, and_iff_left vacuous]

theorem actual_period (x p t : ℕ) :
    (2 : ℤ)^t ∣ residual (itinerary x) p x ↔ Repeats p x t := by
  rw [residual_iff, and_iff_right (fun _ _ => rfl)]

/-- The vanishing residual detects a true return after a single copy. -/
theorem fixed_iff (h : ∀ i < p, w i = itinerary x i) :
    residual w p x = 0 ↔ orbit shortcut p x = x := by
  rw [residual_difference h, mul_eq_zero, or_iff_right (by positivity : (2 : ℤ)^p ≠ 0)]
  omega

theorem residual_step (h : ∀ i < p, w i = itinerary x i) :
    (2 : ℤ)^p * residual w p (orbit shortcut p x) =
      3 ^ ones w p * residual w p x := by
  have a := residual_difference h
  unfold residual at *
  linear_combination (2^p - (3:ℤ)^ones w p) * a

/-- Power a repeating block without evaluating the intermediate states. -/
theorem residual_power (h : ∀ i < p, w i = itinerary x i) (e : Power x p n) :
    (2 : ℤ)^(p*n) * residual w p (orbit shortcut (p*n) x) =
      3 ^ (ones w p * n) * residual w p x := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have b := residual_step (p := p) (x := orbit shortcut (p*n) x) (w := w)
      (fun i il => (h i il).trans (e n (Nat.lt_succ_self n) i il))
    have prev := ih (fun j lt => e j (lt.trans (Nat.lt_succ_self n)))
    rw [Nat.mul_succ, Nat.mul_succ, shortcut_orbit_add, pow_add, mul_assoc, b,
      mul_left_comm, prev, ← mul_assoc, ← pow_add, add_comm (ones w p)]

end ConjectureLab.Collatz.PeriodicJumps


/-!
## Greedy covers by periodic pieces

A piece can stop before a whole copy is complete. Each nonempty
substring of a piece is again a piece. Consequently every longest
prefix choice is optimal, with the count within a factor of two of
the minimum count using exact powers.
-/

namespace ConjectureLab.Collatz.PeriodicJumps

open Sparse

variable {x l k j a b g t r : ℕ}

structure Piece (l x t : ℕ) : Prop where
  pos : 0 < t
  period : ∃ p, 0 < p ∧ p ≤ l ∧ Repeats p x t

theorem Piece.fragment (h : Piece l x t) (pos : 0 < b) (le : a+b ≤ t) :
    Piece l (orbit shortcut a x) b := by
  obtain ⟨p,pp,pl,e⟩ := h.period
  exact ⟨pos,p,pp,pl,e.fragment le⟩

theorem piece_of_block (h : Block l x t) : Piece l x t := by
  obtain ⟨p,n,pp,pl,pn,rfl,e⟩ := h
  exact ⟨Nat.mul_pos pp pn,p,pp,pl,e.repeats pp⟩

inductive Cover (l : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : Cover l 0 x 0
  | step {k x a b : ℕ} (piece : Piece l x a)
      (tail : Cover l k (orbit shortcut a x) b) : Cover l (k+1) x (a+b)

theorem Cover.append (h : Cover l k x a) (e : Cover l j (orbit shortcut a x) b) :
    Cover l (k+j) x (a+b) := by
  induction h with
  | nil x => simpa [orbit] using e
  | @step k x a c piece tail ih =>
    rw [Nat.succ_add, Nat.add_assoc]
    rw [shortcut_orbit_add] at e
    exact .step piece (ih e)

theorem cover_of_blocks (h : Blocks l k x t) : Cover l k x t := by
  induction h with
  | nil x => exact .nil _
  | @step k x t s prev next ih =>
    have last := Cover.step (piece_of_block next) (Cover.nil _)
    rw [Nat.add_zero] at last
    exact ih.append last

theorem Cover.blocks (h : Cover l k x t) : ∃ j ≤ 2*k, Blocks l j x t := by
  induction h with
  | nil x => exact ⟨0,by omega,.nil _⟩
  | step piece tail ih =>
    obtain ⟨p,pp,pl,rep⟩ := piece.period
    obtain ⟨i,hi,first⟩ := rep.pieces pp pl
    obtain ⟨j,hj,last⟩ := ih
    exact ⟨i+j,by omega,first.join last⟩

/-- Cutting the front of a piece never increases the piece count. -/
theorem Cover.suffix (h : Cover l k x t) (le : r ≤ t) :
    ∃ j ≤ k, Cover l j (orbit shortcut r x) (t-r) := by
  induction h generalizing r with
  | nil x =>
    rw [show r = 0 by omega]
    exact ⟨0,le_rfl,.nil _⟩
  | @step k x a b piece tail ih =>
    by_cases early : r < a
    · have cut := piece.fragment (a := r) (b := a-r) (by omega) (by omega)
      have rest : Cover l k (orbit shortcut (a-r) (orbit shortcut r x)) b := by
        rw [← shortcut_orbit_add, Nat.add_sub_of_le early.le]
        exact tail
      rw [show a+b-r=(a-r)+b by omega]
      exact ⟨_,le_rfl,.step cut rest⟩
    · obtain ⟨j,hj,c⟩ := ih (r := r-a) (by omega)
      rw [← shortcut_orbit_add, show a+(r-a)=r by omega, show b-(r-a)=a+b-r by omega] at c
      exact ⟨j,by omega,c⟩

/-- The longest prefix can be truncated to the remaining finite word. -/
structure Longest (l x t g : ℕ) : Prop where
  piece : Piece l x g
  limit : g ≤ t
  maximal : ∀ a ≤ t, Piece l x a → a ≤ g

theorem longest_exists (hl : 0 < l) (ht : 0 < t) (x : ℕ) :
    ∃ g, Longest l x t g := by
  classical
  have first : Piece l x 1 := ⟨by omega,1,by omega,hl,fun i hi => False.elim (by omega)⟩
  exact ⟨Nat.findGreatest (Piece l x) t, Nat.findGreatest_spec ht first,
    Nat.findGreatest_le t, fun _ h e => Nat.le_findGreatest h e⟩

theorem Longest.drop (h : Longest l x t g) (c : Cover l k x t) :
    ∃ j < k, Cover l j (orbit shortcut g x) (t-g) := by
  have limit := h.limit
  have pos := h.piece.pos
  cases c with
  | nil => omega
  | @step k x a b piece tail =>
    have ag := h.maximal a (by omega) piece
    obtain ⟨j,hj,c⟩ := tail.suffix (r := g-a) (by omega)
    rw [← shortcut_orbit_add, Nat.add_sub_of_le ag, show b-(g-a)=a+b-g by omega] at c
    exact ⟨j,by omega,c⟩

inductive Greedy (l : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : Greedy l 0 x 0
  | step {k x a b : ℕ} (first : Longest l x (a+b) a)
      (tail : Greedy l k (orbit shortcut a x) b) : Greedy l (k+1) x (a+b)

theorem greedy_exists (hl : 0 < l) (x t : ℕ) : ∃ k, Greedy l k x t := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    rcases Nat.eq_zero_or_pos t with e|pos
    · rw [e]
      exact ⟨0,.nil _⟩
    obtain ⟨g,h⟩ := longest_exists hl pos x
    have pg := h.piece.pos
    have le := h.limit
    obtain ⟨k,c⟩ := ih (t-g) (by omega) (orbit shortcut g x)
    have a : Longest l x (g+(t-g)) g := by rw [Nat.add_sub_of_le le]; exact h
    exact ⟨k+1,by simpa only [Nat.add_sub_of_le le] using Greedy.step a c⟩

theorem Greedy.cover (h : Greedy l k x t) : Cover l k x t := by
  induction h with
  | nil x => exact .nil _
  | step first tail ih => exact .step first.piece ih

theorem Greedy.optimal (h : Greedy l k x t) (c : Cover l j x t) : k ≤ j := by
  induction h generalizing j with
  | nil => omega
  | step first tail ih =>
    obtain ⟨i,ij,e⟩ := first.drop c
    have bound := ih (by simpa using e)
    omega

/-- An exact block cover never requires fewer pieces than greedy,
and converting the greedy cover to exact blocks costs at most twice
as many pieces. -/
theorem Greedy.compare_blocks (h : Greedy l k x t) :
    (∀ j, Blocks l j x t → k ≤ j) ∧ ∃ j ≤ 2*k, Blocks l j x t :=
  ⟨fun _ c => h.optimal (cover_of_blocks c), h.cover.blocks⟩

end ConjectureLab.Collatz.PeriodicJumps


/-!
## Longest prefixes on the unbounded itinerary

A jump is specified entirely by two divisibility tests at consecutive
precisions. The declaration for bounded nonterminal runs connects
these tests to the exact block budget.
-/

namespace ConjectureLab.Collatz.PeriodicJumps

open Bernstein Sparse

variable {x l k j a b g t r p n i u : ℕ}

/-- The positive maximum of the residual orders over the allowed periods. -/
structure Jump (l x t : ℕ) : Prop where
  pos : 0 < t
  hit : ∃ p, 0 < p ∧ p ≤ l ∧ (2 : ℤ)^t ∣ residual (itinerary x) p x
  stop : ∀ p, 0 < p → p ≤ l → ¬(2 : ℤ)^(t+1) ∣ residual (itinerary x) p x

theorem Jump.piece (h : Jump l x t) : Piece l x t := by
  obtain ⟨p,pp,pl,d⟩ := h.hit
  exact ⟨h.pos,p,pp,pl,(actual_period x p t).mp d⟩

theorem Jump.maximal (h : Jump l x t) (e : Piece l x a) : a ≤ t := by
  obtain ⟨p,pp,pl,rep⟩ := e.period
  by_contra! bad
  exact h.stop p pp pl ((actual_period _ _ _).mpr (fun i hi => rep i (by omega)))

theorem Jump.longest (h : Jump l x t) (le : t ≤ u) : Longest l x u t :=
  ⟨h.piece,le,fun _ _ e => h.maximal e⟩

theorem jump_or_return (hl : 0 < l) (x : ℕ) :
    (∃ t, Jump l x t) ∨ (∃ p, 0 < p ∧ p ≤ l ∧ orbit shortcut p x = x) := by
  classical
  by_cases ret : ∃ p, 0 < p ∧ p ≤ l ∧ orbit shortcut p x = x
  · exact .inr ret
  left
  let f := fun p => (residual (itinerary x) p x).natAbs
  let B := (Finset.range (l+1)).sup f
  have bound (t : ℕ) (q : Piece l x t) : t ≤ B := by
    obtain ⟨p,pp,pl,rep⟩ := q.period
    have nonzero : residual (itinerary x) p x ≠ 0 := fun e =>
      ret ⟨p,pp,pl,(fixed_iff (fun _ _ => rfl)).mp e⟩
    have dvd : (2 : ℕ)^t ∣ f p := by
      simpa only [f, Int.natAbs_pow, show (2:ℤ).natAbs=2 by rfl] using
        Int.natAbs_dvd_natAbs.mpr ((actual_period x p t).mpr rep)
    have le : f p ≤ B := Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
    exact (Nat.lt_pow_self (by decide : 1 < (2:ℕ)) : t < 2^t).le.trans
      ((Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero) dvd).trans le)
  have one : Piece l x 1 := ⟨by omega,1,by omega,hl,fun _ hi => False.elim (by omega)⟩
  obtain ⟨g,top⟩ := longest_exists hl (bound 1 one) x
  obtain ⟨p,pp,pl,rep⟩ := top.piece.period
  refine ⟨g,top.piece.pos,⟨p,pp,pl,(actual_period _ _ _).mpr rep⟩,?_⟩
  intro q pq ql dv
  have bigger : Piece l x (g+1) := ⟨by omega,q,pq,ql,(actual_period _ _ _).mp dv⟩
  exact (Nat.lt_irrefl g) (top.maximal _ (bound _ bigger) bigger)

theorem odd_count_power (e : Power x p n) : oddSteps (p*n) x = n * oddSteps p x := by
  induction n with
  | zero => simp [oddSteps]
  | succ n ih =>
    have last := (equal_coefficients (e n (Nat.lt_succ_self n))).1
    have prev := ih (fun j lt => e j (lt.trans (Nat.lt_succ_self n)))
    rw [Nat.mul_succ, oddSteps_add, ← last, prev, Nat.succ_mul]

theorem periodic_bit (e : Repeats p x t) (le : p*j+i < t) :
    itinerary x i = itinerary x (p*j+i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, show p*j+p+i=p*j+i+p by omega] at le ⊢
    exact (ih (by omega)).trans (e _ le)

/-- Clear the denominators in the two endpoint formulas, and give
the odd count through the final partial copy. -/
theorem periodic_endpoint (e : Repeats p x t) :
    let n := t / p
    let r := t % p
    let y := orbit shortcut (p*n) x
    (2 : ℤ)^(p*n) * residual (itinerary x) p y =
      3 ^ (ones (itinerary x) p * n) * residual (itinerary x) p x ∧
    2^r * orbit shortcut t x = 3^oddSteps r x * y + intercept x r ∧
    oddSteps t x = n * oddSteps p x + oddSteps r x := by
  dsimp only
  have full := e.power (n := t/p) (Nat.mul_div_le _ _)
  have sum := Nat.div_add_mod t p
  have agree : ∀ i < t%p, itinerary x i =
      itinerary (orbit shortcut (p*(t/p)) x) i := by
    intro i hi
    rw [shift_bit]
    exact periodic_bit e (by omega)
  obtain ⟨a,b⟩ := equal_coefficients agree
  refine ⟨residual_power (fun _ _ => rfl) full,?_,?_⟩
  · have eq := evaluate (orbit shortcut (p*(t/p)) x) (t%p)
    rw [← shortcut_orbit_add, sum, ← a, ← b] at eq
    exact eq
  · have eq := oddSteps_add (p*(t/p)) (t%p) x
    rw [sum, odd_count_power full, ← a] at eq
    exact eq

/-- Consecutive jumps, before any possible truncation at the target. -/
inductive Taken (l : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : Taken l 0 x 0
  | step {k x a b : ℕ} (jump : Jump l x a)
      (tail : Taken l k (orbit shortcut a x) b) : Taken l (k+1) x (a+b)

theorem Taken.less (h : Taken l k x t) (lt : t < u) (c : Cover l j x u) : k < j := by
  induction h generalizing u j with
  | nil x => cases c <;> omega
  | @step k x a b jump tail ih =>
    obtain ⟨m,mj,rest⟩ := (jump.longest (show a ≤ u by omega)).drop c
    have smaller := ih (by omega : b < u-a) rest
    omega

def InTail (x : ℕ) := x = 1 ∨ x = 2

theorem InTail.next (h : InTail x) : InTail (shortcut x) := by
  rcases h with rfl|rfl
  · exact .inr rfl
  · exact .inl rfl

theorem InTail.later (h : InTail (orbit shortcut i x)) (le : i ≤ j) :
    InTail (orbit shortcut j x) := by
  induction le with
  | refl => exact h
  | @step j _ ih =>
    rw [shortcut_orbit_add j 1]
    exact ih.next

theorem return_no_visit (px : 2 < x) (pp : 0 < p) (e : orbit shortcut p x = x) :
    ¬ReachesOne shortcut x := by
  rintro ⟨t,hit⟩
  have cycle (n : ℕ) : orbit shortcut (n*p) x = x := by
    induction n with
    | zero => simp [orbit]
    | succ n ih => rw [Nat.succ_mul, shortcut_orbit_add, ih, e]
  have a : InTail (orbit shortcut t x) := .inl hit
  have b := a.later (Nat.le_mul_of_pos_right t pp)
  rw [cycle] at b
  rcases b with b|b <;> omega

/-- Exhausting k nonterminal jumps rules out a visit with at most k
exact blocks, regardless of whether any later visit exists. -/
theorem Taken.exhausted (h : Taken l k x t) (live : 2 < orbit shortcut t x)
    (hit : orbit shortcut u x = 1) (b : Blocks l j x u) : k < j := by
  have lt : t < u := by
    by_contra! le
    have a : InTail (orbit shortcut u x) := .inl hit
    rcases a.later le with z|z <;> omega
  exact h.less lt (cover_of_blocks b)

/-! ## Recover the first visit from the last pair of zero bits -/

structure LastZeros (x n i : ℕ) : Prop where
  bound : i+1 ≤ n
  left : itinerary x i = false
  right : itinerary x (i+1) = false
  last : ∀ j, i < j → j+1 ≤ n → itinerary x j = false → itinerary x (j+1) = false → False

theorem LastZeros.unique (a : LastZeros x n i) (b : LastZeros x n j) : i = j := by
  rcases lt_trichotomy i j with lt|eq|lt
  · exact (a.last j lt b.bound b.left b.right).elim
  · exact eq
  · exact (b.last i lt a.bound a.left a.right).elim

theorem LastZeros.suffix (a : LastZeros x n i) (pp : 0 < p) (e : Repeats p x n) :
    n ≤ i+p+1 := by
  by_contra! bad
  apply a.last (i+p) (by omega) (by omega)
  · exact (e i (by omega)).symm.trans a.left
  · rw [show i+p+1=i+1+p by omega]
    exact (e (i+1) (by omega)).symm.trans a.right

theorem last_zeros_of_endpoint (px : 2 < x) (last : InTail (orbit shortcut n x)) :
    ∃ i, LastZeros x n i ∧ orbit shortcut i x = 4 := by
  classical
  have ex : ∃ j, InTail (orbit shortcut j x) := ⟨n,last⟩
  have bound := Nat.find_min' ex last
  have endpt := Nat.find_spec ex
  have nz : Nat.find ex ≠ 0 := by
    intro z
    rw [z,orbit] at endpt
    rcases endpt with e|e <;> omega
  obtain ⟨i,eq⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have off := Nat.find_min ex (show i < Nat.find ex by omega)
  rw [eq, shortcut_orbit_add i 1] at endpt
  change InTail (shortcut (orbit shortcut i x)) at endpt
  have four : orbit shortcut i x = 4 := by
    generalize orbit shortcut i x = z at off endpt ⊢
    unfold InTail at off endpt
    unfold shortcut at endpt
    split at endpt <;> omega
  have two : orbit shortcut (i+1) x = 2 := by rw [shortcut_orbit_add, four]; rfl
  have on : InTail (orbit shortcut (i+1) x) := .inr two
  refine ⟨i,⟨by omega,?_,?_,?_⟩,four⟩
  · simp [itinerary,four]
  · simp [itinerary,two]
  · intro j lt _ even next
    unfold itinerary at even next
    rw [shortcut_orbit_add j 1] at next
    rcases on.later lt with q|q
    · rw [q] at even
      contradiction
    · rw [q] at next
      contradiction

/-- The endpoint is allowed to be the first 2, one step before the visit.
The ordinary time in the conclusion is i + 2 + oddSteps i x. -/
theorem terminal_clock (px : 2 < x) (last : InTail (orbit shortcut n x))
    (pp : 0 < p) (e : Repeats p x n) :
    ∃ i, LastZeros x n i ∧ n ≤ i+p+1 ∧
      Delays.Clock x (i+2) (oddSteps i x) ∧ Fusion.First (i+2) (oddSteps i x) x 1 := by
  obtain ⟨i,h,four⟩ := last_zeros_of_endpoint px last
  have clock : Delays.Clock x (i+2) (oddSteps i x) :=
    Delays.from_four (by omega) ⟨four,rfl⟩
  exact ⟨i,h,h.suffix pp e,clock,clock.first⟩

end ConjectureLab.Collatz.PeriodicJumps


/-!
## Complete certificates under a bound on the number of blocks

A successful certificate follows the maximal residual at every step.
On the last step it reports the last adjacent zeros in the piece
with the endpoint parity appended. The endpoint itself may be 2.
-/

namespace ConjectureLab.Collatz.PeriodicJumps

open Bernstein Sparse

variable {x k l n i u j t d : ℕ}

inductive Found (l : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | finish {x n i : ℕ} (px : 2 < x) (jump : Jump l x n)
      (last : InTail (orbit shortcut n x)) (zeros : LastZeros x n i) :
      Found l 1 x (i+2) (oddSteps i x)
  | more {x n k t d : ℕ} (px : 2 < x) (jump : Jump l x n)
      (live : 2 < orbit shortcut n x) (tail : Found l k (orbit shortcut n x) t d) :
      Found l (k+1) x (n+t) (oddSteps n x+d)

theorem Found.four (h : Found l k x t d) :
    ∃ i, t=i+2 ∧ orbit shortcut i x=4 ∧ oddSteps i x=d := by
  induction h with
  | @finish x n i px jump last zeros =>
    obtain ⟨a,z,four⟩ := last_zeros_of_endpoint px last
    have eq := z.unique zeros
    exact ⟨i,rfl,by rw [← eq]; exact four,rfl⟩
  | @more x n k t d px jump live tail ih =>
    obtain ⟨a,rfl,four,count⟩ := ih
    exact ⟨n+a,by omega,by rw [shortcut_orbit_add,four],by rw [oddSteps_add,count]⟩

theorem Found.sound (h : Found l k x t d) :
    Delays.Clock x t d ∧ Fusion.First t d x 1 := by
  have px : 0 < x := by cases h <;> omega
  obtain ⟨a,rfl,four,count⟩ := h.four
  have c : Delays.Clock x (a+2) d := Delays.from_four px ⟨four,count⟩
  exact ⟨c,c.first⟩

/-- A promised cover of the input word forces success in at most
its number of pieces. The hit supplied here need not be the first. -/
theorem complete (hl : 0 < l) (px : 2 < x) (c : Cover l k x t)
    (hit : orbit shortcut t x = 1) : ∃ j ≤ k, ∃ u d, Found l j x u d := by
  induction k using Nat.strong_induction_on generalizing x t with
  | ind k ih =>
    have pk : 0 < k := by
      cases c with
      | nil =>
        rw [orbit] at hit
        omega
      | step => omega
    rcases jump_or_return hl x with ⟨n,jump⟩|⟨p,pp,_,ret⟩
    · by_cases terminal : InTail (orbit shortcut n x)
      · obtain ⟨i,zeros,_⟩ := last_zeros_of_endpoint px terminal
        exact ⟨1,pk,_,_,.finish px jump terminal zeros⟩
      have positive := shortcut_positive (show 0 < x by omega) n
      have live : 2 < orbit shortcut n x := by unfold InTail at terminal; omega
      have lt : n < t := by
        by_contra! le
        have endpt : InTail (orbit shortcut t x) := .inl hit
        exact terminal (endpt.later le)
      obtain ⟨a,ak,suf⟩ := (jump.longest lt.le).drop c
      have rest : orbit shortcut (t-n) (orbit shortcut n x) = 1 := by
        rw [← shortcut_orbit_add,Nat.add_sub_of_le lt.le,hit]
      obtain ⟨j,ja,u,d,found⟩ := ih a ak live suf rest
      exact ⟨j+1,by omega,_,_,.more px jump live found⟩
    · exact (return_no_visit px pp ret ⟨t,hit⟩).elim

/-- Both time readings in a promised exact-power cover agree with
those of a maximal-prefix certificate using at most k transitions. -/
theorem promised_first_visit (hl : 0 < l) (px : 2 < x)
    (b : Blocks l k x t) (clock : Delays.Clock x t d) :
    ∃ j ≤ k, Found l j x t d ∧ Fusion.First t d x 1 := by
  obtain ⟨j,jk,u,c,h⟩ := complete hl px (cover_of_blocks b) clock.path.1
  obtain ⟨rfl,rfl⟩ := clock.unique h.sound.1
  exact ⟨j,jk,h,h.sound.2⟩

end ConjectureLab.Collatz.PeriodicJumps


/-!
## Ties and exact counts

Choosing a different maximizing pattern leaves the transition length
and both time readings unchanged. The very last zero can require one
additional periodic piece.
-/

namespace ConjectureLab.Collatz.PeriodicJumps

open Bernstein Sparse

variable {x k l n i u j t d a r p : ℕ}

theorem Jump.unique (h : Jump l x t) (e : Jump l x n) : t = n :=
  Nat.le_antisymm (e.maximal h.piece) (h.maximal e.piece)

theorem Jump.at_least (h : Jump l x t) : l ≤ t := by
  obtain ⟨p,pp,pl,_⟩ := h.hit
  have hl : 0 < l := pp.trans_le pl
  exact h.maximal ⟨hl,l,hl,le_rfl,fun i hi => False.elim (by omega)⟩

/-- No trial word, even one different from the observed first period,
can have a larger residual order. -/
theorem Jump.table_upper (h : Jump l x t) (w : Word) (pp : 0 < p) (pl : p ≤ l) :
    ¬ (2 : ℤ)^(t+1) ∣ residual w p x := by
  intro high
  exact h.stop p pp pl ((actual_period x p _).mpr ((residual_iff _ _ _ _).mp high).2)

/-- The winning pattern can be read from a finite table of residues,
with all coefficients in the formulas determined by that pattern. -/
theorem table_endpoint (w : Word) (pp : 0 < p) (le : p ≤ t)
    (h : (2 : ℤ)^t ∣ residual w p x) :
    let n := t / p
    let r := t % p
    let y := orbit shortcut (p*n) x
    (2 : ℤ)^(p*n) * residual w p y = 3 ^ (ones w p * n) * residual w p x ∧
    2^r * orbit shortcut t x = 3^ones w r * y + offset w r ∧
    oddSteps t x = n * ones w p + ones w r := by
  obtain ⟨agree,rep⟩ := (periodic_match le).mp h
  obtain ⟨o,c⟩ := prefix_eq agree
  obtain ⟨r,s⟩ := prefix_eq (k := t%p) (fun i hi => agree i (hi.trans (Nat.mod_lt _ pp)))
  simpa only [residual, intercept, o, c, r, s, ones_itinerary] using periodic_endpoint rep

theorem Found.count_unique (h : Found l k x t d) (e : Found l j x u i) : k=j := by
  induction h generalizing j u i with
  | finish px jump last zeros =>
    cases e with
    | finish => rfl
    | more _ q live _ =>
      rw [← jump.unique q] at live
      rcases last with z|z <;> omega
  | more px jump live tail ih =>
    cases e with
    | finish _ q last _ =>
      rw [← jump.unique q] at last
      rcases last with z|z <;> omega
    | more _ q _ rest =>
      rw [← jump.unique q] at rest
      exact congrArg Nat.succ (ih rest)

theorem Found.unique (h : Found l k x t d) (e : Found l j x u i) :
    k=j ∧ t=u ∧ d=i :=
  ⟨h.count_unique e, h.sound.1.unique e.sound.1⟩

theorem Found.greedy (h : Found l k x t d) :
    ∃ g, (g=k ∨ g=k+1) ∧ Greedy l g x t := by
  induction h with
  | @finish x n i px jump last zeros =>
    by_cases le : i+2 ≤ n
    · have piece : Piece l x (i+2) :=
        jump.piece.fragment (a := 0) (by omega) (by simpa using le)
      have top : Longest l x (i+2) (i+2) := ⟨piece,le_rfl,fun _ b _ => b⟩
      exact ⟨1,.inl rfl,Greedy.step (b := 0) top (.nil _)⟩
    · have eq : i+2=n+1 := by have := zeros.bound; omega
      obtain ⟨p,pp,pl,_⟩ := jump.hit
      have one : Piece l (orbit shortcut n x) 1 :=
        ⟨by omega,1,by omega,by omega,fun _ hi => False.elim (by omega)⟩
      have top : Longest l (orbit shortcut n x) 1 1 := ⟨one,le_rfl,fun _ b _ => b⟩
      rw [eq]
      exact ⟨2,.inr rfl,Greedy.step (jump.longest (by omega)) (Greedy.step (b := 0) top (.nil _))⟩
  | more px jump live tail ih =>
    obtain ⟨g,eq,e⟩ := ih
    exact ⟨g+1,by omega,Greedy.step (jump.longest (by omega)) e⟩

theorem Found.block_range (h : Found l k x t d) :
    (∀ j, Blocks l j x t → k ≤ j) ∧ ∃ j ≤ 2*(k+1), Blocks l j x t := by
  obtain ⟨g,eq,e⟩ := h.greedy
  obtain ⟨lower,j,limit,b⟩ := e.compare_blocks
  exact ⟨fun m c => (show k ≤ g by omega).trans (lower m c),j,by omega,b⟩

end ConjectureLab.Collatz.PeriodicJumps

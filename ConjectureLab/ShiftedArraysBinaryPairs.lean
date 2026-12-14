module

public import ConjectureLab.ShiftedArraysBinary
import Mathlib.Tactic.Ring

/-! # Inserting and contracting adjacent slots modulo two

The factor C(a,b) = a+b+ab removes a pair of variables from a transfer
step. The adjoint operation contracts the reflected pair. Slots here
are numbered from zero.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable.Binary
open Finset Window
open scoped Classical
variable {i j k : ℕ}

def J : ℕ → A → A
  | 0, p => fun
    | true :: true :: _ => 0
    | _ :: _ :: s => p s
    | _ => 0
  | i+1, p => fun
    | [] => 0
    | b :: s => J i (head p b) s

def R : ℕ → A → A
  | 0, p => fun s => p (true :: true :: s) + p (true :: false :: s) + p (false :: true :: s)
  | i+1, p => fun
    | [] => 0
    | b :: s => R i (head p b) s

@[simp] theorem neg_eq (x : F) : -x = x := neg_eq_of_add_eq_zero_right (twice x)

@[simp] theorem red_insert (i : ℕ) (p : Orbit.V) :
    red (Orbit.insertPair i p) = J i (red p) := by
  funext s
  induction i generalizing s p with
  | zero =>
    match s with
    | [] | [_] => simp [red, Orbit.insertPair, Orbit.pair, J]
    | a :: b :: s => cases a <;> cases b <;> simp [red, Orbit.insertPair, Orbit.pair, J]
  | succ i ih =>
    cases s with
    | nil => simp [red, Orbit.insertPair, J]
    | cons a s => exact ih (Orbit.branch p a) s

theorem J_apply (xs ys : List Bool) (p : A) (a b : Bool) :
    J xs.length p (xs ++ a :: b :: ys) =
      if a && b then 0 else p (xs ++ ys) := by
  induction xs generalizing p with
  | nil => cases a <;> cases b <;> rfl
  | cons d xs ih => exact ih (head p d)

theorem R_apply (xs ys : List Bool) (p : A) :
    R xs.length p (xs ++ ys) = p (xs ++ true :: true :: ys) +
      p (xs ++ true :: false :: ys) + p (xs ++ false :: true :: ys) := by
  induction xs generalizing p with
  | nil => rfl
  | cons d xs ih => exact ih (head p d)

theorem J_congr (hi : i ≤ k) {p q : A} (he : view k p = view k q) :
    view (k+2) (J i p) = view (k+2) (J i q) := by
  apply view_eq.mpr
  intro s hs
  obtain ⟨xs, a, b, ys, rfl, rfl⟩ := Orbit.split_pair i s (by omega)
  simp at hs
  rw [J_apply, J_apply, view_eq.mp he _ (by simp; omega)]

private theorem split_list (s : List Bool) (h : i ≤ s.length) :
    ∃ x y, x.length = i ∧ s = x ++ y :=
  ⟨s.take i, s.drop i, by simp [h], (List.take_append_drop _ _).symm⟩

theorem R_congr (hi : i ≤ k) {p q : A} (he : view (k+2) p = view (k+2) q) :
    view k (R i p) = view k (R i q) := by
  apply view_eq.mpr
  intro s hs
  obtain ⟨x, y, rfl, rfl⟩ := split_list s (i := i) (by omega)
  rw [R_apply, R_apply]
  simp at hs
  congr 2 <;> apply view_eq.mp he <;> simp <;> omega

@[simp] theorem contract_same (i : ℕ) (p : A) : R i (J i p) = 0 := by
  funext s
  induction i generalizing p s with
  | zero => simp [R, J]
  | succ i ih =>
    cases s with
    | nil => rfl
    | cons b s => exact ih (head p b) s

theorem contract_left (hi : i ≤ j) (p : A) :
    R i (J (j+2) p) = J j (R i p) := by
  induction i generalizing j p with
  | zero =>
    have hadd (n : ℕ) (p q : A) : J n (p+q) = J n p + J n q := by
      funext s
      induction n generalizing p q s with
      | zero =>
        match s with
        | [] | [_] => simp [J]
        | a :: b :: s => cases a <;> cases b <;> simp [J]
      | succ n ih =>
        cases s with
        | nil => simp [J]
        | cons b s => exact ih (head p b) (head q b) s
    change J j (head (head p true) true) + J j (head (head p true) false) +
      J j (head (head p false) true) = J j
        (head (head p true) true + head (head p true) false + head (head p false) true)
    rw [hadd, hadd]
  | succ i ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    funext s
    cases s with
    | nil => rfl
    | cons b s => exact congrFun (ih (j := j) (by omega) (head p b)) s

private theorem split_sum (i l : ℕ) (f : List Bool → F) :
    ∑ s : State (l+i), f (List.ofFn s) =
      ∑ x : State i, ∑ y : State l, f (List.ofFn x ++ List.ofFn y) := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, sum_states (k := l+i), sum_states (k := i)]
    simp only [Orbit.list_prepend, List.cons_append]
    exact congrArg₂ (· + ·) (ih (fun s => f (false :: s))) (ih (fun s => f (true :: s)))

private theorem form_sum (i l : ℕ) (p q : A) :
    form (l+i) p q =
      ∑ x : State i, ∑ y : State l, p (List.ofFn x ++ List.ofFn y) *
        q (Orbit.reflect (List.ofFn y) ++ Orbit.reflect (List.ofFn x)) := by
  convert split_sum i l (fun s => p s * q (Orbit.reflect s)) using 1
  · simp [form, view, Orbit.mirror_list]
  · simp [Orbit.reflect]

/-- Reversal changes the starting slot i to k−i for a pair in width k+2. -/
theorem form_J (hi : i + j = k) (p q : A) :
    form (k+2) (J i p) q = form k p (R j q) := by
  rw [show k+2 = (j+2)+i by omega, show k = j+i by omega, form_sum, form_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_states, sum_states, sum_states, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have hx := List.length_ofFn (f := x)
  have hy : (Orbit.reflect (List.ofFn y)).length = j := by simp [Orbit.reflect]
  have he (a b : Bool) : Orbit.reflect (a :: b :: List.ofFn y) =
      Orbit.reflect (List.ofFn y) ++ [!b, !a] := by simp [Orbit.reflect]
  have hJ (a b : Bool) := J_apply (List.ofFn x) (List.ofFn y) p a b
  have hR := R_apply (Orbit.reflect (List.ofFn y)) (Orbit.reflect (List.ofFn x)) q
  rw [hy] at hR
  simp only [hx] at hJ
  simp only [Orbit.list_prepend, hJ, hR, he, List.append_assoc,
    List.cons_append, List.nil_append]
  simp [mul_add, add_comm, add_left_comm]

theorem tick_J (hi : i < k) (p : A) :
    view (k+2) (tick (J (i+1) p)) = view (k+2) (J i (tick p)) := by
  have h := Orbit.steps_insert k i 1 (lift p) hi
  have ht := congrArg (fun f : State (k+2) → ℤ => fun s => (f s : F)) h
  change view (k+2) (red (Orbit.step (Orbit.insertPair (i+1) (lift p)))) =
    view (k+2) (red (Orbit.insertPair i (Orbit.step (lift p)))) at ht
  rw [← tick_red, red_insert, red_lift, red_insert] at ht
  exact ht

theorem tick_R (hi : i < k) (p : A) :
    view k (tick (R (i+1) p)) = view k (R i (tick p)) := by
  apply ext_form
  intro q
  let j := k - (i+1)
  rw [← adj (by omega), ← form_J (i := j) (by unfold j; omega),
    ← form_J (i := j+1) (by unfold j; omega), ← adj (by omega)]
  exact form_congr (tick_J (i := j) (by unfold j; omega) q).symm rfl

theorem J_image (hi : i < k) {p : A} (hp : image k p) : image (k+2) (J i p) := by
  obtain ⟨q, hq⟩ := hp
  exact ⟨J (i+1) q, (tick_J hi q).trans (J_congr hi.le hq)⟩

theorem R_image (hi : i < k) {p : A} (hp : image (k+2) p) : image k (R i p) := by
  obtain ⟨q, hq⟩ := hp
  exact ⟨R (i+1) q, (tick_R hi q).trans (R_congr hi.le hq)⟩

theorem prev_J (hk : 2 ≤ k) (hi : i+1 < k) {p : A} (hp : image k p) :
    view (k+2) (prev (k+2) (J i p)) = view (k+2) (J (i+1) (prev k p)) :=
  prev_eq (by omega) (J_image (by omega) hp) (J_image hi (prev_spec hk hp).1)
    ((tick_J (by omega) _).trans (J_congr (by omega) (prev_spec hk hp).2))

theorem prev_R (hk : 2 ≤ k) (hi : i+1 < k) {p : A} (hp : image (k+2) p) :
    view k (prev k (R i p)) = view k (R (i+1) (prev (k+2) p)) :=
  prev_eq hk (R_image (by omega) hp) (R_image hi (prev_spec (by omega) hp).1)
    ((tick_R (by omega) _).trans (R_congr (by omega) (prev_spec (by omega) hp).2))

theorem form_contract (hi : i+j+1 = k) (hj : j+1 < i) (p q : A) :
    form (k+2) (J i p) (J (i+1) q) = form (k-2) (R j p) (R (j+1) q) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
  rw [Nat.add_sub_cancel, form_J (j := j+1) (by omega),
    show i+1 = i-1+2 by omega, contract_left (by omega), form_symm,
    form_J (j := j) (by omega), form_symm]

/-- Pair a vector in the image with any preimage. At width one the
transfer can have nonzero kernel on its image, so no inverse is assumed. -/
def tau (k : ℕ) (p : A) : F :=
  if h : image k p then form k p h.choose else 0

theorem tau_eq (hk : 0 < k) {p q : A} (he : view k (tick q) = view k p) :
    tau k p = form k p q := by
  have h : image k p := ⟨q, he⟩
  rw [tau, dite_eq_left h]
  calc
    _ = form k (tick q) h.choose := form_congr he.symm rfl
    _ = form k q (tick h.choose) := adj hk _ _
    _ = form k q p := form_congr rfl h.choose_spec
    _ = _ := form_symm k q p

theorem tau_congr (hk : 0 < k) {p q : A} (he : view k p = view k q) :
    tau k p = tau k q := by
  by_cases hp : image k p
  · obtain ⟨a, ha⟩ := hp
    rw [tau_eq hk ha, tau_eq hk (ha.trans he)]
    exact form_congr he rfl
  · have hq : ¬ image k q := fun h => hp (image_eq he.symm h)
    simp [tau, hp, hq]

theorem tau_J (hi : i+j+1 = k) (hj : j+1 < i) {p : A} (hp : image k p) :
    tau (k+2) (J i p) = tau (k-2) (R j p) := by
  obtain ⟨q, hq⟩ := hp
  have h₁ : view (k+2) (tick (J (i+1) q)) = view (k+2) (J i p) :=
    (tick_J (by omega) q).trans (J_congr (by omega) hq)
  have h₂ : view (k-2) (tick (R (j+1) q)) = view (k-2) (R j p) := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
    exact (tick_R (k := n) (i := j) (by omega) q).trans (R_congr (by omega) hq)
  rw [tau_eq (by omega) h₁, tau_eq (by omega) h₂, form_contract hi hj]

/-! ## Consecutive pairs -/

theorem J_adjacent (i : ℕ) (p : A) : J i (J i p) = J (i+2) (J i p) := by
  induction i generalizing p with
  | zero =>
    funext s
    match s with
    | [] | [_] => simp [J]
    | a :: b :: s =>
      have hz (n : ℕ) : J n 0 = 0 := by
        funext t
        induction n generalizing t with
        | zero =>
          match t with
          | [] | [_] => simp [J]
          | c :: d :: t => cases c <;> cases d <;> rfl
        | succ n ih =>
          cases t with
          | nil => rfl
          | cons c t => exact ih t
      cases a <;> cases b
      · rfl
      · rfl
      · rfl
      · exact (congrFun (hz 0) s).symm
  | succ i ih =>
    funext s
    cases s with
    | nil => rfl
    | cons b s => exact congrFun (ih (head p b)) s

theorem last_J (i n : ℕ) (p : A) :
    (J i)^[n+1] p = J (i+2*n) ((J i)^[n] p) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply _ (n+1), ih (J i p), ← Function.iterate_succ_apply (J i) n p, ih p,
      J_adjacent, show i + 2*(n+1) = i+2*n+2 by omega]

theorem contract_run (hi : i ≤ j) (n : ℕ) (p : A) :
    R i ((J (j+2))^[n] p) = (J j)^[n] (R i p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', contract_left hi, ih, Function.iterate_succ_apply']

theorem pull_J (n : ℕ) (p : A) :
    (R 0)^[n] (J (2*n) p) = J 0 ((R 0)^[n] p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, show 2*(n+1) = 2*n+2 by omega,
      contract_left (Nat.zero_le _), ih, Function.iterate_succ_apply]

theorem pull_R (n : ℕ) (p : A) :
    (R 0)^[n+1] p = R 0 ((R 2)^[n] p) := by
  have aux (q : A) : R 0 (R 0 q) = R 0 (R 2 q) := by
    funext s
    simp [R, head]
    abel
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, aux, Function.iterate_succ_apply']

theorem J_many_congr (hi : i ≤ k) {p q : A} (he : view k p = view k q) (n : ℕ) :
    view (k+2*n) ((J i)^[n] p) = view (k+2*n) ((J i)^[n] q) := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show k+2*(n+1) = k+2*n+2 by omega]
    exact J_congr (by omega) ih

theorem J_many_image (hi : i < k) {p : A} (hp : image k p) (n : ℕ) :
    image (k+2*n) ((J i)^[n] p) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply', show k+2*(n+1) = k+2*n+2 by omega]
    exact J_image (by omega) ih

theorem R_many_congr {n : ℕ} (hi : i ≤ k) {p q : A}
    (he : view (k+2*n) p = view (k+2*n) q) :
    view k ((R i)^[n] p) = view k ((R i)^[n] q) := by
  induction n generalizing p q with
  | zero => exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [show k+2*(n+1) = k+2*n+2 by omega] at he
    exact ih (R_congr (by omega) he)

theorem R_many_image {n : ℕ} (hi : i < k) {p : A} (hp : image (k+2*n) p) :
    image k ((R i)^[n] p) := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rw [show k+2*(n+1) = k+2*n+2 by omega] at hp
    exact ih (R_image (by omega) hp)

theorem prev_congr (hk : 2 ≤ k) {p q : A} (hp : image k p) (he : view k p = view k q) :
    view k (prev k p) = view k (prev k q) := by
  have h := prev_spec hk (image_eq he hp)
  exact prev_eq hk hp h.1 (h.2.trans he.symm)

theorem slide {n : ℕ} (hi : i+1 < k) {p : A} (hp : image (k+2*n) p) :
    view k ((R (i+1))^[n] (prev (k+2*n) p)) = view k (prev k ((R i)^[n] p)) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [show k+2*(n+1) = k+2*n+2 by omega] at hp ⊢
    have h := prev_R (k := k+2*n) (i := i) (by omega) (by omega) hp
    exact (R_many_congr (i := i+1) (k := k) hi.le h.symm).trans (ih (R_image (by omega) hp))

/-- Strip the rightmost inserted pair and contract its reflection, then
continue with the shorter window. The parity of the half-width will
select c=0 or c=1. -/
theorem tau_run (c b : ℕ) {p : A} (hp : image (2*c+1+2*b) p) :
    tau (2*c+1+4*b) ((J (c+2*b))^[b] p) = tau (2*c+1) ((R c)^[b] p) := by
  induction b generalizing p with
  | zero => rfl
  | succ b ih =>
    have hm := J_many_image (i := c+2*(b+1)) (by omega) hp b
    rw [last_J, show 2*c+1+4*(b+1) = 2*c+1+2*(b+1)+2*b+2 by omega,
        tau_J (j := c) (by omega) (by omega) hm,
        show c+2*(b+1) = c+2*b+2 by omega, contract_run (by omega),
        show 2*c+1+2*(b+1)+2*b-2 = 2*c+1+4*b by omega, Function.iterate_succ_apply (R c)]
    rw [show 2*c+1+2*(b+1) = 2*c+1+2*b+2 by omega] at hp
    exact ih (R_image (by omega) hp)

end ConjectureLab.ShiftedArraysTable.Binary

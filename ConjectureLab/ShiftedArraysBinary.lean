module

public import ConjectureLab.ShiftedArraysColumnSeries
import Mathlib.Tactic.Ring

/-! # Inverting the subset transfer in characteristic two

On Boolean lists, U and D multiply by 1+s and s+e₂ respectively.
Their squares are the identity and zero in characteristic two. This
gives a kernel vector with any prescribed 10-coordinates. Consequently
the image is stable after just one step.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable.Binary
open Finset Matrix Window
open scoped Classical

abbrev F := ZMod 2
abbrev A := List Bool → F
variable {k : ℕ}

def red (p : Orbit.V) : A := fun s => p s

def lift (p : A) : Orbit.V := fun s => (p s).val

@[simp] theorem red_lift (p : A) : red (lift p) = p := by
  funext s
  simp [red, lift, F]

def head (p : A) (b : Bool) : A := fun s => p (b :: s)

def U (p : A) : A
  | [] => p []
  | true :: s => U (head p true) s
  | false :: s => U (head p false) s + p (true :: s)

def D (p : A) : A
  | [] => 0
  | true :: s => D (head p true) s
  | false :: s => D (head p false) s + U (head p true) s

@[simp] theorem head_add (p q : A) (b : Bool) :
    head (p + q) b = head p b + head q b := rfl

@[simp] theorem U_add (p q : A) : U (p+q) = U p + U q := by
  funext s
  induction s generalizing p q with
  | nil => rfl
  | cons b s ih =>
    cases b <;> simp only [Pi.add_apply, U, head_add, ih]; abel

@[simp] theorem D_add (p q : A) : D (p+q) = D p + D q := by
  funext s
  induction s generalizing p q with
  | nil => simp [D]
  | cons b s ih =>
    cases b <;> simp only [Pi.add_apply, D, head_add, ih, U_add]; abel

@[simp] theorem U_zero : U 0 = 0 := by simpa using U_add 0 0
@[simp] theorem D_zero : D 0 = 0 := by simpa using D_add 0 0

@[simp] theorem head_U₁ (p : A) : head (U p) true = U (head p true) := by
  funext s; simp [head, U]
@[simp] theorem head_U₀ (p : A) : head (U p) false = U (head p false) + head p true := by
  funext s; simp [head, U]
@[simp] theorem head_D₁ (p : A) : head (D p) true = D (head p true) := by
  funext s; simp [head, D]
@[simp] theorem head_D₀ (p : A) : head (D p) false = D (head p false) + U (head p true) := by
  funext s; simp [head, D]

@[simp] theorem twice (x : F) : x + x = 0 := by
  rw [← two_mul, show (2 : F) = 0 by decide, zero_mul]

theorem commute (p : A) : D (U p) = U (D p) := by
  funext s
  induction s generalizing p with
  | nil => rfl
  | cons b s ih =>
    change head (D (U p)) b s = head (U (D p)) b s
    cases b <;> simp [ih, add_assoc, add_comm, add_left_comm]

@[simp] theorem U_sq (p : A) : U (U p) = p := by
  funext s
  induction s generalizing p with
  | nil => rfl
  | cons b s ih =>
    change head (U (U p)) b s = head p b s
    cases b <;> simp [ih, add_assoc]

@[simp] theorem D_sq (p : A) : D (D p) = 0 := by
  funext s
  induction s generalizing p with
  | nil => rfl
  | cons b s ih =>
    change head (D (D p)) b s = 0
    cases b <;> simp [ih, commute]

/-! ## The two outputs of a step -/

@[simp] theorem red_branch (p : Orbit.V) (b : Bool) :
    red (Orbit.branch p b) = head (red p) b := rfl

private theorem fill_end (p : Orbit.V) (s : List Bool) :
    red (Orbit.fill 0 p) (s ++ [false]) = 0 ∧
    red (Orbit.fill 0 p) (s ++ [true]) = red p s ∧
    red (Orbit.fill 1 p) (s ++ [false]) = red p s ∧
    red (Orbit.fill 1 p) (s ++ [true]) = U (red p) s ∧
    red (Orbit.fill 2 p) (s ++ [false]) = U (red p) s ∧
    red (Orbit.fill 2 p) (s ++ [true]) = red p s + D (red p) s := by
  induction s generalizing p with
  | nil => simp [red, Orbit.fill, U, D]
  | cons b s ih =>
    have h (q : Orbit.V) := ih q
    simp only [red] at h
    have e (d : Bool) : s ++ [d] ≠ [] := by simp
    cases b <;> simp [red, Orbit.fill_cons _ _ _ _ (e _), h, U, D, Orbit.branch, add_assoc, add_comm]

def tick (p : A) : A := red (Orbit.step (lift p))

theorem step_end (p : Orbit.V) (s : List Bool) :
    red (Orbit.step p) (s ++ [false]) = (head (red p) true + U (head (red p) false)) s ∧
    red (Orbit.step p) (s ++ [true]) =
      (head (red p) false + D (head (red p) false) + U (head (red p) true)) s := by
  have h (q : Orbit.V) := fill_end q s
  simp only [red] at h
  simp [red, Orbit.step, h, Orbit.branch, head, add_comm]

theorem tick_end (p : A) (s : List Bool) :
    tick p (s ++ [false]) = (head p true + U (head p false)) s ∧
    tick p (s ++ [true]) =
      (head p false + D (head p false) + U (head p true)) s := by
  simpa only [tick, red_lift] using step_end (lift p) s

@[simp] theorem tick_red (p : Orbit.V) : tick (red p) = red (Orbit.step p) := by
  funext s
  induction s using List.reverseRecOn with
  | nil => simp [tick, red, Orbit.step]
  | append_singleton s b _ =>
    cases b <;> simp [tick_end, step_end]

def view (k : ℕ) (p : A) : State k → F := fun s => p (List.ofFn s)

theorem view_eq {p q : A} : view k p = view k q ↔ ∀ s, s.length = k → p s = q s := by
  constructor
  · intro h s hs
    subst k
    simpa [view] using congrFun h s.get
  · exact fun h => funext (fun t => h _ (List.length_ofFn (f := t)))

theorem view_surj (k : ℕ) : Function.Surjective (view k) := by
  intro v
  have hi : Function.Injective (List.ofFn (α := Bool) (n := k)) := List.ofFn_injective
  exact ⟨Function.extend List.ofFn v (fun _ => 0), funext (fun s => hi.extend_apply _ _ s)⟩

theorem view_tick (hk : 0 < k) (p : A) :
    view k (tick p) = view k p ᵥ* transferOver F k := by
  have h (q : Orbit.V) : view k (red q) = fun s => ((Orbit.vec k q s : ℤ) : F) := rfl
  rw [tick, h, Orbit.vec_step _ hk]
  conv_rhs => rw [← red_lift p, h]
  funext t
  simp [transferOver, vecMul, dotProduct]

/-! ## No nonzero image vector goes to zero -/

private def combine (a b : A) : A
  | [] => 0
  | true :: s => a s
  | false :: s => b s

private theorem kernel_patch (z : A) :
    ∃ p : A, tick p = 0 ∧ head (head p true) false = z := by
  let y := combine (U z) 0
  let a := D y
  let p := combine a (U a)
  have ht : head p true = a := rfl
  have hf : head p false = U a := rfl
  have hd : D a = 0 := D_sq y
  refine ⟨p, ?_, ?_⟩
  · funext s
    induction s using List.reverseRecOn with
    | nil => simp [tick, red, Orbit.step]
    | append_singleton s b _ => cases b <;> simp [tick_end, ht, hf, commute, hd]
  · rw [ht, show a = D y from rfl, head_D₀, show head y false = 0 from rfl,
      show head y true = U z from rfl, D_zero, U_sq, zero_add]

/-- In characteristic two, the kernel stabilizes after one step. -/
theorem kernel_step (hk : 2 ≤ k) {v : State k → F}
    (hv : v ᵥ* transferOver F k ^ 2 = 0) : v ᵥ* transferOver F k = 0 := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
  obtain ⟨q, rfl⟩ := view_surj _ v
  obtain ⟨p, hp, hz⟩ := kernel_patch (head (head q true) false)
  have he : view (k+2) p ᵥ* transferOver F (k+2) = 0 := by
    rw [← view_tick (by omega), hp]
    rfl
  have h : view (k+2) q - view (k+2) p = 0 := by
    apply Stable.kernel_detection (r := 2)
    · rw [sub_vecMul, hv, sq, ← vecMul_vecMul, he, zero_vecMul, sub_zero]
    · intro w
      rw [Pi.sub_apply, view, view, Orbit.list_prepend, Orbit.list_prepend]
      exact sub_eq_zero.mpr (congrFun hz (List.ofFn w)).symm
  rw [sub_eq_zero.mp h, he]

def image (k : ℕ) (p : A) := ∃ q : A, view k (tick q) = view k p

theorem tick_congr (hk : 0 < k) {p q : A} (he : view k p = view k q) :
    view k (tick p) = view k (tick q) := by rw [view_tick hk, view_tick hk, he]

theorem cancel (hk : 2 ≤ k) {p q : A} (hp : image k p) (hq : image k q)
    (he : view k (tick p) = view k (tick q)) : view k p = view k q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  have hk' : 0 < k := by omega
  rw [view_tick hk'] at ha hb
  rw [view_tick hk', view_tick hk', ← ha, ← hb] at he
  have hz := kernel_step hk (v := view k a - view k b) (by
    rw [sq, ← vecMul_vecMul, sub_vecMul, sub_vecMul, he, sub_self])
  rwa [sub_vecMul, ha, hb, sub_eq_zero] at hz

theorem pre_exists (hk : 2 ≤ k) {p : A} (hp : image k p) :
    ∃ q : A, image k q ∧ view k (tick q) = view k p := by
  let M := transferOver F k
  let X := Set.range (fun v : State k → F => v ᵥ* M)
  let f : X → X := fun x => ⟨x.val ᵥ* M, x.val, rfl⟩
  have hi : Function.Injective f := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
    have he : a ᵥ* M ᵥ* M = b ᵥ* M ᵥ* M := congrArg Subtype.val h
    have hz : (a-b) ᵥ* M = 0 := kernel_step hk (by
      change (a-b) ᵥ* M ^ 2 = 0
      rw [sq, ← vecMul_vecMul, sub_vecMul, sub_vecMul, he, sub_self])
    rw [sub_vecMul, sub_eq_zero] at hz
    exact Subtype.ext hz
  obtain ⟨a, ha⟩ := hp
  rw [view_tick (by omega)] at ha
  obtain ⟨⟨v, u, hu⟩, he⟩ := Finite.surjective_of_injective hi ⟨view k p, view k a, ha⟩
  obtain ⟨q, hq⟩ := view_surj _ v
  obtain ⟨b, hb⟩ := view_surj _ u
  refine ⟨q, ⟨b, ?_⟩, ?_⟩
  · rw [view_tick (by omega), hq, hb]
    exact hu
  · rw [view_tick (by omega), hq]
    exact congrArg Subtype.val he

def prev (k : ℕ) (p : A) : A :=
  if h : 2 ≤ k ∧ image k p then (pre_exists h.1 h.2).choose else 0

theorem prev_spec (hk : 2 ≤ k) {p : A} (hp : image k p) :
    image k (prev k p) ∧ view k (tick (prev k p)) = view k p := by
  rw [prev, dite_eq_left (And.intro hk hp)]
  exact (pre_exists hk hp).choose_spec

theorem image_eq {p q : A} (he : view k p = view k q) (hp : image k p) : image k q :=
  let ⟨a, ha⟩ := hp
  ⟨a, ha.trans he⟩

theorem prev_eq (hk : 2 ≤ k) {p q : A} (hp : image k p) (hq : image k q)
    (he : view k (tick q) = view k p) : view k (prev k p) = view k q :=
  cancel hk (prev_spec hk hp).1 hq ((prev_spec hk hp).2.trans he.symm)

/-! ## Reversal and complementation -/

def form (k : ℕ) (p q : A) : F :=
  ∑ s : State k, view k p s * view k q (Orbit.mirror s)

theorem form_congr {p q r s : A} (h : view k p = view k q) (h' : view k r = view k s) :
    form k p r = form k q s := by rw [form, h, h', form]

theorem form_symm (k : ℕ) (p q : A) : form k p q = form k q p := by
  rw [form, form, ← Equiv.sum_comp (Orbit.dual k)]
  simp only [Orbit.dual, Equiv.coe_fn_mk, Orbit.mirror_mirror, mul_comm]

@[simp] theorem form_red (p q : Orbit.V) :
    form k (red p) (red q) = (Orbit.bracket k p q : F) := by
  simp [form, Orbit.bracket, view, red, Orbit.vec]

theorem adj (hk : 0 < k) (p q : A) : form k (tick p) q = form k p (tick q) := by
  rw [← red_lift p, ← red_lift q, tick_red, tick_red, form_red, form_red,
      Orbit.adjoint _ _ hk]

theorem shift (hk : 0 < k) (p q : A) (n : ℕ) :
    form k (tick^[n] p) q = form k p (tick^[n] q) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, adj hk, Function.iterate_succ_apply']

theorem alternating (hk : k%2 = 1) (p : A) : form k p p = 0 := by
  apply sum_involution (fun t _ => Orbit.mirror t)
  · intro t _
    simp [mul_comm]
  · intro t _ _ he
    let i : Fin k := ⟨k/2, by omega⟩
    have hi : i.rev = i := Fin.ext (by simp [i, Fin.val_rev]; omega)
    have e := congrFun he i
    change (!(t i.rev)) = t i at e
    rw [hi] at e
    cases t i <;> simp_all
  · exact fun t _ => mem_univ _
  · exact fun t _ => Orbit.mirror_mirror t

theorem ext_form {p q : A} (h : ∀ r, form k r p = form k r q) :
    view k p = view k q := by
  funext s
  obtain ⟨r, hr⟩ := view_surj k (fun t => if t = Orbit.mirror s then 1 else 0)
  simpa [form, hr] using h r

theorem ticks_congr (hk : 0 < k) {p q : A} (h : view k p = view k q) (n : ℕ) :
    view k (tick^[n] p) = view k (tick^[n] q) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact tick_congr hk ih

theorem prev_iter (hk : 2 ≤ k) {p : A} (hp : image k p) (n : ℕ) :
    image k ((prev k)^[n] p) ∧ view k (tick^[n] ((prev k)^[n] p)) = view k p := by
  induction n with
  | zero => exact ⟨hp, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    refine ⟨(prev_spec hk ih.1).1, Eq.trans ?_ ih.2⟩
    exact ticks_congr (by omega) (prev_spec hk ih.1).2 n

end ConjectureLab.ShiftedArraysTable.Binary

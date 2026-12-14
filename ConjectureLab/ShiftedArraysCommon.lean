module

public import ConjectureLab.ShiftedArraysOrbit
import Mathlib.Tactic.FieldSimp

/-! # Changing the number of common positions of a transfer path

For a path of length r, the slots after the first r stay in the window
throughout. Compress q such slots by a signed sum over subsets of a
fixed size, then expand them to an arbitrary number of slots. When q+1
vanishes and two is invertible, the change commutes with every step.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable.Common
open Finset Matrix Window Orbit
open scoped Classical

variable {F : Type*} [Field F] {k : ℕ}

private abbrev A (F : Type*) := List Bool → F

private def tick (f : A F) : A F := fill 2 (branch f false) + fill 1 (branch f true)

private theorem vec_tick (f : A F) (hk : 0 < k) :
    vec k (tick f) = vec k f ᵥ* transferOver F k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  funext t
  change vec (k+1) (fill 2 (branch f false)) t + vec (k+1) (fill 1 (branch f true)) t = _
  rw [fill_eq, fill_eq, vecMul, dotProduct, sum_states]
  simp [-List.ofFn_succ, transferOver, transfer, allowed_iff, vec, branch]

private theorem vec_ticks (f : A F) (hk : 0 < k) (r : ℕ) :
    vec k (tick^[r] f) = vec k f ᵥ* (transferOver F k ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', vec_tick _ hk, ih, vecMul_vecMul, pow_succ]

private theorem fill_sub (c : ℕ) (f g : A F) : fill c (f-g) = fill c f - fill c g := by
  funext s
  induction s generalizing c f g with
  | nil => simp
  | cons a s ih =>
    have e (b : Bool) : branch (f-g) b = branch f b - branch g b := rfl
    by_cases hs : s = []
    · subst s; simp [fill]; split <;> simp
    · simp only [Pi.sub_apply, fill_cons _ _ _ _ hs, e, ih]
      split <;> ring

/-- The signed sum of all coefficients with j positions filled among
the q slots. Negative indices give zero. -/
private def mix : ℕ → ℤ → A F → A F
  | 0, j, f => if j = 0 then f else 0
  | q+1, j, f => mix q j (branch f true) - mix q (j-1) (branch f false)

private theorem mix_add (q : ℕ) (j : ℤ) (f g : A F) :
    mix q j (f+g) = mix q j f + mix q j g := by
  induction q generalizing j f g with
  | zero => simp [mix]; split <;> simp
  | succ q ih =>
    have h (b : Bool) : branch (f+g) b = branch f b + branch g b := rfl
    rw [mix, mix, mix, h, h, ih, ih, add_sub_add_comm]

private theorem mix_local (q : ℕ) (j : ℤ) {f g : A F} (s : List Bool)
    (he : ∀ a : List Bool, a.length = q → f (a++s) = g (a++s)) :
    mix q j f s = mix q j g s := by
  induction q generalizing j f g with
  | zero => rw [mix, mix]; split; exact he [] rfl; rfl
  | succ q ih =>
    rw [mix, mix, Pi.sub_apply, Pi.sub_apply]
    exact congrArg₂ (· - ·) (ih _ (fun a ha => he (true::a) (by simp [ha])))
      (ih _ (fun a ha => he (false::a) (by simp [ha])))

private theorem mix_head (q : ℕ) (j : ℤ) (b : Bool) (c : ℕ) (f : A F)
    {s : List Bool} (hs : s ≠ []) :
    mix q j (branch (fill c f) b) s =
      mix q j (fill c (branch f b)) s +
      if b = false ∧ 0 < c then mix q j (fill (c-1) (branch f true)) s else 0 := by
  split
  · rename_i h
    rw [← Pi.add_apply, ← mix_add]
    exact mix_local q j s (fun a _ => by simp [branch, fill_cons _ _ _ _ (show a++s ≠ [] by
      simp [hs]), h])
  · rename_i h
    rw [add_zero]
    exact mix_local q j s (fun a _ => by simp [branch, fill_cons _ _ _ _ (show a++s ≠ [] by
      simp [hs]), h])

/-- Correction terms for consuming zero, one or two units of capacity. -/
private def Action (U : ℤ → A F → A F) (a : F) (j : ℤ) (f : A F) (s : List Bool) : Prop :=
  U j (fill 0 f) s = fill 0 (U j f) s ∧
  U j (fill 1 f) s = fill 1 (U j f) s + a * fill 0 (U (j-1) f) s ∧
  U j (fill 2 f) s = fill 2 (U j f) s + a * fill 1 (U (j-1) f) s +
    a * (a-1) / 2 * fill 0 (U (j-2) f) s

private theorem mix_action (h₂ : (2 : F) ≠ 0) (q : ℕ) (j : ℤ) (f : A F)
    {s : List Bool} (hs : s ≠ []) :
    Action (mix q) ((j : F)-q-1) j f s := by
  induction q generalizing j f with
  | zero =>
    by_cases hj : j = 0
    · subst j; norm_num [Action, mix]
    by_cases h₁ : j = 1
    · subst j; norm_num [Action, mix]
    by_cases he : j = 2
    · subst j; norm_num [Action, mix]
    simp [Action, mix, hj, sub_ne_zero.mpr h₁, sub_ne_zero.mpr he]
  | succ q ih =>
    have ha (i : ℤ) (g : A F) := ih i g
    unfold Action at ha ⊢
    simp only [mix, Pi.sub_apply, fill_sub, mix_head _ _ _ _ _ hs, Bool.true_eq_false,
      and_self, and_true, and_false, Nat.zero_lt_succ,
      lt_self_iff_false, ↓reduceIte, add_zero, Nat.reduceSub, ha, Nat.cast_succ, Int.cast_sub, Int.cast_one]
    rw [show j-1-1 = j-2 by omega, show j-2-1 = j-1-2 by omega]
    refine ⟨trivial, by ring, ?_⟩
    field_simp
    ring

/-- Expand into the slots of w. False entries of w start filled.
At each initially vacant slot, a filled output advances the index. -/
private def expand (q : ℕ) : List Bool → ℤ → A F → A F
  | [], j, f => mix q j f
  | b :: w, j, f => fun
    | [] => 0
    | a :: s =>
      if b then expand q w (if a then j else j+1) f s
      else if a then 0 else expand q w j f s

private theorem expand_branch (q : ℕ) (a b : Bool) (w : List Bool) (j : ℤ) (f : A F) :
    branch (expand q (b::w) j f) a =
      if b then expand q w (if a then j else j+1) f
      else if a then 0 else expand q w j f := by
  cases a <;> cases b <;> rfl

private theorem expand_cons (q : ℕ) (a b : Bool) (w : List Bool) (j : ℤ) (f : A F)
    (s : List Bool) :
    expand q (b::w) j f (a::s) =
      if b then expand q w (if a then j else j+1) f s
      else if a then 0 else expand q w j f s := rfl

private theorem expand_action (h₂ : (2 : F) ≠ 0) (q : ℕ) (w : List Bool)
    (j : ℤ) (f : A F) {s : List Bool} (hs : w.length < s.length) :
    Action (expand q w) ((j : F)-q-1) j f s := by
  induction w generalizing s j with
  | nil => exact mix_action h₂ q j f (by intro h; simp [h] at hs)
  | cons b w ih =>
    cases s with
    | nil => simp at hs
    | cons a s =>
      have h : w.length < s.length := by simpa using hs
      have hn : s ≠ [] := by intro he; simp [he] at h
      have ha (i : ℤ) := ih i h
      unfold Action at ha ⊢
      cases a <;> cases b <;>
        simp only [fill_cons _ _ _ _ hn, expand_branch, Bool.true_eq_false, Bool.false_eq_true,
          and_self, and_true, and_false, Nat.zero_lt_succ, lt_self_iff_false, ↓reduceIte, add_zero,
          fill_zero, Pi.zero_apply, Nat.reduceSub, expand_cons, ha,
          show j+1-1 = j by omega, show j+1-2 = j-1 by omega, show j-1+1 = j by omega,
          show j-2+1 = j-1 by omega, Int.cast_add, Int.cast_one,
          true_and, mul_zero]
      constructor
      · ring
      · field_simp
        ring

private theorem expand_add (q : ℕ) (w : List Bool) (j : ℤ) (f g : A F) :
    expand q w j (f+g) = expand q w j f + expand q w j g := by
  induction w generalizing j with
  | nil => exact mix_add q j f g
  | cons b w ih =>
    funext s
    match s with
    | [] => simp [expand]
    | a :: s => cases a <;> cases b <;> simp [expand, ih]

private theorem expand_local (q : ℕ) (w : List Bool) (j : ℤ) {f g : A F} (s : List Bool)
    (he : ∀ t : List Bool, t.length+w.length = q+s.length → f t = g t) :
    expand q w j f s = expand q w j g s := by
  induction w generalizing j s with
  | nil => exact mix_local q j s (fun a ha => he _ (by simp [ha]))
  | cons b w ih =>
    cases s with
    | nil => rfl
    | cons a s =>
      rw [expand_cons, expand_cons]
      split_ifs <;> first | rfl | apply ih; intro t ht; apply he; simp; omega

/-! ## Move the common block one slot to the left per step -/

private def pad (q : ℕ) (w : List Bool) : ℕ → A F → A F
  | 0, f => expand q w 0 f
  | i+1, f => fun
    | [] => 0
    | b::s => pad q w i (branch f b) s

private theorem pad_branch (q i : ℕ) (w : List Bool) (f : A F) (b : Bool) :
    branch (pad q w (i+1) f) b = pad q w i (branch f b) := rfl

private theorem pad_add (q i : ℕ) (w : List Bool) (f g : A F) :
    pad q w i (f+g) = pad q w i f + pad q w i g := by
  induction i generalizing f g with
  | zero => exact expand_add q w 0 f g
  | succ i ih =>
    funext s
    cases s with
    | nil => simp [pad]
    | cons b s => exact congrFun (ih (branch f b) (branch g b)) s

private theorem pad_local (q i : ℕ) (w : List Bool) {f g : A F} (s : List Bool)
    (he : ∀ t : List Bool, t.length+w.length = q+s.length → f t = g t) :
    pad q w i f s = pad q w i g s := by
  induction i generalizing s f g with
  | zero => exact expand_local q w 0 s he
  | succ i ih =>
    cases s with
    | nil => rfl
    | cons b s =>
      apply ih (f := branch f b) (g := branch g b) s
      exact fun t ht => he (b::t) (by simp; omega)

variable {q : ℕ}

private theorem pad_fill (h₂ : (2 : F) ≠ 0) (hq : (q : F)+1 = 0) (f : A F)
    {c i : ℕ} (hc : c ≤ 2) (w : List Bool) {s : List Bool} (hs : i+w.length < s.length) :
    fill c (pad q w i f) s = pad q w i (fill c f) s := by
  induction i generalizing f c s with
  | zero =>
    have h := expand_action h₂ q w 0 f (s := s) (by omega)
    have e : ((0 : ℤ) : F) - q - 1 = 0 := by
      rw [Int.cast_zero, sub_sub, hq, sub_zero]
    rw [e] at h
    simp only [Action, zero_mul, zero_div, add_zero] at h
    interval_cases c
    · exact h.1.symm
    · exact h.2.1.symm
    · exact h.2.2.symm
  | succ i ih =>
    cases s with
    | nil => simp at hs
    | cons b s =>
      have ht : i+w.length < s.length := by simp at hs; omega
      have hn : s ≠ [] := by intro he; simp [he] at ht
      rw [fill_cons _ _ _ _ hn, pad_branch, pad_branch, ih _ hc ht,
        ih _ (show c-1 ≤ 2 by omega) ht]
      change _ = pad q w i (branch (fill c f) b) s
      split
      · rename_i h
        rw [← Pi.add_apply, ← pad_add]
        apply pad_local
        intro t ht'
        have hne : t ≠ [] := by intro e; simp [e] at ht'; omega
        rw [Pi.add_apply, branch, fill_cons f c b t hne, ite_eq_left h]
      · rename_i h
        rw [add_zero]
        apply pad_local
        intro t ht'
        have hne : t ≠ [] := by intro e; simp [e] at ht'; omega
        rw [branch, fill_cons f c b t hne, ite_eq_right h, add_zero]

private theorem tick_pad (h₂ : (2 : F) ≠ 0) (hq : (q : F)+1 = 0) (f : A F)
    {i : ℕ} (w : List Bool) (hi : i+w.length < k) :
    vec k (tick (pad q w (i+1) f)) = vec k (pad q w i (tick f)) := by
  apply (vec_congr _ _).mpr
  intro s hs
  have ht : i+w.length < s.length := by omega
  rw [tick, tick, pad_branch, pad_branch, pad_add, Pi.add_apply,
    pad_fill h₂ hq _ (by decide) _ ht, pad_fill h₂ hq _ (by decide) _ ht]
  rfl

private theorem path (h₂ : (2 : F) ≠ 0) (hq : (q : F)+1 = 0) (w : List Bool)
    {r : ℕ} (hr : 0 < r) (f : A F) (h : vec (r+q) f ᵥ* transferOver F (r+q) ^ r = 0) :
    vec (r+w.length) (pad q w r f) ᵥ* transferOver F (r+w.length) ^ r = 0 := by
  have it (i j : ℕ) (hij : i+j = r) :
      vec (r+w.length) (pad q w r f) ᵥ* transferOver F (r+w.length) ^ i =
        vec (r+w.length) (pad q w j (tick^[i] f)) := by
    induction i generalizing j with
    | zero => rw [show j = r by omega, pow_zero, vecMul_one]; rfl
    | succ i ih =>
      rw [pow_succ, ← vecMul_vecMul, ih (j+1) (by omega),
        ← vec_tick _ (by omega), tick_pad h₂ hq _ _ (by omega), Function.iterate_succ_apply']
  rw [it r 0 rfl]
  rw [← vec_ticks _ (by omega)] at h
  have e : vec (r+q) (tick^[r] f) = vec (r+q) (0 : A F) := h
  have h₀ : pad q w 0 (0 : A F) = 0 := by
    have h' := pad_add q 0 w (0 : A F) 0
    rw [add_zero] at h'
    exact (add_left_cancel (show pad q w 0 (0 : A F) + pad q w 0 (0 : A F) =
      pad q w 0 (0 : A F) + 0 by rw [add_zero]; exact h'.symm))
  funext a
  unfold vec
  rw [pad_local q 0 w (g := (0 : A F)) _ (fun t ht => (vec_congr _ _).mp e t (by
    rw [List.length_ofFn] at ht; omega)), h₀]
  rfl

/-! ## The distinguished coordinates of the kernel -/

private theorem mix_initial (j : ℤ) (f : A F) (c : F)
    (h : ∀ t : List Bool, t.length = q →
      f t = if t = List.replicate q true then c else 0) :
    mix q j f [] = if j = 0 then c else 0 := by
  induction q generalizing j f c with
  | zero =>
    have h₀ : f [] = c := by simpa using h [] rfl
    rw [mix]
    split <;> simp [h₀]
  | succ q ih =>
    have ha (t : List Bool) (ht : t.length = q) :
        branch f true t = if t = List.replicate q true then c else 0 := by
      simpa [branch, List.replicate_succ] using h (true::t) (by simp [ht])
    have hb (t : List Bool) (ht : t.length = q) :
        branch f false t = if t = List.replicate q true then 0 else 0 := by
      simpa [branch, List.replicate_succ] using h (false::t) (by simp [ht])
    rw [mix, Pi.sub_apply, ih _ _ _ ha, ih _ _ _ hb, ite_self, sub_zero]

private theorem expand_initial (f : A F) (c : F)
    (h : ∀ t : List Bool, t.length = q →
      f t = if t = List.replicate q true then c else 0) (w s : List Bool)
    (hs : s.length = w.length) (j : ℤ) (hj : 0 ≤ j) :
    expand q w j f s = if s = w ∧ j = 0 then c else 0 := by
  induction w generalizing j s with
  | nil =>
    have : s = [] := by simpa using hs
    subst s
    simp [expand, mix_initial j f c h]
  | cons b w ih =>
    cases s with
    | nil => simp at hs
    | cons a s =>
      have hl : s.length = w.length := by simpa using hs
      cases a <;> cases b <;>
        simp [expand_cons, ih s hl j hj, ih s hl (j+1) (by omega), show j+1 ≠ 0 by omega]

private theorem pad_prefix (q : ℕ) (w a s : List Bool) (f : A F) :
    pad q w a.length f (a++s) = expand q w 0 (fun u => f (a++u)) s := by
  induction a generalizing f with
  | nil => rfl
  | cons b a ih => exact ih (branch f b)

private theorem lists {a b u v : List Bool} (h : a.length = b.length) :
    a++u = b++v ↔ a = b ∧ u = v :=
  ⟨fun e => List.append_inj e h, by rintro ⟨rfl, rfl⟩; rfl⟩

private theorem as_state (s : List Bool) (hs : s.length = k) :
    ∃ v : State k, List.ofFn v = s := by
  subst k
  exact ⟨s.get, List.ofFn_get s⟩

private theorem split_list (s : List Bool) {m n : ℕ} (hs : s.length = m+n) :
    ∃ a u : List Bool, s = a++u ∧ a.length = m ∧ u.length = n := by
  refine ⟨s.take m, s.drop m, (List.take_append_drop m s).symm, ?_, ?_⟩ <;>
    simp [hs]

private theorem lift_basis (h₂ : (2 : F) ≠ 0) (hq : (q : F)+1 = 0) {r m : ℕ}
    (hr : (r+q+2)/2 ≤ r+2) (z : State (r+m)) :
    ∃ p : State (r+m+2) → F, p ᵥ* transferOver F (r+m+2) ^ (r+2) = 0 ∧
      ∀ v, p (prepend true (prepend false v)) = if v = z then 1 else 0 := by
  obtain ⟨b, w, hz, hb, hw⟩ := split_list (List.ofFn z) (m := r) (n := m) (List.length_ofFn)
  obtain ⟨u, hu⟩ := as_state (b ++ List.replicate q true) (k := r+q) (by simp [hb])
  obtain ⟨p, hp, he⟩ := Stable.kernel_basis F hr u
  obtain ⟨f, rfl⟩ := vec_surjective _ p
  have hf (s : List Bool) (hs : s.length = r+q) :
      f (true::false::s) = if s = b ++ List.replicate q true then 1 else 0 := by
    obtain ⟨v, rfl⟩ := as_state s hs
    simp only [← hu, List.ofFn_injective.eq_iff]
    simpa only [vec, list_prepend] using he v
  refine ⟨vec _ (pad q w (r+2) f), ?_, ?_⟩
  · rw [show r+m+2 = r+2+w.length by omega]
    apply path h₂ hq w (by omega)
    rwa [show r+2+q = r+q+2 by omega]
  · intro v
    obtain ⟨a, s, hv, ha, hs⟩ := split_list (List.ofFn v) (m := r) (n := m) (List.length_ofFn)
    have eh : v = z ↔ a = b ∧ s = w := by
      rw [← List.ofFn_injective.eq_iff, hv, hz, lists (ha.trans hb.symm)]
    let g := fun t => f (true::false::(a++t))
    have hg (t : List Bool) (ht : t.length = q) :
        g t = if t = List.replicate q true then (if a = b then 1 else 0) else 0 := by
      dsimp [g]
      rw [hf _ (by simp [ha, ht])]
      simp only [lists (ha.trans hb.symm)]
      split_ifs <;> grind
    rw [vec, list_prepend, list_prepend, hv]
    simp only [eh]
    change pad q w (r+2) f ((true::false::a)++s) = _
    rw [show r+2 = (true::false::a).length by simp [ha], pad_prefix]
    change expand q w 0 g s = _
    rw [expand_initial _ _ hg w s (hs.trans hw.symm) _ le_rfl]
    split_ifs <;> grind

/-- Transfer stabilization from a width with q common slots to any number
of common slots when q + 1 vanishes in the field. -/
theorem rank (F : Type*) [Field F] (h₂ : (2 : F) ≠ 0) (hq : (q : F)+1 = 0)
    {r k : ℕ} (hr : 2 ≤ r) (hq' : q ≤ r+1) (hk : 2 ≤ k) :
    (transferOver F k ^ r).rank = 3 * 2^(k-2) := by
  by_cases h : k/2 ≤ r
  · exact stable_rank F hk h
  obtain ⟨a, rfl⟩ : ∃ a, r = a+2 := ⟨r-2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = a+m+2 := ⟨k-(a+2), by omega⟩
  rw [Nat.add_sub_cancel]
  exact Stable.rank_of_basis F (lift_basis h₂ hq (by omega))

end ConjectureLab.ShiftedArraysTable.Common

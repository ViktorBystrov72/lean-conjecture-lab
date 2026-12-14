module

public import ConjectureLab.ShiftedArraysBinaryPairs

/-! # The first nonzero backward moment at odd widths modulo two

When the width is 2m+1, the extra backward steps reduce to two
computations in width three. We keep the integer count as the source
of the forward moments.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable.Binary
open Finset Window
open scoped Classical
variable {m k t : ℕ}

def single := red (Orbit.full Orbit.empty)
def both := red (Orbit.right Orbit.empty)

private def cube (mask : ℕ) : A
  | [a, b, c] =>
    if mask.testBit ((!a).toNat + 2*(!b).toNat + 4*(!c).toNat) then 1 else 0
  | _ => 0

private theorem width3 (p q : A) (h : ∀ a b c, p [a,b,c] = q [a,b,c]) :
    view 3 p = view 3 q := by
  apply view_eq.mpr
  rintro (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩) hs <;> simp at hs
  exact h _ _ _

private theorem width1 (p q : A) (h : ∀ a, p [a] = q [a]) : view 1 p = view 1 q := by
  apply view_eq.mpr
  rintro (_ | ⟨a, _ | ⟨_, _⟩⟩) hs <;> simp at hs
  exact h _

private theorem cube_form (p q : A) :
    form 3 p q =
      (p [false,false,false] * q [true,true,true] + p [false,false,true] * q [false,true,true] +
      (p [false,true,false] * q [true,false,true] + p [false,true,true] * q [false,false,true])) +
      (p [true,false,false] * q [true,true,false] + p [true,false,true] * q [false,true,false] +
      (p [true,true,false] * q [true,false,false] + p [true,true,true] * q [false,false,false])) := by
  simp only [form, view, Orbit.mirror_list, sum_states, Orbit.list_prepend]
  simp [Orbit.reflect]

private theorem small_table (h : A) (hh : h = single ∨ h = both) :
    ∃ a b c : A, view 3 (tick a) = view 3 (J 0 h) ∧
      view 3 (tick b) = view 3 a ∧ view 3 (tick c) = view 3 b ∧
      view 1 (R 0 b) = view 1 both ∧ form 3 a b = 1 := by
  -- Each mask has one bit per square-free monomial, indexed by its subset.
  rcases hh with rfl | rfl
  · refine ⟨cube 127, cube 194, cube 247, width3 _ _ ?_, width3 _ _ ?_,
      width3 _ _ ?_, width1 _ _ ?_, ?_⟩
    all_goals try rw [cube_form]
    all_goals decide +kernel
  · refine ⟨cube 104, cube 255, cube 14, width3 _ _ ?_, width3 _ _ ?_,
      width3 _ _ ?_, width1 _ _ ?_, ?_⟩
    all_goals try rw [cube_form]
    all_goals decide +kernel

private theorem small (h : A) (hh : h = single ∨ h = both) :
    image 3 (J 0 h) ∧ view 1 (R 0 (prev 3 (prev 3 (J 0 h)))) = view 1 both ∧
    tau 3 (prev 3 (J 0 h)) = 1 := by
  obtain ⟨a, b, c, ha, hb, hc, he, hf⟩ := small_table h hh
  have hi : image 3 (J 0 h) := ⟨a, ha⟩
  have h₁ := prev_eq (by decide) hi ⟨b, hb⟩ ha
  have h₂ := prev_eq (by decide) (prev_spec (by decide) hi).1 ⟨c, hc⟩ (hb.trans h₁.symm)
  refine ⟨hi, (R_congr (k := 1) (by decide) h₂).trans he, ?_⟩
  rw [tau_congr (by decide) h₁, tau_eq (by decide) hb, hf]

private theorem tau_both : tau 1 both = 1 := by
  have he : view 1 (tick single) = view 1 both := width1 _ _ (by decide +kernel)
  rw [tau_eq (by decide) he]
  simp only [form, view, Orbit.mirror_list, sum_states, Orbit.list_prepend]
  simp [Orbit.reflect, red, both, single, Orbit.full, Orbit.empty, Orbit.right]

/-- v m t is the (2m+t)-th preimage of the full state at width 2m+1. -/
def v (m t : ℕ) : A := (prev (2*m+1))^[t] ((J 0)^[m] single)

theorem v_initial (m : ℕ) : v m 0 = red (Orbit.back (2*m+1) (2*m)) := by
  rw [Orbit.back, ite_eq_left (by omega), Orbit.even, show 2*m/2 = m by omega,
    show 2*m+1-2*m = 1 by omega]
  change (J 0)^[m] single = red (Orbit.pair^[m] (Orbit.full Orbit.empty))
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact (red_insert 0 _).symm

theorem v_step (m t : ℕ) : v m (t+1) = prev (2*m+1) (v m t) :=
  Function.iterate_succ_apply' _ _ _

theorem v_image (hm : 1 ≤ m) (t : ℕ) : image (2*m+1) (v m t) := by
  have h (n : ℕ) (hn : 1 ≤ n) : image (2*n+1) ((J 0)^[n] single) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n = 0
      · subst n
        exact (small single (Or.inl rfl)).1
      rw [Function.iterate_succ_apply', show 2*(n+1)+1 = 2*n+1+2 by omega]
      exact J_image (by omega) (ih (by omega))
  exact (prev_iter (by omega) (h m hm) t).1

theorem v_tick (hm : 1 ≤ m) (t : ℕ) :
    view (2*m+1) (tick (v m (t+1))) = view (2*m+1) (v m t) := by
  rw [v_step]
  exact (prev_spec (by omega) (v_image hm t)).2

theorem v_J (hm : 1 ≤ m) (ht : t ≤ 2*m) :
    view (2*(m+1)+1) (v (m+1) t) = view (2*(m+1)+1) (J t (v m t)) := by
  induction t with
  | zero =>
    unfold v
    rw [Function.iterate_succ_apply']
    rfl
  | succ t ih =>
    rw [v_step, v_step]
    refine (prev_congr (by omega) (v_image (by omega) t) (ih (by omega))).trans ?_
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega]
    exact prev_J (by omega) (by omega) (v_image hm t)

theorem v_run (hm : 1 ≤ m) (ht : t ≤ 2*m) (n : ℕ) :
    view (2*(m+n)+1) (v (m+n) t) = view (2*(m+n)+1) ((J t)^[n] (v m t)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← add_assoc, Function.iterate_succ_apply']
    refine (v_J (m := m+n) (by omega) (by omega)).trans ?_
    rw [show 2*(m+n+1)+1 = 2*(m+n)+1+2 by omega]
    exact J_congr (by omega) ih

theorem v_pair (ht : t < m) :
    ∃ q, view (2*m+1) (v m t) = view (2*m+1) (J (2*m-2-t) q) := by
  let n := m-(t+1)
  have h : t+1+n = m := by unfold n; omega
  have hb : ∃ q, view (2*(t+1)+1) (v (t+1) t) = view (2*(t+1)+1) (J t q) := by
    by_cases hz : t = 0
    · subst t
      exact ⟨single, rfl⟩
    · exact ⟨v t t, v_J (by omega) (by omega)⟩
  obtain ⟨q, hq⟩ := hb
  have he := v_run (m := t+1) (t := t) (by omega) (by omega) n
  rw [h] at he
  have he' := J_many_congr (i := t) (by omega) hq n
  rw [show 2*(t+1)+1+2*n = 2*m+1 by omega,
    ← Function.iterate_succ_apply (J t) n q, last_J,
    show t+2*n = 2*m-2-t by omega] at he'
  exact ⟨_, he.trans he'⟩

theorem tau_zero (hm : 2 ≤ m) (ht : t < m) : tau (2*m+1) (v m t) = 0 := by
  rw [tau_eq (by omega) (v_tick (by omega) t)]
  obtain ⟨q, hq⟩ := v_pair ht
  obtain ⟨n, rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
  have he := v_J (m := n) (t := t+1) (by omega) (by omega)
  rw [form_congr hq he, form_symm, show 2*(n+1)+1 = 2*n+1+2 by omega,
      form_J (j := 2*(n+1)-2-t) (by omega), contract_same]
  simp [form, view]

private def h (b : ℕ) := (R 0)^[b] (v b (2*b))

private theorem reduced (b : ℕ) :
    view 3 ((R 0)^[b] (v (b+1) (2*b))) = view 3 (J 0 (h b)) := by
  by_cases hz : b = 0
  · subst b
    rfl
  have he := v_J (m := b) (t := 2*b) (by omega) le_rfl
  rw [show 2*(b+1)+1 = 3+2*b by omega] at he
  rw [R_many_congr (i := 0) (k := 3) (by decide) he, pull_J]
  rfl

private theorem shifted (b : ℕ) :
    view 3 ((R 1)^[b] (v (b+1) (2*b+1))) = view 3 (prev 3 (J 0 (h b))) := by
  have hp := v_image (m := b+1) (by omega) (2*b)
  rw [show 2*(b+1)+1 = 3+2*b by omega] at hp
  rw [v_step, show 2*(b+1)+1 = 3+2*b by omega]
  exact (slide (k := 3) (i := 0) (n := b) (by decide) hp).trans
    (prev_congr (by decide) (R_many_image (by decide) hp) (reduced b))

private theorem h_step (b : ℕ) :
    view 1 (h (b+1)) = view 1 (R 0 (prev 3 (prev 3 (J 0 (h b))))) := by
  have hp := v_image (m := b+1) (by omega) (2*b+1)
  rw [show 2*(b+1)+1 = 3+2*b by omega] at hp
  rw [h, pull_R, show 2*(b+1) = 2*b+1+1 by omega, v_step,
    show 2*(b+1)+1 = 3+2*b by omega]
  exact R_congr (k := 1) (i := 0) (by decide)
    ((slide (k := 3) (i := 1) (n := b) (by decide) hp).trans
      (prev_congr (by decide) (R_many_image (by decide) hp) (shifted b)))

private theorem small_h (b : ℕ) :
    view 1 (h (b+1)) = view 1 both ∧ tau 3 (prev 3 (J 0 (h b))) = 1 := by
  induction b with
  | zero =>
    have hs := small single (Or.inl rfl)
    exact ⟨(h_step 0).trans hs.2.1, hs.2.2⟩
  | succ b ih =>
    have hs := small both (Or.inr rfl)
    have hj := J_congr (i := 0) (by decide) ih.1
    have he := prev_congr (by decide) hs.1 hj.symm
    have hf := prev_congr (by decide) (prev_spec (by decide) hs.1).1 he
    refine ⟨(h_step _).trans ((R_congr (k := 1) (by decide) hf.symm).trans hs.2.1), ?_⟩
    exact (tau_congr (by decide) he.symm).trans hs.2.2

/-- The two possible final widths are one and three. -/
theorem tau_one (hm : 2 ≤ m) : tau (2*m+1) (v m m) = 1 := by
  let b := m/2
  let c := m%2
  have hbc : b+c+b = m := by unfold b c; omega
  have he := v_run (m := b+c) (t := m) (by omega) (by omega) b
  rw [hbc, show 2*m+1 = 2*c+1+4*b by omega] at he
  have hp := v_image (m := b+c) (by omega) m
  rw [show 2*(b+c)+1 = 2*c+1+2*b by omega] at hp
  rw [show 2*m+1 = 2*c+1+4*b by omega, tau_congr (by omega) he]
  have hr := tau_run c b hp
  rw [show c+2*b = m by omega] at hr
  rw [hr]
  rcases show c = 0 ∨ c = 1 by unfold c; omega with hc | hc
  · rw [hc, Nat.add_zero, show m = 2*b by omega]
    change tau 1 (h b) = 1
    obtain ⟨d, hd⟩ : ∃ d, b = d+1 := ⟨b-1, by omega⟩
    rw [hd, tau_congr (by decide) (small_h d).1, tau_both]
  · rw [hc, show m = 2*b+1 by omega]
    exact (tau_congr (by decide) (shifted b)).trans (small_h b).2

/-- The new origin precedes the integer moments by 2m+2 places. -/
def seq (m n : ℕ) : F := form (2*m+1) (v m m) (tick^[n] (v m (m+1)))

theorem seq_zero (hm : 2 ≤ m) : seq m 0 = 1 := by
  have h := tau_one hm
  rwa [tau_eq (by omega) (v_tick (by omega) m)] at h

private theorem v_steps (hm : 1 ≤ m) (s n : ℕ) :
    view (2*m+1) (tick^[s] (v m (n+s))) = view (2*m+1) (v m n) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply, ← add_assoc]
    exact (ticks_congr (by omega) (v_tick hm (n+s)) s).trans ih

private theorem seq_even (hm : 2 ≤ m) (ht : 1 ≤ t) (ht' : t ≤ m) :
    seq m (2*t) = 0 := by
  have h₁ := v_steps (m := m) (by omega) t (m-t)
  have h₂ := v_steps (m := m) (by omega) t (m-t+1)
  rw [show m-t+t = m by omega] at h₁
  rw [show m-t+1+t = m+1 by omega] at h₂
  have hz := tau_zero hm (show m-t < m by omega)
  rw [tau_eq (by omega) (v_tick (by omega) (m-t))] at hz
  rw [seq, two_mul t, Function.iterate_add_apply, ← shift (by omega), form_congr h₁ h₂, hz]

private theorem seq_odd (hm : 2 ≤ m) (t : ℕ) : seq m (2*t+1) = 0 := by
  rw [seq, two_mul t, Function.iterate_add_apply _ _ 1, Function.iterate_one,
    Function.iterate_add_apply, ← shift (by omega)]
  rw [form_congr rfl (ticks_congr (by omega) (v_tick (m := m) (by omega) m) t)]
  exact alternating (by omega) _

private theorem red_steps (n : ℕ) (p : Orbit.V) :
    tick^[n] (red p) = red (Orbit.step^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, tick_red]

theorem seq_moment (hm : 1 ≤ m) (n : ℕ) :
    seq m (n + (2*m+2)) = (Orbit.moment (2*m+1) n : F) := by
  have h₁ := v_steps (m := m) hm m 0
  have h₂ := v_steps (m := m) hm (m+1) 0
  rw [Nat.zero_add, v_initial] at h₁ h₂
  have ht := tick_congr (by omega) h₁
  have hb := Orbit.step_back (k := 2*m+1) (i := 2*m-1) (by omega)
  rw [show 2*m-1+1 = 2*m by omega] at hb
  rw [tick_red, hb] at ht
  rw [seq, show n+(2*m+2) = m+1+(n+(m+1)) by omega,
      Function.iterate_add_apply tick (m+1), Function.iterate_add_apply tick n, ← shift (by omega),
      Function.iterate_succ_apply' tick m, form_congr ht (ticks_congr (by omega) h₂ n),
      red_steps, form_red, Orbit.moment, show 2*m+1-2 = 2*m-1 by omega,
      show 2*m+1-1 = 2*m by omega]

theorem seq_vanish (hm : 2 ≤ m) {n : ℕ} (hn : 0 < n) (hn' : n < 4*(2*m+1)-2) :
    seq m n = 0 := by
  by_cases hl : n < 2*m+2
  · rcases show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega with h | h
    · rw [h]
      exact seq_even hm (by omega) (by omega)
    · rw [h, seq_odd hm]
  obtain ⟨r, rfl⟩ : ∃ r, n = r+(2*m+2) := ⟨n-(2*m+2), by omega⟩
  rw [seq_moment (by omega)]
  by_cases hr : r = 0
  · rw [hr, Orbit.moment_zero (by omega), ite_eq_right (by omega),
      Int.cast_pow, Int.cast_ofNat, show (2 : F) = 0 by decide, zero_pow (by omega)]
  · rw [Orbit.moment_vanish (by omega) (by omega) (by omega), Int.cast_zero]

theorem seq_count (hm : 2 ≤ m) (n : ℕ) :
    seq m (n+(4*(2*m+1)-2)) = (count n (2*m+1) : F) := by
  rw [show n+(4*(2*m+1)-2) = n+3*(2*m+1-1)+(2*m+2) by omega,
    seq_moment (by omega), Orbit.moment_count (by omega), Int.cast_natCast]

end ConjectureLab.ShiftedArraysTable.Binary

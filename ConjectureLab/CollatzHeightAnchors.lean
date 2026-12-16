module

public import ConjectureLab.CollatzHeightFour
import Mathlib.Tactic.Positivity

/-!
# What two finite searches at a minimum would certify

The explicit hypothesis AnchorCheck is the target of the independent
integer search. The reductions to that hypothesis, including the clocks
in ordinary time, are proofs. They do not assume a cycle.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Contacts Finset

variable {Y T : ℕ → ℕ} {m x a d i b u : ℕ}

/-- Minimum at one endpoint of 47 short transitions. Only the indicated
finite prefix matters, even though the odd sequence is defined for all i. -/
def AnchorCheck : Prop :=
  ∀ Y T : ℕ → ℕ, Run Y T → Quick T → ∀ a : ℕ, (a = 0 ∨ a = 47) →
    (∀ i < 48, 2^71 ≤ Y i ∧ Y i < 2^77 ∧ Y a ≤ Y i ∧ Y i ≤ 4*Y a) →
    ReachesOne step (Y a)

private theorem floor_odd (v : Verified m) (r : Run Y T) (f : ¬ReachesOne step (Y 0))
    (i : ℕ) : m ≤ Y i := by
  rw [← (r.follow i).1]
  exact v.high (by have := r.odd 0; omega) f _ _ le_rfl

private theorem no_anchor (h : AnchorCheck) (v : Verified m) (p : 2^71 ≤ m) (w : m < 2^75)
    (r : Run Y T) (f : ¬ReachesOne step (Y 0)) (edge : a = 0 ∨ a = 47)
    (low : ∀ i < 48, Y a ≤ Y i ∧ Y i ≤ 4*m) : False := by
  have q : Quick T := by
    apply v.quick r f
    intro i l
    exact ⟨floor_odd v r f _,by have := (low i l).2; omega⟩
  have z := (later (by have := r.odd 0; omega) f (T a+a)).2
  rw [(r.follow a).1] at z
  apply z
  apply h Y T r q a edge
  intro i l
  obtain ⟨e,g⟩ := low i l
  have := floor_odd v r f a
  omega

/-- In a window of 94 observations the minimum has at least 47 edges
on its left or on its right. -/
theorem Verified.anchored (v : Verified m) (h : AnchorCheck) (p : 2^71 ≤ m) (w : m < 2^75)
    (r : Run Y T) (f : ¬ReachesOne step (Y 0)) :
    ∃ i ≤ 93, 4*m < Y i := by
  by_contra! e
  obtain ⟨k,l,s⟩ := exists_min_image (range 94) Y ⟨0,by simp⟩
  have t := mem_range.mp l
  let j := k-47
  let a := if k < 47 then 0 else 47
  let start := if k < 47 then k else j
  have q : start+a=k := by unfold start a j; split <;> omega
  have z : ¬ReachesOne step (Y (start+0)) := by
    rw [add_zero,← (r.follow start).1]
    exact (later (by have := r.odd 0; omega) f _).2
  apply no_anchor h v p w (r.shift start) z (a:=a) (by unfold a; split <;> simp)
  intro i u
  have g : start+i < 94 := by unfold start j; split <;> omega
  simp only [q]
  exact ⟨s _ (mem_range.mpr g),e _ (by omega)⟩

/-- Transfer an upper bound on odd transitions to a bound on divisions. -/
private theorem divisions (r : Run Y T) (l : i ≤ d) (s : d ≤ 93)
    (high : ∀ j, 2^71 ≤ Y j) (low : Y 0 ≤ b*m) (up : 4*m < Y i)
    (test : (10^15+d)*3^d*b ≤ 10^15*2^u*4) : T i < u := by
  by_contra! g
  have f := (r.window (l.trans s) (fun j _ => high j)).2
  apply (lt_irrefl (10^15*2^u*(4*m)))
  calc
    _ < 10^15*2^u*Y i := Nat.mul_lt_mul_of_pos_left up (by positivity)
    _ ≤ 10^15*2^(T i)*Y i := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) g))
    _ ≤ (10^15+i)*3^i*Y 0 := f
    _ ≤ (10^15+d)*3^d*(b*m) := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.add_le_add_left l _) (Nat.pow_le_pow_right (by decide) l)) low
    _ = (10^15+d)*3^d*b*m := (Nat.mul_assoc _ _ _).symm
    _ ≤ 10^15*2^u*4*m := Nat.mul_le_mul_right _ test
    _ = _ := Nat.mul_assoc _ _ _

/-- From any odd observation, an even value above 12m appears in 241 steps. -/
theorem Verified.odd_peak (v : Verified m) (h : AnchorCheck) (p : 2^71 ≤ m) (w : m < 2^75)
    (o : x%2 = 1) (f : ¬ReachesOne step x) :
    ∃ k ≤ 241, 12*m < orbit step k x := by
  obtain ⟨Y,T,r,rfl⟩ := run_exists o
  have a : ∃ i ≤ 93, T i ≤ 147 ∧ 4*m < Y i := by
    rcases lt_or_ge (4*m) (Y 0) with u|u
    · exact ⟨0,by decide,by rw [r.zero]; decide,u⟩
    obtain ⟨i,l,g⟩ := v.anchored h p w r f
    have z := divisions r l le_rfl (fun j => p.trans (floor_odd v r f j)) u g
      (by decide : (10^15+93)*3^93*4 ≤ 10^15*2^148*4)
    exact ⟨i,l,by omega,g⟩
  obtain ⟨i,l,z,g⟩ := a
  refine ⟨T i+i+1,by omega,?_⟩
  rw [travel,(r.follow i).1]
  change 12*m < step (Y i)
  rw [step,ite_eq_right (by rw [r.odd]; decide)]
  omega

private theorem first_odd (v : Verified m) (p : 2^71 ≤ m) (u : 0 < x)
    (f : ¬ReachesOne step x) (l : x ≤ 12*m) :
    ∃ k ≤ 3, (orbit step k x)%2 = 1 := by
  have z := v.high u f 4 4 le_rfl
  by_contra! a
  have even (j : ℕ) (h : j ≤ 3) : orbit step (j+1) x = orbit step j x / 2 := by
    rw [travel]
    change step (orbit step j x) = _
    rw [step,ite_eq_left (by have := a j h; omega)]
  have e₁ : orbit step 1 x = x/2 := even 0 (by decide)
  have e₂ : orbit step 2 x = orbit step 1 x/2 := even 1 (by decide)
  have e₃ : orbit step 3 x = orbit step 2 x/2 := even 2 (by decide)
  have e₄ : orbit step 4 x = orbit step 3 x/2 := even 3 (by decide)
  omega

/-- This form includes even starts, with time measured from any later position. -/
theorem Verified.repeated_peaks (v : Verified m) (h : AnchorCheck) (p : 2^71 ≤ m)
    (w : m < 2^75) (u : 0 < x) (f : ¬ReachesOne step x) (s : ℕ) :
    ∃ i, s ≤ i ∧ i ≤ s+244 ∧ 12*m < orbit step i x := by
  obtain ⟨a,g⟩ := later u f s
  rcases lt_or_ge (12*m) (orbit step s x) with l|l
  · exact ⟨s,le_rfl,by omega,l⟩
  obtain ⟨k,b,o⟩ := first_odd v p a g l
  obtain ⟨j,t,r⟩ := v.odd_peak h p w o (later a g k).2
  exact ⟨s+(k+j),by omega,by omega,by rw [travel s,travel k]; exact r⟩

/-- A least counterexample is the minimum already at time zero. -/
theorem least_crossing (f : LeastMiss x) (h : AnchorCheck) (p : 2^71 ≤ x) (w : x < 2^75) :
    ∃ k ≤ 119, let y := orbit step k x
               y%6 = 5 ∧ 4*x < y ∧ y < 6*x ∧ 12*x < orbit step (k+1) x := by
  obtain ⟨Y,T,r,e⟩ := run_exists (show x%2 = 1 by have := (least_profile f).1; omega)
  have v := least_verified f
  have u : ¬ReachesOne step (Y 0) := by rw [e]; exact f.miss
  have a : ∃ i ≤ 47, 4*x < Y i := by
    by_contra! z
    exact no_anchor h v p w r u (a:=0) (Or.inl rfl) fun i l =>
      ⟨by rw [e]; exact floor_odd v r u _, z i (by omega)⟩
  classical
  let i := Nat.find a
  have l : i ≤ 47 := (Nat.find_spec a).1
  have y : 4*x < Y i := (Nat.find_spec a).2
  have z : T i < 73 := divisions r l (by decide) (fun j => p.trans (floor_odd v r u j))
    (by rw [e,one_mul]) y (b:=1) (by decide)
  have t : 0 < i := by by_contra! c; rw [Nat.eq_zero_of_le_zero c,e] at y; omega
  let j := i-1
  have b : j < i := by unfold j; omega
  have low : Y j ≤ 4*x := by
    by_contra! q
    exact Nat.find_min a b ⟨by omega,q⟩
  have g := r.edge j
  rw [show j+1=i by omega] at g
  have gap := r.inc b
  have small : T i-T j = 1 := by
    by_contra! q
    have := Nat.mul_le_mul_right (Y i)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ T i-T j))
    omega
  rw [small,pow_one] at g
  have := r.odd i
  refine ⟨T i+i,by omega,?_⟩
  rw [travel (T i+i) 1,← e,(r.follow i).1,e]
  change Y i%6 = 5 ∧ 4*x < Y i ∧ Y i < 6*x ∧ 12*x < step (Y i)
  rw [step,ite_eq_right (by omega)]
  omega

end ConjectureLab.Collatz.Returns

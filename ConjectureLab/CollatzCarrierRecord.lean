module

public import ConjectureLab.CollatzCarrierBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First actual visit to the sparse set of starts

A positive tilted crossing within the allotted length cannot skip a
failure. This makes the first visit a record on the full trajectory.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Carrier

open Finset Real
noncomputable section

variable {x i j n t a : ℕ} {rate : Rate}

/-- The first membership time, in shortcut steps. -/
structure Hit (x a : ℕ) (rate : Rate := original) : Prop where
  pos : 0 < x
  stop : Member (orbit shortcut a x) rate
  earlier : ∀ i < a, Pass (orbit shortcut i x) rate

theorem Hit.unique (h : Hit x a rate) (w : Hit x t rate) : a = t := by
  rcases lt_trichotomy a t with q|q|q
  · exact (h.stop.2 (w.earlier _ q)).elim
  · exact q
  exact (w.stop.2 (h.earlier _ q)).elim

theorem max_tilt (x n : ℕ) : ∃ t ≤ n, ∀ i ≤ n, tilt x i ≤ tilt x t := by
  obtain ⟨t,u,v⟩ := exists_max_image (range (n+1)) (tilt x) (by simp)
  exact ⟨t,Nat.le_of_lt_succ (mem_range.mp u),fun i h => v i (mem_range.mpr (by omega))⟩

theorem pass_tail (p : 0 < x) (f : Fits x (i+j) rate)
    (r : 0 < tilt x (i+j+1)) (u : tilt x i ≤ 0) :
    Pass (orbit shortcut i x) rate := by
  rw [add_assoc,tilt_add] at r
  refine Or.inr ⟨j,by linarith only [r,u],?_⟩
  unfold Fits at f ⊢
  rw [Nat.cast_add] at f
  have d : log x ≤ log (orbit shortcut i x) + i * log 2 / 100000 := by
    linarith only [lower p i,u]
  have z := mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) rate.num)
  linarith only [z,f,rate.stride i,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) log_two_pos.le]

theorem Hit.record (h : Hit x a rate) : Record x a := by
  obtain ⟨t,b,m⟩ := max_tilt x a
  rcases b.eq_or_lt with e|l
  · subst t; exact m
  exfalso
  rcases h.earlier t l with even|⟨j,r,f⟩
  · have z := m (t+1) (by omega)
    rw [tilt_add] at z
    linarith only [z,pass_even even]
  have y : a ≤ t+j := by
    by_contra! d
    have z := m (t+(j+1)) (by omega)
    rw [tilt_add] at z
    linarith only [z,r]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le b
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
  have z := m (t+i) (le_refl _)
  rw [tilt_add] at z
  apply h.stop.2
  rw [shortcut_orbit_add]
  exact pass_tail (shortcut_positive h.pos t) f r (by linarith only [z])

theorem Hit.le (h : Hit x a rate) : orbit shortcut a x ≤ x := by
  rcases Nat.eq_zero_or_pos a with q|q
  · subst a; exact le_refl _
  exact (h.record.drops h.pos h.earlier q).le

theorem Hit.lt (h : Hit x a rate) (l : i < a) :
    orbit shortcut a x < orbit shortcut i x :=
  h.record.floor h.pos h.earlier l

theorem small_halves (p : 0 < x) (q : x ≤ cutoff)
    (h : ∀ i < n, Pass (orbit shortcut i x) rate) : 2^n ≤ x := by
  induction n generalizing x with
  | zero => rw [pow_zero]; omega
  | succ n ih =>
    have e : x%2 = 0 := by
      rcases h 0 (by omega) with a|⟨j,_,f⟩
      · exact a
      exact (q.not_gt (above_cutoff p f)).elim
    have w : 2 * shortcut x = x := by rw [shortcut,ite_eq_left e]; omega
    have l := ih (x:=shortcut x) (by omega) (by omega) (fun i a => h (i+1) (by omega))
    rw [pow_succ]
    omega

theorem long_record (p : 0 < x) (b : x < 2^n)
    (h : ∀ i ≤ 100005*n+1, Pass (orbit shortcut i x) rate) :
    ∃ t ≤ 100005*n+1, orbit shortcut t x < cutoff := by
  obtain ⟨t,u,m⟩ := max_tilt x (100005*n+1)
  have a : Record x t := fun i l => m i (l.trans u)
  have r : orbit shortcut t x ≤ x := by
    rcases Nat.eq_zero_or_pos t with e|e
    · subst t; exact le_refl _
    exact (a.drops p (fun i v => h i (by omega)) e).le
  refine ⟨t,u,a.small b ?_⟩
  by_contra! w
  rcases h t u with e|⟨j,l,f⟩
  · have z := m (t+1) (by omega)
    rw [tilt_add] at z
    linarith only [z,pass_even e]
  have k := fits_length (shortcut_positive p t) (r.trans_lt b) f
  have z := m (t+(j+1)) (by omega)
  rw [tilt_add] at z
  linarith only [z,l]

theorem exists_hit (p : 0 < x) (b : x < 2^n) (rate : Rate := original) :
    ∃ a < 100010*n+32, Hit x a rate := by
  classical
  have e : ∃ i, i < 100010*n+32 ∧ ¬Pass (orbit shortcut i x) rate := by
    by_contra! h
    obtain ⟨t,u,v⟩ := long_record (rate := rate) p b (fun i g => h i (by omega))
    have q := small_halves (rate := rate) (n:=20) (shortcut_positive p t) v.le (by
      intro i l
      rw [← shortcut_orbit_add]
      exact h _ (by omega))
    exact v.not_ge q
  obtain ⟨l,s⟩ := Nat.find_spec e
  refine ⟨Nat.find e,l,p,⟨shortcut_positive p _,s⟩,?_⟩
  intro i u
  by_contra f
  exact Nat.find_min e u ⟨by omega,f⟩

theorem Hit.bound (h : Hit x a rate) (b : x < 2^n) : a < 100010*n+32 := by
  obtain ⟨i,r,q⟩ := exists_hit h.pos b rate
  rwa [h.unique q]

end
end ConjectureLab.Collatz.Carrier

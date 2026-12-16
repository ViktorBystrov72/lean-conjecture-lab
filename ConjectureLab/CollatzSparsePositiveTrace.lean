module

public import ConjectureLab.CollatzSparsePositiveSize
import Mathlib.Tactic.Positivity

/-!
# Bounds at the actual calls of the arithmetic decoder

A visit records the number of completed jumps, the current odd
state and the two elapsed clocks after removing the initial binary
shift. Every visit before the fuel runs out or the state becomes 1
has a next visit. The estimates apply on either outcome.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {x y z t d b a i k n : ℕ}

theorem ones_piece (first : 2^a ∣ x+1) : Piece x a 0 := by
  induction a with
  | zero => exact .empty
  | succ a ih =>
    have lead := (pow_dvd_pow 2 (Nat.le_succ a)).trans first
    refine .odd (ih lead) ?_
    obtain ⟨q,eq⟩ := first
    have u := shortcut_odd_run lead
    rw [eq,pow_succ,mul_assoc,mul_left_comm (3^a)] at u
    have v := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) u
    rw [mul_left_comm (3^a)] at v
    omega

theorem zeros_piece (front : Piece x a 0) (eq : orbit shortcut a x=2^b*y) :
    Piece x a b := by
  induction b generalizing y with
  | zero => exact front
  | succ b ih =>
    rw [pow_succ,mul_assoc] at eq
    refine .even (ih eq) ?_
    rw [shortcut_orbit_add,eq,(Partners.halves b (2*y)).1]
    omega

theorem peak (e : PrefixRuns.Block x a b y) : orbit shortcut a x=2^b*y := by
  obtain ⟨q,first,last⟩ := e.share
  have h := shortcut_odd_run (show 2^a ∣ x+1 from ⟨q,first⟩)
  rw [first,mul_left_comm (3^a),← last] at h
  exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h)

theorem piece_of_block (e : PrefixRuns.Block x a b y) : Piece x a b := by
  obtain ⟨q,first,_⟩ := e.share
  exact zeros_piece (ones_piece ⟨q,first⟩) (peak e)

/-- Reach a scan state after exactly i completed jumps. -/
inductive Visit (x : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | start : Visit x 0 x 0 0
  | more {i y t d : ℕ} (front : Visit x i y t d) (live : y ≠ 1) :
      Visit x (i+1) (jump y).next (t+((jump y).ones+(jump y).zeros)) (d+(jump y).ones)

namespace Visit

theorem through (x k : ℕ) :
    ∃ i y t d, i ≤ k ∧ Visit x i y t d ∧ (i=k ∨ y=1) := by
  induction k with
  | zero => exact ⟨0,x,0,0,le_rfl,.start,Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨i,y,t,d,le,f,h⟩ := ih
    by_cases hit : y=1
    · exact ⟨i,y,t,d,by omega,f,Or.inr hit⟩
    exact ⟨_,_,_,_,Nat.succ_le_succ le,.more f hit,Or.inl (by omega)⟩

theorem resume (v : Visit x i y t d) (j s r : ℕ) :
    scan (i+j) x s r = scan j y (s+t) (r+d) := by
  induction v generalizing j with
  | start => simp
  | @more i y t d front live ih =>
    rw [show i+1+j=i+(j+1) by omega,ih,scan,ite_eq_right live]
    simp only [add_assoc]

theorem path (v : Visit x i y t d) (o : x%2=1) :
    orbit shortcut t x=y ∧ oddSteps t x=d ∧ y%2=1 ∧
      ∃ g, Path i g x t ∧ (0 < i → 0 < g) := by
  induction v with
  | start => exact ⟨rfl,rfl,o,0,.nil _ _,by omega⟩
  | @more i y t d front live ih =>
    obtain ⟨state,odds,oy,g,path,link⟩ := ih
    obtain ⟨e,oz⟩ := jump_spec oy live
    have f := piece_of_block e
    rw [shortcut_orbit_add,oddSteps_add,state,odds]
    exact ⟨e.end_eq,by rw [f.odds],oz,_,.step path link (by rw [state]; exact f),
      fun _ => e.zeros⟩

theorem sizes (v : Visit x i y t d) (input : IntervalInput)
    (o : x%2=1) (size : x < 2^n) (few : i ≤ k) :
    y < 2^budget n k ∧ d+n ≤ budget n k ∧ t+n < 2*budget n k ∧
      t+d+2*n < 3*budget n k := by
  obtain ⟨rfl,rfl,_,g,path,_⟩ := v.path o
  have px : 0 < x := by omega
  exact ⟨path.state_size input px size few le_rfl,
    path.bounded input px size few,path.time_size input px size few⟩

theorem product (v : Visit x i y t d) (input : IntervalInput)
    (o : x%2=1) (size : x < 2^n) (few : i < k) (live : y≠1) :
    powerThree (trailing (y+1))*oddPart (y+1) ≤ 2^budget n k := by
  obtain ⟨state,_,oy,_⟩ := v.path o
  obtain ⟨e,_⟩ := jump_spec oy live
  obtain ⟨_,_,_,g,path,_⟩ := (v.more live).path o
  have small := path.state_size input (by omega) size few
    (j:=t+(jump y).ones) (by omega)
  rw [shortcut_orbit_add,state,peak e] at small
  have f := shortcut_odd_run (show 2^trailing (y+1) ∣ y+1 from
    ⟨_,(split_spec (Nat.succ_pos y)).1⟩)
  have g := f.trans (congrArg (fun v => 3^trailing (y+1)*v)
    (split_spec (show 0 < y+1 by omega)).1)
  rw [mul_left_comm (3^trailing (y+1))] at g
  have u := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) g
  change orbit shortcut (jump y).ones y+1 = _ at u
  rw [peak e] at u
  rw [powerThree_eq,← u]
  exact small

end Visit

theorem initial (px : 0 < x) (size : x < 2^n) :
    oddPart x < 2^n ∧ oddPart x%2=1 ∧ trailing x < n := by
  obtain ⟨eq,o⟩ := split_spec px
  have e := (Nat.le_mul_of_pos_right (2^trailing x)
    (show 0 < oddPart x by omega)).trans_lt (lt_of_eq_of_lt eq.symm size)
  exact ⟨(Nat.shiftRight_le _ _).trans_lt size,o,
    (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp e⟩

theorem call_sizes (input : IntervalInput) (px : 0 < x) (size : x < 2^n)
    (v : Visit (oddPart x) i y t d) (few : i ≤ k) :
    y < 2^budget n k ∧ d+n ≤ budget n k ∧ trailing x+t < 2*budget n k ∧
      trailing x+t+d < 3*budget n k ∧
      (i<k → y≠1 → powerThree (trailing (y+1))*oddPart (y+1) ≤ 2^budget n k) := by
  obtain ⟨sx,o,le⟩ := initial px size
  obtain ⟨value,dlim,tlim,sum⟩ := v.sizes input o sx few
  exact ⟨value,dlim,by omega,by omega,fun lt live => v.product input o sx lt live⟩

theorem decode_at (px : 0 < x) (v : Visit (oddPart x) i y t d) (few : i ≤ k) :
    decode k x = scan (k-i) y (trailing x+t) d := by
  rw [decode,ite_eq_right px.ne']
  have h := v.resume (k-i) (trailing x) 0
  rw [Nat.add_sub_of_le few,Nat.zero_add] at h
  exact h

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive

module

public import ConjectureLab.CollatzSparseWindowChains
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clock transfer on odd predecessor chains

The normalization removes all powers of 3 from the source plus
one and compensates with powers of 2. It preserves the suffix
after the first pair. The bounded decoder gains exactly two
ordinary steps per such power, also preserving failure.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive
namespace TwoRuns

section

variable {n a b c x y z L k h i j D t s : ℕ}

theorem shift_scan (i x s t h : ℕ) :
    Positive.scan i x (s+h) (t+h) =
      (Positive.scan i x s t).map (fun p => (p.1+h,p.2+h)) := by
  induction i generalizing x s t with
  | zero =>
    by_cases e : x=1 <;> simp [Positive.scan,e]
  | succ i ih =>
    by_cases e : x=1
    · simp [Positive.scan,e]
    rw [Positive.scan,Positive.scan,ite_eq_right e,ite_eq_right e]
    dsimp only
    rw [add_right_comm s h,add_right_comm t h,ih]

theorem odd_decode (odd : x%2=1) (i : ℕ) :
    decode i x=Positive.scan i x 0 0 := by
  have zero := (split_eq (x:=x) (y:=x) (a:=0) (by simp) odd).1
  simp only [decode,ite_eq_right (show x≠0 by omega),zero,Nat.shiftRight_zero]

theorem Excess.relation (e : Excess n k x a c) (f : Excess n k y (a+h) c)
    (eq : 2^h*(x+1)=3^h*(y+1)) :
    orbit shortcut (a+h+c) y=orbit shortcut (a+c) x := by
  have w := f.run.formula
  rw [pow_add,pow_add,mul_assoc (3^a),← eq,mul_left_comm (3^a),← e.run.formula] at w
  rw [mul_comm (2^a) (2^h),mul_assoc] at w
  have r := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) w
  have v := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) r
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_right_cancel v)

theorem Excess.decode_shift (e : Excess n k x a c) (f : Excess n k y (a+h) c)
    (eq : 2^h*(x+1)=3^h*(y+1)) (i : ℕ) :
    decode i y=(decode i x).map (fun p => (p.1+h,p.2+h)) := by
  rcases Nat.eq_zero_or_pos h with rfl|hp
  · simp only [pow_zero,one_mul,add_left_inj] at eq
    subst y
    simp
  have live : x ≠ 1 := by
    intro one
    have p : ¬3 ∣ x+1 := by rw [one]; decide
    have d : 3 ∣ 2^h*(x+1) := by
      rw [eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self 3 hp.ne') _
    exact p (((by decide : Nat.Coprime 3 2).pow_right h).dvd_of_dvd_mul_left d)
  have next : y ≠ 1 := by
    have v := (pow_dvd_pow 2 (show 2 ≤ a+h by have := e.bits.1; omega)).trans f.run.divides
    intro bad
    rw [bad] at v
    exact (by decide : ¬(2:ℕ)^2 ∣ 1+1) v
  rw [odd_decode f.source_odd,odd_decode e.source_odd]
  cases i with
  | zero => simp [Positive.scan,live,next]
  | succ i =>
    rw [Positive.scan,Positive.scan,ite_eq_right next,ite_eq_right live,e.jump_eq,f.jump_eq,
      e.relation f eq]
    simp only [zero_add]
    rw [add_right_comm a h,shift_scan]

theorem Excess.clock_shift (e : Excess n k x a c) (f : Excess n k y (a+h) c)
    (eq : 2^h*(x+1)=3^h*(y+1)) (i : ℕ) :
    firstTime i y=(firstTime i x).map (fun D => D+2*h) := by
  unfold firstTime
  rw [e.decode_shift f eq]
  cases decode i x with
  | none => rfl
  | some p =>
    simp only [Option.map_some,Option.some.injEq]
    omega

theorem Excess.arrival (e : Excess n k x a c) (f : Excess n k y (a+h) c)
    (eq : 2^h*(x+1)=3^h*(y+1)) (D : ℕ) :
    Delays.Arrival y D ↔ ∃ S, Delays.Arrival x S ∧ D=S+2*h := by
  rw [← eventually_firstTime f.pos]
  constructor
  · rintro ⟨i,v⟩
    rw [e.clock_shift f eq] at v
    cases a : firstTime i x with
    | none => simp [a] at v
    | some S =>
      rw [a,Option.map_some,Option.some.injEq] at v
      exact ⟨_,firstTime_arrival a,v.symm⟩
  rintro ⟨S,arr,rfl⟩
  obtain ⟨i,v⟩ := (eventually_firstTime e.pos).mpr arr
  exact ⟨i,by rw [e.clock_shift f eq,v]; rfl⟩

def stripThree (u : ℕ) : ℕ × ℕ :=
  if p : 0 < u ∧ 3 ∣ u then
    let z := stripThree (u/3)
    (z.1+1,z.2)
  else (0,u)
termination_by u
decreasing_by omega

theorem stripThree_spec {u : ℕ} (pos : 0 < u) :
    u=3^(stripThree u).1*(stripThree u).2 ∧ ¬3 ∣ (stripThree u).2 := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    rw [stripThree]
    split
    next yes =>
      obtain ⟨eq,prim⟩ := ih (u/3) (by omega) (by omega)
      refine ⟨?_,prim⟩
      simp only [pow_succ',mul_assoc,← eq]
      omega
    next no => simpa using (show ¬3 ∣ u from fun h => no ⟨pos,h⟩)

def offset (x : ℕ) := (stripThree (x+1)).1

def representative (x : ℕ) :=
  2^offset x*(stripThree (x+1)).2-1

theorem representative_eq (x : ℕ) :
    2^offset x*(x+1)=3^offset x*(representative x+1) ∧
      ¬3 ∣ representative x+1 ∧ representative x ≤ x := by
  obtain ⟨eq,prim⟩ := stripThree_spec (Nat.succ_pos x)
  have p : 0 < (stripThree (x+1)).2 := by
    by_contra! bad
    have v := Nat.eq_zero_of_le_zero bad
    rw [v,mul_zero] at eq
    omega
  have r : representative x+1 = 2^offset x*(stripThree (x+1)).2 :=
    Nat.sub_add_cancel (show 0 < 2^offset x*(stripThree (x+1)).2 by positivity)
  refine ⟨?_,?_,?_⟩
  · rw [r,mul_left_comm (3^offset x),show 3^offset x*(stripThree (x+1)).2=x+1 from eq.symm]
  · rw [r]
    exact fun d => prim (((by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left d)
  apply Nat.le_of_succ_le_succ
  change representative x+1 ≤ x+1
  rw [r]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)).trans eq.ge

theorem Excess.normalize (e : Excess n k x a c) :
    Excess n k (representative x) (a+offset x) c := by
  obtain ⟨eq,_,le⟩ := representative_eq x
  have h : 2^(a+offset x)*(2^c*orbit shortcut (a+c) x+1)=
      3^(a+offset x)*(representative x+1) := by
    rw [pow_add,pow_add,mul_assoc (3^a),← eq,mul_left_comm (3^a),← e.run.formula]
    ring
  obtain ⟨w,finish⟩ := Piece.of_formula h
  have pos : 0 < representative x := by
    have dv := (pow_dvd_pow 2 (show 1 ≤ a+offset x by have := e.bits.1; omega)).trans w.divides
    rw [pow_one] at dv
    omega
  obtain ⟨b,long,d⟩ := e.long
  exact ⟨pos,le.trans_lt e.size,e.zeros,w,b,by omega,by rwa [finish]⟩

theorem Excess.rep_time (e : Excess n k x a c) (i : ℕ) :
    firstTime i (representative x) = (firstTime i x).map (fun D => D+2*offset x) :=
  e.clock_shift e.normalize (representative_eq x).1 i

theorem Excess.rep_arrival (e : Excess n k x a c) (D : ℕ) :
    Delays.Arrival x D ↔ Delays.Arrival (representative x) (D+2*offset x) := by
  rw [e.arrival e.normalize (representative_eq x).1]
  exact ⟨fun h => ⟨D,h,rfl⟩,fun ⟨S,h,eq⟩ => by rwa [Nat.add_right_cancel eq]⟩

end
end TwoRuns
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive

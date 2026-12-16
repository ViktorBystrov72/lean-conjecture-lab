module

public import ConjectureLab.CollatzMarkedBlock
import Mathlib.Tactic.Positivity

/-!
# A single recursively composed summary for a first-visit deadline

The recursion uses an affine lift, one additional residue bit at each
node, and a pair of coordinates for a marked input. Neither the full
parity word nor a list of orbit states is part of a summary.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Marked

open Partners Delays

variable {x y t d i j k l m n s u v D B : ℕ} {p q : Summary}

/-- Applied only to the four residues modulo 4. -/
def leaf (r : ℕ) : Summary :=
  ⟨if r%2=0 then 0 else 1, if r%2=0 then r/2 else (3*r+1)/2,
    if 4 ∣ r then some (0,0) else none⟩

theorem leaf_valid (r : ℕ) : Valid 1 r (leaf r) := by
  refine ⟨by simp [leaf,oddSteps],by simp [leaf,orbit,shortcut],?_⟩
  simp only [leaf]
  split
  · rename_i h
    exact ⟨by decide,h,rfl,fun j l v => by omega⟩
  rename_i h
  intro i l
  rw [show i=0 by omega]
  exact h

/-- The two calls inside a node have a data dependence. -/
def evaluate : ℕ → ℕ → Summary
  | 0,x => extend (leaf (x%4)) (x/4)
  | j+1,x =>
    let k := 2^j
    let r := x%2^(k+k+1)
    let left := evaluate j r
    let right := evaluate j left.value
    extend (join k left right) (x/2^(k+k+1))

theorem evaluate_valid (j x : ℕ) : Valid (2^j) x (evaluate j x) := by
  induction j generalizing x with
  | zero => exact Valid.lift (k:=1) (x:=x) (leaf_valid _)
  | succ j ih =>
    rw [pow_succ,Nat.mul_two,evaluate]
    exact Valid.lift ((ih _).append (ih _))

theorem local_bound (j x : ℕ) :
    let k := 2^j
    let r := evaluate j (x%2^(k+1))
    r.value < 3^r.odds * 2 := by
  let k := 2^j
  let y := x%2^(k+1)
  have h := evaluate_valid j y
  have g : y < 2^k*2 := by rw [← pow_succ]; exact Nat.mod_lt _ (by positivity)
  have t := shortcut_block_lt (s:=k) (v:=2) g
  change orbit shortcut (2^j) y < 3^oddSteps (2^j) y * 2 at t
  rwa [h.lastValue,h.count] at t

theorem four_path (c : Clock x t d) : Path t d (4*x) 4 := by
  have v := Query.shift_four c
  have h : oddSteps (t+2) (4*x) = oddSteps t x := by
    rw [Nat.add_comm,oddSteps_add,Query.shift_two x 0]
    have a : oddSteps 2 (4*x)=0 := by
      rw [oddSteps,Query.shift_start,oddSteps]
      simp [oddSteps]
      omega
    rw [a,zero_add]
    rfl
  rw [oddSteps_add,v,show oddSteps 2 4=0 by rfl,add_zero,c.path.2] at h
  exact ⟨v,h⟩

theorem Valid.last_at (g : Valid k (4*x) p) (c : Clock x t d) (l : t < k) :
    p.tag = some (t,d) := by
  have a := g.mark
  have h := four_path c
  have r : 4 ∣ orbit shortcut t (4*x) := h.1.symm ▸ dvd_refl _
  cases v : p.tag with
  | none =>
    rw [v] at a
    exact (a _ l r).elim
  | some w =>
    obtain ⟨i,u⟩ := w
    rw [v] at a
    obtain ⟨_,b,f,s⟩ := a
    rcases lt_trichotomy i t with e|e|e
    · exact (s _ e l r).elim
    · subst i
      rw [← f,h.2]
    have lo := shortcut_positive (show 0 < 4*x from Nat.mul_pos (by decide) c.pos) i
    have hi := (Query.passed_time c).mpr e
    omega

theorem clock_of_small (p : 0 < x) (h : orbit shortcut k (4*x) ≤ 2) :
    ∃ t d, Clock x t d ∧ t < k := by
  have lo := shortcut_positive (show 0 < 4*x by positivity) k
  have y : orbit shortcut k x ≤ 2 := by
    rw [← Query.shift_two,shortcut_orbit_add]
    rcases (show orbit shortcut k (4*x) = 1 ∨ orbit shortcut k (4*x)=2 by omega) with v|v
    · rw [v]; decide
    rw [v]; decide
  have px := shortcut_positive p k
  have r : ReachesOne shortcut x := by
    rcases (show orbit shortcut k x=1 ∨ orbit shortcut k x=2 by omega) with v|v
    · exact ⟨k,v⟩
    exact ⟨k+1,by rw [shortcut_orbit_add,v]; rfl⟩
  obtain ⟨t,d,c⟩ := exists_clock p ((reachesOne_iff_shortcut x).mpr r)
  exact ⟨t,d,c,(Query.passed_time c).mp h⟩

theorem Valid.read_iff (g : Valid k (4*x) p) (v : 0 < x) :
    p.value ≤ 2 ∧ p.tag = some (t,d) ↔ Clock x t d ∧ t < k := by
  rw [← g.lastValue]
  constructor
  · rintro ⟨h,a⟩
    obtain ⟨i,u,c,l⟩ := clock_of_small v h
    rw [g.last_at c l,Option.some.injEq,Prod.mk.injEq] at a
    obtain ⟨rfl,rfl⟩ := a
    exact ⟨c,l⟩
  rintro ⟨c,l⟩
  exact ⟨(Query.passed_time c).mpr l,g.last_at c l⟩

/-- Returns a certified first time within budget or an exact finite miss. -/
def deadline (B x : ℕ) : Option ℕ :=
  let p := evaluate (Nat.clog 2 (B+1)) (4*x)
  if p.value ≤ 2 then
    p.tag.bind fun a => if a.1+a.2 ≤ B then some (a.1+a.2) else none
  else none

theorem deadline_iff (p : 0 < x) :
    deadline B x = some D ↔ D ≤ B ∧ Arrival x D := by
  have g := evaluate_valid (Nat.clog 2 (B+1)) (4*x)
  have b := Nat.le_pow_clog (show 1 < 2 by decide) (B+1)
  simp only [deadline]
  constructor
  · split
    · rename_i h
      rw [Option.bind_eq_some_iff]
      rintro ⟨⟨t,d⟩,a,r⟩
      have c := ((g.read_iff p).mp ⟨h,a⟩).1
      dsimp only at r
      split at r
      · rename_i l
        obtain rfl := Option.some.inj r
        exact ⟨l,c.first.2⟩
      contradiction
    simp
  rintro ⟨l,t⟩
  obtain ⟨i,u,c,rfl⟩ := (first_iff p).mp t
  have r := (g.read_iff p).mpr ⟨c,by omega⟩
  rw [ite_eq_left r.1,r.2,Option.bind_some]
  exact ite_eq_left l

theorem deadline_none (p : 0 < x) :
    deadline B x = none ↔ ¬∃ D ≤ B, Arrival x D := by
  constructor
  · rintro h ⟨d,l,t⟩
    rw [(deadline_iff p).mpr ⟨l,t⟩] at h
    contradiction
  intro h
  cases v : deadline B x with
  | none => rfl
  | some d => exact (h ⟨d,(deadline_iff p).mp v⟩).elim

end ConjectureLab.Collatz.Marked

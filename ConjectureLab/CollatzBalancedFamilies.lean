module

public import ConjectureLab.CollatzBalancedClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplying uniform one-block counts at independent balanced cuts

A schedule lists the odd counts of successive blocks in forward order.
Any additional local predicate is permitted. Its evaluation cost must
be accounted for separately.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Balanced

open Partners Positions Delays Diagonal Finset

variable {x y z d t i j a L : ℕ} {as : List ℕ} {Q : ℕ → ℕ → ℕ → Prop}
variable {A : ℕ → ℕ}

/-- An integer upper bound of 1/16 on the additive error of a block. -/
def thin (a x y : ℕ) : Prop := 16*(4^a*y) ≤ 16*(3^a*x) + 4^a

/-- A forward block used in the counting argument. -/
structure Segment (Q : ℕ → ℕ → ℕ → Prop) (a x y : ℕ) : Prop where
  pos : 0 < a
  unit : ¬3 ∣ x
  path : Path (2*a) a x y
  small : thin a x y
  extra : Q a x y

/-- Every requested root has sufficiently many distinct predecessors. -/
def Uniform (Q : ℕ → ℕ → ℕ → Prop) (A : ℕ → ℕ) (a : ℕ) : Prop :=
  ∀ y : ℕ, ¬3 ∣ y → ∃ S : Finset ℕ, A a ≤ S.card ∧ ∀ x ∈ S, Segment Q a x y

/-- The semantic condition for a schedule, in forward order. -/
def Walk (Q : ℕ → ℕ → ℕ → Prop) (x : ℕ) : List ℕ → ℕ → Prop
  | [], y => x = y
  | a::as, y => ∃ z, Segment Q a x z ∧ Walk Q z as y

/-- Every test endpoint is given by the input and the prescribed index. -/
def scan (Q : ℕ → ℕ → ℕ → Prop) (x i : ℕ) : List ℕ → Prop
  | [] => True
  | a::as =>
    0 < a ∧ ¬3 ∣ read x i ∧ Piece x i a ∧ thin a (read x i) (read x (i+a)) ∧
    Q a (read x i) (read x (i+a)) ∧ scan Q x (i+a) as

/-- A strict error of less than 1/4 at every cut, including the final cut. -/
def tracking (x i y : ℕ) : Prop :=
  3^i*x ≤ 4^i*y ∧ 4*(4^i*y) < 4*(3^i*x)+4^i

theorem tracking.start (x : ℕ) : tracking x 0 x := by simp [tracking]

theorem tracking.prediction (g : tracking x i y) (p : 0 < x) : read x i = y := by
  apply (upper_iff (by decide : 0 < 3) (by decide : 0 < 4) p).mpr
  have hi : 0 < 4^i := by positivity
  exact ⟨g.1,by have := g.2; omega⟩

theorem tracking.finish (g : tracking x i 1) (p : 0 < x) : forecast x = i := by
  apply (forecast_iff p).mpr
  simp only [tracking,mul_one] at g
  omega

theorem three_quarters (p : 0 < a) : 4*3^a ≤ 3*4^a := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [pow_succ,pow_succ]
  linarith only [Nat.pow_le_pow_left (show 3 ≤ 4 by decide) a]

theorem tracking.next (g : tracking x i y) (f : Segment Q a y z) :
    tracking x (i+a) z := by
  have s := (shortcut_envelope (2*a) y).1
  rw [f.path.1,f.path.2,pow_mul,show (2:ℕ)^2=4 by decide] at s
  have u := Nat.mul_le_mul_left (3^a) g.1
  have v := Nat.mul_le_mul_left (4^i) s
  have h := Nat.mul_lt_mul_of_pos_left g.2 (by positivity : 0 < 4*3^a)
  have k := Nat.mul_le_mul_left (4^i) f.small
  have l := Nat.mul_le_mul_left (4^i) (three_quarters f.pos)
  rw [tracking,pow_add,pow_add]
  exact ⟨by linarith only [u,v],by linarith only [h,k,l]⟩

theorem walk_iff (p : 0 < x) (g : tracking x i y) :
    Walk Q y as z ↔ scan Q x i as ∧ read x (i+as.sum) = z := by
  induction as generalizing i y with
  | nil => simp [Walk,scan,g.prediction p]
  | cons a as ih =>
    rw [Walk,scan,List.sum_cons,← Nat.add_assoc]
    constructor
    · rintro ⟨v,f,t⟩
      have w := g.next f
      obtain ⟨r,s⟩ := (ih w).mp t
      refine ⟨⟨f.pos,?_,?_,?_,?_,r⟩,s⟩
      · rw [g.prediction p]
        exact f.unit
      · rw [piece_iff,g.prediction p,w.prediction p]
        exact f.path
      · rw [g.prediction p,w.prediction p]
        exact f.small
      rw [g.prediction p,w.prediction p]
      exact f.extra
    rintro ⟨⟨l,u,b,m,t,r⟩,s⟩
    rw [piece_iff,g.prediction p] at b
    rw [g.prediction p] at u m t
    have f : Segment Q a y (read x (i+a)) := ⟨l,u,b,m,t⟩
    exact ⟨_,f,(ih (g.next f)).mpr ⟨r,s⟩⟩

theorem Walk.tracked (w : Walk Q y as z) (g : tracking x i y) :
    tracking x (i+as.sum) z := by
  induction as generalizing i y with
  | nil =>
    have r : y=z := w
    simpa only [List.sum_nil,Nat.add_zero,r] using g
  | cons a as ih =>
    obtain ⟨_,f,t⟩ := w
    rw [List.sum_cons,← Nat.add_assoc]
    exact ih t (g.next f)

theorem scan_iff (p : 0 < x) :
    Walk Q x as 1 ↔ scan Q x 0 as ∧ forecast x = as.sum := by
  have u := tracking.start x
  constructor
  · intro h
    have t := h.tracked u
    rw [Nat.zero_add] at t
    exact ⟨((walk_iff p u).mp h).1,t.finish p⟩
  rintro ⟨s,t⟩
  exact (walk_iff p u).mpr ⟨s,by rw [Nat.zero_add,read_last p t]⟩

theorem scan.cuts (s : scan Q x i as) (b : ∀ a ∈ as, a ≤ L) (g : Cuts x L i) :
    Cuts x L (i+as.sum) := by
  induction as generalizing i with
  | nil => simpa using g
  | cons a as ih =>
    obtain ⟨l,_,p,_,_,v⟩ := s
    rw [List.sum_cons,← Nat.add_assoc]
    exact ih v (fun y hy => b y (List.mem_cons_of_mem a hy))
      (g.next l (b a (List.mem_cons_self ..)) p)

theorem scan.arrival (s : scan Q x 0 as) (p : 0 < x) (e : forecast x = as.sum) :
    Arrival x (3*as.sum) := by
  have v := s.cuts (L:=as.sum) (fun _ h => List.single_le_sum (by intros; omega) _ h) .start
  rw [Nat.zero_add,← e] at v
  rw [← e]
  exact v.certify p

/-- Disjointness is automatic because each block has a fixed shortcut length. -/
theorem schedule_count (ok : ∀ a ∈ as, Uniform Q A a) (u : ¬3 ∣ z) :
    ∃ S : Finset ℕ, (as.map A).prod ≤ S.card ∧
      ∀ x ∈ S, ¬3 ∣ x ∧ Walk Q x as z := by
  classical
  induction as with
  | nil => exact ⟨{z},by simp,by simp [Walk,u]⟩
  | cons a as ih =>
    obtain ⟨U,c,t⟩ := ih (fun i h => ok i (List.mem_cons_of_mem a h))
    have g (y) (hy : y ∈ U) := ok a (List.mem_cons_self ..) y (t y hy).1
    choose! P h using g
    have f : (↑U : Set ℕ).PairwiseDisjoint P := by
      intro y hy v hv ne
      exact disjoint_left.mpr fun x l r => ne
        (((h y hy).2 x l).path.1.symm.trans ((h v hv).2 x r).path.1)
    refine ⟨U.biUnion P,?_,?_⟩
    · rw [List.map_cons,List.prod_cons,card_biUnion f]
      have r := Nat.mul_le_mul_left (A a) c
      rw [Nat.mul_comm (A a) U.card] at r
      apply r.trans
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun i hi => (h i hi).1
    intro x hx
    obtain ⟨y,hy,hyx⟩ := mem_biUnion.mp hx
    have v := (h y hy).2 x hyx
    exact ⟨v.unit,y,v,(t y hy).2⟩

theorem forecast_count (ok : ∀ a ∈ as, Uniform Q A a) :
    ∃ S : Finset ℕ, (as.map A).prod ≤ S.card ∧
      ∀ x ∈ S, ¬3 ∣ x ∧ scan Q x 0 as ∧ forecast x = as.sum ∧ Arrival x (3*as.sum) := by
  obtain ⟨S,l,h⟩ := schedule_count ok (show ¬3 ∣ 1 by decide)
  refine ⟨S,l,fun x hx => ?_⟩
  obtain ⟨u,w⟩ := h x hx
  have p : 0 < x := by omega
  obtain ⟨s,e⟩ := (scan_iff p).mp w
  exact ⟨u,s,e,s.arrival p e⟩

end ConjectureLab.Collatz.Balanced

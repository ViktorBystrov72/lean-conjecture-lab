module

public import ConjectureLab.Pack18.Batch
public import ConjectureLab.Pack18.Blend
public import ConjectureLab.Pack18.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projection tables for one source tile

At each signed direction the first column records a lower support bound for
the two adjacent bands and the second for all other bands. The source and
target use opposite choices of column. Each number is untrusted and the
source check must succeed before a target can use it.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Clip
open Packed

def origin : Nat := 2^59

def Level (K : Nat) := 0 < K ∧ K ≤ 2048
def lanes (K : Nat) := 4*(K+1)

structure Table where
  localBound : Nat
  otherBound : Nat

def Table.pick (s : Table) (source : Bool) (i l : Nat) : Nat :=
  let x := get s.localBound l
  let y := get s.otherBound l
  if source then (if active (4*i) l then x else y) else
    (if active (4*i) l then y else x)

def Table.pack (s : Table) (source : Bool) (K i : Nat) :=
  if source then blend (lanes K) (4*i) s.otherBound s.localBound else
    blend (lanes K) (4*i) s.localBound s.otherBound

def shift (x : Int) := (offset + x).toNat
def orient (source : Bool) (a : Int) := if source then -a else a

def ax (K : Nat) (source : Bool) (l : Nat) := shift (orient source (nx K (l/4) (l%4)))
def ay (K : Nat) (source : Bool) (l : Nat) := shift (orient source (ny K (l/4) (l%4)))
def gain (K i l : Nat) := min origin (weight K i (l/4))

def rhs (source : Bool) (p : Nat) := if source then 3*origin-p else origin+p

def boundLine (K i : Nat) (s : Table) (source : Bool) (l : Nat) : Plane :=
  ⟨ax K source l, ay K source l,rhs source (s.pick source i l)+gain K i l⟩

def collect (f : Nat → Nat) : Nat → Nat → Nat
  | _,0 => 0
  | l,n+1 => f l + base * collect f (l+1) n

theorem collect_row (f : Nat → Nat) (n : Nat) :
    collect f 0 n = row n f := by
  suffices h : ∀ l, collect f l n = row n (fun i => f (l+i)) by simpa using h 0
  intro l
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [collect,ih,row,Nat.add_zero]
    congr 2
    apply row_ext
    intro i _
    congr 1
    omega

def packedRhs (K i : Nat) (s : Table) (source : Bool) :=
  let n := lanes K
  let p := s.pack source K i
  (if source then ones n * (3*origin) - p else ones n * origin + p) +
    collect (gain K i) 0 n

def testTable (K i : Nat) (s : Table) (source : Bool) : Batch :=
  let n := lanes K
  ⟨ones n,top n,collect (ax K source) 0 n,collect (ay K source) 0 n,packedRhs K i s source⟩

variable {K i e : Nat} {s : Table} {source : Bool}

theorem pick_lt (s : Table) (source : Bool) (i l : Nat) : s.pick source i l < 2*origin := by
  have p : 0 < lim := by decide
  simp only [Table.pick,Packed.get]
  split <;> split <;> apply Nat.mod_lt _ p

theorem pack_eq (s : Table) (source : Bool) (hi : i < K) :
    s.pack source K i = row (lanes K) (s.pick source i) := by
  have h : 4*i+8 ≤ lanes K := by unfold lanes; omega
  cases source <;> simp only [Table.pack,Bool.false_eq_true,↓reduceIte,blend_eq h] <;> rfl

theorem rhs_eq (s : Table) (source : Bool) (hi : i < K) :
    packedRhs K i s source = row (lanes K) (fun l => (boundLine K i s source l).k) := by
  have h (l : Nat) (_ : l < lanes K) : s.pick true i l ≤ 3*origin := by
    have := pick_lt s true i l
    omega
  cases source
  · simp only [packedRhs,pack_eq s false hi,Bool.false_eq_true,↓reduceIte,constant,
      collect_row,row_add,boundLine,rhs]
  · simp only [packedRhs,pack_eq s true hi,↓reduceIte,constant,collect_row,boundLine,rhs]
    rw [row_sub (f:=fun _=>3*origin) h,row_add]

def Good (x : Int) : Prop := -(offset:Int) ≤ x ∧ x ≤ (offset:Int)
theorem Good.neg {x : Int} (h : Good x) : Good (-x) := by unfold Good at *; omega
theorem Good.signed {x : Int} (h : Good x) (s : Bool) : Good (orient s x) := by
  cases s
  · exact h
  · exact h.neg

theorem good_axis (hK : Level K) (he : e ≤ K) (z : Nat) :
    Good (nx K e z) ∧ Good (ny K e z) := by
  have a : A K e ≤ offset :=
    (Nat.sub_le _ _).trans ((Nat.mul_le_mul hK.2 hK.2).trans (by decide))
  have b : B K e ≤ offset :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (he.trans hK.2)) hK.2).trans (by decide)
  have ca : Good (A K e) := by unfold Good; omega
  have cb : Good (B K e) := by unfold Good; omega
  match z with
  | 0 => exact ⟨ca,cb⟩
  | 1 => exact ⟨cb.neg,ca⟩
  | 2 => exact ⟨ca.neg,cb.neg⟩
  | _+3 => exact ⟨cb,ca.neg⟩

theorem shift_le {x : Int} (h : Good x) : shift x ≤ 2*offset := by
  unfold Good at h
  unfold shift
  omega

theorem unshift {x : Int} (h : Good x) : (shift x:ℝ)-offset = (x:ℝ) := by
  unfold Good at h
  have hx : ((shift x:Int) - (offset:Int)) = x := by unfold shift; omega
  exact_mod_cast hx

theorem testTable_spec (hK : Level K) (hi : i < K) (s : Table) (source : Bool) :
    (testTable K i s source).Spec (lanes K) (boundLine K i s source) := by
  refine ⟨rfl,rfl,collect_row _ _,collect_row _ _,rhs_eq s source hi,?_⟩
  intro l hl
  unfold lanes at hl
  obtain ⟨ha,hb⟩ := good_axis hK (show l/4 ≤ K by omega) (l%4)
  rw [Plane.valid,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true (shift_le (ha.signed source)),
    decide_eq_true (shift_le (hb.signed source))⟩,decide_eq_true ?_⟩
  simp only [boundLine]
  have p := pick_lt s source i l
  have b : bias = 2*origin := by decide
  have g : gain K i l ≤ origin := min_le_left _ _
  unfold rhs
  split <;> omega

end ConjectureLab.Pack18.Clip

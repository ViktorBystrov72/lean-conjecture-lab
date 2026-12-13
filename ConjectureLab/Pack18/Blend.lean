module

public import ConjectureLab.Pack18.Packed
import Mathlib.Tactic.Ring

/-! # Selecting the eight signed axes at the two endpoints of a band -/
@[expose] public section
namespace ConjectureLab.Pack18.Packed

def lim : Nat := 2^60

theorem sum_lt {n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i < base) :
    row n f < base^n := by
  induction n generalizing f with
  | zero => simp [row]
  | succ n ih =>
    rw [row,pow_succ']
    have s := ih (f:=fun i=>f (i+1)) (fun i hi=>h (i+1) (by omega))
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left base s)
    rw [Nat.mul_succ,add_comm _ base]
    exact Nat.add_lt_add_right (h 0 (by omega)) _

theorem word_and (x y i : Nat) :
    word (x &&& y) i = (word x i &&& word y i) := by
  simp only [word,base,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem mask_eq {n : Nat} (f : Nat → Nat) (h : ∀ i, i < n → f i < base) (x : Nat) :
    (x &&& row n f) = row n (fun i => word x i &&& f i) := by
  have b : (x &&& row n f) < base^n := lt_of_le_of_lt Nat.and_le_right (sum_lt h)
  rw [expand b]
  exact row_ext fun i hi => by rw [word_and,row_word h hi]

theorem row_zero (n : Nat) : row n (fun _ => 0) = 0 := by
  rw [← constant,Nat.mul_zero]

theorem split (l n : Nat) (f : Nat → Nat) :
    row (l+n) f = row l f + base^l * row n (fun i => f (i+l)) := by
  induction l generalizing f with
  | zero => simp [row]
  | succ l ih =>
    rw [Nat.succ_add,row,row,ih (fun i=>f (i+1)),pow_succ]
    simp only [Nat.add_succ]
    ring

def mask (start : Nat) := (ones 8*(lim-1)) <<< (128*start)
def active (start i : Nat) := start ≤ i ∧ i < start+8
instance (start i : Nat) : Decidable (active start i) := by unfold active; infer_instance

theorem mask_row {n s : Nat} (hs : s+8 ≤ n) :
    mask s = row n (fun i => if active s i then lim-1 else 0) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_assoc,split,split 8]
  have a : row s (fun i => if active s i then lim-1 else 0) = 0 := by
    apply Eq.trans _ (row_zero s)
    exact row_ext fun i hi => by split <;> simp_all only [active]; omega
  have b : row 8 (fun i => if active s (i+s) then lim-1 else 0) = ones 8*(lim-1) := by
    rw [constant]
    exact row_ext fun i hi => by split <;> simp_all only [active]; omega
  have c : row m (fun i => if active s (i+8+s) then lim-1 else 0) = 0 := by
    apply Eq.trans _ (row_zero m)
    exact row_ext fun i _ => by split <;> simp_all only [active]; omega
  rw [a,b,c,mul_zero,add_zero,zero_add,mask,Nat.shiftLeft_eq,pow_mul,base,mul_comm]

def get (x i : Nat) := word x i % lim
def blend (n s x y : Nat) :=
  let p := mask s
  (x &&& (ones n * (lim-1) - p)) + (y &&& p)

theorem blend_eq {n s : Nat} (hs : s+8 ≤ n) (x y : Nat) :
    blend n s x y = row n (fun i => if active s i then get y i else get x i) := by
  let f := fun i => if active s i then lim-1 else 0
  have a (i : Nat) (_hi : i < n) : f i ≤ lim-1 := by unfold f; split <;> omega
  have b : lim - 1 < base := by decide
  have c (i : Nat) (hi : i < n) : f i < base := lt_of_le_of_lt (a i hi) b
  have d (i : Nat) (_hi : i < n) : lim-1-f i < base :=
    lt_of_le_of_lt (Nat.sub_le _ _) b
  unfold blend
  dsimp only
  rw [mask_row hs,constant,row_sub (f:=fun _=>lim-1) a,mask_eq _ d,mask_eq _ c,row_add]
  apply row_ext
  intro i hi
  by_cases test : active s i <;> simp [f,test,get] <;> exact Nat.and_two_pow_sub_one_eq_mod _ 60

end ConjectureLab.Pack18.Packed

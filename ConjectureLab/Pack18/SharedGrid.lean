module

public import ConjectureLab.Pack18.FastRows

/-! # Building the angular tables one checked row at a time -/
@[expose] public section
namespace ConjectureLab.Pack18.Clip
open Packed

def quadCosts (K i : Nat) : Nat → Nat → Nat
  | _,0 => 0
  | j,n+1 => ones 4 * min origin (weight K i j) +
      base^4 * quadCosts K i (j+1) n

set_option maxRecDepth 8000 in
theorem quad_eq (K i j n : Nat) :
    quadCosts K i j n = row (4*n) (fun k => gain K i (4*j+k)) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [quadCosts,ih,
      Nat.mul_succ 4 n,Nat.add_comm (4*n) 4,split 4,constant]
    refine congrArg₂ Nat.add ?_ (congrArg (fun v => base^4*v) ?_)
    · exact row_ext fun k hk => by unfold gain; rw [show (4*j+k)/4=j by omega]
    · exact row_ext fun k _ => by rw [show 4*(j+1)+k=4*j+(k+4) by omega]

theorem costs_eq (K i : Nat) : costs K i = quadCosts K i 0 (K+1) := by
  rw [costs,collect_row,quad_eq]
  simp only [Nat.mul_zero,Nat.zero_add,lanes]

def Checked (m : Matrix) (K n : Nat) :=
  ∀ i, i < n → m.weights[i]? = some (costs K i)

theorem none_checked (m : Matrix) (K : Nat) : Checked m K 0 := by
  intro i hi
  omega

theorem next_checked (m : Matrix) (K i : Nat) (d : Checked m K i)
    (w : Nat) (read : m.weights[i]? = some w)
    (valid : w = quadCosts K i 0 (K+1)) : Checked m K (i+1) := by
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
  · rw [read,valid,costs_eq]
  · exact d _ lt

theorem shared_matches (m : Matrix) (K : Nat)
    (h : m = matrixBase K m.weights) (d : Checked m K K) : m.Matches K := ⟨h,d⟩

end ConjectureLab.Pack18.Clip

module

public import ConjectureLab.CollatzQueryBlock
public import ConjectureLab.CollatzDefectCover

/-!
# The exact image after any positive number of blocks

The first image consists of the upper halves of ternary bands with
multiples of three removed. Every point there has arbitrarily large
preimages in the very same set.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Blocks

open Partners

variable {x y k d n : ℕ}

def Admitted (y : ℕ) : Prop := ∃ d, Band d y

theorem admitted (p : 0 < x) : Admitted (nextValue x) := ⟨_,band p⟩

theorem Band.positive (b : Band d y) : 0 < y := by
  have := b.2.2
  omega

theorem Band.source (b : Band d y) :
    ∃ x, ¬3 ∣ x ∧ nextValue x = y ∧ width x ≤ 4*d := by
  by_cases e : y = 2
  · subst y
    have a : d = 1 := b.read.symm.trans (by decide)
    exact ⟨5,by decide,by decide,by rw [a]; decide⟩
  obtain ⟨S,f,r⟩ := inverse_tree (d:=d) (b:=0) b.2.2 (Nat.zero_le _) (k:=4*d) (by omega)
  obtain ⟨x,h⟩ := Finset.card_pos.mp (show 0 < S.card by rw [f]; decide)
  obtain ⟨u,q⟩ := r x h
  have a := width_of_path q b (.inl e)
  exact ⟨x,u,by rw [nextValue,a,q.1],a.le⟩

theorem normalize (u : ¬3 ∣ x) :
    ∃ z, Admitted z ∧ x ≤ z ∧ z ≤ 2*x ∧ nextValue z = nextValue x := by
  have p : 0 < x := by omega
  let d := Nat.log 3 x + 1
  have a : x < 3^d := Nat.lt_pow_succ_log_self (by decide) _
  have c : 3^d ≤ 3*x := by
    rw [show d = Nat.log 3 x + 1 by rfl,pow_succ']
    exact Nat.mul_le_mul_left 3 (Nat.pow_log_le_self _ p.ne')
  by_cases h : 3^d < 2*x
  · exact ⟨x,⟨d,h,a.le,u⟩,le_rfl,by omega,rfl⟩
  exact ⟨2*x,⟨d,by omega,by omega,by omega⟩,by omega,le_rfl,next_double p⟩

theorem next_scale (p : 0 < x) (k : ℕ) : nextValue (2^k*x) = nextValue x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_assoc,next_double (by positivity),ih]

theorem preimages (b : Band d y) (k : ℕ) :
    ∃ z, Admitted z ∧ nextValue z = y ∧ k ≤ width z ∧ width z ≤ k+4*d+1 := by
  obtain ⟨x,u,a,l⟩ := b.source
  obtain ⟨z,h,v,w,e⟩ := normalize (Frontier.scale_unit u k)
  have p : 0 < x := by omega
  have q : 0 < z := (show 0 < 2^k*x by positivity).trans_le v
  refine ⟨z,h,e.trans ((next_scale p k).trans a),?_,?_⟩
  · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.le_mul_of_pos_right _ p).trans (v.trans (width_bounds q).1)
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_succ',pow_add]
  exact w.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    ((width_bounds p).1.trans (Nat.pow_le_pow_right (by decide) l))))

theorem iterate_pos (p : 0 < x) (n : ℕ) : 0 < orbit nextValue n x := by
  induction n generalizing x with
  | zero => exact p
  | succ n ih => exact ih (next_pos p)

theorem many_preimages (b : Admitted y) (n k : ℕ) :
    ∃ x, Admitted x ∧ k ≤ width x ∧ orbit nextValue (n+1) x = y := by
  induction n generalizing y with
  | zero =>
    obtain ⟨d,c⟩ := b
    obtain ⟨z,a,e,l,_⟩ := preimages c k
    exact ⟨z,a,l,e⟩
  | succ n ih =>
    obtain ⟨z,a,_,e⟩ := ih b
    obtain ⟨d,c⟩ := a
    obtain ⟨x,h,q,l,_⟩ := preimages c k
    exact ⟨x,h,l,by rw [orbit,q,e]⟩

theorem range_iff (n y : ℕ) :
    (∃ x, 0 < x ∧ orbit nextValue (n+1) x = y) ↔ Admitted y := by
  constructor
  · rintro ⟨x,p,rfl⟩
    induction n generalizing x with
    | zero => exact admitted p
    | succ n ih => exact ih _ (next_pos p)
  intro b
  obtain ⟨x,⟨d,c⟩,_,e⟩ := many_preimages b n 0
  exact ⟨x,c.positive,e⟩

end Blocks
end ConjectureLab.Collatz

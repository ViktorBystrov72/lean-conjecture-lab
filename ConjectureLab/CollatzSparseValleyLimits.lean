module

public import ConjectureLab.CollatzSparseValleyCharge
public import ConjectureLab.CollatzSparseValleyElementary
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Integer cutoffs from the run bound and the logarithmic charge

The parameter b is any exponent for which RunBound k b holds.
For a fixed candidate period limit P, the minimum cutoff is the
smallest of the available upper bounds, each made exclusive.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {k b p x z P i y t d n : ℕ}

def runLimit (b : ℕ) := (296+64*b)*2^b

def startBits (b : ℕ) := 148+32*b

def valleyLimit (k P : ℕ) : ℕ :=
  min (16*P^16) (min (k*(2^83*P)^14+1)
    (min (k*(16*P^15)+1)
      (if P ≤ 2^2049 then Nat.sqrt (k^2*(256*P^3))+1 else 16*P^16)))

theorem runLimit_eq (b : ℕ) : runLimit b = 2*(2^b*startBits b) := by
  unfold runLimit startBits
  ring

theorem valleyLimit_bits (k b : ℕ) : valleyLimit k (runLimit b) ≤ 2^startBits b := by
  apply le_trans (min_le_left _ _)
  have h : b+1 ≤ 2^b := Nat.lt_two_pow_self
  have l : 296+64*b ≤ 2^9*2^b := by norm_num; omega
  have p : runLimit b ≤ 2^(9+2*b) := by
    refine (Nat.mul_le_mul_right (2^b) l).trans_eq ?_
    rw [← pow_add,← pow_add]
    congr 1
    omega
  refine (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left p 16)).trans_eq ?_
  rw [show (16:ℕ)=2^4 by decide,← pow_mul,← pow_add]
  congr 1
  unfold startBits
  norm_num
  omega

theorem Minimum.run_limit (e : Minimum x p) (f : RunBound k b)
    (few : ABC.valleys p x ≤ k) : p < runLimit b := by
  obtain ⟨d,path⟩ := Path.of_word x p
  have a := (f.sizes path e.pos e.bits_size (e.pairs.le.trans few)).2.1
  have cap : p < 2^(b+1)*(20+16*Nat.log 2 p) := by
    rw [pow_succ',mul_assoc]
    exact lt_of_le_of_lt (Nat.le_add_right _ _) a
  have hi := log_cut e.long cap
  have u : 20+16*Nat.log 2 p ≤ startBits b := by unfold startBits; omega
  apply cap.trans_le
  rw [runLimit_eq,pow_succ',mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u)

theorem Minimum.valley_limit (e : Minimum x p) (few : ABC.valleys p x ≤ k)
    (le : p < P) : x < valleyLimit k P := by
  have old : x < 16*P^16 :=
    e.small.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le.le _))
  unfold valleyLimit
  refine lt_min old (lt_min (Nat.lt_succ_of_le ?_) (lt_min (Nat.lt_succ_of_le ?_) ?_))
  · exact (e.linear14 few).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ le.le) _))
  · exact (e.linear15 few).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le.le _)))
  split
  next short =>
    exact Nat.lt_succ_of_le (Nat.le_sqrt'.mpr ((e.quadratic few (le.trans_le short)).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le.le _)))))
  exact old

theorem RunBound.closed (f : RunBound k b) (px : 0 < x) (pp : 0 < p)
    (loop : orbit shortcut p x=x) (few : ABC.valleys p x ≤ k) :
    p < runLimit b ∧ ∃ i < p, Minimum (orbit shortcut i x) p ∧
      orbit shortcut i x < valleyLimit k (runLimit b) := by
  obtain ⟨i,ip,e,h⟩ := rotated px pp loop
  have small := e.run_limit f (h.le.trans few)
  exact ⟨small,_,ip,e,e.valley_limit (h.le.trans few) small⟩

theorem RunBound.visits (f : RunBound k b) (v : Visit x i y t d)
    (odd : x%2=1) (size : x < 2^n) (few : i ≤ k) :
    y < 2^(2^b*n) ∧ d+n ≤ 2^b*n ∧ t+n < 2*(2^b*n) ∧
      (i<k → y≠1 → powerThree (trailing (y+1))*oddPart (y+1) ≤ 2^(2^b*n)) := by
  obtain ⟨state,odds,oy,g,path,_⟩ := v.path odd
  have px : 0 < x := by omega
  obtain ⟨dt,tt,all⟩ := f.sizes path px size few
  rw [odds] at dt
  refine ⟨state ▸ all t le_rfl,dt,tt,?_⟩
  intro lt live
  obtain ⟨e,_⟩ := jump_spec oy live
  obtain ⟨_,_,_,_,path',_⟩ := (v.more live).path odd
  have small := (f.sizes path' px size lt).2.2 (t+(jump y).ones) (by omega)
  rw [shortcut_orbit_add,state,peak e] at small
  have first := (split_spec (Nat.succ_pos y)).1
  have h := shortcut_odd_run (show 2^trailing (y+1) ∣ y+1 from ⟨_,first⟩)
  have r := h.trans (congrArg (fun u => 3^trailing (y+1)*u) first)
  rw [mul_left_comm (3^trailing (y+1))] at r
  have u := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) r
  change orbit shortcut (jump y).ones y+1 = _ at u
  rw [peak e] at u
  rw [powerThree_eq,← u]
  exact small

theorem RunBound.probe_sizes (f : RunBound k b) (odd : z%2=1)
    (small : z < valleyLimit k (runLimit b)) (v : Visit z i y t d) (few : i ≤ k) :
    y < 2^(2^b*startBits b) ∧ t < runLimit b ∧
      (i<k → y≠1 → powerThree (trailing (y+1))*oddPart (y+1) ≤
        2^(2^b*startBits b)) := by
  have h := f.visits v odd (small.trans_le (valleyLimit_bits _ _)) few
  rw [runLimit_eq]
  exact ⟨h.1,lt_of_le_of_lt (Nat.le_add_right _ _) h.2.2.1,h.2.2.2⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive

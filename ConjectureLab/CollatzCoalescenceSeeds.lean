module

public import ConjectureLab.CollatzCoalescenceWindows

/-!
# Dyadic prefixes with a common upper bound on all odd counts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Fusion Finset

variable {L h p a x k d y i : ℕ}

def seeds (L h p : ℕ) :=
  (range (2^h)).filter fun a => ∀ i < L+1, oddSteps h (a+i) ≤ p

theorem seeds_mem :
    a ∈ seeds L h p ↔ a < 2^h ∧ ∀ i ≤ L, oddSteps h (a+i) ≤ p := by
  simp only [seeds,mem_filter,mem_range,Nat.lt_succ_iff]

theorem seed_count (v : a ∈ seeds L h p) : oddSteps h a ≤ p :=
  (seeds_mem.mp v).2 0 (Nat.zero_le _)

theorem prefix_count (x h i : ℕ) :
    oddSteps h (x+i) = oddSteps h (x%2^h+i) := by
  calc
    _ = oddSteps h (2^h*(x/2^h)+(x%2^h+i)) := by rw [← add_assoc,Nat.div_add_mod]
    _ = _ := oddSteps_affine _ _ _

theorem seed_iff :
    x%2^h ∈ seeds L h p ↔ ∀ i ≤ L, oddSteps h (x+i) ≤ p := by
  rw [seeds_mem,and_iff_right (Nat.mod_lt _ (Nat.two_pow_pos _))]
  exact forall_congr' fun i => forall_congr' fun _ => by rw [← prefix_count]

def Settled (L h p : ℕ) := ∀ a ∈ seeds L h p, Run h a L

theorem settled (l : horizon p ≤ h) (L : ℕ) : Settled L h p :=
  fun _ v => interval l (seeds_mem.mp v).2

/-- The part of the window count covered by a cut at time h. -/
def covered (L h p k d y : ℕ) :=
  (windows L (h+k) d y).filter fun x => x%2^h ∈ seeds L h p

theorem cover_full (l : d ≤ p) (L h k y : ℕ) :
    covered L h p k d y = windows L (h+k) d y := by
  apply filter_true_of_mem
  intro x hx
  apply seed_iff.mpr
  intro i w
  have e := (mem.mp (windows_mem.mp hx i w)).2
  exact (oddSteps_mono (Nat.le_add_right h k) _).trans (e.trans_le l)

theorem cover_class (v : a ∈ seeds L h p) (r : Run h a L) (l : p ≤ d) (k y : ℕ) :
    ((covered L h p k d y).filter fun x => x%2^h = a) =
      cylinder h 0 a 0 k (d-oddSteps h a) y := by
  have u := (seeds_mem.mp v).1
  have g := (seed_count v).trans l
  ext x
  simp only [covered,cylinder,mem_filter,pow_zero,mul_one,mul_zero,zero_add,
    Nat.mod_eq_of_lt u,Nat.add_sub_of_le g]
  refine ⟨fun ⟨⟨b,_⟩,e⟩ => ⟨windows_mem.mp b 0 (Nat.zero_le _),e⟩,
    fun ⟨b,e⟩ => ⟨⟨windows_mem.mpr ?_,by rw [e]; exact v⟩,e⟩⟩
  intro i w
  have z : x ≡ a [MOD 2^h] := e.trans (Nat.mod_eq_of_lt u).symm
  have m := ((r.congr z) i w).advance k
  exact mem.mpr ⟨m.1.symm.trans (mem.mp b).1,m.2.symm.trans (mem.mp b).2⟩

end ConjectureLab.Collatz.Coalescence

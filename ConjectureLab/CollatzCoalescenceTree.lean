module

public import ConjectureLab.CollatzCoalescenceLimit

/-!
# A binary prefix tree for computing the finite tests
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Finset Fusion

variable {L h p x : ℕ}

def seedList (L p : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | h+1 => ((seedList L p h).flatMap (fun a => [a,2^h+a])).filter
      (fun a => decide (∀ i < L+1, oddSteps (h+1) (a+i) ≤ p))

theorem seed_parent {x : ℕ} (v : x ∈ seeds L (h+1) p) :
    x%2^h ∈ seeds L h p := seed_iff.mpr (fun i w =>
      (oddSteps_mono (Nat.le_succ h) _).trans ((seeds_mem.mp v).2 i w))

theorem seedList_mem : x ∈ seedList L p h ↔ x ∈ seeds L h p := by
  induction h generalizing x with
  | zero => simp [seedList,seeds_mem,oddSteps]
  | succ h ih =>
    rw [seedList,List.mem_filter,List.mem_flatMap,decide_eq_true_eq]
    simp only [ih,List.mem_cons,List.not_mem_nil,or_false,Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨a,v,w⟩,u⟩
      have l := (seeds_mem.mp v).1
      exact seeds_mem.mpr ⟨by rw [pow_succ]; omega,u⟩
    intro v
    obtain ⟨l,u⟩ := seeds_mem.mp v
    refine ⟨⟨_,seed_parent v,?_⟩,u⟩
    rw [pow_succ] at l
    by_cases a : x < 2^h
    · exact Or.inl (Nat.mod_eq_of_lt a).symm
    rw [Nat.mod_eq_sub_mod (by omega : 2^h ≤ x),Nat.mod_eq_of_lt (by omega : x-2^h < 2^h)]
    exact Or.inr (by omega)

theorem seedList_eq (L h p : ℕ) : seeds L h p = (seedList L p h).toFinset := by
  ext
  rw [List.mem_toFinset,seedList_mem]

def Valid (L h p a : ℕ) :=
  oddSteps h a = p ∧ ∀ i < L+1,
    orbit shortcut h a = orbit shortcut h (a+i) ∧ oddSteps h (a+i) = p

instance (L h p a : ℕ) : Decidable (Valid L h p a) := by
  unfold Valid
  infer_instance

theorem cut_of_list {S : List ℕ} (e : seedList L p h = S)
    (g : ∀ a ∈ S, Valid L h p a) : Cut L h p := by
  have w (a) (v : a ∈ seeds L h p) : Valid L h p a :=
    g _ (e ▸ seedList_mem.mpr v)
  refine ⟨fun a v i u => ?_,fun a v => (w a v).1⟩
  obtain ⟨f,l⟩ := (w a v).2 i (Nat.lt_succ_of_le u)
  exact ⟨f,(w a v).1.trans l.symm⟩

end ConjectureLab.Collatz.Coalescence

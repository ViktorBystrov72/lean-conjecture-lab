module

public import ConjectureLab.CollatzQueryPrescribed
public import ConjectureLab.CollatzFusionTable
import Mathlib.Tactic.Positivity

/-!
# Disjoint intervals of prescribed first-visit time

Use synchronized low bits, one more odd input to select an intermediate
target, and then a binary inverse tree. Distinct intermediate targets
separate the whole intervals.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Frontier Partners Delays

variable {s n a b L x y k i d : ℕ}

theorem cylinder_run (l : a < 2^s) (r : Fusion.Run s a L)
    (h : x ∈ cylinder s n a b k d y) (v : i ≤ L) :
    Path (s+k) (oddSteps s a+d) (x+i) y := by
  have w : x ≡ a [MOD 2^s] :=
    ((cylinder_mem l).mp h).1.trans (Nat.mod_eq_of_lt l).symm
  have m := ((r.congr w) i v).advance k
  have p := mem.mp (mem_filter.mp h).1
  exact ⟨m.1.symm.trans p.1,m.2.symm.trans p.2⟩

def Apart (L : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ z ∈ S, ∀ i ≤ L, ∀ j ≤ L, x+i = z+j → x=z

theorem lift_targets (l : a < 2^s) (r : Fusion.Run s a L)
    (v : period (oddSteps s a+n) ≤ k) (b : ℕ)
    (T : Finset ℕ) (u : ∀ z ∈ T, ¬3 ∣ z) :
    ∃ S : Finset ℕ, S.card = T.card ∧ Apart L S ∧ ∀ x ∈ S,
      x ≡ 2^s*b+a [MOD 2^s*3^n] ∧
        ∃ z ∈ T, ∀ i ≤ L, Path (s+k) (oddSteps s a+1) (x+i) z := by
  classical
  have e (z) (a' : z ∈ T) : ∃ x, x ∈ cylinder s n a b k 1 z := by
    have w := (one_cylinder l (u z a') n b k).1
    exact card_pos.mp ((Nat.div_pos v (period_pos _)).trans_le w)
  choose! f hf using e
  have h (z) (a' : z ∈ T) (i) (hi : i ≤ L) :
      Path (s+k) (oddSteps s a+1) (f z+i) z := cylinder_run l r (hf z a') hi
  have inj : Set.InjOn f T := by
    intro z hz w hw eq
    exact (h z hz 0 (Nat.zero_le _)).1.symm.trans
      (by rw [eq]; exact (h w hw 0 (Nat.zero_le _)).1)
  refine ⟨T.image f,by rw [card_image_of_injOn inj],?_,?_⟩
  · intro X hX Z hZ i hi j hj a'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hX
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hZ
    exact congrArg f ((h z hz i hi).1.symm.trans (by rw [a']; exact (h w hw j hj).1))
  intro X hX
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hX
  exact ⟨(mem_filter.mp (hf z hz)).2,z,hz,h z hz⟩

theorem interval_paths (l : a < 2^s) (r : Fusion.Run s a L) (u : ¬3 ∣ y)
    (v : period (oddSteps s a+n) ≤ k) (b m : ℕ) :
    ∃ S : Finset ℕ, S.card = 2^m ∧ Apart L S ∧ ∀ x ∈ S,
      x ≡ 2^s*b+a [MOD 2^s*3^n] ∧
        ∀ i ≤ L, Path (s+k+6*m) (oddSteps s a+1+m) (x+i) y := by
  obtain ⟨T,c,g⟩ := inverse_tree (d := m) u le_rfl (k := 6*m) (by omega)
  obtain ⟨S,t,p,f⟩ := lift_targets l r v b T (fun z a' => (g z a').1)
  refine ⟨S,t.trans c,p,fun x hx => ?_⟩
  obtain ⟨q,z,hz,w⟩ := f x hx
  exact ⟨q,fun i hi => (w i hi).join (g z hz).2⟩

theorem interval_clocks (l : a < 2^s) (r : Fusion.Run s a L)
    (v : period (oddSteps s a+n) ≤ k) (b m : ℕ) :
    ∃ S : Finset ℕ, S.card = 2^m ∧ Apart L S ∧ ∀ x ∈ S,
      x ≡ 2^s*b+a [MOD 2^s*3^n] ∧
        ∀ i ≤ L, Clock (x+i) (s+k+6*m+2) (oddSteps s a+1+m) := by
  obtain ⟨S,c,w,h⟩ := interval_paths l r (by decide : ¬3 ∣ 4) v b m
  exact ⟨S,c,w,fun x hx => ⟨(h x hx).1,fun i hi =>
    first_visit.mp (mem.mpr ((h x hx).2 i hi))⟩⟩

end ConjectureLab.Collatz.Census

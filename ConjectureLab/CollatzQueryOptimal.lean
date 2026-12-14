module

public import ConjectureLab.CollatzQueryThirteen

/-!
# Thirteen is the least uniform time shift for adjacent pairs

A smaller shift would have to send a power of two into the layer at
ordinary time twelve. The full inverse recurrence computes this layer.
The lower bound does not require that the pairs be disjoint.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Delays

variable {x D C : ℕ}

def rowList : ℕ → List ℕ
  | 0 => [1]
  | D+1 => (rowList D).flatMap fun y =>
    if y%6=4 ∧ 4 < y then [2*y,y/3] else [2*y]

theorem row_mem : x ∈ rowList D ↔ x ∈ layer D := by
  induction D generalizing x with
  | zero => simp [rowList,layer_zero]
  | succ D ih =>
    rw [rowList,List.mem_flatMap,layer_next]
    constructor
    · rintro ⟨y,h,w⟩
      have a := ih.mp h
      have b := (mem_layer.mp a).1
      have e : 1 < x ∧ step x = y := by
        unfold step
        split at w <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at w <;>
          split <;> omega
      exact ⟨e.1,e.2.symm ▸ a⟩
    rintro ⟨p,h⟩
    refine ⟨step x,ih.mpr h,?_⟩
    unfold step
    split_ifs <;> simp only [List.mem_cons,List.not_mem_nil,or_false] <;> omega

theorem twelve : ∀ x ∈ rowList 12, x+1 ∉ rowList 12 := by
  decide +kernel

theorem no_pair_twelve (p : 0 < x) (h : Arrival x 12) : ¬Arrival (x+1) 12 :=
  fun v => twelve x (row_mem.mpr (mem_layer.mpr ⟨p,h⟩))
    (row_mem.mpr (mem_layer.mpr ⟨by omega,v⟩))

def PairShift (C : ℕ) : Prop :=
  ∀ x : ℕ, 0 < x → ∃ z, 0 < z ∧ ∀ i ≤ 1, ∀ D, Arrival (z+i) D ↔
    ∃ N, Arrival x N ∧ D=N+C

theorem pair_shift_least (h : PairShift C) : 13 ≤ C := by
  by_contra! l
  obtain ⟨z,p,g⟩ := h (2^(12-C)) (Nat.two_pow_pos _)
  have w (i) (v : i ≤ 1) : Arrival (z+i) 12 :=
    (g i v 12).mpr ⟨_,(pure_clock (12-C)).first.2,by omega⟩
  exact no_pair_twelve p (w 0 (by decide)) (w 1 le_rfl)

theorem pair_shift : PairShift 13 := by
  obtain ⟨f,c,_⟩ := thirteen
  exact fun x p => ⟨f x,p.trans_le (c.lower p),fun _ hi => c.arrivals p hi⟩

theorem pair_shift_iff : PairShift C ↔ 13 ≤ C := by
  refine ⟨pair_shift_least,fun h x p => ?_⟩
  let b := C-13
  have q : 0 < 2^b*x := Nat.mul_pos (Nat.two_pow_pos _) p
  obtain ⟨z,u,g⟩ := pair_shift _ q
  refine ⟨z,u,fun i hi D => ?_⟩
  rw [g i hi D]
  constructor
  · rintro ⟨N,v,l⟩
    obtain ⟨s,w,e⟩ := ((power_translation b x).arrivals p q).mp v
    exact ⟨s,w,by unfold b at e; omega⟩
  rintro ⟨s,w,l⟩
  exact ⟨s+(b+0),((power_translation b x).arrivals p q).mpr ⟨s,w,rfl⟩,
    by unfold b; omega⟩

theorem pair_layer (D : ℕ) :
    ∃ S : Finset ℕ, S.card = (layer D).card ∧ Apart 1 S ∧
      ∀ z ∈ S, ∀ i ≤ 1, z+i ∈ layer (D+13) := by
  obtain ⟨f,c,_⟩ := thirteen
  have p (x) (h : x ∈ layer D) := (mem_layer.mp h).1
  have inj : Set.InjOn f (layer D) := fun x h y g => c.inj (p x h) (p y g)
  refine ⟨(layer D).image f,card_image_of_injOn inj,?_,?_⟩
  · intro z hz w hw i hi j hj e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact congrArg f (c.apart (p _ hx) (p _ hy) i hi j hj e)
  intro z hz i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have q := (p x hx).trans_le (c.lower (p x hx))
  exact mem_layer.mpr ⟨by omega,(c.arrivals (p x hx) hi _).mpr
    ⟨D,(mem_layer.mp hx).2,rfl⟩⟩

end ConjectureLab.Collatz.Census

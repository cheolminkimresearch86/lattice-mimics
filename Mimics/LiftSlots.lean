module

public import Mimics.LiftLimit
public import Mimics.Sample

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}

open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}

abbrev Select (z : Fin L → Fin M) (q : Fin r → Fin M) :=
  { f : Fin r ↪ Fin L // z ∘ f = q }

def choices (z : Fin L → Fin M) (q : Fin r → Fin M) := Nat.card (Select z q)

theorem occ_card (z : Fin L → Fin M) (j : Fin M) :
    Fintype.card {i // z i = j} = occ z j := by
  simp [Fintype.card_subtype,occ]

def slotAt (z : Fin L → Fin M) (j : Fin M) :
    {i // z i = j} ≃ Fin (occ z j) := Fintype.equivFinOfCardEq (occ_card z j)

theorem choices_cap {z : Fin L → Fin M} (hz : ∀ j, occ z j ≤ 2)
    (q : Fin r → Fin M) : choices z q ≤ 2^r := by
  classical
  let e (f : Select z q) (i : Fin r) : Fin 2 :=
    Fin.castLE (hz (q i)) (slotAt z (q i) ⟨f.val i,congrFun f.property i⟩)
  have hi : Function.Injective e := by
    intro f g h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    have hh := congrArg Fin.val (congrFun h i)
    exact congrArg Subtype.val ((slotAt z (q i)).injective (Fin.ext hh))
  simpa [choices,Nat.card_eq_fintype_card,Fintype.card_fun] using Fintype.card_le_of_injective e hi

variable (z : Fin L → Fin M) (q : ℤ → Fin M) (u : Sites r)

def chooseSlot (f : Select z (q ∘ u)) : Slots (occ z ∘ q) u :=
  fun j => {
    toFun := fun i => slotAt z (q j.val) ⟨f.val i.val,
      (congrFun f.property i.val).trans (congrArg q i.property)⟩
    inj' := fun _ _ h => Subtype.ext (f.val.injective (congrArg Subtype.val
      ((slotAt z (q j.val)).injective h))) }

def useSlot (g : Slots (occ z ∘ q) u) (i : Fin r) :=
  ((slotAt z (q (u i))).symm (g ⟨u i,⟨i,rfl⟩⟩ ⟨i,rfl⟩)).val

theorem useSlot_at (g : Slots (occ z ∘ q) u) (j : Set.range u)
    (i : {k // u k = j.val}) :
    useSlot z q u g i.val = ((slotAt z (q j.val)).symm (g j i)).val := by
  obtain ⟨j,hj⟩ := j
  obtain ⟨i,hi⟩ := i
  dsimp only at hi
  subst j
  rfl

theorem useSlot_mem (g : Slots (occ z ∘ q) u) (i : Fin r) :
    z (useSlot z q u g i) = q (u i) :=
  ((slotAt z (q (u i))).symm (g ⟨u i,⟨i,rfl⟩⟩ ⟨i,rfl⟩)).property

def slotEquiv (h : ∀ i j, q (u i) = q (u j) → u i = u j) :
    Select z (q ∘ u) ≃ Slots (occ z ∘ q) u where
  toFun := chooseSlot z q u
  invFun g := ⟨⟨useSlot z q u g,by
    intro i k he
    have hik := h i k (by rw [←useSlot_mem z q u g i,←useSlot_mem z q u g k,he])
    let j : Set.range u := ⟨u k,⟨k,rfl⟩⟩
    have hf := (useSlot_at z q u g j ⟨i,hik⟩).symm.trans
      (he.trans (useSlot_at z q u g j ⟨k,rfl⟩))
    exact congrArg Subtype.val ((g j).injective ((slotAt z (q j.val)).symm.injective
      (Subtype.ext hf)))⟩,funext (useSlot_mem z q u g)⟩
  left_inv f := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    change useSlot z q u (chooseSlot z q u f) i = _
    exact congrArg Subtype.val ((slotAt z (q (u i))).symm_apply_apply
      ⟨f.val i,congrFun f.property i⟩)
  right_inv g := by
    funext j
    apply Function.Embedding.ext
    intro i
    apply (slotAt z (q j.val)).symm.injective
    simp only [chooseSlot,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply]
    exact Subtype.ext (useSlot_at z q u g j i)

theorem choices_local (h : ∀ i j, q (u i) = q (u j) → u i = u j) :
    choices z (q ∘ u) = multiplicity (occ z ∘ q) u := by
  rw [choices,Nat.card_congr (slotEquiv z q u h),
    ←Nat.card_congr (patternEquiv _ _)]
  exact pattern_card _ _

end Mimics.Quad

module

public import Mimics.MarkWindow

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {T : Finset Slot} {χ : ℤ → ℝ}

open Work2.Model.Config
variable {N : Counts} {r : ℕ} {F U : ℤ → ℝ} {θ : ℝ}

abbrev Batch (r : ℕ) := {T : Finset Slot // T.card = r}

def slotOf (N : Counts) : GridLabels N ↪ Slot :=
  ⟨fun l => (l.1,l.2.val),by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    change (i,k.val) = (j,l.val) at h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    exact congrArg (Sigma.mk i) (Fin.ext h)⟩

def batch (x : Fin r ↪ GridLabels N) : Batch r :=
  ⟨univ.map (x.trans (slotOf N)), by simp⟩

theorem batch_live (x : Fin r ↪ GridLabels N) : N ∈ live (batch x).val := by
  intro l hl
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hl
  exact (x i).2.isLt

abbrev Row (N : Counts) (A : Batch r) :=
  {x : Fin r ↪ GridLabels N // batch x = A}

def enumerate {A : Batch r} (x : Row N A) : Fin r ≃ A.val :=
  let f : Fin r → A.val := fun i => ⟨slotOf N (x.val i), by
    rw [←show (batch x.val).val = A.val from congrArg Subtype.val x.property]
    exact Finset.mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h => x.val.injective ((slotOf N).injective (congrArg Subtype.val h)),
      by rw [Fintype.card_fin,Fintype.card_coe,A.property]⟩)

theorem enumerate_bij {A : Batch r} (ha : N ∈ live A.val) :
    Function.Bijective (enumerate (N:=N) (A:=A)) := by
  constructor
  · intro x y h
    exact Subtype.ext (Function.Embedding.ext fun i => (slotOf N).injective
      (congrArg (fun e : Fin r ≃ A.val => (e i).val) h))
  intro e
  let g : A.val → GridLabels N := fun i => ⟨i.val.1,⟨i.val.2,ha _ i.property⟩⟩
  have hg (i : A.val) : slotOf N (g i) = i.val := rfl
  let x : Fin r ↪ GridLabels N := ⟨g ∘ e,fun _ _ h =>
    e.injective (Subtype.ext (congrArg (slotOf N) h))⟩
  have hx : batch x = A := by
    apply Subtype.ext
    ext l
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
      exact (e i).property
    · intro h
      obtain ⟨i,hi⟩ := e.surjective ⟨l,h⟩
      exact Finset.mem_map.mpr ⟨i,mem_univ _,(hg _).trans (congrArg Subtype.val hi)⟩
  exact ⟨⟨x,hx⟩, Equiv.ext fun i => Subtype.ext (hg _)⟩

theorem rows_card {A : Batch r} (h : N ∈ live A.val) :
    Nat.card (Row N A) = r.factorial := by
  rw [Nat.card_congr (Equiv.ofBijective _ (enumerate_bij h)),Nat.card_eq_fintype_card,
    Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,A.property])),
    Fintype.card_fin]

end Mimics.Pattern

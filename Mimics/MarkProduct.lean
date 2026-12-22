module

public import Mimics.BinaryLimit
public import Mathlib.MeasureTheory.Constructions.UnitInterval

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern


abbrev Slot := ℤ × ℕ
abbrev Deck := Slot → unitInterval

def dice (S : Finset Slot) : ProbabilityMeasure (S → unitInterval) :=
  ⟨Measure.pi (fun _ => volume),inferInstance⟩

def showMarks (S : Finset Slot) (x : Deck) : S → unitInterval := fun i => x i.val

theorem show_cont (S : Finset Slot) : Continuous (showMarks S) :=
  continuous_pi fun i => continuous_apply i.val

def spread (D : Finset Slot) (x : D → unitInterval) : Deck :=
  fun i => if h : i ∈ D then x ⟨i,h⟩ else 0

theorem spread_cont (D : Finset Slot) : Continuous (spread D) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ D
  · simp only [spread,dite_eq_left h]; exact continuous_apply _
  · simp only [spread,dite_eq_right h]; exact continuous_const

theorem finite_marginal {S D : Finset Slot} (h : S ⊆ D) :
    ((dice D).map (spread D)).map (showMarks S) = dice S := by
  classical
  let e : S → D := fun i => ⟨i.val,h i.property⟩
  have he : Function.Injective e := fun i j hij => Subtype.ext (congrArg (fun z : D => z.val) hij)
  apply Subtype.ext
  change ((Measure.pi (fun _ : D => (volume : Measure unitInterval))).map (spread D)).map (showMarks S) = Measure.pi (fun _ : S => (volume : Measure unitInterval))
  rw [Measure.map_map (show_cont S).measurable (spread_cont D).measurable]
  symm
  apply Measure.pi_eq
  intro U hU
  let f := Function.extend e U (fun _ => Set.univ)
  have hU' : (showMarks S ∘ spread D) ⁻¹' Set.univ.pi U =
      (↑(univ.image e) : Set D).pi f := by
    ext x
    change (∀ i ∈ (Set.univ : Set S), showMarks S (spread D x) i ∈ U i) ↔
      ∀ j ∈ (↑(univ.image e) : Set D), x j ∈ f j
    have hx (i : S) : showMarks S (spread D x) i = x (e i) := by
      simp [e,showMarks,spread,h i.property]
    simp only [hx,f,Set.mem_univ,mem_coe,forall_mem_image,mem_univ,he.extend_apply]
  rw [Measure.map_apply ((show_cont S).comp (spread_cont D)).measurable
    (MeasurableSet.univ_pi hU),hU']
  change Measure.pi (fun _ : D => (volume : Measure unitInterval)) _ = _
  rw [Measure.pi_pi_finset,prod_image he.injOn]
  simp only [f,he.extend_apply]

def Fair (μ : ProbabilityMeasure Deck) := ∀ S, μ.map (showMarks S) = dice S

theorem fair_exists : ∃ μ, Fair μ := by
  let T (S : Finset Slot) := {μ : ProbabilityMeasure Deck | μ.map (showMarks S) = dice S}
  have ht (S) : IsClosed (T S) :=
    isClosed_eq (ProbabilityMeasure.continuous_map (show_cont S)) continuous_const
  have hn (U : Finset (Finset Slot)) :
      (Set.univ ∩ ⋂ S ∈ U, T S).Nonempty := by
    let D := U.biUnion id
    refine ⟨(dice D).map (spread D),Set.mem_univ _,Set.mem_iInter.mpr fun S =>
      Set.mem_iInter.mpr fun h => finite_marginal ?_⟩
    exact fun i hi => mem_biUnion.mpr ⟨S,h,hi⟩
  obtain ⟨μ,_,hh⟩ := isCompact_univ.inter_iInter_nonempty T ht hn
  exact ⟨μ,Set.mem_iInter.mp hh⟩

end Mimics.Pattern

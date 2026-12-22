module

public import Mimics.MarkMean

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {T : Finset Slot} {χ : ℤ → ℝ}


open scoped Classical in
def cut (χ : ℤ → ℝ) (w : LabSpace) : Finset Slot :=
  if h : (keep χ w).Finite then h.toFinset else ∅

def bag (T : Finset Slot) : Multiset ℤ := T.val.map Prod.fst
def output (χ : ℤ → ℝ) (w : LabSpace) := bag (cut χ w)
def retained (P : Measure Counts) (μ : ProbabilityMeasure Deck) (χ : ℤ → ℝ) :=
  (ensemble P μ).map (output χ)

theorem cut_eq (χ : ℤ → ℝ) {w : LabSpace} (hf : (keep χ w).Finite) :
    (cut χ w : Set Slot) = keep χ w := by simp [cut,hf]

theorem keep_exact (χ : ℤ → ℝ) (T : Finset Slot) :
    MeasurableSet {w | keep χ w = (T : Set Slot)} := by
  have he : {w | keep χ w = (T : Set Slot)} =
      ⋂ l : Slot, if l ∈ T then {w | l ∈ keep χ w} else {w | l ∈ keep χ w}ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.ext_iff,mem_coe]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ T <;> simp [hi]
  rw [he]
  exact MeasurableSet.iInter fun i => by split; exact keep_meas _ _;exact (keep_meas _ _).compl

theorem cut_meas (χ : ℤ → ℝ) : Measurable (cut χ) := by
  classical
  intro A _
  let R (H : Set (Finset Slot)) := ⋃ T ∈ H, {w | keep χ w = (T : Set Slot)}
  have hm (H) : MeasurableSet (R H) :=
    MeasurableSet.iUnion fun T => MeasurableSet.iUnion fun _ => keep_exact χ T
  have he : cut χ ⁻¹' A = R A ∪ ((R Set.univ)ᶜ ∩ { _w : LabSpace | ∅ ∈ A}) := by
    ext w
    simp only [R,Set.mem_preimage,Set.mem_union,Set.mem_iUnion,Set.mem_inter_iff,
      Set.mem_compl_iff,Set.mem_ofPred_eq,Set.mem_univ,exists_prop,true_and]
    by_cases hf : (keep χ w).Finite
    · constructor
      · intro h
        exact Or.inl ⟨_,h,(cut_eq χ hf).symm⟩
      · rintro (⟨T,hT,h⟩ | ⟨h,_⟩)
        · rwa [show cut χ w = T from coe_injective ((cut_eq χ hf).trans h)]
        · exact (h ⟨_,(cut_eq χ hf).symm⟩).elim
    · have hh (T : Finset Slot) : keep χ w ≠ ↑T := fun h => hf (h.symm ▸ T.finite_toSet)
      simp [cut,hf,hh]
  rw [he]
  exact (hm _).union ((hm _).compl.inter (by by_cases h : ∅ ∈ A <;> simp [h]))

theorem output_meas (χ : ℤ → ℝ) : Measurable (output χ) :=
  (measurable_of_countable bag).comp (cut_meas χ)

instance retained_prob [IsProbabilityMeasure P] (μ : ProbabilityMeasure Deck) (χ : ℤ → ℝ) :
    IsProbabilityMeasure (retained P μ χ) :=
  (Measure.isProbabilityMeasure_map_iff (output_meas χ).aemeasurable).mpr inferInstance

theorem cut_prob (hb : BoundedMeans P) (hμ : Fair μ) (hc : ProbCut χ) (T : Finset Slot) :
    (ensemble P μ).real {w | T ⊆ cut χ w} =
      P.real (live T) * ∏ l ∈ T, χ l.1 := by
  have hh : {w | T ⊆ cut χ w} =ᵐ[ensemble P μ] {w | (T : Set Slot) ⊆ keep χ w} := by
    filter_upwards [finite_keep hb hμ hc] with w hw
    simp only [←cut_eq χ hw,coe_subset]
  rw [measureReal_congr hh,measureReal_def,keep_prob P hμ hc,ENNReal.toReal_mul,ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal (hc.pos _).le,measureReal_def]

end Mimics.Pattern

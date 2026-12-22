module

public import Mimics.PathMax
public import Mimics.AnyMultiplier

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
variable {μ ν κ : ProbabilityMeasure Path3} {S T : Set (ProbabilityMeasure Path3)}
variable {E : Set Path3} {ha : 0 < a}

def InvariantSet (μ : ProbabilityMeasure Path3) (E : Set Path3) : Prop :=
  MeasurableSet E ∧ ∀ k, roll k ⁻¹' E =ᵐ[(μ : Measure Path3)] E

theorem invariant_compl (h : InvariantSet μ E) : InvariantSet μ Eᶜ := by
  refine ⟨h.1.compl,fun k => ?_⟩
  filter_upwards [h.2 k] with x hx
  exact not_congr hx

def sectionLaw (h : (μ : Measure Path3) E ≠ 0) : ProbabilityMeasure Path3 :=
  ⟨((μ : Measure Path3) E)⁻¹ • (μ : Measure Path3).restrict E,⟨by
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,ENNReal.inv_mul_cancel h
      (measure_ne_top _ _)]⟩⟩

theorem section_full (h : (μ : Measure Path3) E ≠ 0) (he : MeasurableSet E) :
    (sectionLaw h : Measure Path3) E = 1 := by
  change (((μ : Measure Path3) E)⁻¹ • (μ : Measure Path3).restrict E) E = _
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply he,Set.inter_self,
    ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

theorem restrict_roll (hi : ∀ k, μ.map (roll k) = μ) (he : InvariantSet μ E) (k : ℤ) :
    ((μ : Measure Path3).restrict E).map (roll k) = (μ : Measure Path3).restrict E := by
  rw [←Measure.restrict_congr_set (he.2 k),←Measure.restrict_map (roll_cont k).measurable he.1,
    ←ProbabilityMeasure.toMeasure_map, hi,Measure.restrict_congr_set (he.2 k)]

theorem section_roll (hi : ∀ k, μ.map (roll k) = μ) (he : InvariantSet μ E)
    (h : (μ : Measure Path3) E ≠ 0) (k : ℤ) :
    (sectionLaw h).map (roll k) = sectionLaw h := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change (((μ : Measure Path3) E)⁻¹ • (μ : Measure Path3).restrict E).map (roll k) = _
  rw [Measure.map_smul _ (roll_cont k).measurable.aemeasurable,restrict_roll hi he]
  rfl

theorem section_int {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : (μ : Measure Path3) E ≠ 0) (f : Path3 → V) :
    (μ : Measure Path3).real E • (∫ X, f X ∂(sectionLaw h : Measure Path3)) =
      ∫ X in E, f X ∂(μ : Measure Path3) := by
  change _ • (∫ X, f X ∂(((μ : Measure Path3) E)⁻¹ • (μ : Measure Path3).restrict E)) = _
  have hn : (μ : Measure Path3).real E ≠ 0 :=
    (ENNReal.toReal_pos h (measure_ne_top _ _)).ne'
  rw [integral_smul_measure,ENNReal.toReal_inv,←Measure.real,smul_inv_smul₀ hn]

theorem section_split (he : MeasurableSet E) (h : (μ : Measure Path3) E ≠ 0)
    (hc : (μ : Measure Path3) Eᶜ ≠ 0) : Splits μ (sectionLaw h) (sectionLaw hc) := by
  refine ⟨(μ : Measure Path3).real E,(μ : Measure Path3).real Eᶜ,
    ENNReal.toReal_pos h (measure_ne_top _ _),ENNReal.toReal_pos hc (measure_ne_top _ _),?_,?_⟩
  · rw [measureReal_compl he];simp [Measure.real]
  intro f hf
  rw [av,av,av,←smul_eq_mul,←smul_eq_mul,section_int h,section_int hc,
    setIntegral_compl he (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  ring

end Mimics.Quad

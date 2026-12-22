module

public import Mimics.MixingEvents
public import Mimics.Shift
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section
/-! The original L1 mixing interface. Integrate the event limit on [0,1]
by the layer-cake formula. No regularity of the weight is assumed. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace Mimics

theorem bounded_event_limit {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] (F : ℕ → Set X) (c : ℝ)
    (mix : ∀ E, MeasurableSet E →
      Tendsto (fun n => P.real (E ∩ F n)) atTop (𝓝 (P.real E * c)))
    (g : X → ℝ) (hg : Measurable g) (hb : ∀ x, g x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => ∫ x in F n, g x ∂P) atTop (𝓝 ((∫ x, g x ∂P) * c)) := by
  let E := fun t => {x | t ≤ g x}
  have hm (t : ℝ) : MeasurableSet (E t) := measurableSet_le measurable_const hg
  have lay (ν : Measure X) [IsFiniteMeasure ν] :
      (∫ x, g x ∂ν) = ∫ t in Ioc (0 : ℝ) 1, ν.real (E t) := by
    have hi : Integrable g ν := (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
        exact (hb x).2)
    exact hi.integral_eq_integral_Ioc_meas_le (Eventually.of_forall fun x => (hb x).1)
      (Eventually.of_forall fun x => (hb x).2)
  simp only [lay, ← integral_mul_const]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro n
    have hanti : Antitone (fun t => (P.restrict (F n)).real (E t)) := by
      intro s t hst
      exact measureReal_mono fun x hx => hst.trans hx
    exact hanti.measurable.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, measureReal_restrict_apply (hm t)]
    exact measureReal_le_one
  · apply Eventually.of_forall
    intro t
    simp only [measureReal_restrict_apply (hm t)]
    exact mix _ (hm t)

theorem reference_events {P : Measure Counts} {a : ℝ} (ha : 0 < a) (h : Sampled a P)
    {E F : Set Counts} (he : MeasurableSet E) (hf : MeasurableSet F) :
    Tendsto (fun n : ℕ => P.real (E ∩ shift n ⁻¹' F)) atTop (𝓝 (P.real E * P.real F)) := by
  have hm (n : ℕ) : Measurable (shift n) := (translateIndices n).measurable
  have aux : ∀ G : Set Counts, MeasurableSet G →
      P.real G = (P.map Binary.decode).real (Binary.encode ⁻¹' G) := by
    intro G hG
    rw [← map_measureReal_apply Binary.encode_meas hG, Binary.roundtrip h]
  have heq (n : ℕ) : P.real (E ∩ shift n ⁻¹' F) =
      (P.map Binary.decode).real ((Binary.encode ⁻¹' E) ∩
        (Binary.move n ⁻¹' (Binary.encode ⁻¹' F))) := aux _ (he.inter (hm n hf))
  simp_rw [heq, aux _ he, aux _ hf]
  exact Binary.mixing_all ha (Binary.decodes h) _ _ (Binary.encode_meas he) (Binary.encode_meas hf)

theorem reference_mixing {P : Measure Counts} {a : ℝ} (ha : 0 < a) (h : Sampled a P) :
    MixingInput P (fun n : ℕ => translateIndices (n : ℤ)) := by
  let _ := h.1
  intro g hg hb F hf
  exact bounded_event_limit (P := P) (fun n => shift n ⁻¹' F) (P.real F)
    (fun _ he => reference_events ha h he hf) g hg hb

/-- Exactly two substantive inputs remain here, sampling and common mass. -/
theorem common_after_reference {P Q : Measure Counts} {a B : ℝ} {ha : 0 < a}
    (h : Sampled a P) (hp : FixedClass ha B P)
    (hc : ∃ μ : Measure Counts, 0 < μ.real univ ∧ ∀ R, FixedClass ha B R → μ ≤ R)
    (hq : FixedClass ha B Q) : Q = P :=
  common_fixed hp (reference_mixing ha h) hc hq

end Mimics

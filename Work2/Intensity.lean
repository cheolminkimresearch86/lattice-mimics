module

public import Work2.PairMeasurability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-! Unit intensity identifies the entire first-moment measure with Lebesgue
measure; in particular every locally finite sample has temperate growth almost surely. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Work2.Model

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem meanMeasure_eq_volume (hX : Measurable X) (hu : UnitIntensity P X) :
    P.bind (fun ω => (X ω).countingMeasure) = volume := by
  symm
  apply Measure.ext_of_Ico
  intro a b hab
  have hm : Measurable (fun ω => (X ω).countingMeasure) := Config.measurable_countingMeasure.comp hX
  rw [Measure.bind_apply measurableSet_Ico hm.aemeasurable,
    Real.volume_Ico]
  have he := hu a b hab.le
  have hi : Integrable (fun ω => (X ω).realCount (Ico a b)) P :=
    Integrable.of_integral_ne_zero (by rw [he]; exact (sub_pos.mpr hab).ne')
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => ENNReal.toReal_nonneg))]
  apply lintegral_congr
  intro ω
  rw [Config.realCount, ← Config.countingMeasure_apply _ measurableSet_Ico,
    ENNReal.ofReal_toReal (measure_Ico_lt_top.ne)]

theorem ae_temperate (hX : Measurable X) (hu : UnitIntensity P X) :
    ∀ᵐ ω ∂P, (X ω).countingMeasure.HasTemperateGrowth := by
  obtain ⟨k,hk⟩ := (inferInstance : (volume : Measure ℝ).HasTemperateGrowth).exists_integrable
  let w (x : ℝ) := (1 + ‖x‖) ^ (-(k : ℝ))
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hm : Measurable (fun ω => (X ω).countingMeasure) := Config.measurable_countingMeasure.comp hX
  have hmass : (∫⁻ ω, ∫⁻ x, ‖w x‖ₑ ∂(X ω).countingMeasure ∂P) < ∞ := by
    rw [← Measure.lintegral_bind hm.aemeasurable hw.enorm.aemeasurable,
        meanMeasure_eq_volume hX hu]
    exact hk.hasFiniteIntegral
  have H := ae_lt_top ((Measure.measurable_lintegral hw.enorm).comp
    hm) hmass.ne
  filter_upwards [H] with ω hω
  exact ⟨k, hw.aestronglyMeasurable, hω⟩

theorem ae_integrable_schwartz (hX : Measurable X) (hu : UnitIntensity P X) :
    ∀ᵐ ω ∂P, ∀ f : SchwartzMap ℝ ℂ, Integrable f (X ω).countingMeasure := by
  filter_upwards [ae_temperate hX hu] with ω hω
  letI := hω
  exact fun f => f.integrable

#print axioms meanMeasure_eq_volume
#print axioms ae_temperate
#print axioms ae_integrable_schwartz
end Work2.Model

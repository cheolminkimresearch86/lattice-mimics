module

public import Mimics.Targets
public import Work2.W8RobustDensity

@[expose] public section
/-! Paper I, §2.1. The unchanged W17 Gram and eigenvalue arguments
are valid at every order, including at repeated coordinates. -/
noncomputable section
open MeasureTheory Set Work2.Model Work2.W8
namespace Mimics

theorem sineDensity_bounds {r : ℕ} (x : Coordinates r) :
    0 ≤ sineDensity x ∧ sineDensity x ≤ 1 :=
  ⟨(sinc_gram_psd x).det_nonneg, (le_abs_self _).trans (abs_sineDensity_le_one x)⟩

theorem continuous_density (r : ℕ) : Continuous (@sineDensity r) := by
  apply Continuous.matrix_det
  exact continuous_pi fun i => continuous_pi fun j =>
    Work2.continuous_sineKernel.comp ((continuous_apply i).sub (continuous_apply j))

theorem reference_norm {r : ℕ} (F : SchwartzMap (Coordinates r) ℂ) (x : Coordinates r) :
    ‖F x * (sineDensity x : ℂ)‖ ≤ ‖F x‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_sineDensity_le_one x)

theorem reference_integrable {r : ℕ} (F : SchwartzMap (Coordinates r) ℂ) :
    Integrable (fun x => F x * (sineDensity x : ℂ)) := by
  exact F.integrable.norm.mono'
    (F.continuous.measurable.mul (Complex.measurable_ofReal.comp
      (continuous_density r).measurable)).aestronglyMeasurable (ae_of_all _ (reference_norm F))

theorem reference_bound {r : ℕ} (F : SchwartzMap (Coordinates r) ℂ) :
    ‖∫ x, F x * (sineDensity x : ℂ)‖ ≤ ∫ x, ‖F x‖ :=
  (norm_integral_le_integral_norm _).trans
    (integral_mono (reference_integrable F).norm F.integrable.norm (reference_norm F))

end Mimics

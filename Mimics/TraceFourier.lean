module

public import Mimics.WideSimple
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

open SchwartzMap
open scoped FourierTransform ContDiff
variable {r : ℕ}

/- Product-coordinate Fourier conventions follow Work 2, FourierTrace and Marginal.
   Both directions are used here to preserve the topology for unbounded spectra. -/
abbrev Space (r : ℕ) := EuclideanSpace ℝ (Fin r)
abbrev chart (r : ℕ) : Space r ≃L[ℝ] Coordinates r :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => ℝ)
abbrev Test (r : ℕ) := SchwartzMap (Coordinates r) ℂ

def pull (r : ℕ) : Test r →L[ℂ] SchwartzMap (Space r) ℂ :=
  compCLMOfContinuousLinearEquiv ℂ (chart r)
def push (r : ℕ) : SchwartzMap (Space r) ℂ →L[ℂ] Test r :=
  compCLMOfContinuousLinearEquiv ℂ (chart r).symm

theorem pull_push (f : SchwartzMap (Space r) ℂ) : pull r (push r f) = f := by
  ext x
  change f ((chart r).symm (chart r x)) = f x
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem push_pull (f : Test r) : push r (pull r f) = f := by
  ext x
  change f (chart r ((chart r).symm x)) = f x
  rw [ContinuousLinearEquiv.apply_symm_apply]

def spectrum (r : ℕ) : Test r →L[ℂ] Test r :=
  (push r).comp ((FourierTransform.fourierCLM ℂ _).comp (pull r))
def synth (r : ℕ) : Test r →L[ℂ] Test r :=
  (push r).comp ((FourierTransform.fourierInvCLM ℂ _).comp (pull r))

theorem invert (F : Test r) : synth r (spectrum r F) = F := by
  change push r (𝓕⁻ (pull r (push r (𝓕 (pull r F))))) = F
  rw [pull_push,FourierTransform.fourierInv_fourier_eq,push_pull]

theorem recover (F : Test r) : spectrum r (synth r F) = F := by
  change push r (𝓕 (pull r (push r (𝓕⁻ (pull r F))))) = F
  rw [pull_push,FourierTransform.fourier_fourierInv_eq,push_pull]

theorem fourier_chart (F : Test r) (ξ : Space r) :
    𝓕 (fun x : Space r => F (chart r x)) ξ = Work2.Model.fourier F (chart r ξ) := by
  rw [Real.fourier_eq', Work2.Model.fourier]
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin r)).integral_comp']
  congr 1
  funext x
  simp [PiLp.inner_apply, smul_eq_mul, mul_comm, chart, MeasurableEquiv.toLp]
  exact mul_comm _ _

theorem spectrum_eq (F : Test r) : ⇑(spectrum r F) = Work2.Model.fourier F := by
  funext ξ
  change 𝓕 (pull r F) ((chart r).symm ξ) = _
  rw [fourier_coe]
  change 𝓕 (fun x : Space r => F (chart r x)) ((chart r).symm ξ) = _
  rw [fourier_chart,ContinuousLinearEquiv.apply_symm_apply]

theorem fourier_synth (F : Test r) : Work2.Model.fourier (synth r F) = ⇑F := by
  rw [←spectrum_eq,recover]

theorem analyze_inj {F G : Test r} (h : Work2.Model.fourier F = Work2.Model.fourier G) : F = G := by
  rw [←spectrum_eq,←spectrum_eq] at h
  have he : spectrum r F = spectrum r G := DFunLike.coe_injective h
  exact (invert F).symm.trans ((congrArg (synth r) he).trans (invert G))

theorem inversion (F : Test r) (x : Coordinates r) :
    F x = ∫ ξ : Coordinates r, Complex.exp (((2 * Real.pi * ∑ i, ξ i * x i : ℝ) : ℂ) *
      Complex.I) * Work2.Model.fourier F ξ := by
  conv_lhs => rw [←invert F]
  change 𝓕⁻ (pull r (spectrum r F)) ((chart r).symm x) = _
  rw [fourierInv_coe,Real.fourierInv_eq']
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin r)).integral_comp']
  congr 1
  funext ξ
  change Complex.exp _ • (spectrum r F (chart r ξ)) = _
  rw [spectrum_eq]
  simp [PiLp.inner_apply,smul_eq_mul,chart,MeasurableEquiv.toLp,mul_comm]
  exact mul_comm _ _

end Mimics.HalfTest

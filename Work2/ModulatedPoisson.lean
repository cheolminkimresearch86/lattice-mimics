module

public import Work2.Poisson
public import Work2.SineFourier

@[expose] public section

/-! Dual Poisson summation on the half grid, including continuous modulation
through the closed band [-1,1]. The input test itself has strictly smaller band. -/

open Set MeasureTheory SchwartzMap
open scoped FourierTransform
namespace Work2

theorem poisson_half_modulated (f : SchwartzMap ℝ ℂ)
    (hf : tsupport (fourierTransformCLM ℝ f) ⊆ Ioo (-1) 1) (t : ℝ) (ht : |t| ≤ 1) :
    (∑' k : ℤ, f ((k:ℝ)/2) * fourier k ((t/2:ℝ) : UnitAddCircle)) =
      2 * fourierTransformCLM ℝ f (-t) := by
  let g : SchwartzMap ℝ ℂ := (FourierTransform.fourierCLE ℝ (SchwartzMap _ _)).symm (dilateHalf f)
  have hforward (k : ℤ) : fourierTransformCLM ℝ g k = f ((k:ℝ)/2) := by
    have he : FourierTransform.fourierCLE ℝ (SchwartzMap _ _) g = dilateHalf f := (FourierTransform.fourierCLE ℝ (SchwartzMap _ _)).apply_symm_apply _
    exact (congrArg (fun F : SchwartzMap ℝ ℂ => F k) he).trans (dilateHalf_apply _ _)
  have hg (u : ℝ) : g u = 2 * fourierTransformCLM ℝ f (2*(-u)) := by
    change fourierTransformCLM ℝ (dilateHalf f) (-u) = _
    exact fourier_dilateHalf _ _
  have h := g.tsum_eq_tsum_fourier (t/2)
  change (∑' k : ℤ, g (t/2 + k)) = ∑' k : ℤ, fourierTransformCLM ℝ g k * fourier k (↑(t/2:ℝ) : UnitAddCircle) at h
  simp_rw [hforward] at h
  rw [← h, tsum_eq_single 0]
  · rw [hg]; congr 2; push_cast; ring
  · intro k hk
    rw [hg]
    apply mul_eq_zero_of_right
    apply image_eq_zero_of_notMem_tsupport
    intro hbad
    obtain ⟨hl,hr⟩ := hf hbad
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
    have hk₁ : (-1:ℝ) < k := by linarith
    have hk₂ : (k:ℝ) < 1 := by linarith
    have h₁ : (-1:ℤ) < k := by exact_mod_cast hk₁
    have h₂ : k < (1:ℤ) := by exact_mod_cast hk₂
    omega

/-- Same formula written directly as the equality of the grid sum and the
physical-space integral of the modulated function. -/
theorem poisson_half_wave (f : SchwartzMap ℝ ℂ)
    (hf : tsupport (fourierTransformCLM ℝ f) ⊆ Ioo (-1) 1) (t : ℝ) (ht : |t| ≤ 1) :
    (∑' k : ℤ, f ((k:ℝ)/2) * Complex.exp (((2*Real.pi*t*((k:ℝ)/2):ℝ):ℂ)*Complex.I)) =
      2 * ∫ x : ℝ, f x * Complex.exp (((2*Real.pi*t*x:ℝ):ℂ)*Complex.I) := by
  have he (k : ℤ) : fourier k ((t/2:ℝ) : UnitAddCircle) =
      Complex.exp (((2*Real.pi*t*((k:ℝ)/2):ℝ):ℂ)*Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast; ring
  have h := poisson_half_modulated f hf t ht
  simp_rw [he] at h
  rw [h, fourierTransformCLM_apply, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast; ring

#print axioms poisson_half_modulated
#print axioms poisson_half_wave
end Work2

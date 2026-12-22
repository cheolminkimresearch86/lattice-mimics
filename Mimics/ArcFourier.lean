module

public import Mimics.ArcMap
public import Work2.W8CutoffEnvelope

@[expose] public section
noncomputable section
namespace Mimics.Spectrum
open AddCircle Set MeasureTheory Work2
open scoped InnerProductSpace Real
abbrev basis : HilbertBasis ℤ ℂ H := fourierBasis

theorem L2_coefficient (a : ℝ) (i j : ℤ) :
    basis.repr (projection a (basis j)) i =
    fourierCoeff ((band a).indicator (fourier j : Circle1 → ℂ)) i := by
  rw [basis,fourierBasis_repr]
  unfold fourierCoeff
  apply integral_congr_ae
  change (fun x => _ • (project a (fourierBasis j)) x) =ᵐ[μ] _
  filter_upwards [project_ae a (fourierBasis j), coeFn_fourierLp (T := (1:ℝ)) 2 j]
    with t ht he
  rw [ht,coe_fourierBasis]
  by_cases h : t ∈ band a <;> simp only [Set.indicator,h,ite_true,ite_false,he]

theorem product_modulation (i j : ℤ) (x : ℝ) :
    fourier (-i) (x : Circle1) * fourier j (x : Circle1) = modulation x ((j:ℝ)-i) := by
  rw [fourier_coe_apply,fourier_coe_apply,← Complex.exp_add,modulation]
  congr 1
  push_cast
  ring

theorem coeff_integral {a : ℝ} (ha : a < 1) (i j : ℤ) :
    fourierCoeff ((band a).indicator (fourier j : Circle1 → ℂ)) i =
    Cutoffs.inverse (Cutoffs.box (a/2)) ((j:ℝ)-i) := by
  let J := Ioc (-(1/2:ℝ)) (-(1/2)+1)
  let F : ℝ → ℂ := fun x => modulation x ((j:ℝ)-i) * (Cutoffs.box (a/2) x : ℂ)
  have he : J.indicator F = F := by
    ext x
    by_cases h : x ∈ J
    · rw [indicator_of_mem h]
    · have hg : x ∉ Icc (-(a/2)) (a/2) := by
        intro hx
        exact h (by constructor <;> linarith [hx.1,hx.2])
      rw [indicator_of_notMem h]
      unfold F Cutoffs.box
      rw [indicator_of_notMem hg]
      simp
  have hint : (∫ x in J, F x) = Cutoffs.inverse (Cutoffs.box (a/2)) ((j:ℝ)-i) := by
    rw [← integral_indicator (show MeasurableSet J from measurableSet_Ioc),he]
    rfl
  rw [fourierCoeff_eq_intervalIntegral _ _ (-(1/2:ℝ)),one_div,inv_one,one_smul,
    intervalIntegral.integral_of_le (by norm_num),← hint]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change fourier (-i) (x : Circle1) • (band a).indicator (fourier j : Circle1 → ℂ) x = F x
  rw [smul_eq_mul]
  by_cases h : x ∈ Icc (-(a/2)) (a/2)
  · rw [indicator_of_mem ((band_real ha hx).mpr h),product_modulation]
    simp [F,Cutoffs.box,h]
  · rw [indicator_of_notMem (mt (band_real ha hx).mp h)]
    simp [F,Cutoffs.box,h]

theorem projection_kernel {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (i j : ℤ) :
    basis.repr (projection a (basis j)) i = (Kernel a i j : ℂ) := by
  rw [L2_coefficient,coeff_integral ha.2,Cutoffs.inverse_box (half_pos ha.1),
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Kernel]
  rw [show a*((j:ℝ)-i) = -(a*((i:ℝ)-j)) by ring,sineKernel_neg,Complex.ofReal_mul]

end Mimics.Spectrum

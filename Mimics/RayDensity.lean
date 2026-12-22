module

public import Mimics.RayCoordinates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

def omegaD (R y z : ℝ) := √(R^2-y^2) / (π * √(z^2-R^2) * |z-y|)

def sweep (R y : ℝ) : Measure ℝ :=
  (volume.restrict (rays R)).withDensity (fun z => ENNReal.ofReal (omegaD R y z))

theorem omega_meas (R y : ℝ) : Measurable (fun z => ENNReal.ofReal (omegaD R y z)) := by
  unfold omegaD; fun_prop

theorem omega_nn (R y z : ℝ) : 0 ≤ omegaD R y z := by unfold omegaD; positivity

def speed (R y t : ℝ) := -(R*(R^2-y^2)*sin t)/(y-R*cos t)^2

theorem outside_deriv (ht : t ∈ angles R y) :
    HasDerivWithinAt (outside R y) (speed R y t) (angles R y) t := by
  have h1 := (Real.hasDerivAt_cos t).const_mul (R*y)
  have h2 := (Real.hasDerivAt_cos t).const_mul R
  convert ((h1.const_sub (R^2)).div (h2.const_sub y) ht.2).hasDerivWithinAt using 1
  · rfl
  · unfold speed; ring

theorem radius_square (hy : |y| < R) (ht : t ∈ angles R y) :
    √(outside R y t ^ 2 - R^2) = R*√(R^2-y^2)*sin t / |y-R*cos t| := by
  have hr := (abs_nonneg y).trans_lt hy
  have hp := disk_pos hy
  have hs := sin_pos_of_pos_of_lt_pi ht.1.1 ht.1.2
  rw [outside_sq ht,sqrt_div (by positivity),sqrt_mul (by positivity),sqrt_mul (by positivity),
    sqrt_sq hr.le,sqrt_sq hs.le,sqrt_sq_eq_abs]

theorem jacobian (hy : |y| < R) (ht : t ∈ angles R y) :
    |speed R y t| * omegaD R y (outside R y t) = π⁻¹ := by
  have hr := (abs_nonneg y).trans_lt hy
  have hp := disk_pos hy
  have hs := sin_pos_of_pos_of_lt_pi ht.1.1 ht.1.2
  have he := ht.2
  have hh := abs_pos.mpr he
  have hk := Real.pi_pos
  rw [omegaD,radius_square hy ht,jump_ray ht,abs_div,abs_of_pos hp,speed,abs_div,abs_neg,
    abs_of_pos (by positivity),abs_of_pos (sq_pos_of_ne_zero he),←sq_abs (y-R*cos t)]
  field_simp

theorem cos_fiber (u : ℝ) : ∀ᵐ t : ℝ, t ∈ Set.Ioo (0:ℝ) π → cos t ≠ u := by
  filter_upwards [volume.ae_ne (arccos u)] with t ht h he
  exact ht (by rw [←he,arccos_cos h.1.le h.2.le])

theorem angles_ae (hr : 0 < R) (y : ℝ) : angles R y =ᵐ[volume] Set.Ioo (0:ℝ) π := by
  filter_upwards [cos_fiber (y/R)] with t ht
  exact ⟨fun h => h.1,fun h => ⟨h,fun he =>
    ht h ((eq_div_iff hr.ne').mpr (by linarith))⟩⟩

theorem density_integral (R y : ℝ) (f : ℝ → ℝ) :
    (∫ z, f z ∂sweep R y) = ∫ z in rays R, omegaD R y z * f z := by
  rw [sweep,integral_withDensity_eq_integral_toReal_smul (omega_meas R y)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (omega_nn _ _ _),smul_eq_mul]

theorem sweep_integral (hy : |y| < R) (f : ℝ → ℝ) :
    (∫ z, f z ∂sweep R y) = π⁻¹ * ∫ t in Set.Ioo (0:ℝ) π, f (outside R y t) := by
  have hr := (abs_nonneg y).trans_lt hy
  rw [density_integral,←rays_exact hy,
    integral_image_eq_integral_abs_deriv_smul (angle_meas R y)
      (fun _ h => outside_deriv h) (outside_inj hy),
    ←Measure.restrict_congr_set (angles_ae hr y),←integral_const_mul]
  apply setIntegral_congr_fun (angle_meas _ _)
  intro t ht
  dsimp only
  rw [smul_eq_mul,←mul_assoc,jacobian hy ht]

theorem sweep_integrable (hy : |y| < R) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun t => f (outside R y t)) (Set.Ioo (0:ℝ) π)) :
    Integrable f (sweep R y) := by
  rw [sweep,integrable_withDensity_iff_integrable_smul' (omega_meas R y)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (omega_nn _ _ _),smul_eq_mul]
  rw [←rays_exact hy]
  apply (integrableOn_image_iff_integrableOn_abs_deriv_smul (angle_meas R y)
    (fun _ h => outside_deriv h) (outside_inj hy) _).mpr
  have hh : IntegrableOn (fun t => π⁻¹ * f (outside R y t)) (angles R y) :=
    ((hf.mono_set (s:=angles R y) fun _ ht => ht.1).const_mul π⁻¹)
  refine hh.congr_fun ?_ (angle_meas _ _)
  intro t ht
  dsimp only
  rw [smul_eq_mul,←mul_assoc,jacobian hy ht]

theorem sweep_prob (hy : |y| < R) : IsProbabilityMeasure (sweep R y) := by
  have hu := sweep_integral hy (fun _ => 1)
  rw [integral_const,smul_eq_mul,mul_one,setIntegral_const,smul_eq_mul,mul_one,
    Real.volume_real_Ioo,sub_zero,max_eq_left Real.pi_pos.le,inv_mul_cancel₀ Real.pi_pos.ne'] at hu
  constructor
  exact (ENNReal.toReal_eq_one_iff _).mp hu

end Mimics.Endpoint

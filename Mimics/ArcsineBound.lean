module

public import Mimics.SweepFubini

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

theorem arcsine_integral (hr : 0 < R) :
    Integrable (fun y => 1/√(R^2-y^2)) (innerVol R) ∧
    (∫ y, 1/√(R^2-y^2) ∂innerVol R) = π := by
  have hc : ContinuousOn (fun y => arcsin (y/R)) (Set.Icc (-R) R) :=
    (continuous_arcsin.comp (continuous_id'.div_const R)).continuousOn
  have hd : ∀ y ∈ Set.Ioo (-R) R, HasDerivAt (fun t => arcsin (t/R)) (1/√(R^2-y^2)) y :=
    fun _ hy => asin_deriv (abs_lt.mpr hy)
  have hle : -R ≤ R := by linarith
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd (fun _ _ => by positivity)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr hi)
  rw [intervalIntegral.integral_of_le hle,neg_div,div_self hr.ne',arcsin_one,arcsin_neg_one] at he
  rw [innerVol,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ⟨hi,he.trans (by ring)⟩

theorem root_ext (hr : 0 < R) (hz : R < |z|) : 0 < z^2-R^2 := by
  nlinarith [sq_abs z]

theorem omega_major (hy : |y| < R) (hz : R < |z|) :
    omegaD R y z ≤ 2*R/(π*√(z^2-R^2)) * (1/√(R^2-y^2)) := by
  have hr := (abs_nonneg y).trans_lt hy
  have h0 := disk_pos hy
  have h1 := root_ext hr hz
  have h2 : 0 < |z-y| := by linarith [abs_sub_abs_le_abs_sub z y]
  rw [omegaD]
  field_simp
  rw [sq_sqrt h0.le]
  nlinarith [abs_sub_abs_le_abs_sub z y,sq_abs y,sq_nonneg (R-|y|)]

theorem along_int (hr : 0 < R) (hz : R < |z|) :
    Integrable (fun y => omegaD R y z) (innerVol R) := by
  apply ((arcsine_integral hr).1.const_mul (2*R/(π*√(z^2-R^2)))).mono'
  · apply Measurable.aestronglyMeasurable
    unfold omegaD;fun_prop
  filter_upwards [inside_ae R] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (omega_nn _ _ _)]
  exact omega_major hy hz

theorem corr_int (hr : 0 < R) (hb : BddData R A h) (hz : R < |z|) :
    Integrable (fun y => h y * omegaD R y z) (innerVol R) := by
  apply (along_int hr hz).bdd_mul (c:=A) hb.1
  simpa only [Real.norm_eq_abs] using hb.2

theorem tip_bound (hr : 0 < R) (ha : 0 ≤ A) (hb : BddData R A h) (hz : R < |z|) :
    |correction R h z| ≤ 2*A*R/√(z^2-R^2) := by
  apply (correction_abs R h z).trans
  apply (integral_mono_ae (corr_int hr hb.abs hz)
    ((arcsine_integral hr).1.const_mul (A*(2*R/(π*√(z^2-R^2))))) ?_).trans_eq
  · rw [integral_const_mul,(arcsine_integral hr).2]
    have hp := pi_pos
    field_simp
  filter_upwards [inside_ae R,hb.2] with y hy hh
  rw [mul_assoc]
  exact mul_le_mul hh (omega_major hy hz) (omega_nn _ _ _) ha

theorem exterior_bound (hr : 0 < R) (ha : 0 ≤ A) (hb : BddData R A h)
    (hz : 2*R ≤ |z|) :
    |correction R h z| ≤ 8*A*R^2/(π*|z|^2) := by
  apply (correction_abs R h z).trans
  apply (integral_mono_ae (corr_int hr hb.abs (by linarith : R < |z|))
    (integrable_const (A*(4*R/(π*|z|^2)))) ?_).trans_eq
  · rw [innerVol,setIntegral_const,Real.volume_real_Ioo,max_eq_left (by linarith),smul_eq_mul]
    ring
  filter_upwards [inside_ae R,hb.2] with y hy hh
  exact mul_le_mul hh (far_envelope hy hz) (omega_nn _ _ _) ha

end Mimics.Endpoint

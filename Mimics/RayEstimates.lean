module

public import Mimics.ConstantSurplus
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

abbrev innerVol (R : ℝ) : Measure ℝ := volume.restrict (Set.Ioo (-R) R)
abbrev outerVol (R : ℝ) : Measure ℝ := volume.restrict (rays R)
def correction (R : ℝ) (h : ℝ → ℝ) (z : ℝ) := ∫ y, h y * omegaD R y z ∂innerVol R
def kernel (R : ℝ) (p : ℝ × ℝ) := omegaD R p.1 p.2
def BddData (R A : ℝ) (h : ℝ → ℝ) :=
  AEStronglyMeasurable h (innerVol R) ∧ ∀ᵐ y ∂innerVol R, |h y| ≤ A

theorem inside_ae (R : ℝ) : ∀ᵐ y ∂innerVol R, |y| < R := by
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:= -R) (b:=R))] with y hy
  exact abs_lt.mpr hy

theorem bounded_integrable (hb : BddData R A h) : Integrable h (innerVol R) := by
  apply (integrable_const (μ:=innerVol R) A).mono' hb.1
  simpa only [Real.norm_eq_abs] using hb.2

theorem log_loc (x a b : ℝ) : IntegrableOn (fun z => log |x-z|) (Set.Ioo a b) := by
  have hi := (intervalIntegral.intervalIntegrable_log' (a:=x-a) (b:=x-b)).comp_sub_left x
  simp only [sub_sub_cancel] at hi
  simp only [log_abs]
  exact (integrableOn_Ioc_iff_integrableOn_Ioo).mp hi.1

theorem kernel_mass (hy : |y| < R) :
    Integrable (omegaD R y) (outerVol R) ∧ (∫ z, omegaD R y z ∂outerVol R) = 1 := by
  have := sweep_prob hy
  have hi := integrable_const (μ:=sweep R y) (1:ℝ)
  rw [sweep,integrable_withDensity_iff_integrable_smul' (omega_meas R y)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  have hu := density_integral R y (fun _ => 1)
  simp only [ENNReal.toReal_ofReal (omega_nn _ _ _),smul_eq_mul,mul_one] at hi
  simp only [integral_const,smul_eq_mul,mul_one,probReal_univ] at hu
  exact ⟨hi,hu.symm⟩

theorem kernel_log (hy : |y| < R) (hx : |x| ≠ R) (hne : x ≠ y) :
    Integrable (fun z => omegaD R y z * log |x-z|) (outerVol R) ∧
    (∫ z, omegaD R y z * log |x-z| ∂outerVol R) =
      log |x-y| + if |x| < R then gain R x y else 0 := by
  obtain ⟨hi,he⟩ := (lemma_8_1 hy).2 x hx hne
  rw [sweep,integrable_withDensity_iff_integrable_smul' (omega_meas R y)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  simp only [ENNReal.toReal_ofReal (omega_nn _ _ _),smul_eq_mul] at hi
  rw [density_integral] at he
  exact ⟨hi,(sub_eq_iff_eq_add.mp he).trans (add_comm _ _)⟩

theorem near_envelope (hy : |y| < R) (hz : R < |z|) (hδ : 0 < δ) (ht : δ ≤ |z|-R) :
    omegaD R y z ≤ R/(π*δ*δ) := by
  have hr := (abs_nonneg y).trans_lt hy
  have hu : δ ≤ |z-y| := by linarith [abs_sub_abs_le_abs_sub z y]
  have hw : δ ≤ √(z^2-R^2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_abs z,mul_nonneg hr.le hδ.le]
  have hs : √(R^2-y^2) ≤ R := sqrt_le_iff.mpr ⟨hr.le,by nlinarith⟩
  exact div_le_div₀ hr.le hs (by positivity)
    (mul_le_mul (mul_le_mul_of_nonneg_left hw pi_pos.le) hu hδ.le (by positivity))

theorem far_envelope (hy : |y| < R) (hz : 2*R ≤ |z|) :
    omegaD R y z ≤ 4*R/(π*|z|^2) := by
  have hr := (abs_nonneg y).trans_lt hy
  have hp : 0 < |z| := by linarith
  have he := near_envelope hy (by linarith : R < |z|) (half_pos hp) (by linarith)
  exact he.trans_eq (by ring)

end Mimics.Endpoint

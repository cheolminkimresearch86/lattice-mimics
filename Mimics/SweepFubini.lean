module

public import Mimics.RayEstimates

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

def jointDensity (R : ℝ) (h f : ℝ → ℝ) (p : ℝ × ℝ) := h p.1 * (kernel R p * f p.2)

theorem mass_integrable (R : ℝ) :
    Integrable (kernel R) ((innerVol R).prod (outerVol R)) := by
  apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable; unfold kernel omegaD;fun_prop)).mpr
  constructor
  · filter_upwards [inside_ae R] with y hy
    exact (kernel_mass hy).1
  · apply (integrable_const (μ:=innerVol R) (1:ℝ)).congr
    filter_upwards [inside_ae R] with y hy
    simp only [kernel,Real.norm_eq_abs,abs_of_nonneg (omega_nn _ _ _)]
    exact (kernel_mass hy).2.symm

theorem joint_integrable (hb : BddData R A h)
    (hf : Integrable (fun p => kernel R p * f p.2) ((innerVol R).prod (outerVol R))) :
    Integrable (jointDensity R h f) ((innerVol R).prod (outerVol R)) := by
  apply hf.bdd_mul (c:=A) hb.1.comp_fst
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb.2] with p hp
  exact (Real.norm_eq_abs _).le.trans hp

theorem sweep_swap (hb : BddData R A h)
    (hf : Integrable (fun p => kernel R p * f p.2) ((innerVol R).prod (outerVol R))) :
    Integrable (fun z => correction R h z * f z) (outerVol R) ∧
    (∫ z, correction R h z * f z ∂outerVol R) =
      ∫ y, h y * ∫ z, omegaD R y z * f z ∂outerVol R ∂innerVol R := by
  have hi := joint_integrable hb hf
  have he : (fun z => correction R h z * f z) =
      fun z => ∫ y, jointDensity R h f (y,z) ∂innerVol R := by
    funext z
    rw [correction,←integral_mul_const]
    simp only [jointDensity,kernel,mul_assoc]
  rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [←integral_integral_swap (f:=fun y z => jointDensity R h f (y,z)) hi]
  apply integral_congr_ae
  filter_upwards with y
  simp only [jointDensity,kernel,integral_const_mul]

theorem correction_mass (hb : BddData R A h) :
    Integrable (correction R h) (outerVol R) ∧
    (∫ z, correction R h z ∂outerVol R) = ∫ y, h y ∂innerVol R := by
  have hh := sweep_swap (f:=fun _ => 1) hb (by simpa using mass_integrable R)
  simp only [mul_one] at hh
  refine ⟨hh.1,hh.2.trans (integral_congr_ae ?_)⟩
  filter_upwards [inside_ae R] with y hy
  rw [(kernel_mass hy).2,mul_one]

theorem correction_abs (R : ℝ) (h : ℝ → ℝ) (z : ℝ) :
    |correction R h z| ≤ correction R (fun y => |h y|) z := by
  unfold correction
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (omega_nn _ _ _)] using
    norm_integral_le_integral_norm (μ:=innerVol R) (fun y => h y * omegaD R y z)

theorem BddData.abs (hb : BddData R A h) : BddData R A (fun y => |h y|) :=
  ⟨hb.1.norm.congr (ae_of_all _ fun _ => Real.norm_eq_abs _),by simpa only [abs_abs] using hb.2⟩

theorem BddData.l1 (hr : 0 < R) (hb : BddData R A h) :
    (∫ y, |h y| ∂innerVol R) ≤ 2*R*A := by
  apply (integral_mono_ae (bounded_integrable hb.abs) (integrable_const A) hb.2).trans_eq
  rw [innerVol,setIntegral_const,Real.volume_real_Ioo,max_eq_left (by linarith),smul_eq_mul]
  ring

theorem correction_l1 (hr : 0 < R) (hb : BddData R A h) :
    (∫ z, |correction R h z| ∂outerVol R) + (∫ y, |h y| ∂innerVol R) ≤ 4*R*A := by
  have hi := correction_mass hb.abs
  have h1 := integral_mono ((correction_mass hb).1.abs) hi.1 (correction_abs R h)
  rw [hi.2] at h1
  linarith [hb.l1 hr]

end Mimics.Endpoint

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

def bumpCost (R x δ z : ℝ) :=
  (Set.Ioo (x-δ) (x+δ)).indicator
    (fun z => 2 * (R/(π*δ*δ)) * abs (log |x-z|)) z

theorem cost_integrable (R x δ : ℝ) : Integrable (bumpCost R x δ) (outerVol R) := by
  have hh : Integrable (fun z => abs (log |x-z|)) (volume.restrict (Set.Ioo (x-δ) (x+δ))) :=
    (log_loc x (x-δ) (x+δ)).abs
  exact (IntegrableOn.integrable_indicator (hh.const_mul (2 * (R/(π*δ*δ))))
    measurableSet_Ioo).mono_measure Measure.restrict_le_self

theorem modulus_local (hy : |y| < R) (hz : R < |z|) (hδ : 0 < δ)
    (hd : 2*δ ≤ abs (|x|-R)) :
    ‖omegaD R y z * log |x-z|‖ ≤ omegaD R y z * log |x-z| +
      2*|log δ| * omegaD R y z + bumpCost R x δ z := by
  have hr := (abs_nonneg y).trans_lt hy
  have hp := omega_nn R y z
  have hl : 0 ≤ 2*|log δ| * omegaD R y z := by positivity
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
  unfold bumpCost
  by_cases h : |x-z| < δ
  · have hz1 : z ∈ Set.Ioo (x-δ) (x+δ) := by
      obtain ⟨hu,hv⟩ := abs_lt.mp h
      constructor <;> linarith
    rw [Set.indicator_of_mem hz1]
    have ht : δ ≤ |z|-R := by
      have hh := abs_sub_abs_le_abs_sub x z
      have hh' := abs_sub_abs_le_abs_sub z x
      rw [abs_sub_comm z x] at hh'
      rcases le_abs.mp hd with h1|h1 <;> linarith
    have hu := near_envelope hy hz hδ ht
    nlinarith [mul_le_mul_of_nonneg_right hu (abs_nonneg (log |x-z|)),
      mul_le_mul_of_nonneg_left (neg_le_abs (log |x-z|)) hp]
  · have hz1 : z ∉ Set.Ioo (x-δ) (x+δ) := by
      rintro ⟨hl',hu'⟩
      exact h (abs_lt.mpr ⟨by linarith,by linarith⟩)
    rw [Set.indicator_of_notMem hz1,add_zero]
    have hlog := Real.log_le_log hδ (not_lt.mp h)
    apply le_trans (mul_le_mul_of_nonneg_left (show abs (log |x-z|) ≤ log |x-z| + 2*|log δ| from
      abs_le.mpr ⟨by linarith [neg_le_abs (log δ)],by linarith [abs_nonneg (log δ)]⟩) hp)
    exact le_of_eq (by ring)

def cost (R x δ : ℝ) := 2*|log δ| + ∫ z, bumpCost R x δ z ∂outerVol R

theorem row_cost (hy : |y| < R) (hx : |x| ≠ R) (hne : x ≠ y) (hδ : 0 < δ)
    (hd : 2*δ ≤ abs (|x|-R)) :
    (∫ z, ‖omegaD R y z * log |x-z|‖ ∂outerVol R) ≤
      (log |x-y| + if |x| < R then gain R x y else 0) + cost R x δ := by
  have hl := kernel_log hy hx hne
  have hm := kernel_mass hy
  have hu := hm.1.const_mul (2*|log δ|)
  have hv := cost_integrable R x δ
  apply (integral_mono_ae hl.1.norm ((hl.1.add hu).add hv) ?_).trans_eq
  · rw [integral_add' (hl.1.add hu) hv,integral_add' hl.1 hu,hl.2,
      integral_const_mul,hm.2,mul_one,cost,add_assoc]
  · filter_upwards [ae_restrict_mem (μ:=volume) (ray_meas R)] with z hz
    exact modulus_local hy hz hδ hd

end Mimics.Endpoint

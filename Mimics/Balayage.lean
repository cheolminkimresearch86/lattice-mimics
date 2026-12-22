module

public import Mimics.RayGreen

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

theorem pole_subtract (hy : |y| < R) (hx : |x| ≠ R) (hne : x ≠ y) :
    AngleMean (fun t => log |x-outside R y t|)
      (log |x-y| + if |x| < R then gain R x y else 0) := by
  have hr := (abs_nonneg y).trans_lt hy
  have hb : osc R x y ≠ 0 := mul_ne_zero hr.ne' (sub_ne_zero.mpr hne)
  have hd := log_cos_cross (a:=y) (b:=-R) (by rw [abs_neg,abs_of_pos hr];exact hy.le)
    (neg_ne_zero.mpr hr.ne')
  rw [abs_neg,abs_of_pos hr] at hd
  have hh := (ray_num hy hx hne).sub hd
  rw [add_right_comm _ (log (R/2)),add_sub_cancel_right] at hh
  apply hh.congr
  filter_upwards [cosine_nonzero (amp R x y) hb,cosine_nonzero y (neg_ne_zero.mpr hr.ne')]
    with t h1 h2 ht
  have hu := h2 ht
  have he : x-outside R y t = -(amp R x y + osc R x y*cos t)/(y+ -R*cos t) := by
    rw [neg_mul,←sub_eq_add_neg] at hu ⊢
    unfold outside amp osc;field_simp;ring
  rw [he,abs_div,abs_neg,log_div (abs_ne_zero.mpr (h1 ht)) (abs_ne_zero.mpr hu)]

theorem lemma_8_1 (hy : |y| < R) :
    IsProbabilityMeasure (sweep R y) ∧ ∀ x : ℝ, |x| ≠ R → x ≠ y →
      Integrable (fun z => log |x-z|) (sweep R y) ∧
      (∫ z, log |x-z| ∂sweep R y) - log |x-y| = if |x| < R then gain R x y else 0 := by
  refine ⟨sweep_prob hy,fun x hx hn => ?_⟩
  have hh := pole_subtract hy hx hn
  refine ⟨sweep_integrable hy hh.1,?_⟩
  rw [sweep_integral hy,hh.2,inv_mul_cancel_left₀ pi_pos.ne',add_sub_cancel_left]

theorem singularity (hx : |x| < R) :
    Tendsto (fun y => gain R x y + log |x-y|) (𝓝[≠] x)
      (𝓝 (log (R^2-x^2) - log (R/2))) := by
  let f := fun y => (amp R x y + √(amp R x y ^ 2 - osc R x y ^ 2))/2
  have h : f x = R^2-x^2 := by
    unfold f
    rw [discriminant,←sq,Real.sqrt_sq (disk_pos hx).le,amp,←sq]
    ring
  have hc : ContinuousAt f x := by unfold f amp osc;fun_prop
  have hp : f x ≠ 0 := h.symm ▸ (disk_pos hx).ne'
  have hh := ((hc.log hp).tendsto.sub_const (log (R/2))).mono_left
    (nhdsWithin_le_nhds (s:={x}ᶜ))
  rw [h] at hh
  apply hh.congr'
  have hu : ∀ᶠ y in 𝓝[≠] x, |y| < R :=
    ((continuous_abs.tendsto x).eventually (gt_mem_nhds hx)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hu,self_mem_nhdsWithin] with y hy hn
  rw [show log (f y) = _ from green_log hx hy (Ne.symm hn)]
  ring

end Mimics.Endpoint

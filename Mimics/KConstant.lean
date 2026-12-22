module

public import Mimics.KBound

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

variable {r : ℕ} {X : Measure Config}

theorem translation_l1 (f : SchwartzMap ℝ ℂ) :
    Tendsto (fun d : ℝ => ∫⁻ u, ‖f (u-d) - f u‖ₑ) (𝓝 0) (𝓝 0) := by
  have hi : Integrable f := f.integrable
  let g (d u : ℝ) := ‖f (u-d) - f u‖ - ‖f (u-d)‖
  have hg : Tendsto (fun d => ∫ u, g d u) (𝓝 0) (𝓝 (∫ u, -‖f u‖)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖f u‖)
      (Eventually.of_forall fun d => (show Continuous (g d) by unfold g;fun_prop).aestronglyMeasurable)
      (Eventually.of_forall fun d => ae_of_all _ fun u => ?_) hi.norm (ae_of_all _ fun u => ?_)
    · have h := abs_norm_sub_norm_le (f (u-d) - f u) (f (u-d))
      rw [sub_right_comm (f (u-d)) (f u),sub_self,zero_sub,norm_neg] at h
      exact h
    · have hh : Continuous (fun d => g d u) := by unfold g;fun_prop
      simpa [g] using hh.tendsto (0:ℝ)
  rw [integral_neg] at hg
  have ht := hg.add_const (∫ u, ‖f u‖)
  rw [neg_add_cancel] at ht
  have hu := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hu
  refine hu.congr' (Eventually.of_forall fun d => ?_)
  have hd := hi.comp_sub_right d
  have hj : Integrable (fun u => f (u-d) - f u) := hd.sub hi
  unfold g
  rw [integral_sub hj.norm hd.norm,
    integral_sub_right_eq_self (fun u => ‖f u‖),sub_add_cancel,
    ofReal_integral_norm_eq_lintegral_eNorm hj]

theorem invariant_factorials (h : KLaw X) (hr : 0 < r) (F : Test r) (t : ℝ) :
    mean X (translated F (fun _ => t)) = mean X F := by
  obtain ⟨K,hK,hb⟩ := mean_bound h hr F
  have ht : Tendsto (fun c : ℝ => t/c) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  have hh := ENNReal.Tendsto.mul_const ((translation_l1 kernel).comp ht) (Or.inr hK)
  rw [zero_mul] at hh
  apply sub_eq_zero.mp
  exact eNorm_eq_zero.mp (nonpos_iff_eq_zero.mp
    (ge_of_tendsto hh ((eventually_gt_atTop (0:ℝ)).mono fun c hc => hb t c hc.ne')))

theorem moved_K (h : KLaw X) (t : ℝ) : KLaw (X.map (move t)) := by
  let _ := h.1
  refine ⟨Alignment.move_prob X t,fun r hr F hf => ?_⟩
  obtain ⟨hs,hi⟩ := full_order h hr (translated F (fun _ => t))
  refine ⟨(move t).measurableEmbedding.ae_map_iff.mpr ?_,
    (move t).measurableEmbedding.integrable_map_iff.mpr ?_, ?_⟩
  · exact hs.mono fun C hC => ((Equiv.refl (Fin r)).embeddingCongr (moveLabels t C)).summable_iff.mp hC
  · simpa only [Function.comp_def,translate_factorial] using hi
  · unfold Agrees
    rw [integral_map_equiv]
    simp_rw [translate_factorial]
    exact (invariant_factorials h hr F t).trans (h.2 r hr F hf).2.2

theorem equal_means (h : KLaw X) (t : ℝ) (hr : 0 < r) (F : Test r) :
    mean (X.map (move t)) F = mean X F := by
  unfold mean
  rw [integral_map_equiv]
  simp_rw [translate_factorial]
  exact invariant_factorials h hr F t

end Mimics.HalfTest

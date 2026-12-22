module

public import Mimics.TiltSeries

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

variable {a : ℝ} {P : Measure Counts} {c : Coeff} {θ : ℝ}

theorem reindex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hp : Sampled a P) (j : ℤ) (f : Counts → E) :
    (∫ N, f (shift j N) ∂P) = ∫ N, f N ∂P := by
  have he : P.map (translateIndices j) = P := Binary.reference_stationary hp _
  conv_rhs => rw [←he,integral_map_equiv]
  rfl

theorem term_score_section (c : Coeff) (θ : ℝ) (j : ℤ) :
    Measurable (termScore c j θ) :=
  (termScore_meas c j).comp (measurable_const.prodMk measurable_id)

theorem score_section (c : Coeff) (θ : ℝ) : Measurable (score c θ) :=
  (score_meas c).comp (measurable_const.prodMk measurable_id)

theorem section_int [IsFiniteMeasure P] (c : Coeff) (ht : θ ∈ Set.Ico (0:ℝ) 1) :
    Integrable (score c θ) P :=
  (integrable_const (ceiling c)).mono' (score_section c θ).aestronglyMeasurable
    (ae_of_all _ fun N => (Real.norm_eq_abs _).le.trans (score_bound c ht N))

theorem score_zero_of [IsFiniteMeasure P] (ht : θ ∈ Set.Ico (0:ℝ) 1)
    (h : ∀ j : ℤ, (∫ N, base c (shift j N) ∂P) = 0) :
    (∫ N, score c θ N ∂P) = 0 := by
  have hi (j) : Integrable (termScore c j θ) P :=
    (integrable_const (termCost c j)).mono' (term_score_section c θ j).aestronglyMeasurable
      (ae_of_all _ (termScore_bound c ht j))
  have hs : Summable (fun j => ∫ N, ‖termScore c j θ N‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
      ((cost_summable c).mul_left (P.real Set.univ))
    intro j
    simpa only [integral_const,smul_eq_mul] using
      integral_mono (hi j).norm (integrable_const (termCost c j)) (termScore_bound c ht j)
  unfold score
  rw [←integral_tsum_of_summable_integral_norm hi hs]
  simp only [termScore,integral_const_mul,h,mul_zero,tsum_zero]

theorem score_zero (hp : Sampled a P) (hc : balanced P c) (ht : θ ∈ Set.Ico (0:ℝ) 1) :
    (∫ N, score c θ N ∂P) = 0 := by
  let _ := hp.1
  exact score_zero_of ht (fun j => (reindex hp j (base c)).trans (base_zero hc))

theorem score_site_zero (hp : Sampled a P) (hc : balanced P c)
    (ht : θ ∈ Set.Ico (0:ℝ) 1) (i : ℤ) :
    (∫ N in Binary.occupied {i}, score c θ N ∂P) = 0 := by
  let _ := hp.1
  apply score_zero_of ht
  intro j
  have he (N : Counts) : (Binary.occupied {i}).indicator (fun M => base c (shift j M)) N =
      (Binary.occupied {i-j}).indicator (base c) (shift j N) := by
    simp [Set.indicator,Binary.occupied,shift]
  rw [←integral_indicator (Binary.occupied_meas _)]
  simp_rw [he]
  rw [reindex hp j ((Binary.occupied {i-j}).indicator (base c)),
    integral_indicator (Binary.occupied_meas _),base_site_zero hc]

end Mimics.Coupling

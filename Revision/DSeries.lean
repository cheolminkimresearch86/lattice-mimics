module
public import Revision.DGap
public import Mimics.CountMarginal
@[expose] public section
noncomputable section

/- Adapted from v1.1.0, TiltSeries.lean, with the normalized derivative. -/
section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling.Derivative

set_option maxHeartbeats 800000

open HalfTest
variable (c : Coeff)

def termCost (j : ℤ) := scale * Tail.weight j * size c
def ceiling := ∑' j, termCost c j
def termScore (j : ℤ) (θ : ℝ) (N : Counts) := pulse (θ+j) * base c (shift j N)
def score (θ : ℝ) (N : Counts) := ∑' j, termScore c j θ N

theorem cost_summable : Summable (termCost c) :=
  (Tail.weight_summable.mul_left scale).mul_right (size c)

theorem termCost_nn (j : ℤ) : 0 ≤ termCost c j :=
  mul_nonneg (mul_nonneg scale_nn (Tail.weight_nn _)) (size_nn _)

theorem ceiling_nn : 0 ≤ ceiling c := tsum_nonneg (termCost_nn _)

theorem termScore_bound {θ : ℝ} (ht : θ ∈ Set.Ico (0:ℝ) 1) (j : ℤ) (N : Counts) :
    ‖termScore c j θ N‖ ≤ termCost c j := by
  rw [Real.norm_eq_abs,termScore,abs_mul]
  exact mul_le_mul (pulse_major ht j) (base_bound c _) (abs_nonneg _)
    (mul_nonneg scale_nn (Tail.weight_nn _))

theorem termScore_meas (j : ℤ) : Measurable (Function.uncurry (termScore c j)) :=
  (pulse_cont.measurable.comp (measurable_fst.add_const (j:ℝ))).mul
    ((base_meas c).comp ((translateIndices j).measurable.comp measurable_snd))

theorem score_meas : Measurable (Function.uncurry (score c)) :=
  Measurable.tsum (fun j => termScore_meas c j)

theorem score_bound {θ : ℝ} (ht : θ ∈ Set.Ico (0:ℝ) 1) (N : Counts) :
    |score c θ N| ≤ ceiling c := by
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => termScore_bound c ht j N) (cost_summable c)
  rw [←Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun j => termScore_bound c ht j N) (cost_summable c))

theorem score_cont (N : Counts) : ContinuousOn (fun θ => score c θ N) (Set.Ico (0:ℝ) 1) := by
  apply continuousOn_tsum (f:=fun j θ => termScore c j θ N) _
    (cost_summable c) (fun j θ ht => termScore_bound c ht j N)
  intro j
  exact ((pulse_cont.comp (continuous_id.add_const (j:ℝ))).mul continuous_const).continuousOn


end Mimics.Coupling.Derivative
end

/- Adapted from v1.1.0, TiltBalance.lean, with the normalized derivative. -/
section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling.Derivative

set_option maxHeartbeats 800000

variable {a : ℝ} {P : Measure Counts} {c : Coeff} {θ : ℝ}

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


end Mimics.Coupling.Derivative
end

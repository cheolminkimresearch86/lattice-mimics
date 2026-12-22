module

public import Mimics.CountCompact

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Stability
set_option maxHeartbeats 800000

variable {μ : ℕ → Law} {ν : Law} {C K : ℝ} {f : Counts → ℝ}

def truncate (hf : Continuous f) (hk : 0 < K) : BoundedContinuousFunction Counts ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max (-K) (min K (f x)))
    (continuous_const.max (continuous_const.min hf)) K fun x => by
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem trunc_error (hf : Continuous f) (hk : 0 < K)
    (hi : Integrable (fun N => (f N)^2) (ν : Measure Counts))
    (hu : (∫ N, (f N)^2 ∂(ν : Measure Counts)) ≤ C) :
    |(∫ N, f N ∂(ν : Measure Counts)) - ∫ N, truncate hf hk N ∂(ν : Measure Counts)| ≤ C/K := by
  have h := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi).integrable
    (by norm_num)
  have hb (x : ℝ) : ‖x - max (-K) (min K x)‖ ≤ x^2/K := by
    rw [Real.norm_eq_abs,le_div_iff₀ hk]
    rcases le_total K x with he|he
    · rw [min_eq_left he,max_eq_right (by linarith),abs_of_nonneg (by linarith)]
      nlinarith [sq_nonneg (x-K),mul_nonneg (sub_nonneg.mpr he) hk.le]
    rw [min_eq_right he]
    rcases le_total (-K) x with h1|h1
    · rw [max_eq_right h1,sub_self,abs_zero,zero_mul]
      positivity
    rw [max_eq_left h1,abs_of_nonpos (by linarith)]
    nlinarith [sq_nonneg (x+K),mul_nonneg (sub_nonneg.mpr h1) hk.le]
  have hi' := (truncate hf hk).integrable (ν : Measure Counts)
  rw [←integral_sub h hi',←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (h.sub hi').norm (hi.div_const K) (fun x => hb (f x))).trans ?_)
  rw [integral_div]
  exact div_le_div_of_nonneg_right hu hk.le

theorem weak_moment (ht : Tendsto μ atTop (𝓝 ν)) (hf : Continuous f) (hc : 0 ≤ C)
    (hu : ∀ᶠ i in atTop, Integrable (fun N => f N ^ 2) (μ i : Measure Counts) ∧
      (∫ N, f N ^ 2 ∂(μ i : Measure Counts)) ≤ C) :
    Tendsto (fun i => ∫ N, f N ∂(μ i : Measure Counts)) atTop
      (𝓝 (∫ N, f N ∂(ν : Measure Counts))) := by
  obtain ⟨hi,hb⟩ := lower_integral ht (hf.pow 2) (fun N => sq_nonneg _) hc hu
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨K,hK⟩ := exists_gt (C/(ε/3))
  have hk := (div_nonneg hc (show (0:ℝ) ≤ ε/3 by positivity)).trans_lt hK
  have hsmall : C/K < ε/3 := (div_lt_iff₀ hk).mpr ((div_lt_iff₀' (by positivity)).mp hK)
  have ht' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht (truncate hf hk)
  filter_upwards [hu,Metric.tendsto_nhds.mp ht' (ε/3) (by positivity)] with i hm hn
  rw [Real.dist_eq] at hn ⊢
  have hx := abs_le.mp (trunc_error hf hk hm.1 hm.2)
  have hy := abs_le.mp (trunc_error hf hk hi hb)
  rw [abs_lt] at hn ⊢
  constructor <;> linarith

end Mimics.Stability

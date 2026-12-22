module

public import Mimics.TupleLaw
public import Mimics.GridEmbedding
public import Mimics.MixingInput

@[expose] public section
/-! Paper I §2.3. Integrate the ordered occurrence sum under the sampled
law at every real offset. The estimates also justify the infinite series. -/
noncomputable section
open MeasureTheory Work2.Model Set Filter
namespace Mimics.Sampling
variable {a B : ℝ} {r : ℕ} {P : Measure Counts} {F : SchwartzMap (Coordinates r) ℂ}

theorem term_bound (a θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ) (s : Sites r) (N : Counts) :
    ‖term a θ F s N‖ ≤ ‖F (loc a θ s)‖ := by
  by_cases hn : N ∈ active s <;> simp [term, hn]

theorem term_int [IsProbabilityMeasure P] (a θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ)
    (s : Sites r) : Integrable (term a θ F s) P :=
  (integrable_const _).indicator (active_meas _)

theorem norm_series [IsProbabilityMeasure P] (ha : 0 < a) (θ : ℝ)
    (F : SchwartzMap (Coordinates r) ℂ) :
    Summable (fun s => ∫ N, ‖term a θ F s N‖ ∂P) := by
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
    (summable_grid ha θ F).norm
  intro s
  simpa using integral_mono (term_int (P := P) a θ F s).norm
    (integrable_const ‖F (loc a θ s)‖) (term_bound a θ F s)

theorem series_int [IsProbabilityMeasure P] (ha : 0 < a) (θ : ℝ)
    (F : SchwartzMap (Coordinates r) ℂ) : Integrable (fun N => ∑' s, term a θ F s N) P := by
  have hm (s : Sites r) : Measurable (term a θ F s) :=
    measurable_const.indicator (active_meas s)
  have hs := (summable_grid ha θ F).norm
  refine (integrable_const (∑' s, ‖F (loc a θ s)‖)).mono'
    (Measurable.tsum hm).aestronglyMeasurable (ae_of_all _ fun N => ?_)
  have ht := Summable.of_nonneg_of_le (fun s => norm_nonneg (term a θ F s N))
    (fun s => term_bound a θ F s N) hs
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum (fun s => term_bound a θ F s N) hs)

theorem grid_expectation (h : Sampled a P) (ha : 0 < a) (θ : ℝ)
    (F : SchwartzMap (Coordinates r) ℂ) :
    HasSum (fun j : Sites r => (a^r : ℝ) • (F (loc a θ j) * (sineDensity (loc a θ j) : ℂ)))
      (∫ C, C.factorialSum F ∂fixed ha θ P) := by
  let _ := h.1
  have he : (fun N => (grid ha θ N).factorialSum F) =ᵐ[P] (fun N => ∑' s, term a θ F s N) :=
    h.2.1.mono fun _ hn => (label_series ha θ F hn).2
  rw [fixed, (embedding_grid ha θ).integral_map, integral_congr_ae he]
  have hh := hasSum_integral_of_summable_integral_norm (term_int a θ F)
    (norm_series (P := P) ha θ F)
  convert hh using 1
  funext s
  rw [term, integral_indicator_const _ (active_meas _), active_physical h θ]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

theorem sampled_order (h : Sampled a P) (ha : 0 < a) (hw : a * (1+B) ≤ 1)
    (θ : ℝ) (r : ℕ) : AtOrder B (fixed ha θ P) r := by
  let _ := h.1
  intro F hf
  refine ⟨(embedding_grid ha θ).ae_map_iff.mpr ?_,
    (embedding_grid ha θ).integrable_map_iff.mpr ?_, ?_⟩
  · exact h.2.1.mono fun _ hn => (label_series ha θ F hn).1
  · exact (series_int ha θ F).congr (h.2.1.mono fun _ hn => (label_series ha θ F hn).2.symm)
  · exact (grid_expectation h ha θ F).unique (quadrature ha hw hf θ)

end Mimics.Sampling

namespace Mimics
variable {a B : ℝ} {P : Measure Counts}

theorem sampled_mimic (h : Sampled a P) (ha : 0 < a) (hw : a * (1+B) ≤ 1) (θ : ℝ) :
    Mimic B (fixed ha θ P) :=
  ⟨(Measure.isProbabilityMeasure_map_iff (embedding_grid ha θ).measurable.aemeasurable).mpr h.1,
    fun r _ => Sampling.sampled_order h ha hw θ r⟩

theorem admissible_fixed (ha : 0 < a) (hB : 0 < B) (hw : a * (1+B) ≤ 1) :
    ∃ P, Sampled a P ∧ ∀ θ : ℝ, Mimic B (fixed ha θ P) := by
  have hu : a < 1 := by nlinarith
  obtain ⟨P,h,_⟩ := reference a ⟨ha,hu⟩
  exact ⟨P,h,sampled_mimic h ha hw⟩

theorem common_after_sample {Q : Measure Counts} {ha : 0 < a} (h : Sampled a P)
    (hw : a * (1+B) ≤ 1)
    (hc : ∃ μ : Measure Counts, 0 < μ.real univ ∧ ∀ R, FixedClass ha B R → μ ≤ R)
    (hq : FixedClass ha B Q) : Q = P :=
  common_after_reference h ⟨h.1, sampled_mimic h ha hw 0⟩ hc hq

end Mimics

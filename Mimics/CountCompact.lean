module

public import Mimics.StabilityInput
public import Mimics.BinaryLimit

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Stability
set_option maxHeartbeats 800000

variable {μ : ℕ → Law} {ν : Law} {C : ℝ}

theorem site_markov (h : Moment ν 1 C) (j : ℤ) (k : ℕ) (hk : 0 < k) :
    (ν : Measure Counts) {N | k ≤ N j} ≤ ENNReal.ofReal C / k := by
  have hm : Measurable (fun N : Counts => (N j:ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp (measurable_pi_apply _)
  obtain ⟨hi,hu⟩ := h j
  simp only [pow_one] at hi hu
  have h' := ENNReal.ofReal_le_ofReal hu
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Nat.cast_nonneg _)] at h'
  simp only [ENNReal.ofReal_natCast] at h'
  have hb := meas_ge_le_lintegral_div (μ:=(ν : Measure Counts)) hm.aemeasurable
    (ε:=(k:ℝ≥0∞)) (by positivity) (by finiteness)
  simpa using hb.trans (ENNReal.div_le_div_right h' k)

theorem compact_moment (hc : 0 ≤ C) :
    IsCompact (closure {ν : Law | Moment ν 1 C}) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℤ
  choose k hk using fun i => exists_nat_gt (C/(δ i:ℝ))
  let K := Set.univ.pi (fun i : ℤ => Set.Iic (k i))
  refine ⟨K,isCompact_univ_pi (fun i => (Set.finite_Iic _).isCompact),?_⟩
  rintro _ ⟨ν,hν,rfl⟩
  have he : Kᶜ ⊆ ⋃ i : ℤ, {N : Counts | k i ≤ N i} := by
    intro N hn
    by_contra h
    exact hn fun i _ => (show N i ≤ k i from le_of_not_ge fun hi => h (Set.mem_iUnion.mpr ⟨i,hi⟩))
  refine (measure_mono he).trans ((measure_iUnion_le _).trans
    (le_trans (tsum_le_tsum ?_) hd.le))
  intro i
  have hp : 0 < (δ i:ℝ) := by exact_mod_cast hδ i
  have hg : 0 < k i := by exact_mod_cast (div_nonneg hc hp.le).trans_lt (hk i)
  refine (site_markov hν i _ hg).trans ?_
  rw [ENNReal.div_le_iff (by positivity) (by finiteness)]
  change ENNReal.ofReal C ≤ (δ i:ℝ≥0∞) * k i
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul hp.le]
  exact ENNReal.ofReal_le_ofReal ((div_lt_iff₀' hp).mp (hk i)).le

theorem compact_counts (h : Bounds μ) :
    ∃ ν : Law, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  obtain ⟨C,hc,hu⟩ := h 1 zero_lt_one
  obtain ⟨ν,_,φ,hs,ht⟩ := (compact_moment hc).tendsto_subseq'
    (x:=μ) (hu.mono fun _ hn => subset_closure hn).frequently
  exact ⟨ν,φ,hs,ht⟩

theorem lower_integral (ht : Tendsto μ atTop (𝓝 ν)) {f : Counts → ℝ}
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (hc : 0 ≤ C)
    (hu : ∀ᶠ i in atTop, Integrable f (μ i : Measure Counts) ∧
      (∫ N, f N ∂(μ i : Measure Counts)) ≤ C) :
    Integrable f (ν : Measure Counts) ∧ (∫ N, f N ∂(ν : Measure Counts)) ≤ C := by
  have h := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μs:=fun n => (μ n : Measure Counts)) (μ:=(ν : Measure Counts)) hf hn
    (fun _ hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hG)
  have hg : (∫⁻ N, ENNReal.ofReal (f N) ∂(ν : Measure Counts)) ≤ ENNReal.ofReal C := by
    refine h.trans (liminf_le_of_le (h:=?_))
    intro b hb
    obtain ⟨i,hi,hu'⟩ := (hb.and hu).exists
    rw [←ofReal_integral_eq_lintegral_ofReal hu'.1 (ae_of_all _ hn)] at hi
    exact hi.trans (ENNReal.ofReal_le_ofReal hu'.2)
  have hi : Integrable f (ν : Measure Counts) := by
    refine ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simp_rw [Real.norm_of_nonneg (hn _)]
    exact hg.trans_lt ENNReal.ofReal_lt_top
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)] at hg
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hc).mp hg⟩

theorem limit_moment (ht : Tendsto μ atTop (𝓝 ν)) {r : ℕ} (hc : 0 ≤ C)
    (hu : ∀ᶠ i in atTop, Moment (μ i) r C) : Moment ν r C := by
  intro j
  have h : Continuous (fun N : Counts => (N j:ℝ)) :=
    (continuous_of_discreteTopology (f:=fun n : ℕ => (n:ℝ))).comp (continuous_apply j)
  exact lower_integral ht (h.pow r) (fun N => by positivity) hc (hu.mono fun _ hi => hi j)

end Mimics.Stability

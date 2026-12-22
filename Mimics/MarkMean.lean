module

public import Mimics.MarkHits
public import Mimics.Sample
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {T : Finset Slot} {χ : ℤ → ℝ}


def BoundedMeans (P : Measure Counts) : Prop :=
  ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ j : ℤ, (∫⁻ N, (N j:ℝ≥0∞) ∂P) ≤ K

theorem means {θ : ℝ} (hB : 0 < B) (hp : Mimic B (fixed ha θ P)) :
    BoundedMeans P := by
  let _ := hp.1
  obtain ⟨_,g,_⟩ := envelope_exists hB 1
  refine ⟨ENNReal.ofReal (momentCap g 1),ENNReal.ofReal_ne_top,fun j => ?_⟩
  let x := site a θ j
  obtain ⟨hi,hu⟩ := ordinary_moment zero_lt_one (hp.2 1 le_rfl) g x x (by linarith)
  simp only [pow_one,Set.Icc_self] at hi hu
  have ht := ENNReal.ofReal_le_ofReal hu
  have hh := (embedding_grid ha θ).integrable_map_iff.mp hi
  rw [fixed,(embedding_grid ha θ).integral_map] at ht
  simp only [Function.comp_def,x,Config.realCount,Config.count_singleton,grid_at,
    ENNReal.toReal_natCast] at ht hh
  rw [ofReal_integral_eq_lintegral_ofReal hh (ae_of_all _ fun _ => Nat.cast_nonneg _)] at ht
  simpa only [ENNReal.ofReal_natCast] using ht

theorem live_tsum (P : Measure Counts) (j : ℤ) :
    ∑' k : ℕ, P (live {(j,k)}) = ∫⁻ N, (N j:ℝ≥0∞) ∂P := by
  let f (k : ℕ) := (live {(j,k)}).indicator (1 : Counts → ℝ≥0∞)
  have he (N : Counts) : ∑' k : ℕ, f k N = (N j:ℝ≥0∞) := by
    rw [tsum_eq_sum (s:=range (N j))]
    · have h (k : ℕ) (hk : k ∈ range (N j)) : f k N = 1 := by
        simp [f,live,mem_range.mp hk]
      rw [sum_congr rfl h];simp
    · intro k hk
      simp [f,live,show ¬ k < N j from fun h => hk (mem_range.mpr h)]
  have hm (k : ℕ) : Measurable (f k) := measurable_const.indicator (live_meas _)
  simp_rw [←he]
  rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
  exact tsum_congr fun k => (lintegral_indicator_one (live_meas _)).symm

theorem finite_keep (hb : BoundedMeans P) (hμ : Fair μ) (hc : ProbCut χ) :
    ∀ᵐ w ∂ensemble P μ, (keep χ w).Finite := by
  obtain ⟨K,hk,hb⟩ := hb
  have ht (l : Slot) : ensemble P μ {w | l ∈ keep χ w} =
      P (live {l}) * ENNReal.ofReal (χ l.1) := by
    simpa only [coe_singleton,Set.singleton_subset_iff,prod_singleton] using keep_prob P hμ hc {l}
  apply ae_finite_setOfPred_mem (s:=fun l => {w | l ∈ keep χ w})
  simp_rw [ht]
  rw [tsum_prod (f:=fun j k => P (live {(j,k)}) * ENNReal.ofReal (χ j))]
  simp_rw [ENNReal.tsum_mul_right,live_tsum]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (fun j => mul_le_mul_left (hb j) (ENNReal.ofReal (χ j))))
  rw [ENNReal.tsum_mul_left,←ENNReal.ofReal_tsum_of_nonneg (fun j => (hc.pos j).le) hc.summ]
  exact ENNReal.mul_ne_top hk ENNReal.ofReal_ne_top

end Mimics.Pattern

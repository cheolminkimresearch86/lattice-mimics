module

public import Mimics.BatchMajorant

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {T : Finset Slot} {χ : ℤ → ℝ}

open Work2.Model.Config
variable {N : Counts} {r : ℕ} {F U : ℤ → ℝ} {θ : ℝ}

def hit (χ : ℤ → ℝ) (T : Finset Slot) := {w | T ⊆ cut χ w}
def item (χ U : ℤ → ℝ) (T : Finset Slot) :=
  (hit χ T).indicator (fun _ => weight U T)
def tally (χ U : ℤ → ℝ) (w : LabSpace) := ∑' T, item χ U T w

theorem hit_meas (χ : ℤ → ℝ) (T : Finset Slot) : MeasurableSet (hit χ T) :=
  (show MeasurableSet {S | T ⊆ S} from (Set.to_countable _).measurableSet).preimage (cut_meas χ)

theorem item_int [IsProbabilityMeasure P] (χ U : ℤ → ℝ) (T : Finset Slot) :
    Integrable (item χ U T) (ensemble P μ) := (integrable_const _).indicator (hit_meas _ _)

theorem item_mean [IsProbabilityMeasure P] (hb : BoundedMeans P) (hμ : Fair μ)
    (hc : ProbCut χ) (U : ℤ → ℝ) (T : Finset Slot) :
    (∫ w, item χ U T w ∂ensemble P μ) = massTerm P (fun i => χ i * U i) T := by
  rw [item,integral_indicator_const _ (hit_meas _ _),hit,cut_prob hb hμ hc,smul_eq_mul,
    massTerm,weight,weight,prod_mul_distrib,mul_assoc]

theorem item_norm [IsProbabilityMeasure P] (hb : BoundedMeans P) (hμ : Fair μ)
    (hc : ProbCut χ) (U : ℤ → ℝ) (T : Finset Slot) :
    (∫ w, ‖item χ U T w‖ ∂ensemble P μ) = ‖massTerm P (fun i => χ i * U i) T‖ := by
  rw [←item_mean hb hμ hc]
  unfold item
  simp_rw [norm_indicator_eq_indicator_norm]
  rw [integral_indicator_const _ (hit_meas _ _),integral_indicator_const _ (hit_meas _ _),
    smul_eq_mul,smul_eq_mul,norm_mul,Real.norm_of_nonneg measureReal_nonneg]

theorem item_sum (χ U : ℤ → ℝ) (w : LabSpace) :
    HasSum (fun T => item χ U T w) (∏ l ∈ cut χ w, (1 + U l.1)) := by
  rw [prod_one_add]
  have he (T : Finset Slot) (ht : T ∉ (cut χ w).powerset) : item χ U T w = 0 :=
    Set.indicator_of_notMem (fun h => ht (mem_powerset.mpr h)) _
  apply (summable_of_ne_finset_zero he).hasSum_iff.mpr
  rw [tsum_eq_sum he]
  exact sum_congr rfl fun T h => Set.indicator_of_mem (mem_powerset.mp h) _

theorem tally_mean [IsProbabilityMeasure P] (hb : BoundedMeans P) (hμ : Fair μ)
    (hc : ProbCut χ) (hs : Summable (massTerm P (fun i => χ i * U i))) :
    Integrable (tally χ U) (ensemble P μ) ∧
    (∫ w, tally χ U w ∂ensemble P μ) = ∑' T, massTerm P (fun i => χ i * U i) T := by
  have hn : Summable (fun T => ∫ w, ‖item χ U T w‖ ∂ensemble P μ) := by
    simp only [item_norm hb hμ hc]; exact hs.norm
  have hh := hasSum_integral_of_summable_integral_norm (fun T => item_int χ U T) hn
  simp only [item_mean hb hμ hc] at hh
  refine ⟨?_,hh.tsum_eq.symm⟩
  let G (T) (w) := ‖item χ U T w‖
  have hg (T) : Integrable (G T) (ensemble P μ) := (item_int _ _ _).norm
  have hv := hasSum_integral_of_summable_integral_norm hg (by
    simp only [G,norm_norm]; exact hn)
  have hi : Integrable (fun w => ∑' T, G T w) (ensemble P μ) := by
    by_contra hf
    have hu := hv.summable.le_tsum ∅ (fun T _ => integral_nonneg fun w => norm_nonneg _)
    rw [hv.tsum_eq,integral_undef hf] at hu
    norm_num [G,item,hit,weight] at hu
  exact hi.mono' (Measurable.tsum (fun T => measurable_const.indicator (hit_meas χ T))).aestronglyMeasurable
    (ae_of_all _ fun w => norm_tsum_le_tsum_norm (item_sum χ U w).summable.norm)

end Mimics.Pattern

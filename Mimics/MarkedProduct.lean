module

public import Mimics.BatchBand
public import Mimics.CutSeries

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {T : Finset Slot} {χ : ℤ → ℝ}

open Work2.Model.Config
variable {N : Counts} {r : ℕ} {F U : ℤ → ℝ} {θ : ℝ}

def generating (U : ℤ → ℝ) (z : ℝ) (Y : Multiset ℤ) :=
  z^Y.card * (Y.map U).prod

theorem tally_eq (χ U : ℤ → ℝ) (z : ℝ) :
    generating U z ∘ output χ = tally χ (fun i => z * U i - 1) := by
  funext w
  rw [tally,(item_sum _ _ _).tsum_eq]
  simp only [Function.comp_apply,output,bag,generating,Multiset.card_map,
    Multiset.map_map,add_sub_cancel]
  simp only [prod_mul_distrib,prod_const]
  rfl

theorem per_disk [IsProbabilityMeasure P] (hp : Mimic B (fixed ha θ P))
    (hc : ProbCut χ) (hf : BandSeq a θ B (fun i => χ i * U i)) (hb : BandSeq a θ B χ)
    (hu : ∀ i, 0 ≤ U i) (z : ℝ) :
    Summable (massTerm P (fun i => χ i * (z * U i - 1))) := by
  have hn (i) := mul_nonneg (hc.pos i).le (hu i)
  have hh := majorant hp ((hf.scale |z|).add hb) (fun i =>
    add_nonneg (mul_nonneg (abs_nonneg z) (hn i)) (hc.pos i).le)
  refine hh.of_norm_bounded fun T => ?_
  rw [massTerm,norm_mul,Real.norm_of_nonneg measureReal_nonneg,massTerm]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  rw [Real.norm_eq_abs,weight,abs_prod,weight]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => ?_
  rw [show χ l.1 * (z * U l.1 - 1) = z * (χ l.1 * U l.1) - χ l.1 by ring]
  simpa only [abs_mul,abs_of_nonneg (hn l.1),abs_of_pos (hc.pos l.1)] using
    abs_sub (z * (χ l.1 * U l.1)) (χ l.1)

theorem generating_mean [IsProbabilityMeasure P] (hm : BoundedMeans P) (hμ : Fair μ)
    (hc : ProbCut χ) {z : ℝ} (hs : Summable (massTerm P (fun i => χ i * (z * U i - 1)))) :
    Integrable (generating U z) (retained P μ χ) ∧
    (∫ Y, generating U z Y ∂retained P μ χ) =
      ∑' T, massTerm P (fun i => χ i * (z * U i - 1)) T := by
  have h := tally_mean hm hμ hc hs
  have ha := (output_meas χ).aemeasurable (μ:=ensemble P μ)
  have hg := (measurable_of_countable (generating U z)).aestronglyMeasurable
    (μ:=retained P μ χ)
  constructor
  · rw [retained,integrable_map_measure hg ha,tally_eq]
    exact h.1
  · rw [retained,integral_map ha hg]
    exact (congrArg (fun f => ∫ w, f w ∂ensemble P μ) (tally_eq χ U z)).trans h.2

end Mimics.Pattern

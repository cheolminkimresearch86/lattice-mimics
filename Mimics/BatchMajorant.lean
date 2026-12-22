module

public import Mimics.BatchLimit

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {T : Finset Slot} {χ : ℤ → ℝ}

open Work2.Model.Config
variable {N : Counts} {r : ℕ} {F U : ℤ → ℝ} {θ : ℝ}

theorem weight_nn (hF : ∀ i, 0 ≤ F i) (T : Finset Slot) : 0 ≤ weight F T :=
  prod_nonneg fun _ _ => hF _

theorem mass_nn (hF : ∀ i, 0 ≤ F i) (P : Measure Counts) (T : Finset Slot) :
    0 ≤ massTerm P F T := mul_nonneg measureReal_nonneg (weight_nn hF T)

theorem entry_int [IsProbabilityMeasure P] (F : ℤ → ℝ) (T : Finset Slot) :
    Integrable (entry F T) P := (integrable_const _).indicator (live_meas _)

theorem entry_mean (P : Measure Counts) (F : ℤ → ℝ) (T : Finset Slot) :
    (∫ N, entry F T N ∂P) = massTerm P F T :=
  integral_indicator_const _ (live_meas _)

theorem entry_norm (P : Measure Counts) (F : ℤ → ℝ) (T : Finset Slot) :
    (∫ N, ‖entry F T N‖ ∂P) = ‖massTerm P F T‖ := by
  unfold entry massTerm
  simp_rw [norm_indicator_eq_indicator_norm]
  rw [integral_indicator_const _ (live_meas _),norm_mul,Real.norm_of_nonneg measureReal_nonneg]
  rfl

theorem mass_control [IsProbabilityMeasure P] (hF : ∀ i, 0 ≤ F i)
    (hs : matched P F r) (hi : Integrable (partition F r) P) :
    Summable (fun A : Batch r => massTerm P F A.val) ∧ profile P F r ≤ perOrder P F r := by
  have hn (A : Batch r) (N : Counts) : 0 ≤ entry F A.val N :=
    Set.indicator_nonneg (fun _ _ => weight_nn hF _) _
  have hu (s : Finset (Batch r)) :
      ∑ A ∈ s, massTerm P F A.val ≤ perOrder P F r := by
    have he : ∀ A ∈ s, Integrable (entry F A.val) P := fun A _ => entry_int _ _
    have hm := integral_mono_ae (integrable_finsetSum s he) hi
      (hs.mono fun N hN => hN.sum_le_tsum s (fun A _ => hn A N))
    rw [integral_finsetSum s he] at hm
    simp only [entry_mean] at hm
    exact hm
  exact ⟨summable_of_sum_le (fun A => mass_nn hF _ _) hu,
    (summable_of_sum_le (fun A => mass_nn hF _ _) hu).tsum_le_of_sum_le hu⟩

theorem majorant [IsProbabilityMeasure P] (hp : Mimic B (fixed ha θ P))
    (hf : BandSeq a θ B F) (hn : ∀ i, 0 ≤ F i) : Summable (massTerm P F) := by
  obtain ⟨K,hK⟩ := match_bound hp hf
  have h (n) := mass_control hn (hK n).1 (hK n).2.1
  apply (Equiv.sigmaFiberEquiv (@Finset.card Slot)).summable_iff.mp
  apply (summable_sigma_of_nonneg (fun A => mass_nn hn _ _)).mpr
  exact ⟨fun r => (h r).1,Summable.of_nonneg_of_le
    (fun _ => tsum_nonneg fun _ => mass_nn hn _ _)
    (fun r => (h r).2.trans (hK r).2.2) (Real.summable_pow_div_factorial K)⟩

theorem recover_order [IsProbabilityMeasure P] (hs : Summable (massTerm P F)) (r : ℕ) :
    profile P F r = perOrder P F r := by
  have hh := hs.norm.comp_injective (Subtype.val_injective (p:=fun s => s.card = r))
  have ht := hasSum_integral_of_summable_integral_norm
    (fun A : Batch r => entry_int (P:=P) F A.val)
    (by simp only [entry_norm];exact hh)
  simp only [entry_mean] at ht
  exact ht.tsum_eq

theorem mass_equal [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : Mimic B (fixed ha θ P)) (hq : Mimic B (fixed ha θ Q))
    (hf : BandSeq a θ B F) (hs : Summable (massTerm P F)) (ht : Summable (massTerm Q F)) :
    ∑' T, massTerm P F T = ∑' T, massTerm Q F T := by
  have he (R : Measure Counts) [IsProbabilityMeasure R] (h : Summable (massTerm R F)) :
      HasSum (perOrder R F) (∑' T, massTerm R F T) := by
    convert h.hasSum.tsum_fiberwise Finset.card using 1
    exact funext fun n => (recover_order h n).symm
  apply (he P hs).unique
  convert he Q ht using 1
  funext n
  cases n with
  | zero => rw [(order_zero (P:=P) F).2.2,(order_zero (P:=Q) F).2.2]
  | succ n =>
    obtain ⟨f,h,d,hd,hb⟩ := hf
    rw [(match_series hp h hd hb n).2.2,(match_series hq h hd hb n).2.2]

end Mimics.Pattern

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

theorem live_inj (h : ∀ i, N i ≤ 1) (hl : N ∈ live T) :
    Set.InjOn Prod.fst (T : Set Slot) := by
  intro i hi j hj he
  have h1 := (hl i hi).trans_le (h _)
  have h2 := (hl j hj).trans_le (h _)
  exact Prod.ext he (by omega)

theorem simple_product (h : ∀ i, N i ≤ 1) (hn : ∀ i, 0 ≤ F i) (hs : Summable F)
    (S : Finset (Finset Slot)) :
    ∑ T ∈ S, entry F T N ≤ Real.exp (∑' i, F i) := by
  let D := (S.biUnion id).filter fun i => i.2 < N i.1
  have hd : N ∈ live D := fun _ h => (mem_filter.mp h).2
  have hsub (T) (ht : T ∈ S) (hT : N ∈ live T) : T ∈ D.powerset :=
    mem_powerset.mpr fun i hi => mem_filter.mpr ⟨mem_biUnion.mpr ⟨T,ht,hi⟩,hT i hi⟩
  calc
    _ = ∑ T ∈ S.filter (fun T => T ⊆ D), entry F T N := by
      symm
      refine sum_subset (filter_subset _ _) fun T ht hT => ?_
      exact Set.indicator_of_notMem (fun h' => hT
        (mem_filter.mpr ⟨ht,mem_powerset.mp (hsub T ht h')⟩)) _
    _ ≤ ∑ T ∈ D.powerset, entry F T N :=
      sum_le_sum_of_subset_of_nonneg (fun _ h => mem_powerset.mpr (mem_filter.mp h).2)
        (fun _ _ _ => Set.indicator_nonneg (fun _ _ => weight_nn hn _) _)
    _ = ∏ i ∈ D, (1 + F i.1) := by
      rw [prod_one_add]
      exact sum_congr rfl fun T ht => Set.indicator_of_mem
        (show N ∈ live T from fun l hl => hd l (mem_powerset.mp ht hl)) _
    _ ≤ ∏ i ∈ D, Real.exp (F i.1) :=
      prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (hn i.1))
        (fun i _ => by rw [add_comm];exact Real.add_one_le_exp _)
    _ ≤ _ := by
      rw [←Real.exp_sum, Real.exp_le_exp,←sum_image (f:=F) (live_inj h hd)]
      exact hs.sum_le_tsum _ fun _ _ => hn _

theorem binary_series [IsProbabilityMeasure P] (hp : ∀ᵐ N ∂P, ∀ j, N j ≤ 1)
    (hn : ∀ i, 0 ≤ F i) (hs : Summable F) :
    Summable (massTerm P F) ∧ ∑' T, massTerm P F T ≤ Real.exp (∑' i, F i) := by
  have hh (S : Finset (Finset Slot)) :
      ∑ T ∈ S, massTerm P F T ≤ Real.exp (∑' i, F i) := by
    have hi : ∀ T ∈ S, Integrable (entry F T) P := fun _ _ => entry_int _ _
    have h := integral_mono_ae (integrable_finsetSum S hi) (integrable_const _)
      (hp.mono fun _ hN => simple_product hN hn hs S)
    rw [integral_finsetSum S hi] at h
    simpa only [entry_mean,integral_const,probReal_univ,one_smul] using h
  exact ⟨summable_of_sum_le (fun _ => mass_nn hn _ _) hh,
    Real.tsum_le_of_sum_le (fun _ => mass_nn hn _ _) hh⟩

theorem simple_cut [IsProbabilityMeasure P] (hp : ∀ᵐ N ∂P, ∀ j, N j ≤ 1)
    (μ : ProbabilityMeasure Deck) (χ : ℤ → ℝ) :
    ∀ᵐ w ∂ensemble P μ, Set.InjOn Prod.fst (cut χ w : Set Slot) := by
  filter_upwards [show ∀ᵐ w ∂ensemble P μ, ∀ j, w.1 j ≤ 1 from
    Measure.quasiMeasurePreserving_fst.ae hp] with w hw
  apply live_inj hw
  by_cases h : (keep χ w).Finite
  · intro l hl
    change l ∈ (cut χ w : Set Slot) at hl
    rw [cut_eq χ h] at hl
    exact hl.1
  simp [cut,h,live]

end Mimics.Pattern
